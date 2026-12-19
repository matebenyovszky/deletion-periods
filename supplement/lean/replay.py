"""Rebuild the 325 project modules and replay every one from its imports."""
import concurrent.futures as cf
from graphlib import TopologicalSorter
import os, re, sys, shutil, subprocess, tempfile, hashlib
from pathlib import Path

if not __debug__:
    raise SystemExit("Use Python without -O")
sys.stdout.reconfigure(encoding="utf-8")
root = Path(__file__).resolve().parent
sources = {p.stem:p for p in root.glob("*.lean")}
assert len(sources) == 325
env = dict(os.environ)
env["LEAN_PATH"] = os.pathsep.join([".", *(str(Path(x).resolve()) for x in
    env.get("LEAN_PATH","").split(os.pathsep) if x and x != ".")])
jobs = int(os.environ.get("REPLAY_JOBS","2"))
if len(sys.argv)==2:
    work = Path(sys.argv[1]).resolve()
    work.mkdir(parents=True,exist_ok=False)
else:
    tmp = tempfile.TemporaryDirectory()
    work = Path(tmp.name)
def run(*args):
    p = subprocess.run(["lean",*args],cwd=work,env=env,stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT,encoding="utf8")
    if p.returncode:
        raise RuntimeError((args,p.returncode,p.stdout))
    return p.stdout
version=run("--version")
print(version,flush=True)
assert "version 4.33.1," in version
graph=TopologicalSorter()
for m,p in sorted(sources.items()):
    s=p.read_text(encoding="utf-8-sig")
    assert not re.search(r"\b(sorry|axiom|admit|native_decide)\b",s),m
    deps=re.findall(r"^import (\S+)",s,re.M)
    assert all(i in sources or i.split('.')[0] in ('Lean','Init','Mathlib','Std') for i in deps)
    graph.add(m,*(i for i in deps if i in sources))
    shutil.copyfile(p,work/p.name)
    print("SOURCE",m,hashlib.sha256(p.read_bytes()).hexdigest())
graph.prepare()
def build(m):
    s=run("-j","2","-o",m+".olean",m+".lean")
    lines=re.findall(r"depends on axioms: \[([^\]]*)\]",s)
    num=len(lines)+s.count("does not depend on any axioms")
    assert num==sources[m].read_text(encoding="utf-8-sig").count("#print axioms")>0,m
    assert "sorryAx" not in s and all(set(x.split(", "))<=
      {"propext","Classical.choice","Quot.sound"} for x in lines),m
    return s,num
def replay(m):
    driver=work/("Replay_"+m+".lean")
    driver.write_text(f'import LeanChecker\n#eval do\n  replayFromImports `{m}\n  IO.println "replaying {m}"\n',encoding="utf8")
    s=run("-j","2",driver.name)
    assert s.splitlines().count("replaying "+m)==1,m
    return s,0
todo,checks,active=[],[],{}
built=set()
done=set()
n=0
with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
    while graph.is_active() or active or checks or todo:
        todo.extend(graph.get_ready())
        while len(active)<jobs and (todo or checks):
            task,m=(build,todo.pop()) if todo else (replay,checks.pop())
            active[pool.submit(task,m)]=(task,m)
        finished,_=cf.wait(active,return_when=cf.FIRST_COMPLETED)
        for f in finished:
            task,m=active.pop(f)
            s,num=f.result()
            if task==build:
                print("Checking",m,flush=True)
                graph.done(m)
                built.add(m)
                checks.append(m)
                n+=num
            else:
                done.add(m)
            print(s,end="",flush=True)
assert built==done==set(sources)
assert all(p.read_bytes()==(work/p.name).read_bytes() for p in sources.values())
print(f"SUMMARY modules={len(done)} axiom_reports={n}")
print("PASS")
