import AuditCapacity
namespace Deletion.AuditData
open Finset Residues
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {N P : ℕ} {a : ℕ → ℤ}
def ruleOut (N : ℕ) : List ℕ → ℕ → ℕ → List ℕ → Bool
  | [], _, h, _ => h != 0
  | m::ms, P, holes, pr =>
    if budget N (m::ms) < pop N holes then true else
    (List.range (Nat.gcd P m)).all fun r =>
      let v := mask N m r
      let fresh := holes &&& v
      let rest := pr.map (fun x => cut x v)
      if fresh = 0 ∨ 0 ∈ rest then true
      else ruleOut N ms (Nat.lcm P m) (cut holes v) (fresh::rest)

theorem ruleOutSound (ms : List ℕ) (ok : ∀ m ∈ ms, Valid N m) (nd : ms.Nodup)
    (can : Canonical P a ms) (h : ℕ) (pr : List ℕ) (live : Live N a ms h pr)
    (bound : Bounded N h) (cov : Fits N a ms h) :
    ruleOut N ms P h pr ≠ true := by
  induction ms generalizing P h pr with
  | nil =>
    have zero : h = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : h.testBit i = true
      · obtain ⟨m,hm,_⟩ := cov i (bound i hi) hi
        exact (List.not_mem_nil hm).elim
      simp [hi]
    simp [ruleOut,zero]
  | cons m ms ih =>
    obtain ⟨nm,dist⟩ := List.nodup_cons.mp nd
    obtain ⟨⟨r,rr⟩,next⟩ := can
    have valid := ok m List.mem_cons_self
    have lt := r.isLt.trans_le (Nat.le_of_dvd valid.1 (Nat.gcd_dvd_right P m))
    let v := mask N m r.val
    have matchRow (i : ℕ) (hi : i < N) : v.testBit i = true ↔ Hits a m (i:ℤ) := by
      rw [show v = mask N m r.val from rfl,bitMask valid hi lt]
      exact ⟨fun z => z.trans rr.symm,fun z => Int.ModEq.trans z rr⟩
    let fresh := h &&& v
    let rest := pr.map (fun x => cut x v)
    have cont : Live N a ms (cut h v) (fresh::rest) := by
      constructor
      · intro d hd
        obtain ⟨i,hi,hb,hit,only⟩ := live.1 d (List.mem_cons_of_mem _ hd)
        refine ⟨i,hi,(bitCut _ _ _).mpr ⟨hb,?_⟩,hit,
          fun j hj => only j (List.mem_cons_of_mem _ hj)⟩
        intro bit
        exact nm ((only m List.mem_cons_self ((matchRow i hi).mp bit)).symm ▸ hd)
      · intro x hx
        rcases List.mem_cons.mp hx with eq|tail
        · subst x
          obtain ⟨i,hi,hb,hit,only⟩ := live.1 m List.mem_cons_self
          refine ⟨i,hi,?_,?_⟩
          · rw [show fresh = h &&& v from rfl,Nat.testBit_and,hb,(matchRow i hi).mpr hit]
            rfl
          · intro j hj row
            exact nm ((only j (List.mem_cons_of_mem _ hj) row) ▸ hj)
        · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp tail
          obtain ⟨i,hi,hb,avoid⟩ := live.2 y hy
          exact ⟨i,hi,(bitCut _ _ _).mpr ⟨hb,fun t => avoid m List.mem_cons_self
              ((matchRow i hi).mp t)⟩,fun j hj => avoid j (List.mem_cons_of_mem _ hj)⟩
    have liveNZ (y : ℕ) (hy : y ∈ fresh::rest) : y ≠ 0 := by
      obtain ⟨i,_,hit,_⟩ := cont.2 y hy
      exact nonemptyBit _ i hit
    intro good
    have le := (popLower N h N bound).trans (fitBound N a _ h ok cov)
    rw [ruleOut,if_neg (not_lt.mpr le),List.all_eq_true] at good
    have step := good r.val (List.mem_range.mpr r.isLt)
    change (if fresh = 0 ∨ 0 ∈ rest then true else
      ruleOut N ms (Nat.lcm P m) (cut h v) (fresh::rest)) = true at step
    rw [if_neg (show ¬ (fresh = 0 ∨ 0 ∈ rest) from
      fun t => t.elim (liveNZ _ List.mem_cons_self)
        (fun z => liveNZ 0 (List.mem_cons_of_mem _ z) rfl))] at step
    have left : Fits N a ms (cut h v) := by
      intro i hi hb
      obtain ⟨b,abs⟩ := (bitCut ..).mp hb
      obtain ⟨d,hd,hit⟩ := cov i hi b
      rcases List.mem_cons.mp hd with rfl|hd
      · exact (abs ((matchRow i hi).mpr hit)).elim
      exact ⟨d,hd,hit⟩
    exact ih (fun i hi => ok i (List.mem_cons_of_mem _ hi)) dist next _ _ cont
      (fun i hb => bound i ((bitCut ..).mp hb).1) left step

theorem noMin (ms : List ℕ) (N : ℕ) (pos : 0 < N) (nd : ms.Nodup)
    (ok : ∀ m ∈ ms, Valid N m)
    (check : ruleOut N ms 1 (2^N-1) [] = true) :
    ¬ MIN ms.toFinset := by
  intro mi
  obtain ⟨a,can,cover,priv⟩ := (restrictSearch ms (fun m hm => (ok m hm).1)).2.mp mi
  apply ruleOutSound ms ok nd can _ _ _ _ _ check
  · refine ⟨?_,by simp⟩
    intro m hm
    obtain ⟨x,hit,only⟩ := priv m (List.mem_toFinset.mpr hm)
    obtain ⟨lt,eq⟩ := norm pos x
    refine ⟨_,lt,by rw [Nat.testBit_two_pow_sub_one];exact decide_eq_true lt,
      (eq.symm.of_dvd (Int.natCast_dvd_natCast.mpr (ok _ hm).2.1)).trans hit,?_⟩
    intro d hd h
    exact only d (List.mem_toFinset.mpr hd)
      ((eq.of_dvd (Int.natCast_dvd_natCast.mpr (ok _ hd).2.1)).trans h)
  · intro i hi
    rw [Nat.testBit_two_pow_sub_one] at hi
    exact of_decide_eq_true hi
  · intro i _ _
    obtain ⟨m,hm,hit⟩ := cover i
    exact ⟨m,List.mem_toFinset.mp hm,hit⟩
#print axioms ruleOutSound
#print axioms noMin
end Deletion.AuditData
