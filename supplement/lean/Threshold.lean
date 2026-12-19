import PeriodBound
import Five

namespace Deletion.Digit
set_option autoImplicit false
open Finset
variable {N : ℕ} {D : Finset ℕ}

def hitsAt (a : D → Fin N) (m : D) (x : Fin N) : Prop :=
  (x.val:ℤ) ≡ ((a m).val:ℤ) [ZMOD (m.val:ℤ)]

/-- Everything in this predicate has finite type. The two assignments
    are independent. In the second one we ignore the deleted row z. -/
def Bad (N : ℕ) (D : Finset ℕ) : Prop :=
  ∃ (a b : D → Fin N) (z : D),
    (∀ x, ∃ m, hitsAt a m x) ∧
    (∀ m : D, ∃ x, hitsAt a m x ∧ ∀ l, hitsAt a l x → l = m) ∧
    ∀ x, ∃ m, m ≠ z ∧ hitsAt b m x

def res (pos : 0 < N) (z : ℤ) := Five.modFin z N pos

theorem congr (pos : 0 < N) (z : ℤ) {m : ℕ} (dv : m ∣ N) :
    ((res pos z).val:ℤ) ≡ z [ZMOD (m:ℤ)] := by
  apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr dv)
  rw [res,Five.modVal]
  exact Int.emod_emod _ _

theorem reduce (mi : MIN D) (red : Reducible D) (pos : 0 < N)
    (per : ∀ m ∈ D, m ∣ N) : Bad N D := by
  obtain ⟨r,mr⟩ := mi
  obtain ⟨V,lt,t,ct⟩ := red
  obtain ⟨z,hz,nz⟩ := Set.not_subset.mp lt.2
  let encode (s : ℕ → ℤ) (m : D) := res pos (s m.val)
  refine ⟨encode r,encode t,⟨z,hz⟩,?_,?_,?_⟩
  · intro x
    obtain ⟨m,hm,h⟩ := mr.1 x.val
    exact ⟨⟨m,hm⟩,Int.ModEq.trans h (congr pos _ (per _ hm)).symm⟩
  · intro m
    obtain ⟨x,hx,only⟩ := mr.2 _ m.property
    have d := per _ m.property
    refine ⟨res pos x,((congr pos x d).trans hx).trans (congr pos _ d).symm,?_⟩
    intro l hl
    have e := per _ l.property
    exact Subtype.ext (only _ l.property (((congr pos x e).symm.trans hl).trans (congr pos _ e)))
  · intro x
    obtain ⟨m,hm,h⟩ := ct x.val
    refine ⟨⟨m,lt.1 hm⟩,?_,Int.ModEq.trans h (congr pos _ (per _ (lt.1 hm))).symm⟩
    intro e
    exact nz ((show m = z from congrArg Subtype.val e) ▸ hm)

theorem restore (bad : Bad N D) (pos : 0 < N) (per : ∀ m ∈ D, m ∣ N) :
    MIN D ∧ Reducible D := by
  obtain ⟨a,b,z,cover,priv,drop⟩ := bad
  let dec (c : D → Fin N) (m : ℕ) : ℤ := if h : m ∈ D then (c ⟨m,h⟩).val else 0
  have eq (c : D → Fin N) (m : D) : dec c m.val = ((c m).val:ℤ) := by
    unfold dec
    rw [dif_pos m.property]
  have lift (c : D → Fin N) (m : D) (x : ℤ) (h : hitsAt c m (res pos x)) :
      Hits (dec c) m.val x := by
    rw [Hits,eq]
    exact (congr pos x (per _ m.property)).symm.trans h
  refine ⟨⟨dec a,?_,?_⟩,D.erase z.val,erase_ssubset z.property,dec b,?_⟩
  · intro x
    obtain ⟨m,h⟩ := cover (res pos x)
    exact ⟨m.val,m.property,lift a m x h⟩
  · intro m hm
    obtain ⟨x,hx,only⟩ := priv ⟨m,hm⟩
    refine ⟨x.val,?_,?_⟩
    · unfold Hits
      rw [eq a ⟨m,hm⟩]
      exact hx
    · intro l hl hit
      unfold Hits at hit
      rw [eq a ⟨l,hl⟩] at hit
      exact congrArg Subtype.val (only ⟨l,hl⟩ hit)
  · intro x
    obtain ⟨m,ne,h⟩ := drop (res pos x)
    exact ⟨m.val,mem_erase.mpr ⟨fun e => ne (Subtype.ext e),m.property⟩,lift b m x h⟩

def Checks : Prop :=
  ∀ n ∈ nine, ∀ D ∈ (divisors n).powerset,
    F n + 2 ≤ D.card → D.card ≤ 10 → D.lcm id = n → ¬ Bad n D

theorem threshold :
    Checks ↔ ∀ D : Finset ℕ, Good D → D.card ≤ 10 → MIN D → IRR D := by
  constructor
  · intro test D g le mi
    obtain ⟨a,ma⟩ := mi
    refine ⟨g,⟨a,ma.1⟩,?_⟩
    intro red
    obtain ⟨mem,sub,b⟩ := periods g ⟨a,ma⟩ red le
    exact test _ mem D (mem_powerset.mpr sub) b le rfl
      (reduce ⟨a,ma⟩ red (Nat.pos_of_ne_zero (nonzero g)) (fun _ hm => dvd_lcm hm))
  · intro h n _ D sub _ le eq bad
    have g : Good D := fun _ hm => (mem_filter.mp (mem_powerset.mp sub hm)).2.1
    subst n
    obtain ⟨mi,red⟩ := restore bad (Nat.pos_of_ne_zero (nonzero g)) (fun _ hm => dvd_lcm hm)
    exact (h D g le mi).2.2 red

#print axioms reduce
#print axioms restore
#print axioms threshold
end Deletion.Digit
