import RhoBounds
namespace Deletion.Rho
open Finset Block
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Extends (S : Finset ℕ) (k : ℕ) : Prop :=
  ∃ (D : Finset ℕ) (a : ℕ), Good D ∧ MIN D ∧ D.card = k ∧ S ⊆ D ∧
    0 < a ∧ a*9 ∈ D ∧ a*9 ∉ S ∧ ∀ m ∈ D, m ∣ a*9*5

theorem extend {S : Finset ℕ} {k : ℕ} (h : Extends S k) : Extends S (k+1) := by
  obtain ⟨D,a,g,mi,rfl,sub,ha,he,miss,old⟩ := h
  have b := binaryBlock a ha
  have exp := b.imageMin old (Subset.refl _) mi
  refine ⟨expand (a*9) (Binary a) D,a*2,?_,exp,?_,?_,by omega,?_,?_,?_⟩
  · intro m hm
    rcases (memExpand _ _ _ _).mp hm with ⟨md,_⟩|⟨mb,_⟩
    · exact g m md
    · simp only [Binary,mem_insert,mem_singleton] at mb
      omega
  · have dis : Disjoint (D.erase (a*9)) (Binary a) := disjoint_left.mpr
      (fun m md mb => b.fresh mb (old m (mem_erase.mp md).2))
    have dc := card_pos.mpr (show D.Nonempty from ⟨a*9,he⟩)
    rw [expand,if_pos he,card_union_of_disjoint dis,card_erase_of_mem he,b.size]
    omega
  · intro m hm
    exact (memExpand _ _ _ _).mpr (Or.inl ⟨sub hm,fun eq => miss (eq ▸ hm)⟩)
  · rw [show a*2*9 = a*9*2 by omega]
    exact (memExpand _ _ _ _).mpr (Or.inr ⟨b.top,he⟩)
  · intro hs
    rw [show a*2*9 = a*9*2 by omega] at hs
    exact b.fresh b.top (old _ (sub hs))
  · intro m hm
    rcases (memExpand _ _ _ _).mp hm with ⟨md,_⟩|⟨mb,_⟩
    · rw [show a*2*9*5 = (a*9*5)*2 by omega]
      exact dvd_mul_of_dvd_left (old m md) _
    · rw [show a*2*9*5 = (a*9*2)*5 by omega]
      exact dvd_mul_of_dvd_left (b.divides mb) _

def nine : Finset ℕ := {2,3,8,9,12,18,24,36,72}
theorem base : Extends nine 11 := by
  refine ⟨Eleven.big,16,?_,Eleven.min11,?_,?_,by decide,?_,?_,?_⟩
  all_goals simp only [Good,Eleven.big,nine] <;> decide +kernel

theorem cover : ∃ a, Covers nine a := by
  let r (m : ℕ) := if m = 72 then (13:ℤ) else (Eleven.a10 m:ℤ)
  have link : ∀ t ∈ Ozturk104.small, t.d ∈ nine ∧ r t.d = t.a ∧ t.a < t.d := by
    unfold r
    decide +kernel
  refine ⟨r,?_⟩
  intro x
  obtain ⟨t,ht,hx⟩ := Ozturk104.covers_small x
  obtain ⟨mem,eq,lt⟩ := link t ht
  refine ⟨t.d,mem,?_⟩
  unfold Hits Int.ModEq
  rw [eq,← Int.natCast_emod,Nat.mod_eq_of_lt lt]
  exact hx

theorem allNine {k : ℕ} (hk : 11 ≤ k) : Occurs k 9 := by
  have h : Extends nine k := by
    induction k,hk using Nat.le_induction with
    | base => exact base
    | succ k _ ih => exact extend ih
  obtain ⟨D,_,g,mi,sz,sub,_⟩ := h
  exact ⟨D,g,mi,sz,leastNine g mi sub cover (by decide +kernel)⟩
#print axioms extend
#print axioms base
#print axioms cover
#print axioms allNine
end Deletion.Rho

