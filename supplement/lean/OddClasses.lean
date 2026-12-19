import OddTranslations

namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {D : Finset ℕ} {R : Finset (ℕ → ℤ)} {k : ℕ}

theorem finiteClasses (rel : (ℕ → ℤ) → (ℕ → ℤ) → Prop) [DecidableRel rel]
    (refl : ∀ r, rel r r) (trans : ∀ r s t, rel r s → rel s t → rel r t)
    (small : ∀ r s, Translates D r s → rel r s)
    (rep : Representatives D (Translates D) R)
    (size : ∀ r ∈ R, (R.filter (rel r)).card = k) :
    ∃ Q : Finset (ℕ → ℤ), R.card = Q.card * k ∧ Representatives D rel Q := by
  classical
  let f := fun r => R.filter (rel r)
  have same {r s} (hr : r ∈ R) (hs : s ∈ R) (h : rel r s) : f s = f r := by
    refine eq_of_subset_of_card_le ?_ (by unfold f;rw [size _ hr,size _ hs])
    intro t ht
    obtain ⟨mem,hit⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem,trans r s t h hit⟩
  have self (r) (hr : r ∈ R) : r ∈ f r := mem_filter.mpr ⟨hr,refl r⟩
  have chooseRep (C) (h : C ∈ R.image f) : ∃ r ∈ R, f r = C := mem_image.mp h
  choose! g mem eq using chooseRep
  have inj : Set.InjOn g ↑(R.image f) := by
    intro A ha B hb e
    exact (eq A ha).symm.trans ((congrArg f e).trans (eq B hb))
  refine ⟨(R.image f).image g,?_,?_,?_,?_⟩
  · rw [card_image_of_injOn inj]
    calc
      R.card = ∑ C ∈ R.image f, (R.filter (fun r => f r = C)).card :=
        card_eq_sum_card_image f R
      _ = ∑ _C ∈ R.image f, k := by
        apply sum_congr rfl
        intro C hc
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
        have fil : R.filter (fun s => f s = f r) = f r := by
          ext s
          rw [mem_filter]
          constructor
          · rintro ⟨hs,e⟩
            rw [← e]
            exact self _ hs
          · intro h
            obtain ⟨hs,t⟩ := mem_filter.mp h
            exact ⟨hs,same hr hs t⟩
        rw [fil]
        exact size r hr
      _ = _ := by rw [sum_const,smul_eq_mul]
  · intro r hr
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hr
    exact rep.1 _ (mem C hC)
  · intro r hr s hs h
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hr
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hs
    exact congrArg g ((eq C hC).symm.trans
      ((same (mem C hC) (mem B hB) h).symm.trans (eq B hB)))
  · intro r cov
    obtain ⟨s,hs,t⟩ := rep.2.2 _ cov
    have hc := mem_image_of_mem f hs
    have h : g (f s) ∈ f s := by
      have h0 := self _ (mem (f s) hc)
      rw [eq (f s) hc] at h0
      exact h0
    exact ⟨_,mem_image_of_mem g hc,trans _ _ _ (small _ _ t) (mem_filter.mp h).2⟩
#print axioms finiteClasses
end Deletion.Extremal.TwoShapes

