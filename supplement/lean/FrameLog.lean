import FactorialLog
import Frame
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Deletion.Frame
set_option autoImplicit false
open Finset

/-- A row has a unique prime-power tag: the small factor is
strictly smaller than the prime, so it is coprime to that prime. -/
theorem batchUnique {m q r : ℕ} (hm : m ∈ batch q) (hn : m ∈ batch r) : q = r := by
  by_cases a : IsPrimePow q
  · by_cases b : IsPrimePow r
    · rw [batch,if_pos a] at hm
      rw [batch,if_pos b] at hn
      obtain ⟨p,i,hp,ip,rfl⟩ := (isPrimePow_nat_iff _).mp a
      obtain ⟨l,j,hl,jp,rfl⟩ := (isPrimePow_nat_iff _).mp b
      rw [hp.pow_minFac ip.ne'] at hm
      rw [hl.pow_minFac jp.ne'] at hn
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
      obtain ⟨t,ht,eq⟩ := mem_image.mp hn
      obtain ⟨sp,sl⟩ := mem_Ico.mp hs
      obtain ⟨tp,tl⟩ := mem_Ico.mp ht
      have dv : p^i ∣ l^j*t := by rw [eq]; exact dvd_mul_right _ _
      have dw : l^j ∣ p^i*s := by rw [← eq]; exact dvd_mul_right _ _
      have same : p = l := by
        by_contra ne
        have pt := (hp.dvd_mul.mp (dvd_trans (dvd_pow_self p ip.ne') dv)).resolve_left
          (fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hl).mp (hp.dvd_of_dvd_pow h)))
        have ls := (hl.dvd_mul.mp (dvd_trans (dvd_pow_self l jp.ne') dw)).resolve_left
          (fun h => ne ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow h)).symm)
        have ha := Nat.le_of_dvd sp ls
        have hb := Nat.le_of_dvd tp pt
        omega
      subst l
      have ct := hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt tl) (Nat.le_of_dvd tp h))
      have cs := hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt sl) (Nat.le_of_dvd sp h))
      exact Nat.dvd_antisymm ((ct.pow_left i).dvd_of_dvd_mul_right dv)
        ((cs.pow_left j).dvd_of_dvd_mul_right dw)
    · simp [batch,b] at hn
  · simp [batch,a] at hm

theorem batchReciprocal {q : ℕ} (a : IsPrimePow q) :
    reciprocal (batch q) = harmonic q.minFac / (q:ℚ) := by
  have pos : 0 < q := by
    obtain ⟨p,i,hp,_,rfl⟩ := (isPrimePow_nat_iff _).mp a
    exact pow_pos hp.pos _
  unfold reciprocal harmonic
  rw [batch,if_pos a,sum_image (fun _ _ _ _ h => Nat.mul_left_cancel pos h),
    div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro t _
  rw [Nat.cast_mul,mul_inv_rev]

theorem harmonicLower (p : ℕ) (hp : 1 ≤ p) : Real.log (p:ℝ) ≤ (harmonic p:ℝ) := by
  have h := log_add_one_le_harmonic (p-1)
  have he : p-1+1 = p := by omega
  rw [he,harmonic_eq_sum_Icc,← Finset.Ico_add_one_right_eq_Icc,he] at h
  exact h

noncomputable def logTerm (q : ℕ) : ℝ :=
  if IsPrimePow q then Real.log (q.minFac:ℝ) / (q:ℝ) else 0

theorem batchLog (q : ℕ) : logTerm q ≤ (reciprocal (batch q):ℝ) := by
  by_cases a : IsPrimePow q
  · rw [logTerm,if_pos a,batchReciprocal a,Rat.cast_div,Rat.cast_natCast]
    exact div_le_div_of_nonneg_right (harmonicLower _ (Nat.minFac_pos q)) (Nat.cast_nonneg _)
  · simp [logTerm,reciprocal,batch,a]

theorem allBatches (x N : ℕ) :
    (∑ q ∈ range (x+1), (reciprocal (batch q):ℝ)) ≤ (reciprocal (frame x N):ℝ) := by
  have dis : Set.PairwiseDisjoint (↑(range (x+1)) : Set ℕ) batch := by
    intro q _ r _ ne
    exact disjoint_left.mpr (fun _ hm hn => ne (batchUnique hm hn))
  have eq : reciprocal (rows x) = ∑ q ∈ range (x+1), reciprocal (batch q) := by
    unfold reciprocal rows
    rw [sum_biUnion dis]
  have sub : rows x ⊆ frame x N := fun _ h => mem_insert_of_mem h
  have le : reciprocal (rows x) ≤ reciprocal (frame x N) :=
    sum_le_sum_of_subset_of_nonneg sub (fun m _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [← Rat.cast_sum, ← eq]
  exact_mod_cast le

theorem frameLog (x N : ℕ) (hx : 4 ≤ x) :
    Real.log (x:ℝ) - 1 + 1/(x:ℝ) ≤ (reciprocal (frame x N) : ℝ) :=
  (logLowerStrong x (by omega)).trans
    ((sum_le_sum (fun q _ => batchLog q)).trans (allBatches x N))

theorem batchLogReal (q : ℕ) :
    (if IsPrimePow q then Real.log (q.minFac:ℝ) / (q:ℝ) else 0) ≤
      ∑ t ∈ batch q, (t:ℝ)⁻¹ := by
  simpa only [logTerm,reciprocal,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using batchLog q

theorem extra (x N : ℕ) (f : ℕ → ℝ) (hx : 4 ≤ x)
    (h : ∀ q : ℕ, f q + (if IsPrimePow q then Real.log (q.minFac:ℝ) / (q:ℝ) else 0) ≤
      ∑ t ∈ batch q, (t:ℝ)⁻¹) :
    (∑ q ∈ Finset.range (x+1), f q) + (Real.log (x:ℝ) - 1 + 1/(x:ℝ)) ≤
      (reciprocal (frame x N) : ℝ) := by
  apply le_trans (add_le_add_right (logLowerStrong x (by omega)) _)
  rw [← sum_add_distrib]
  apply le_trans _ (allBatches x N)
  apply sum_le_sum
  intro q _
  simpa only [reciprocal,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using h q

#print axioms frameLog
#print axioms batchLogReal
#print axioms extra
end Deletion.Frame
