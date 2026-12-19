import FrameRows
namespace Deletion.Frame
set_option autoImplicit false
open Finset

theorem mem_rows (x m : ℕ) :
    m ∈ rows x ↔ ∃ p j t : ℕ, p.Prime ∧ 0 < j ∧ p^j ≤ x ∧ 1 ≤ t ∧ t < p ∧ p^j*t = m := by
  constructor
  · intro hm
    obtain ⟨q,hq,hb⟩ := mem_biUnion.mp hm
    unfold batch at hb
    split at hb
    next pp =>
      obtain ⟨p,j,hp,jp,rfl⟩ := (isPrimePow_nat_iff _).mp pp
      rw [hp.pow_minFac jp.ne'] at hb
      obtain ⟨t,ht,eq⟩ := mem_image.mp hb
      exact ⟨p,j,t,hp,jp,Nat.le_of_lt_succ (mem_range.mp hq),
        (mem_Ico.mp ht).1,(mem_Ico.mp ht).2,eq⟩
    simp at hb
  · rintro ⟨p,j,t,hp,jp,le,lo,hi,rfl⟩
    refine mem_biUnion.mpr ⟨p^j,mem_range.mpr (Nat.lt_succ_of_le le),?_⟩
    have q := (isPrimePow_nat_iff _).mpr ⟨p,j,hp,jp,rfl⟩
    rw [batch,if_pos q,hp.pow_minFac jp.ne']
    exact mem_image.mpr ⟨t,mem_Ico.mpr ⟨lo,hi⟩,rfl⟩

def primes (x : ℕ) := (range (x+1)).filter Nat.Prime
def layer (p : ℕ) := (Ico 1 p).image (fun t => p*t)
def harmonic (p : ℕ) : ℚ := ∑ t ∈ Ico 1 p, (t:ℚ)⁻¹

theorem sep {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    Disjoint (layer p) (layer q) := by
  rw [disjoint_left]
  intro m hm hn
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
  obtain ⟨t,ht,et⟩ := mem_image.mp hn
  have dv : p ∣ q*t := et.symm ▸ dvd_mul_right p s
  have dw : q ∣ p*s := et ▸ dvd_mul_right q t
  have pt := (hp.dvd_mul.mp dv).resolve_left (fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have qs := (hq.dvd_mul.mp dw).resolve_left (fun h => ne.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
  obtain ⟨sp,sl⟩ := mem_Ico.mp hs
  obtain ⟨tp,tl⟩ := mem_Ico.mp ht
  have a := Nat.le_of_dvd sp qs
  have b := Nat.le_of_dvd tp pt
  omega

theorem lower (x N : ℕ) :
    (∑ p ∈ primes x, harmonic p / (p:ℚ)) ≤ reciprocal (frame x N) := by
  have sub : (primes x).biUnion layer ⊆ frame x N := by
    intro m hm
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hm
    obtain ⟨le,pr⟩ := mem_filter.mp hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    apply mem_insert_of_mem
    apply (mem_rows _ _).mpr
    exact ⟨p,1,t,pr,by decide,by rw [pow_one];exact Nat.le_of_lt_succ (mem_range.mp le),
      (mem_Ico.mp ht).1,(mem_Ico.mp ht).2,by rw [pow_one]⟩
  have dis : Set.PairwiseDisjoint (↑(primes x) : Set ℕ) layer := by
    intro p hp q hq ne
    exact sep (mem_filter.mp hp).2 (mem_filter.mp hq).2 ne
  have eq : reciprocal ((primes x).biUnion layer) =
      ∑ p ∈ primes x, harmonic p / (p:ℚ) := by
    unfold reciprocal
    rw [sum_biUnion dis]
    apply sum_congr rfl
    intro p hp
    have pos := (mem_filter.mp hp).2.pos
    unfold layer harmonic
    rw [sum_image (fun a _ b _ h => Nat.mul_left_cancel pos h),div_eq_mul_inv,Finset.sum_mul]
    apply sum_congr rfl
    intro t _
    rw [Nat.cast_mul,mul_inv_rev]
  rw [← eq]
  exact sum_le_sum_of_subset_of_nonneg sub
    (fun m _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The digit-frame proposition, with x=4 included.  The proof builds
the frame by coprime splits at successive prime powers. -/
theorem proposition24 (x : ℕ) (hx : 4 ≤ x) :
    ∃ N, Period x N ∧ IRR (frame x N) ∧ (frame x N).card = 1 + weight x ∧
      (∑ p ∈ primes x, harmonic p / (p:ℚ)) ≤ reciprocal (frame x N) := by
  obtain ⟨N,b⟩ := build x hx
  exact ⟨N,b.per,b.irr,b.size,lower x N⟩

#print axioms mem_rows
#print axioms lower
#print axioms proposition24
/-- The non-asymptotic input to the analytic lower bound.
    It applies at every intermediate k, not just at a frame size. -/
theorem finiteBound (x k : ℕ) (hx : 4 ≤ x) (hk : 1 + weight x ≤ k) :
    ∃ s, Maximum k s ∧ (∑ p ∈ primes x, harmonic p / (p:ℚ)) ≤ s := by
  obtain ⟨N,_,h,len,lo⟩ := proposition24 x hx
  have five : 5 ≤ 1 + weight x := by
    have le : weight 4 ≤ weight x := by
      unfold weight
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
    have four : weight 4 = 4 := by decide +kernel
    omega
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨s,a⟩ := attained _ five
    exact ⟨s,a,lo.trans (a.2 _ h len)⟩
  | succ k le ih =>
    obtain ⟨s,a,lb⟩ := ih
    obtain ⟨t,b⟩ := attained (k+1) (by omega)
    exact ⟨t,b,lb.trans (strict a b).le⟩

#print axioms finiteBound
end Deletion.Frame
