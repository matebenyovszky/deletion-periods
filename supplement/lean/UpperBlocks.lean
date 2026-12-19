import LowerLimit
import DigitBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- Finite loss term for the cited upper bound of Öztürk, Theorem 1.4.
   Any selected primes greater than sqrt k absent from the period give
   disjoint blocks of unavailable moduli. -/
namespace Erdos1189.Upper
open Finset Deletion Real
set_option autoImplicit false
set_option maxHeartbeats 2700000

def block (k p : ℕ) := (Icc 1 (k/p)).image (fun t => p*t)

theorem blockMem {k p m : ℕ} (h : m ∈ block k p) (pos : 0 < p) :
    m ∈ Icc 1 k ∧ p ∣ m := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  obtain ⟨lo,hi⟩ := mem_Icc.mp ht
  exact ⟨mem_Icc.mpr ⟨Nat.mul_pos pos lo,by rw [mul_comm];exact (Nat.le_div_iff_mul_le pos).mp hi⟩,
    dvd_mul_right _ _⟩

theorem blockUnique {k p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lp : k < p*p) (lq : k < q*q) (a : m ∈ block k p) (b : m ∈ block k q) :
    p = q := by
  obtain ⟨hm,pm⟩ := blockMem a hp.pos
  have qm := (blockMem b hq.pos).2
  obtain ⟨lo,hi⟩ := mem_Icc.mp hm
  by_contra ne
  have co := hp.coprime_iff_not_dvd.mpr (fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have le := (Nat.le_of_dvd lo (co.mul_dvd_of_dvd_of_dvd pm qm)).trans hi
  rcases le_total p q with l|l
  · exact (not_le_of_gt lp) ((Nat.mul_le_mul_left p l).trans le)
  · rw [mul_comm] at le
    exact (not_le_of_gt lq) ((Nat.mul_le_mul_left q l).trans le)

theorem blockLoss {k p : ℕ} (hp : 0 < p) (hk : 0 < k) :
    (log (k:ℝ) - log (p:ℝ)) / p ≤ ∑ m ∈ block k p, (m:ℝ)⁻¹ := by
  have pp : (0:ℝ) < p := by positivity
  have kp : (0:ℝ) < k := by positivity
  have cut : (k:ℝ)/p < ((k/p:ℕ):ℝ) + 1 := by
    apply (div_lt_iff₀ pp).mpr
    exact_mod_cast (show k < (k/p+1)*p by
      rw [Nat.add_mul,one_mul,mul_comm]
      have := Nat.mod_add_div k p
      have := Nat.mod_lt k hp
      omega)
  have harm := log_add_one_le_harmonic (k/p)
  rw [Nat.cast_add,Nat.cast_one] at harm
  have est := (log_le_log (div_pos kp pp) cut.le).trans harm
  rw [log_div kp.ne' pp.ne',harmonic_eq_sum_Icc,Rat.cast_sum] at est
  rw [block,sum_image (fun _ _ _ _ h => Nat.mul_left_cancel hp h)]
  refine (div_le_div_of_nonneg_right est pp.le).trans ?_
  rw [Finset.sum_div]
  exact le_of_eq (sum_congr rfl fun t _ => by
    rw [Rat.cast_inv,Rat.cast_natCast,Nat.cast_mul,mul_inv_rev,div_eq_mul_inv])

theorem missing {D P : Finset ℕ} (g : Good D) {k : ℕ} (hk : 0 < k)
    (pr : ∀ p ∈ P, p.Prime) (big : ∀ p ∈ P, k < p*p)
    (absent : ∀ p ∈ P, ¬ p ∣ D.lcm id) :
    (∑ p ∈ P, (log (k:ℝ) - log (p:ℝ)) / p) +
    (∑ i ∈ D.filter (fun i => i ≤ k), (i:ℝ)⁻¹) ≤ (_root_.harmonic k:ℝ) := by
  let U := P.biUnion (block k)
  have dis : Set.PairwiseDisjoint (↑P : Set ℕ) (block k) := by
    intro p hp q hq ne
    exact disjoint_left.mpr fun _ a b => ne (blockUnique (pr p hp) (pr q hq) (big p hp) (big q hq) a b)
  have excl : Disjoint U (D.filter (fun i => i ≤ k)) := by
    refine disjoint_left.mpr ?_
    intro m hm hn
    obtain ⟨p,hp,mp⟩ := mem_biUnion.mp hm
    exact absent p hp (dvd_trans (blockMem mp (pr p hp).pos).2 (dvd_lcm (mem_filter.mp hn).1))
  have sub : U ∪ D.filter (fun i => i ≤ k) ⊆ Icc 1 k := by
    intro m hm
    rcases mem_union.mp hm with a|b
    · obtain ⟨p,hp,mp⟩ := mem_biUnion.mp a
      exact (blockMem mp (pr p hp).pos).1
    obtain ⟨md,le⟩ := mem_filter.mp b
    exact mem_Icc.mpr ⟨(g m md).le,le⟩
  have cost : (∑ p ∈ P, (log (k:ℝ) - log (p:ℝ)) / p) ≤ ∑ m ∈ U, (m:ℝ)⁻¹ := by
    unfold U
    rw [sum_biUnion dis]
    exact sum_le_sum fun p hp => blockLoss (pr p hp).pos hk
  refine (add_le_add cost le_rfl).trans ?_
  rw [← sum_union excl,harmonic_eq_sum_Icc,Rat.cast_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast]
  exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
#print axioms missing
#print axioms blockUnique
#print axioms blockLoss
end Erdos1189.Upper
