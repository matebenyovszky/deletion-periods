import Maximum
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Order.Interval.Finset.Nat
namespace Deletion.Frame
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Least common multiple of 1,...,x specified by its universal property. -/
structure Period (x N : ℕ) : Prop where
  pos : 0 < N
  div : ∀ m : ℕ, 0 < m → m ≤ x → m ∣ N
  least : ∀ M : ℕ, (∀ m : ℕ, 0 < m → m ≤ x → m ∣ M) → N ∣ M

variable {x N p j : ℕ}

theorem Period.large (per : Period x N) (hx : 4 ≤ x) : x < N := by
  have a := Nat.le_of_dvd per.pos (per.div x (by omega) le_rfl)
  by_contra h
  have eq : N = x := by omega
  have d := per.div (x-1) (by omega) (by omega)
  rw [eq] at d
  have b : x-1 ∣ 1 := by
    have := Nat.dvd_sub d (dvd_refl (x-1))
    rwa [show x - (x-1) = 1 by omega] at this
  have := Nat.eq_one_of_dvd_one b
  omega

theorem Period.bound (per : Period x N) (hp : p.Prime) (dv : p^(j+1) ∣ N) :
    p^(j+1) ≤ x := by
  by_contra h
  have pd : p ∣ N := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero j)) dv
  obtain ⟨Q,hq⟩ := pd
  have nq : N ∣ Q := by
    apply per.least
    intro m mp mx
    obtain ⟨t,mt⟩ := per.div m mp mx
    have pt : p ∣ t := by
      by_contra nt
      have cp := (hp.coprime_iff_not_dvd.mpr nt).pow_left (j+1)
      have := Nat.le_of_dvd mp (cp.dvd_of_dvd_mul_right (mt ▸ dv : p^(j+1) ∣ m*t))
      omega
    obtain ⟨u,tu⟩ := pt
    refine ⟨u,Nat.mul_left_cancel hp.pos ?_⟩
    rw [← hq,mt,tu,Nat.mul_left_comm]
  have qp : 0 < Q := Nat.pos_of_ne_zero (fun e => per.pos.ne' (by rw [hq,e,mul_zero]))
  have a := Nat.le_of_dvd qp nq
  have b := Nat.mul_lt_mul_of_pos_right hp.one_lt qp
  rw [one_mul,← hq] at b
  omega

theorem Period.gap (per : Period x N) (np : ¬ IsPrimePow (x+1)) :
    Period (x+1) N := by
  refine ⟨per.pos,?_,fun M all => per.least M (fun m mp hm => all m mp (by omega))⟩
  intro m mp mx
  by_cases a : m ≤ x
  · exact per.div m mp a
  have eq : m = x+1 := by omega
  apply (Nat.dvd_iff_prime_pow_dvd_dvd N m).mpr
  intro p k hp dv
  by_cases z : k=0
  · simp [z]
  have le := Nat.le_of_dvd mp dv
  have ne : p^k ≠ x+1 := fun e => np ((isPrimePow_nat_iff _).mpr ⟨p,k,hp,by omega,e⟩)
  exact per.div _ (pow_pos hp.pos _) (by omega)

theorem Period.jump (per : Period x N) (hp : p.Prime) (eq : p^(j+1) = x+1) :
    Period (x+1) (N*p) ∧ ∃ E, N = p^j * E ∧ p.Coprime E := by
  have ap := pow_pos hp.pos j
  have le : p^j ≤ x := by
    have h := Nat.mul_lt_mul_of_pos_left hp.one_lt ap
    rw [mul_one,← pow_succ,eq] at h
    omega
  obtain ⟨E,en⟩ := per.div _ ap le
  have ce : p.Coprime E := by
    apply hp.coprime_iff_not_dvd.mpr
    intro dv
    have bad : p^(j+1) ∣ N := by rw [en,pow_succ]; exact Nat.mul_dvd_mul_left _ dv
    have := per.bound hp bad
    omega
  refine ⟨⟨Nat.mul_pos per.pos hp.pos,?_,?_⟩,E,en,ce⟩
  · intro m mp mx
    by_cases b : m ≤ x
    · exact dvd_mul_of_dvd_left (per.div m mp b) _
    rw [show m = x+1 by omega,← eq,pow_succ]
    exact mul_dvd_mul (per.div _ ap le) (dvd_refl p)
  · intro M all
    obtain ⟨t,tm⟩ := per.least M (fun m mp hm => all m mp (by omega))
    have d := all (x+1) (by omega) le_rfl
    rw [tm,en,← eq,pow_succ,Nat.mul_assoc] at d
    have pt := ce.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left ap d)
    rw [tm]
    exact mul_dvd_mul (dvd_refl N) pt

#print axioms Period.jump
end Deletion.Frame
