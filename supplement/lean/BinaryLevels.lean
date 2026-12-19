import Prefix

namespace Deletion.BinaryTail
set_option autoImplicit false
open Finset

/-- Two possible shapes at each binary level, including level zero. -/
theorem shape {p m a : ℕ} (hp : p.Prime) (dv : m ∣ p*2^a) :
    ∃ i ≤ a, m = 2^i ∨ m = p*2^i := by
  by_cases d : p ∣ m
  · obtain ⟨n,rfl⟩ := d
    obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (Nat.dvd_of_mul_dvd_mul_left hp.pos dv)
    exact ⟨i,hi,Or.inr (by rw [e])⟩
  · obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      ((hp.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left dv)
    exact ⟨i,hi,Or.inl e⟩

theorem atLevel {m p i : ℕ} (hp : p.Prime) (dv : m ∣ p*2^(i+1)) (nd : ¬ m ∣ p*2^i) :
    m = 2^(i+1) ∨ m = p*2^(i+1) := by
  obtain ⟨j,hj,e⟩ := shape hp dv
  have eq : j = i+1 := by
    by_contra ne
    have d := Nat.pow_dvd_pow 2 (show j ≤ i by omega)
    apply nd
    rcases e with rfl|rfl
    · exact dvd_mul_of_dvd_right d _
    · exact mul_dvd_mul (dvd_refl _) d
  rwa [← eq]

/-- Every level-zero row is p. All higher rows are even. -/
theorem labelled {D : Finset ℕ} {p a : ℕ} (hp : p.Prime) (odd : Odd p) (g : Good D)
    (lc : D.lcm id = p*2^a) :
    ∃ lev : ℕ → ℕ, (∀ m ∈ D, lev m ≤ a ∧ (m = 2^(lev m) ∨ m = p*2^(lev m)) ∧
      (lev m = 0 ↔ Odd m)) ∧ ∃ m ∈ D, lev m = a := by
  classical
  have ex (m : ℕ) (hm : m ∈ D) := shape hp (show m ∣ p*2^a by rw [← lc]; exact dvd_lcm hm)
  let lev (m : ℕ) := if h : m ∈ D then (ex m h).choose else 0
  have spec (m : ℕ) (hm : m ∈ D) : lev m ≤ a ∧ (m = 2^(lev m) ∨ m = p*2^(lev m)) := by
    unfold lev
    rw [dif_pos hm]
    exact (ex m hm).choose_spec
  refine ⟨lev,?_,?_⟩
  · intro m hm
    obtain ⟨le,eq⟩ := spec m hm
    refine ⟨le,eq,?_⟩
    constructor
    · intro z
      rw [z,pow_zero,mul_one] at eq
      exact (eq.resolve_left (g m hm).ne') ▸ odd
    · intro om
      by_contra pos
      have d : 2 ∣ 2^lev m := dvd_pow_self 2 pos
      have dv : 2 ∣ m := eq.elim (fun h => h.symm ▸ d)
        (fun h => h.symm ▸ dvd_mul_of_dvd_right d p)
      exact (Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr om)) dv
  · by_contra! no
    cases a with
    | zero =>
      have empty : D = ∅ := by
        apply eq_empty_of_forall_notMem
        intro m hm
        exact no m hm (Nat.eq_zero_of_le_zero (spec m hm).1)
      simp [empty,hp.ne_one.symm] at lc
    | succ i =>
      have dvd : D.lcm id ∣ p*2^i := by
        apply Finset.lcm_dvd
        intro m hm
        obtain ⟨le,eq⟩ := spec m hm
        have ne := no m hm
        have d := Nat.pow_dvd_pow 2 (show lev m ≤ i by omega)
        exact eq.elim (fun h => h.symm ▸ dvd_mul_of_dvd_right d p)
          (fun h => h.symm ▸ mul_dvd_mul (dvd_refl p) d)
      rw [lc] at dvd
      have le := Nat.le_of_dvd (pow_pos (by decide : 0 < (2:ℕ)) i)
        (Nat.dvd_of_mul_dvd_mul_left hp.pos dvd)
      rw [pow_succ] at le
      have := pow_pos (by decide : 0 < (2:ℕ)) i
      omega

theorem levels {D : Finset ℕ} {p a : ℕ} (hp : p.Prime) (odd : Odd p) (g : Good D)
    (lc : D.lcm id = p*2^a) :
    (∀ i : ℕ, ∀ m ∈ D, m ∣ p*2^(i+1) → ¬ m ∣ p*2^i → m = 2^(i+1) ∨ m = p*2^(i+1)) ∧
    ∃ lev : ℕ → ℕ, (∀ m ∈ D, lev m ≤ a ∧ (m = 2^(lev m) ∨ m = p*2^(lev m))) ∧
      (∃ m ∈ D, lev m = a) := by
  obtain ⟨lev,h,top⟩ := labelled hp odd g lc
  exact ⟨fun _ _ _ dv nd => atLevel hp dv nd,lev,fun m hm => ⟨(h m hm).1,(h m hm).2.1⟩,top⟩

theorem weight {p a : ℕ} (hp : p.Prime) : Digit.F (p*2^a)+1 = a+p := by
  have two : 0 < (2:ℕ) := by decide
  rw [Prefix.F_mul hp.pos (pow_pos two a),Prefix.F_pow two,Prefix.F_prime hp,
    Prefix.F_prime Nat.prime_two]
  have := hp.pos
  omega

#print axioms levels
#print axioms weight
end Deletion.BinaryTail

