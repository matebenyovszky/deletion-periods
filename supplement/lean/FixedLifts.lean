import Repeated144
namespace Deletion.Pin
open Finset
set_option autoImplicit false

def Fixed (b : ℕ → ℤ) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, b i ≡ b j [ZMOD (n:ℤ)]

variable {D A : Finset ℕ} {b : ℕ → ℤ} {n i j : ℕ}

theorem Fixed.start (b : ℕ → ℤ) (A : Finset ℕ) : Fixed b A 1 := by
  intro i hi j hj
  simp [Int.ModEq]

theorem Fixed.binary (p : Fixed b A n) (s : Separate D b) (sub : A ⊆ D)
    (hi : i ∈ A) (di : i ∣ n*2) : Fixed b (A.erase i) (n*2) := by
  have aux {x : ℕ} (h : x ∈ A.erase i) : ∃ t : ℤ, b x-b i = n*t ∧ ¬ 2 ∣ t := by
    obtain ⟨ne,m⟩ := mem_erase.mp h
    obtain ⟨t,ht⟩ := (p i hi x m).dvd
    refine ⟨t,ht,fun dv => s i (sub hi) x (sub m) ne.symm ?_⟩
    apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr di)
    rw [Int.modEq_iff_dvd,ht,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_dvd_mul_left _ dv
  intro x hx y hy
  obtain ⟨u,hu,nu⟩ := aux hx
  obtain ⟨v,hv,nv⟩ := aux hy
  rw [Int.modEq_iff_dvd,show b y-b x = (b y-b i)-(b x-b i) by omega,
    hv,hu,← mul_sub,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_dvd_mul_left _ (by omega : 2 ∣ v-u)

theorem Fixed.ternary (p : Fixed b A n) (s : Separate D b) (sub : A ⊆ D)
    (hi : i ∈ A) (hj : j ∈ A) (ne : i ≠ j) (di : i ∣ n*3) (dj : j ∣ n*3) :
    Fixed b ((A.erase i).erase j) (n*3) := by
  intro x hx y hy
  obtain ⟨xj,xh⟩ := mem_erase.mp hx
  obtain ⟨xi,xm⟩ := mem_erase.mp xh
  obtain ⟨yj,yh⟩ := mem_erase.mp hy
  obtain ⟨yi,ym⟩ := mem_erase.mp yh
  have vi := Int.natCast_dvd_natCast.mpr di
  have vj := Int.natCast_dvd_natCast.mpr dj
  rw [Nat.cast_mul,Nat.cast_ofNat] at vi vj ⊢
  exact liftThree (p _ hi _ hj) (p _ hi _ xm) (p _ hi _ ym)
    (fun c => s _ (sub hi) _ (sub hj) ne (c.of_dvd vi))
    (fun c => s _ (sub hi) _ (sub xm) xi.symm (c.of_dvd vi))
    (fun c => s _ (sub hi) _ (sub ym) yi.symm (c.of_dvd vi))
    (fun c => s _ (sub hj) _ (sub xm) xj.symm (c.of_dvd vj))
    (fun c => s _ (sub hj) _ (sub ym) yj.symm (c.of_dvd vj))

/-- A fibre modulo n has at most w private representatives if every
modulus divides n*w. -/
theorem Fixed.count {w : ℕ} (p : Fixed b A n) (s : Separate D b) (sub : A ⊆ D)
    (hw : 0 < w) (dv : ∀ i ∈ A, i ∣ n*w) : A.card ≤ w := by
  classical
  by_cases e : A.Nonempty
  · obtain ⟨z,hz⟩ := e
    have ex : ∀ i : ℕ, ∃ t : ℤ, i ∈ A → b i - b z = n*t := by
      intro i
      by_cases h : i ∈ A
      · obtain ⟨t,ht⟩ := (p _ hz _ h).dvd
        exact ⟨t,fun _ => ht⟩
      · exact ⟨0,fun c => (h c).elim⟩
    choose t ht using ex
    apply le_trans _ (card_range w).le
    apply card_le_card_of_injOn (fun i => (t i % (w:ℤ)).toNat)
    · intro i hi
      apply mem_range.mpr
      change (t i % (w:ℤ)).toNat < w
      have pos : 0 < (w:ℤ) := by omega
      have h := Int.emod_lt_of_pos (t i) pos
      omega
    · intro i hi j hj eq
      change (t i % (w:ℤ)).toNat = (t j % (w:ℤ)).toNat at eq
      have nz : (w:ℤ) ≠ 0 := by omega
      have same : t i ≡ t j [ZMOD (w:ℤ)] := by
        have ai := Int.emod_nonneg (t i) nz
        have aj := Int.emod_nonneg (t j) nz
        unfold Int.ModEq
        omega
      by_contra ne
      apply s _ (sub hi) _ (sub hj) ne
      apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dv i hi))
      rw [Int.modEq_iff_dvd,show b j-b i = (b j-b z)-(b i-b z) by omega,
        ht j hj,ht i hi,← mul_sub,Nat.cast_mul]
      exact mul_dvd_mul_left _ same.dvd
  · rw [not_nonempty_iff_eq_empty.mp e,card_empty]
    exact Nat.zero_le _

#print axioms Fixed.binary
#print axioms Fixed.ternary
#print axioms Fixed.count
end Deletion.Pin
