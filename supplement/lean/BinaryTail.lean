import GridCover

namespace Deletion.BinaryTail
set_option autoImplicit false

/-- A point still uncovered by rows available at level j. -/
def OpenAt (D : Finset ℕ) (r : ℕ → ℤ) (p j : ℕ) (x : ℤ) :=
  ∀ m ∈ D, m ∣ p*2^j → ¬ Hits r m x

private theorem four {x x' y y' u v w : ℤ}
    (a : x = u ∨ x = v ∨ x = w) (b : x' = u ∨ x' = v ∨ x' = w)
    (c : y = u ∨ y = v ∨ y = w) (d : y' = u ∨ y' = v ∨ y' = w)
    (ab : x ≠ x') (cd : y ≠ y') (ac : x ≠ y) (ad : x ≠ y')
    (bc : x' ≠ y) (bd : x' ≠ y') : False := by
  grind

/-- One step downwards. Of the four distinct lifts of two open binary
prefixes, at most two can be closed by rows newly available at this step. -/
private theorem down {D : Finset ℕ} {r : ℕ → ℤ} {p j : ℕ}
    (odd : Odd p)
    (step : ∀ m ∈ D, m ∣ p*2^(j+1) → ¬ m ∣ p*2^j →
      m = 2^(j+1) ∨ m = p*2^(j+1))
    (ih : ∀ x y, OpenAt D r p (j+1) x → OpenAt D r p (j+1) y →
      x ≡ y [ZMOD ((2^(j+1):ℕ):ℤ)])
    (x y : ℤ) (hx : OpenAt D r p j x) (hy : OpenAt D r p j y) :
    x ≡ y [ZMOD ((2^j:ℕ):ℤ)] := by
  let M := p*2^j
  let q : ℕ := 2^(j+1)
  let t (z : ℤ) := z + (M:ℤ)
  let f (z : ℤ) := z % (q:ℤ)
  have ex : ∃ w : ℤ, ∀ z, OpenAt D r p (j+1) z → f z = w := by
    by_cases h : ∃ z, OpenAt D r p (j+1) z
    · obtain ⟨z,hz⟩ := h
      exact ⟨f z,fun u hu => ih u z hu hz⟩
    · exact ⟨0,fun u hu => (h ⟨u,hu⟩).elim⟩
  obtain ⟨w,uniqueNext⟩ := ex
  have split (z : ℤ) (hz : OpenAt D r p j z) :
      f z = f (r q) ∨ f z = f (r (p*q)) ∨ f z = w := by
    by_cases h : OpenAt D r p (j+1) z
    · exact Or.inr (Or.inr (uniqueNext z h))
    unfold OpenAt at h
    push Not at h
    obtain ⟨m,hm,dv,hit⟩ := h
    rcases step m hm dv (fun d => hz m hm d hit) with rfl|rfl
    · exact Or.inl hit
    · exact Or.inr (Or.inl (Int.ModEq.of_dvd
        (Int.natCast_dvd_natCast.mpr (dvd_mul_left q p)) hit))
  have liftEq (z : ℤ) {m : ℕ} (dv : m ∣ M) : z ≡ t z [ZMOD (m:ℤ)] := by
    rw [Int.modEq_iff_dvd,show t z - z = (M:ℤ) by unfold t; omega]
    exact Int.natCast_dvd_natCast.mpr dv
  have liftOpen (z : ℤ) (hz : OpenAt D r p j z) : OpenAt D r p j (t z) :=
    fun m hm d hit => hz m hm d ((liftEq z d).trans hit)
  have separated (z : ℤ) : f z ≠ f (t z) := by
    intro eq
    have d := Int.modEq_iff_dvd.mp (show z ≡ t z [ZMOD (q:ℤ)] from eq)
    rw [show t z - z = (M:ℤ) by unfold t; omega] at d
    have h : 2^(j+1) ∣ p*2^j := Int.natCast_dvd_natCast.mp d
    rw [pow_succ,Nat.mul_comm p] at h
    have h2 := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0 < 2)) h
    obtain ⟨k,hk⟩ := odd
    omega
  by_contra ne
  have cross {u v : ℤ} (hu : x ≡ u [ZMOD ((2^j:ℕ):ℤ)])
      (hv : y ≡ v [ZMOD ((2^j:ℕ):ℤ)]) : f u ≠ f v := by
    intro eq
    have dv : 2^j ∣ q := pow_dvd_pow 2 (Nat.le_succ j)
    exact ne (hu.trans ((Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr dv)
      (show u ≡ v [ZMOD (q:ℤ)] from eq)).trans hv.symm))
  have xx := liftEq x (dvd_mul_left (2^j) p)
  have yy := liftEq y (dvd_mul_left (2^j) p)
  exact four (split x hx) (split _ (liftOpen x hx)) (split y hy)
    (split _ (liftOpen y hy)) (separated x) (separated y)
    (cross .rfl .rfl) (cross .rfl yy) (cross xx .rfl) (cross xx yy)

/-- At any level the uncovered points, if any, share one binary prefix. -/
theorem unique {D : Finset ℕ} {r : ℕ → ℤ} {p a j : ℕ} {x y : ℤ}
    (odd : Odd p) (dv : ∀ m ∈ D, m ∣ p*2^a) (cov : Covers D r)
    (step : ∀ i : ℕ, ∀ m ∈ D, m ∣ p*2^(i+1) → ¬ m ∣ p*2^i →
      m = 2^(i+1) ∨ m = p*2^(i+1))
    (hx : OpenAt D r p j x) (hy : OpenAt D r p j y) :
    x ≡ y [ZMOD ((2^j:ℕ):ℤ)] := by
  let P (i : ℕ) := ∀ u v, OpenAt D r p i u → OpenAt D r p i v →
    u ≡ v [ZMOD ((2^i:ℕ):ℤ)]
  have top : P (max a j) := by
    intro u v hu _
    obtain ⟨m,hm,hit⟩ := cov u
    have d := (dv m hm).trans (mul_dvd_mul_left p (pow_dvd_pow 2 (le_max_left a j)))
    exact (hu m hm d hit).elim
  have h : P j := Nat.decreasingInduction' (P := P)
    (fun i _ _ ih => down odd (step i) ih) (le_max_right a j) top
  exact h x y hx hy

#print axioms unique
end Deletion.BinaryTail
