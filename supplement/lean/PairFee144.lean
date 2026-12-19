import Chains144
namespace Deletion.Digit
set_option autoImplicit false
open Pin Finset GridCover
set_option maxHeartbeats 6000000

def pairFee (m : ℕ) := if m ∣ 36 then 0 else
  if 3 ∣ m then 4 / period 36 m else 2 * (4 / period 36 m)

private theorem pairBound {D : Finset ℕ} {a : ℕ → ℤ} (cov : Covers D a)
    (sub : D ⊆ divisors 144) {x y : ℤ} (diff : ¬ x ≡ y [ZMOD 3])
    (skip : ∀ i ∈ D, i ∣ 36 → ¬ Hits a i x ∧ ¬ Hits a i y) :
    8 ≤ ∑ i ∈ D, pairFee i := by
  have one := column (e:=36) (w:=4) cov (Subset.refl _) (by decide) (by decide)
    (fun _ hm => (mem_filter.mp (sub hm)).2.2)
  have both := Nat.add_le_add (one x) (one y)
  rw [← sum_add_distrib] at both
  apply both.trans
  apply sum_le_sum
  intro i hi
  unfold row pairFee
  by_cases d : i ∣ 36
  · obtain ⟨p,q⟩ := skip i hi d
    unfold Hits Int.ModEq at p q
    simp [chip,d,Nat.gcd_eq_left d,p,q]
  rw [if_neg d]
  generalize 4 / period 36 i = r
  by_cases h : 3 ∣ i
  · have g : (3:ℤ) ∣ (↑(i.gcd 36):ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_gcd h (by decide))
    have no : x % (↑(i.gcd 36):ℤ) ≠ y % (↑(i.gcd 36):ℤ) :=
      fun c => diff (Int.ModEq.of_dvd g c)
    rw [if_pos h]
    unfold chip
    split_ifs <;> omega
  · rw [if_neg h]
    unfold chip
    split_ifs <;> omega

/-- Two private fibres with different residues modulo 3 would require
eight units. A shortfall therefore forces all four witnesses together. -/
theorem noPair144 {D : Finset ℕ} (mi : MIN D) (sub : D ⊆ divisors 144)
    (h2 : 2 ∈ D) (h4 : 4 ∈ D) (h16 : 16 ∈ D) (h24 : 24 ∈ D) (h48 : 48 ∈ D)
    (extra : ∃ r ∈ D, r=72 ∨ r=144) (low : (∑ i ∈ D, pairFee i) < 8) : False := by
  obtain ⟨r,hr,which⟩ := extra
  obtain ⟨a,cov,priv⟩ := mi
  let b (i : ℕ) := if h : i ∈ D then (priv i h).choose else 0
  have pr : ∀ i ∈ D, Hits a i (b i) ∧ ∀ j ∈ D, Hits a j (b i) → j = i := by
    intro i hi
    unfold b
    rw [dif_pos hi]
    exact (priv i hi).choose_spec
  have s : Separate D b :=
    fun i hi j hj ne eq => ne ((pr j hj).2 _ hi (eq.symm.trans (pr i hi).1))
  have p := (Fixed.start b D).binary s (Subset.refl _) h2 (by decide)
  have q := p.binary s (erase_subset _ _) (mem_erase.mpr ⟨by decide,h4⟩) (by decide)
  let A := D.filter (fun m => ¬ m ∣ 36)
  have rem : A ⊆ D := filter_subset _ _
  have inc : A ⊆ (D.erase 2).erase 4 := by
    intro i hi
    obtain ⟨h,n⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨by rintro rfl;exact n (by decide),
      mem_erase.mpr ⟨by rintro rfl;exact n (by decide),h⟩⟩
  have avoid (i : ℕ) (hi : i ∈ A) (m : ℕ) (hm : m ∈ D) (dv : m ∣ 36) :
      ¬ Hits a m (b i) := fun c =>
    (mem_filter.mp hi).2 ((pr i (rem hi)).2 m hm c ▸ dv)
  have pin : Fixed b A 12 := by
    intro i hi j hj
    have same : b i ≡ b j [ZMOD 3] := by
      by_contra diff
      exact low.not_ge (pairBound cov sub diff
        (fun m hm dv => ⟨avoid _ hi _ hm dv,avoid _ hj _ hm dv⟩))
    have four : b i ≡ b j [ZMOD 4] := q _ (inc hi) _ (inc hj)
    exact (Int.modEq_and_modEq_iff_modEq_mul (m:=4) (n:=3) (by decide)).mp ⟨four,same⟩
  have m24 : 24 ∈ A := mem_filter.mpr ⟨h24,by decide⟩
  have m16 : 16 ∈ A.erase 24 :=
    mem_erase.mpr ⟨by decide,mem_filter.mpr ⟨h16,by decide⟩⟩
  have mid := pin.binary s rem m24 (by decide)
  have last := mid.binary s ((erase_subset _ _).trans rem) m16 (by decide)
  have m48 : 48 ∈ (A.erase 24).erase 16 :=
    mem_erase.mpr ⟨by decide,mem_erase.mpr ⟨by decide,mem_filter.mpr ⟨h48,by decide⟩⟩⟩
  have nr : ¬ r ∣ 36 := by rcases which with rfl|rfl <;> decide
  have mr : r ∈ (A.erase 24).erase 16 :=
    mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨hr,nr⟩⟩⟩
  exact s 48 h48 r hr (by omega) (last _ m48 _ mr)

#print axioms noPair144
end Deletion.Digit
