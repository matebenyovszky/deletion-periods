import ExtremalMinimal
/- General form of BinaryCount.countRows. Only positivity and coprimality are used. -/
namespace Deletion.Extremal.OddRows
open Finset
set_option autoImplicit false
variable {D : Finset ℕ} {p a : ℕ} {lev : ℕ → ℕ} {r b : ℕ → ℤ}

private theorem half {n x y z : ℤ} (hx : z ≡ x [ZMOD n]) (hy : z ≡ y [ZMOD n])
    (nx : ¬ z ≡ x [ZMOD n*2]) (ny : ¬ z ≡ y [ZMOD n*2]) :
    x ≡ y [ZMOD n*2] := by
  obtain ⟨i,hi⟩ := hx.dvd
  obtain ⟨j,hj⟩ := hy.dvd
  have oi : ¬ 2 ∣ i := fun h =>
    nx (Int.modEq_iff_dvd.mpr (hi ▸ (mul_dvd_mul_left n h) : n*2 ∣ x-z))
  have oj : ¬ 2 ∣ j := fun h =>
    ny (Int.modEq_iff_dvd.mpr (hj ▸ (mul_dvd_mul_left n h) : n*2 ∣ y-z))
  rw [Int.modEq_iff_dvd,show y-x = (y-z)-(x-z) by omega,hj,hi,← Int.mul_sub]
  exact mul_dvd_mul_left n (by omega : 2 ∣ j-i)

/-- Select a path to the top level. Charge rows on this path to
the p odd-coordinate labels. Charge each other row to its level. -/
theorem countRows (hp : 0 < p) (cp : p.Coprime 2)
    (shape : ∀ m ∈ D, lev m ≤ a ∧ (m = 2^(lev m) ∨ m = p*2^(lev m)))
    (priv : ∀ m ∈ D, Hits r m (b m) ∧ ∀ n ∈ D, Hits r n (b m) → n = m)
    (x : ℤ)
    (pin : ∀ m ∈ D, ∀ j : ℕ, lev m = j+1 → x ≡ b m [ZMOD ((2^j:ℕ):ℤ)]) :
    D.card ≤ a+p := by
  classical
  let onPath (m : ℕ) := x ≡ b m [ZMOD ((2^(lev m):ℕ):ℤ)]
  let S := D.filter onPath
  have same (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) (h : lev i ≤ lev j)
      (lab : (b i % (p:ℤ)).toNat = (b j % (p:ℤ)).toNat) : i = j := by
    obtain ⟨di,xi⟩ := mem_filter.mp hi
    obtain ⟨dj,xj⟩ := mem_filter.mp hj
    have pp : (0:ℤ) < p := Int.natCast_pos.mpr hp
    have co : b i ≡ b j [ZMOD (p:ℤ)] := by
      have := Int.emod_nonneg (b i) pp.ne'
      have := Int.emod_nonneg (b j) pp.ne'
      unfold Int.ModEq
      omega
    have eq : b i ≡ b j [ZMOD ((2^(lev i):ℕ):ℤ)] :=
      Int.ModEq.trans (Int.ModEq.symm xi) (Int.ModEq.of_dvd
        (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 h)) xj)
    have full : b i ≡ b j [ZMOD ((p*2^(lev i):ℕ):ℤ)] := by
      rw [Nat.cast_mul]
      apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using cp.pow_right (lev i))).mp
      exact ⟨co,eq⟩
    have dv : i ∣ p*2^(lev i) := by
      rcases (shape i di).2 with e|e
      · exact dvd_trans (dvd_of_eq e) (dvd_mul_left _ _)
      · exact dvd_of_eq e
    exact (priv j dj).2 i di ((full.symm.of_dvd (Int.natCast_dvd_natCast.mpr dv)).trans (priv i di).1)
  have onCount : S.card ≤ (range p).card := by
    apply card_le_card_of_injOn (fun i => (b i % (p:ℤ)).toNat)
    · intro i _
      have pp : (0:ℤ) < p := Int.natCast_pos.mpr hp
      have := Int.emod_lt_of_pos (b i) pp
      apply mem_range.mpr
      change (b i % (p:ℤ)).toNat < p
      omega
    · intro i hi j hj eq
      rcases le_total (lev i) (lev j) with l|l
      · exact same i hi j hj l eq
      · exact (same j hj i hi l eq.symm).symm
  have offCount : (D \ S).card ≤ (range a).card := by
    have off (i : ℕ) (hi : i ∈ D \ S) :
        i ∈ D ∧ ¬ onPath i ∧ 0 < lev i := by
      obtain ⟨di,nn⟩ := mem_sdiff.mp hi
      have h : ¬ onPath i := fun v => nn (mem_filter.mpr ⟨di,v⟩)
      exact ⟨di,h,Nat.pos_of_ne_zero (fun e => h (by simp [onPath,e,Int.ModEq]))⟩
    apply card_le_card_of_injOn (fun i => lev i - 1)
    · intro i hi
      obtain ⟨di,_,pos⟩ := off i hi
      have := (shape i di).1
      exact mem_range.mpr (show lev i-1 < a by omega)
    · intro i hi j hj sameLev
      obtain ⟨di,ni,pi⟩ := off i hi
      obtain ⟨dj,nj,pj⟩ := off j hj
      change lev i-1 = lev j-1 at sameLev
      let k := lev i-1
      have ei : lev i = k+1 := by unfold k;omega
      have ej : lev j = k+1 := by unfold k;omega
      unfold onPath at ni nj
      rw [ei,pow_succ,Nat.cast_mul,Nat.cast_ofNat] at ni
      rw [ej,pow_succ,Nat.cast_mul,Nat.cast_ofNat] at nj
      have eq : b i ≡ b j [ZMOD ((2^(k+1):ℕ):ℤ)] := by
        rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat]
        exact half (pin i di k ei) (pin j dj k ej) ni nj
      rcases (shape i di).2 with x1|x1
      · rw [ei] at x1
        apply (priv j dj).2 i di
        exact (eq.symm.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_of_eq x1))).trans (priv i di).1
      rcases (shape j dj).2 with x2|x2
      · rw [ej] at x2
        apply Eq.symm
        apply (priv i di).2 j dj
        exact (eq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_of_eq x2))).trans (priv j dj).1
      rw [ei] at x1
      rw [ej] at x2
      exact x1.trans x2.symm
  rw [card_range] at onCount
  rw [card_range,card_sdiff_of_subset (show S ⊆ D from filter_subset _ _)] at offCount
  omega

#print axioms countRows
end Deletion.Extremal.OddRows

