import NeedTwo144
namespace Deletion.Digit
set_option autoImplicit false
open Finset GridCover
set_option maxHeartbeats 6000000

theorem scale_eq {e m : ℕ} (ep : 0 < e) (b x y : ℤ) :
    b + e*x ≡ b + e*y [ZMOD (m:ℤ)] ↔ x ≡ y [ZMOD (period e m : ℤ)] := by
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,add_sub_add_left_eq_sub,← mul_sub,
    Int.natCast_dvd,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast]
  constructor
  · exact period_dvd ep
  · intro h
    have d := Nat.mul_dvd_mul (Nat.gcd_dvd_right m e) h
    unfold period at d
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left m e)] at d

def reduced (D : Finset ℕ) := (D.erase 2).image (period 2)

private theorem active {D : Finset ℕ} {a : ℕ → ℤ} (ma : Minimal D a) (two : 2 ∈ D)
    {m : ℕ} (hm : m ∈ D.erase 2) :
    ∃ x : ℤ, Hits a m (a 2+1+2*x) ∧ ∀ j ∈ D, Hits a j (a 2+1+2*x) → j = m := by
  obtain ⟨ne,h⟩ := mem_erase.mp hm
  obtain ⟨z,hz,only⟩ := ma.2 _ h
  have diff : ¬ z ≡ a 2 [ZMOD 2] := fun c => ne (only _ two c).symm
  unfold Int.ModEq at diff
  have eq : a 2+1+2*((z-(a 2+1))/2) = z := by omega
  exact ⟨(z-(a 2+1))/2,by rw [eq];exact ⟨hz,only⟩⟩

/-- On the parity missed by row 2 the periods may shrink. When they
remain pairwise distinct, private points pass to the restricted display. -/
theorem parityMin {D : Finset ℕ} (mi : MIN D) (two : 2 ∈ D)
    (inj : Set.InjOn (period 2) ↑(D.erase 2)) : MIN (reduced D) := by
  classical
  obtain ⟨a,ma⟩ := mi
  let f (m : ℕ) := if h : m ∈ D.erase 2 then (active ma two h).choose else 0
  let r (d : ℕ) := if h : ∃ m ∈ D.erase 2, period 2 m = d then f h.choose else 0
  have eq (m : ℕ) (hm : m ∈ D.erase 2) : r (period 2 m) = f m := by
    have h : ∃ i ∈ D.erase 2, period 2 i = period 2 m := ⟨m,hm,rfl⟩
    unfold r
    rw [dif_pos h,inj h.choose_spec.1 hm h.choose_spec.2]
  have point (m : ℕ) (hm : m ∈ D.erase 2) :
      Hits a m (a 2+1+2*f m) ∧ ∀ j ∈ D, Hits a j (a 2+1+2*f m) → j=m := by
    unfold f
    rw [dif_pos hm]
    exact (active ma two hm).choose_spec
  have test (m : ℕ) (hm : m ∈ D.erase 2) (x : ℤ) :
      Hits r (period 2 m) x ↔ Hits a m (a 2+1+2*x) := by
    unfold Hits
    rw [eq m hm,← scale_eq (e:=2) (m:=m) (by decide) (a 2+1) x (f m)]
    have hit := (point m hm).1
    exact ⟨fun h => h.trans hit,fun h => h.trans (Int.ModEq.symm hit)⟩
  refine ⟨r,?_,?_⟩
  · intro x
    obtain ⟨m,hm,hit⟩ := ma.1 (a 2+1+2*x)
    have ne : m ≠ 2 := by
      rintro rfl
      change (a 2+1+2*x)%2 = a 2%2 at hit
      omega
    have mem := mem_erase.mpr ⟨ne,hm⟩
    exact ⟨period 2 m,mem_image_of_mem _ mem,(test m mem x).mpr hit⟩
  · intro d hd
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
    refine ⟨f m,(test m hm _).mpr (point m hm).1,?_⟩
    intro l hl hit
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
    exact congrArg (period 2) ((point m hm).2 _ (mem_erase.mp hj).2 ((test j hj _).mp hit))

/-- The subcover can use unrelated residues. First take a minimal
subcover of that assignment. Its projected rows are a strict subset. -/
theorem parityRed {D : Finset ℕ} (red : Reducible D) (sub : D ⊆ divisors 144)
    (sz : D.card ≤ 10) (inj : Set.InjOn (period 2) ↑(D.erase 2)) :
    Reducible (reduced D) := by
  obtain ⟨V,lt,a,c⟩ := red
  obtain ⟨W,sw,mw⟩ := extractMinimal c
  have small := (card_le_card sw).trans (card_le_card lt.1)
  have ws := sw.trans lt.1
  have two := Tree.needTwo144 (ws.trans sub) (small.trans sz) mw.1
  have inc : W.erase 2 ⊆ D.erase 2 := erase_subset_erase _ ws
  have wi : Set.InjOn (period 2) ↑(W.erase 2) :=
    fun _ hi _ hj eq => inj (inc hi) (inc hj) eq
  obtain ⟨r,pr⟩ := parityMin ⟨a,mw⟩ two wi
  refine ⟨reduced W,⟨image_subset_image inc,?_⟩,r,pr.1⟩
  intro rev
  apply lt.2
  intro m hm
  by_cases h : m = 2
  · exact sw (h.symm ▸ two)
  have md := mem_erase.mpr ⟨h,hm⟩
  have im : period 2 m ∈ reduced D := mem_image_of_mem _ md
  obtain ⟨j,hj,eq⟩ := mem_image.mp (rev im)
  have same : j = m := inj (inc hj) md eq
  exact sw (same ▸ (mem_erase.mp hj).2)

theorem duplicate144 {D : Finset ℕ} (mi : MIN D) (red : Reducible D)
    (sub : D ⊆ divisors 144) (sz : D.card ≤ 10) :
    (3 ∈ D ∧ 6 ∈ D) ∨ (9 ∈ D ∧ 18 ∈ D) := by
  obtain ⟨a,ma⟩ := mi
  have two := Tree.needTwo144 sub sz ma.1
  have bound : (reduced D).card ≤ 9 := by
    apply card_image_le.trans
    rw [card_erase_of_mem two]
    omega
  have good : Good (reduced D) := by
    have test : ∀ i ∈ divisors 144, i ≠ 2 → 1 < period 2 i := by decide +kernel
    intro m hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact test _ (sub (mem_erase.mp hi).2) (mem_erase.mp hi).1
  by_contra no
  have inj : Set.InjOn (period 2) ↑(D.erase 2) := by
    have test : ∀ i ∈ divisors 144, ∀ j ∈ divisors 144, period 2 i = period 2 j →
        i = j ∨ (i=3 ∧ j=6) ∨ (i=6 ∧ j=3) ∨ (i=9 ∧ j=18) ∨ (i=18 ∧ j=9) := by
      decide +kernel
    intro i hi j hj eq
    have ii := (mem_erase.mp hi).2
    have jj := (mem_erase.mp hj).2
    rcases test i (sub ii) j (sub jj) eq with same|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact same
    · exact (no (.inl ⟨ii,jj⟩)).elim
    · exact (no (.inl ⟨jj,ii⟩)).elim
    · exact (no (.inr ⟨ii,jj⟩)).elim
    · exact (no (.inr ⟨jj,ii⟩)).elim
  exact (throughNine _ good bound (parityMin ⟨a,ma⟩ two inj)).2.2 (parityRed red sub sz inj)

#print axioms scale_eq
#print axioms parityMin
#print axioms parityRed
#print axioms duplicate144
end Deletion.Digit
