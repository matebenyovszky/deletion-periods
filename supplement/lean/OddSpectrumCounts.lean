import OddSpectrumIntervals
namespace Deletion.Extremal
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Admissible first two exponents for the unsigned grid index b. -/
def spectrumPairs (a b : ℕ) : Finset (ℕ × ℕ) :=
  (range a ×ˢ range a).filter fun p => p.2 < p.1 ∧
    ∃ d : ℕ, d < 2^p.2 ∧ b + 2*d = 2^p.1 + 2^p.2

theorem memSpectrumPairs {x y a b : ℕ} : (x,y) ∈ spectrumPairs a b ↔
    y < x ∧ x < a ∧ ∃ d : ℕ, d < 2^y ∧ b + 2*d = 2^x + 2^y := by
  simp only [spectrumPairs,mem_filter,mem_product,mem_range]
  exact ⟨fun h => ⟨h.2.1,h.1.1,h.2.2⟩,
    fun h => ⟨⟨h.2.1,h.1.trans h.2.1⟩,h.1,h.2.2⟩⟩

private theorem zeroExponent {x a b : ℕ} : (x,0) ∈ spectrumPairs a b ↔
    1 ≤ x ∧ x < a ∧ b = 2^x + 1 := by
  rw [memSpectrumPairs,pow_zero]
  constructor
  · rintro ⟨hx,ha,d,hd,e⟩
    exact ⟨hx,ha,by omega⟩
  · rintro ⟨hx,ha,e⟩
    exact ⟨hx,ha,0,by decide,by omega⟩

private theorem oddPowerPlusOne {x : ℕ} (h : 1 ≤ x) : Odd ((2:ℕ)^x + 1) := by
  refine ⟨2^(x-1),?_⟩
  have e : (2:ℕ)^x = 2^(x-1)*2 := by rw [← pow_succ,show x-1+1 = x by omega]
  omega

private theorem noBoth {b : ℕ} (o : Odd b) (e : Even b) : False := by
  obtain ⟨t,ht⟩ := o
  obtain ⟨s,hs⟩ := e
  omega

theorem memSpectrumPairsOdd {x y a b : ℕ} (hb : Odd b) :
    (x,y) ∈ spectrumPairs a b ↔ y = 0 ∧ 1 ≤ x ∧ x < a ∧ b = 2^x + 1 := by
  constructor
  · intro h
    by_cases hz : y = 0
    · subst y
      exact ⟨rfl,zeroExponent.mp h⟩
    obtain ⟨hyx,_,d⟩ := memSpectrumPairs.mp h
    exact (noBoth hb ((spectrumPairIff x y b (by omega) hyx).mpr d).1).elim
  · rintro ⟨rfl,h⟩
    exact zeroExponent.mpr h

/-- Multiplicity of the odd indices in the pair parametrization. -/
theorem cardSpectrumPairsOdd (a b : ℕ) (hb : Odd b) :
    (spectrumPairs a b).card =
      if ∃ x : ℕ, 1 ≤ x ∧ x < a ∧ b = 2^x + 1 then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨x,hx,ha,eq⟩ := h
    have one : spectrumPairs a b = {(x,0)} := by
      ext ⟨u,v⟩
      rw [memSpectrumPairsOdd hb,mem_singleton]
      constructor
      · rintro ⟨rfl,_,_,e⟩
        have ue : u = x := (Nat.pow_right_inj (by decide : 1 < (2:ℕ))).mp (by omega)
        rw [ue]
      · intro p
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
        exact ⟨rfl,hx,ha,eq⟩
    rw [one,card_singleton]
  · rename_i h
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    rintro ⟨x,y⟩ hp
    exact h ⟨x,((memSpectrumPairsOdd hb).mp hp).2⟩

def spectrumIntervals (a b : ℕ) : Finset (ℕ × ℕ) :=
  (range a ×ˢ range a).filter fun p =>
    1 ≤ p.2 ∧ p.2 < p.1 ∧ 2^p.1 - 2^p.2 + 2 ≤ b ∧ b ≤ 2^p.1 + 2^p.2

theorem spectrumPairsEven (a b : ℕ) (hb : Even b) :
    spectrumPairs a b = spectrumIntervals a b := by
  ext ⟨x,y⟩
  simp only [spectrumIntervals,mem_filter,mem_product,mem_range]
  constructor
  · intro h
    have hy : 1 ≤ y := by
      by_contra hn
      have hz : y = 0 := by omega
      subst y
      obtain ⟨hx,_,e⟩ := zeroExponent.mp h
      rw [e] at hb
      exact noBoth (oddPowerPlusOne hx) hb
    obtain ⟨hyx,ha,d⟩ := memSpectrumPairs.mp h
    exact ⟨⟨ha,hyx.trans ha⟩,hy,hyx,((spectrumPairIff x y b hy hyx).mpr d).2⟩
  · rintro ⟨⟨ha,_⟩,hy,hyx,p⟩
    exact memSpectrumPairs.mpr ⟨hyx,ha,(spectrumPairIff x y b hy hyx).mp ⟨hb,p⟩⟩

theorem cardSpectrumPairsEven (a b : ℕ) (hb : Even b) :
    (spectrumPairs a b).card = (spectrumIntervals a b).card := by
  rw [spectrumPairsEven a b hb]

theorem spectrumPairsNonempty (a b : ℕ) (ha : 2 ≤ a) :
    (spectrumPairs a b).Nonempty ↔
    (∃ x : ℕ, 1 ≤ x ∧ x < a ∧ b = 2^x + 1) ∨
    (Even b ∧ 4 ≤ b ∧ b ≤ 3 * 2^(a-2)) := by
  rw [spectrumEvenUnion a b ha]
  constructor
  · rintro ⟨⟨x,y⟩,hp⟩
    by_cases hz : y = 0
    · subst y
      exact Or.inl ⟨x,zeroExponent.mp hp⟩
    exact Or.inr ⟨x,y,by omega,memSpectrumPairs.mp hp⟩
  · rintro (⟨x,hx⟩ | ⟨x,y,_,hxy⟩)
    · exact ⟨(x,0),zeroExponent.mpr hx⟩
    · exact ⟨(x,y),memSpectrumPairs.mpr hxy⟩

/-- Distinct unsigned indices. Division by two also handles a=2. -/
def spectrumValues (a : ℕ) : Finset ℕ :=
  ((range a \ range 1).image fun x => 2^x + 1) ∪
  ((range (3*2^(a-2)/2 + 1) \ range 2).image fun i => 2*i)

theorem memSpectrumValues (a b : ℕ) (ha : 2 ≤ a) :
    b ∈ spectrumValues a ↔ (spectrumPairs a b).Nonempty := by
  rw [spectrumPairsNonempty a b ha]
  simp only [spectrumValues,mem_union,mem_image,mem_sdiff,mem_range]
  constructor
  · rintro (⟨x,⟨hx,hl⟩,e⟩ | ⟨i,⟨hi,hl⟩,e⟩)
    · exact Or.inl ⟨x,by omega,hx,e.symm⟩
    · exact Or.inr ⟨⟨i,by omega⟩,by omega,by omega⟩
  · rintro (⟨x,hx,hxa,e⟩ | ⟨⟨i,he⟩,lo,hi⟩)
    · exact Or.inl ⟨x,⟨hxa,by omega⟩,e.symm⟩
    · exact Or.inr ⟨i,⟨by omega,by omega⟩,by omega⟩

theorem cardSpectrumValues (a : ℕ) (ha : 3 ≤ a) :
    (spectrumValues a).card = 3*2^(a-3)+a-2 := by
  have dis : Disjoint ((range a \ range 1).image fun x => 2^x + 1)
      ((range (3*2^(a-2)/2 + 1) \ range 2).image fun i => 2*i) := by
    apply disjoint_left.mpr
    intro b hb he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨i,_,e⟩ := mem_image.mp he
    have lo := mem_sdiff.mp hx
    have hx1 : 1 ≤ x := not_lt.mp (fun h => lo.2 (mem_range.mpr h))
    exact noBoth (oddPowerPlusOne hx1) ⟨i,by omega⟩
  have inj₁ : Function.Injective (fun x : ℕ => (2:ℕ)^x + 1) :=
    fun _ _ e => (Nat.pow_right_inj (by decide : 1 < (2:ℕ))).mp (Nat.add_right_cancel e)
  have inj₂ : Function.Injective (fun i : ℕ => 2*i) := fun _ _ e => Nat.mul_left_cancel (by decide) e
  have e : (2:ℕ)^(a-2) = 2^(a-3)*2 := by
    rw [← pow_succ,show a-3+1 = a-2 by omega]
  have pos : 0 < (2:ℕ)^(a-3) := Nat.two_pow_pos _
  have sub : 2 ≤ 3*2^(a-2)/2+1 := by omega
  rw [spectrumValues,card_union_of_disjoint dis,card_image_of_injOn inj₁.injOn,
    card_image_of_injOn inj₂.injOn,card_sdiff_of_subset (range_mono (by omega : 1 ≤ a)),
    card_sdiff_of_subset (range_mono sub),card_range,card_range,card_range,card_range]
  omega

theorem cardSpectrumValuesTwo : (spectrumValues 2).card = 1 := by decide +kernel

#print axioms memSpectrumPairs
#print axioms memSpectrumPairsOdd
#print axioms cardSpectrumPairsOdd
#print axioms spectrumPairsEven
#print axioms cardSpectrumPairsEven
#print axioms spectrumPairsNonempty
#print axioms memSpectrumValues
#print axioms cardSpectrumValues
#print axioms cardSpectrumValuesTwo
end
end Deletion.Extremal
