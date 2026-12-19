import OddSpectrumStatement
namespace Deletion.Extremal
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {a b x y z : ℕ}

private theorem twiceLe (h : x < y) : (2:ℕ)^x * 2 ≤ 2^y := by
  rw [← pow_succ]
  exact Nat.pow_le_pow_right (by decide) h

private theorem slot {x y : ℕ} : (x,y) ∈ spectrumIntervals a b ↔
    1 ≤ y ∧ y < x ∧ x < a ∧ 2^x + 2 ≤ b + 2^y ∧ b ≤ 2^x + 2^y := by
  simp only [spectrumIntervals,mem_filter,mem_product,mem_range]
  constructor
  · rintro ⟨⟨hx,_⟩,lo,lt,h,g⟩
    exact ⟨lo,lt,hx,by omega,g⟩
  · rintro ⟨lo,lt,hx,h,g⟩
    have := twiceLe lt
    exact ⟨⟨hx,lt.trans hx⟩,lo,lt,by omega,g⟩

/-- At fixed y, the allowed intervals for different x are disjoint. -/
theorem exponentUnique : Set.InjOn Prod.snd (spectrumIntervals a b : Set (ℕ × ℕ)) := by
  rintro ⟨x,y⟩ h ⟨z,w⟩ g (e : y = w)
  subst w
  obtain ⟨_,lt,_,p,q⟩ := slot.mp h
  obtain ⟨_,lt',_,r,s⟩ := slot.mp g
  rcases lt_trichotomy x z with l|l|l
  · have := twiceLe lt
    have := twiceLe l
    omega
  · rw [l]
  · have := twiceLe lt'
    have := twiceLe l
    omega

private def slots (a : ℕ) := range (a-1) \ range 1

private theorem slotsMem : y ∈ slots a ↔ 1 ≤ y ∧ y+1 < a := by
  simp only [slots,mem_sdiff,mem_range]
  omega

private theorem slotCard (ha : 4 ≤ a) : (slots a).card = a-2 := by
  rw [slots,card_sdiff_of_subset (range_mono (by omega : 1 ≤ a-1)),card_range,card_range]
  omega

private theorem slotSub : (spectrumIntervals a b).image Prod.snd ⊆ slots a := by
  intro i hi
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hi
  obtain ⟨lo,lt,hi,_⟩ := slot.mp h
  exact slotsMem.mpr ⟨lo,by change y+1 < a; omega⟩

def peakIndices (a : ℕ) : Finset ℕ :=
  {2^(a-2)+2, 2^(a-1), 2^(a-1)+2}

private theorem necessary (hb : Even b) (ha : 4 ≤ a) (all : slots a ⊆ (spectrumIntervals a b).image Prod.snd) :
    b ∈ peakIndices a := by
  obtain ⟨⟨x,y⟩,h,(e : y = 1)⟩ := mem_image.mp (all (slotsMem.mpr ⟨le_rfl,by omega⟩))
  subst y
  obtain ⟨_,_,hi,p,q⟩ := slot.mp h
  obtain ⟨⟨z,w⟩,g,(f : w = a-2)⟩ := mem_image.mp (all ((slotsMem (y:=a-2)).mpr ⟨by omega,by omega⟩))
  subst w
  obtain ⟨_,l,u,r,_⟩ := slot.mp g
  have ez : z = a-1 := by omega
  subst z
  have eq : (2:ℕ)^(a-1) = 2^(a-2)*2 := by rw [← pow_succ,show a-2+1=a-1 by omega]
  simp only [peakIndices,mem_insert,mem_singleton]
  rw [pow_one] at p q
  by_cases sm : x ≤ a-2
  · have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) sm
    omega
  · have ex : x = a-1 := by omega
    subst x
    obtain ⟨d,hd⟩ := hb
    omega

private theorem sufficient (ha : 4 ≤ a) (h : b ∈ peakIndices a) :
    slots a ⊆ (spectrumIntervals a b).image Prod.snd := by
  intro y hy
  obtain ⟨lo,lt⟩ := slotsMem.mp hy
  have two : 2 ≤ (2:ℕ)^y := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) lo
  have eq : (2:ℕ)^(a-1) = 2^(a-2)*2 := by rw [← pow_succ,show a-2+1=a-1 by omega]
  simp only [peakIndices,mem_insert,mem_singleton] at h
  rcases h with l|l
  · by_cases s : y < a-2
    · exact mem_image.mpr ⟨(a-2,y),slot.mpr ⟨lo,s,by omega,by omega,by omega⟩,rfl⟩
    · have e : y = a-2 := by omega
      subst y
      exact mem_image.mpr ⟨(a-1,a-2),slot.mpr ⟨lo,by omega,by omega,by omega,by omega⟩,rfl⟩
  · exact mem_image.mpr ⟨(a-1,y),slot.mpr ⟨lo,by omega,by omega,by omega,by omega⟩,rfl⟩

theorem intervalPeak (ha : 4 ≤ a) (hb : Even b) :
    (spectrumIntervals a b).card ≤ a-2 ∧
    ((spectrumIntervals a b).card = a-2 ↔ b ∈ peakIndices a) := by
  rw [← card_image_of_injOn exponentUnique,← slotCard ha]
  refine ⟨card_le_card slotSub,?_,?_⟩
  · intro h
    exact necessary hb ha (eq_of_subset_of_card_le slotSub h.ge).symm.subset
  · intro h
    exact congrArg Finset.card (Subset.antisymm slotSub (sufficient ha h))

private theorem peakEven (ha : 4 ≤ a) (h : b ∈ peakIndices a) : Even b := by
  have f : (2:ℕ)^(a-2) = 2^(a-3)*2 := by rw [← pow_succ,show a-3+1=a-2 by omega]
  have g : (2:ℕ)^(a-1) = 2^(a-2)*2 := by rw [← pow_succ,show a-2+1=a-1 by omega]
  simp only [peakIndices,mem_insert,mem_singleton] at h
  exact ⟨b/2, by omega⟩

def peakSums (k : ℕ) := (peakIndices (k-3)).image (spectrumSum (k-3))

theorem threePeaks (k : ℕ) (hk : 7 ≤ k) : (peakSums k).card = 3 := by
  rw [peakSums,card_image_of_injective _ (spectrumSumInj _)]
  generalize he : k-3 = a
  have lo : 4 ≤ (2:ℕ)^(a-2) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ a-2 by omega)
  have g : (2:ℕ)^(a-1) = 2^(a-2)*2 := by rw [← pow_succ,show a-2+1=a-1 by omega]
  rw [peakIndices,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  · simp
  · simp only [mem_insert,mem_singleton]
    omega

/-- All rational sums in the maximal-modulus family satisfy the sharp
multiplicity bound. The three exceptional values are exactly the maximizers. -/
theorem sharpMultiplicity (k : ℕ) (hk : 7 ≤ k) (q : ℚ) :
    let n := ((maximalSets k).filter (fun D => reciprocal D = q)).card
    n ≤ k-5 ∧ (n = k-5 ↔ q ∈ peakSums k) := by
  dsimp only
  by_cases ex : ∃ b, spectrumSum (k-3) b = q
  · obtain ⟨b,rfl⟩ := ex
    have iff : spectrumSum (k-3) b ∈ peakSums k ↔ b ∈ peakIndices (k-3) := by
      constructor
      · intro h
        obtain ⟨i,hi,e⟩ := mem_image.mp h
        exact spectrumSumInj (k-3) e ▸ hi
      · exact fun h => mem_image.mpr ⟨b,h,rfl⟩
    rw [multiplicity k b (by omega),iff]
    split
    · rw [show k-5 = k-3-2 by omega]
      exact intervalPeak (by omega) (by assumption)
    · rename_i ne
      have h : b ∉ peakIndices (k-3) := fun h => ne (peakEven (by omega) h)
      split <;> exact ⟨by omega, iff_of_false (by omega) h⟩
  · have zero : ((maximalSets k).filter (fun D => reciprocal D = q)).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro D h
      obtain ⟨hd,e⟩ := mem_filter.mp h
      have m : q ∈ (maximalSets k).image reciprocal := mem_image.mpr ⟨D,hd,e⟩
      rw [maximalSpectrum k (by omega)] at m
      obtain ⟨b,_,h⟩ := mem_image.mp m
      exact ex ⟨b,h⟩
    have ne : q ∉ peakSums k := by
      intro h
      obtain ⟨b,_,e⟩ := mem_image.mp h
      exact ex ⟨b,e⟩
    rw [zero]
    exact ⟨by omega, iff_of_false (by omega) ne⟩

#print axioms exponentUnique
#print axioms intervalPeak
#print axioms threePeaks
#print axioms sharpMultiplicity
end
end Deletion.Extremal
