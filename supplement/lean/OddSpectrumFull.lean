import OddSpectrumFibers
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {a x y z b i j : ℕ} {S T U V : Finset ℕ}

open scoped Classical
noncomputable section

def spectrumSum (a b : ℕ) : ℚ := 1 + 2 * ((b:ℚ)-1) / (3*2^a)

lemma gridEquiv (a b : ℕ) (D : Finset ℕ) :
    gridPoint a D = (b:ℚ) ↔ reciprocal D = spectrumSum a b := by
  have pos : 0 < (3:ℚ)*2^a := by positivity
  rw [gridPoint,spectrumSum,← sub_eq_iff_eq_add',eq_div_iff pos.ne']
  constructor <;> intro h <;> linarith only [h]

theorem spectrumSumInj (a : ℕ) : Function.Injective (spectrumSum a) := by
  intro b c h
  have pos : 0 < (3:ℚ)*2^a := by positivity
  unfold spectrumSum at h
  have z := (div_left_inj' pos.ne').mp (add_left_cancel h)
  exact_mod_cast (show (b:ℚ) = (c:ℚ) by linarith)

theorem coveredIndex {D : Finset ℕ} (h : D ∈ candidates 3 a) :
    ∃ b : ℕ, gridPoint a D = b := by
  obtain ⟨S,hs,rfl⟩ := mem_image.mp h
  obtain ⟨x,y,U,lt,hi,sub,rfl⟩ := splitLevels hs
  have le : 2^y ≤ (2:ℕ)^x := Nat.pow_le_pow_right (by decide) lt.le
  have bd := bitBound sub
  exact ⟨2^x + 2^y - 2*bitSum U,(levelsValue lt hi sub).mpr (by omega)⟩

theorem spectrumImage (a : ℕ) (ha : 2 ≤ a) :
    (candidates 3 a).image reciprocal = (spectrumValues a).image (spectrumSum a) := by
  ext q
  constructor
  · intro h
    obtain ⟨D,cand,rfl⟩ := mem_image.mp h
    obtain ⟨b,hb⟩ := coveredIndex cand
    exact mem_image.mpr ⟨b,(fiberNonempty a b ha).mp ⟨D,mem_filter.mpr ⟨cand,hb⟩⟩,
      ((gridEquiv a b D).mp hb).symm⟩
  · intro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    obtain ⟨D,hd⟩ := (fiberNonempty a b ha).mpr hb
    obtain ⟨cand,val⟩ := mem_filter.mp hd
    exact mem_image.mpr ⟨D,cand,(gridEquiv a b D).mp val⟩

def maximalSets (k : ℕ) := candidates 3 (k-3)

theorem maximalSetsIff (k : ℕ) (hk : 5 ≤ k) (D : Finset ℕ) :
    D ∈ maximalSets k ↔ Erdos1189.IsIrreducibleCoveringSet D ∧ D.card = k ∧
      3*2^(k-3) ∈ D ∧ ∀ m ∈ D, m ≤ 3*2^(k-3) := by
  rw [maximalSets,classification Nat.prime_three (by decide : Odd 3)]
  constructor
  · rintro ⟨irr,sz,mem⟩
    have g := (Erdos1189.irreducible_iff D).mpr irr
    exact ⟨g,by omega,mem,upperAll k hk g (by omega)⟩
  · rintro ⟨irr,sz,mem,_⟩
    exact ⟨(Erdos1189.irreducible_iff D).mp irr,by omega,mem⟩

theorem maximalSpectrum (k : ℕ) (hk : 5 ≤ k) :
    (maximalSets k).image reciprocal =
      (spectrumValues (k-3)).image (spectrumSum (k-3)) :=
  spectrumImage _ (by omega)

theorem distinctSums (k : ℕ) (hk : 5 ≤ k) :
    ((maximalSets k).image reciprocal).card =
      if k = 5 then 1 else 3*2^(k-6)+(k-3)-2 := by
  rw [maximalSpectrum k hk,card_image_of_injective _ (spectrumSumInj _)]
  split
  · subst k
    exact cardSpectrumValuesTwo
  · rw [cardSpectrumValues (k-3) (by omega),show k-3-3 = k-6 by omega]

theorem multiplicity (k b : ℕ) (hk : 5 ≤ k) :
    ((maximalSets k).filter (fun D => reciprocal D = spectrumSum (k-3) b)).card =
    if Even b then (spectrumIntervals (k-3) b).card else
      if ∃ x : ℕ, 1 ≤ x ∧ x < k-3 ∧ b = 2^x + 1 then 1 else 0 := by
  have eq : (maximalSets k).filter (fun D => reciprocal D = spectrumSum (k-3) b) =
      spectrumFiber (k-3) b := by
    ext D
    rw [maximalSets,spectrumFiber,mem_filter,mem_filter,gridEquiv]
  rw [eq]
  split
  · exact fiberEven _ _ (by assumption)
  · exact fiberOdd _ _ (Nat.not_even_iff_odd.mp (by assumption))

#print axioms gridEquiv
#print axioms spectrumSumInj
#print axioms coveredIndex
#print axioms spectrumImage
#print axioms maximalSetsIff
#print axioms maximalSpectrum
#print axioms distinctSums
#print axioms multiplicity
end
end Deletion.Extremal
