import OddMove
import OddMatch
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {a n : ℕ} {S : Finset ℕ} {r s : ℕ → ℤ}

abbrev Code (n a : ℕ) (S : Finset ℕ) := Fin (2^a) × (↥(indices n a S) ≃ Fin n)

lemma tagBijection (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) (pr : Private (family n a S) r) :
    Function.Bijective (fun i : ↥(indices n a S) => mark hn (r (n*2^i.val))) := by
  obtain ⟨inj,all⟩ := permutation hn odd sub many pr
  constructor
  · intro i j e
    exact Subtype.ext (inj i.property j.property (congrArg Fin.val e))
  · intro l
    have mem : l.val ∈ (indices n a S).image (label n r) := by
      rw [all];exact mem_range.mpr l.isLt
    obtain ⟨i,hi,eq⟩ := mem_image.mp mem
    exact ⟨⟨i,hi⟩,Fin.ext eq⟩

lemma highPower (hn : 1 < n) (sub : S ⊆ range a) (many : n-1 ≤ S.card) :
    1 < (2^a : ℕ) := by
  have z := card_le_card sub
  rw [card_range] at z
  exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)

noncomputable def encode (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) (pr : Private (family n a S) r) : Code n a S :=
  (mark (highPower hn sub many) (r (n*2^a)),Equiv.ofBijective _ (tagBijection hn odd sub many pr))

theorem sameCode (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) (pr : Private (family n a S) r) (ps : Private (family n a S) s) :
    Match (family n a S) r s ↔ encode hn odd sub many pr = encode hn odd sub many ps := by
  rw [coordinates hn odd sub pr ps]
  constructor
  · rintro ⟨b,lab⟩
    refine Prod.ext ((eqMark (highPower hn sub many) _ _).mp b) ?_
    exact Equiv.ext (fun i => Fin.ext (lab i i.property))
  · intro h
    exact ⟨(eqMark (highPower hn sub many) _ _).mpr (congrArg Prod.fst h),
      fun i hi => congrArg (fun c : Code n a S => (c.2 ⟨i,hi⟩).val) h⟩

theorem allCodes (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) (c : Code n a S) :
    ∃ r, ∃ pr : Private (family n a S) r, encode hn odd sub many pr = c := by
  obtain ⟨s,_,ps⟩ := minimalFamily hn odd sub many
  let base := (encode hn odd sub many (r:=s) ps).2
  let u := base.symm.trans c.2
  let t := (c.1.val:ℤ) - s (n*2^a)
  obtain ⟨f,lab,bin,act⟩ := move hn odd sub u t
  let r (m : ℕ) := f (s m)
  have pr : Private (family n a S) r := by
    intro m hm
    obtain ⟨x,hit,only⟩ := ps m hm
    exact ⟨f x,(act m hm _ _).mpr hit,
      fun l hl h => only l hl ((act l hl _ _).mp h)⟩
  refine ⟨r,pr,Prod.ext ?_ ?_⟩
  · have eq := bin (s (n*2^a))
    unfold t at eq
    rw [show s (n*2^a) + ((c.1.val:ℤ) - s (n*2^a)) = c.1.val by omega] at eq
    exact Fin.ext ((tagIff (highPower hn sub many) c.1.isLt).mpr eq)
  · apply Equiv.ext
    intro i
    change mark hn (f (s (n*2^i.val))) = c.2 i
    rw [lab]
    change c.2 (base.symm (base i)) = c.2 i
    rw [base.symm_apply_apply]

#print axioms sameCode
#print axioms allCodes
end Deletion.Extremal.TwoShapes
