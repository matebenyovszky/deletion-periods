import BinarySizes
import Five

namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {D T : Finset ℕ} {a : ℕ → ℤ} {r s k A E : ℕ}

theorem irrSizes (h : IRR D) (cov : Covers D a) : Sizes D a D.card D.card := by
  have lower : ∀ T ⊆ D, ∀ b, Covers T b → D.card ≤ T.card := by
    intro T sub b cv
    by_cases eq : T = D
    · exact card_le_card eq.ge
    · exact (h.2.2 ⟨T,Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩,b,cv⟩).elim
  exact ⟨⟨D,Subset.refl _,rfl,a,cov⟩,⟨D,Subset.refl _,rfl,cov⟩,lower,
    fun T sub => lower T sub a⟩

theorem doubleIrr (h : IRR D) : IRR (double D) := by
  obtain ⟨b,cv⟩ := h.2.1
  refine ⟨goodDouble h.1,⟨_,ascend h.1 cv⟩,?_⟩
  rintro ⟨V,lt,c,hc⟩
  have lo := ((irrSizes h cv).doubleStep h.1).lower V lt.1 c hc
  rw [← cardDouble h.1] at lo
  exact (card_lt_card lt).not_ge lo

theorem atLeastFive (g : Good D) (cov : Covers D a) : 5 ≤ D.card := by
  by_contra no
  obtain ⟨V,sub,mi⟩ := extractMinimal cov
  have le := card_le_card sub
  obtain ⟨period,_,weight⟩ := Digit.seven
    (show Good V from fun m hm => g m (sub hm)) ⟨_,mi⟩ (by omega)
  have bound : ∀ n ∈ Digit.fourPeriods, 4 ≤ Digit.F n := by decide +kernel
  have := bound _ period
  omega

def output (D : Finset ℕ) (A E : ℕ) := D.erase (A*E) ∪ ({2*A,2*(A*E)} : Finset ℕ)

/-- Binary split of the row A*E. The exponent condition makes A its full
two-part. The two orientations correspond to b = 0 and b = 1. -/
structure Display (D : Finset ℕ) (A E : ℕ) (a c : ℕ → ℤ) (b : ℕ) : Prop where
  irr : IRR D
  power : ∃ t : ℕ, A = 2^t
  odd : Nat.Coprime 2 E
  large : 1 < E
  member : A*E ∈ D
  shortFresh : 2*A ∉ D.erase (A*E)
  longFresh : 2*(A*E) ∉ D.erase (A*E)
  bit : b ≤ 1
  original : Covers D a
  retained : ∀ m ∈ D.erase (A*E), c m = a m
  short : c (2*A) ≡ a (A*E) + ((A*E:ℕ):ℤ)*b [ZMOD ((2*A:ℕ):ℤ)]
  long : c (2*(A*E)) ≡ a (A*E) + ((A*E:ℕ):ℤ)*((1-b:ℕ):ℤ) [ZMOD ((2*(A*E):ℕ):ℤ)]

variable {b : ℕ} {c : ℕ → ℤ}

lemma Display.pos (h : Display D A E a c b) : 0 < A := by
  obtain ⟨t,rfl⟩ := h.power
  exact Nat.pow_pos (by decide)

lemma Display.good (h : Display D A E a c b) : Good (output D A E) := by
  intro m hm
  have := h.pos
  have := h.irr.1 _ h.member
  simp only [output,mem_union,mem_insert,mem_singleton] at hm
  rcases hm with old|rfl|rfl
  · exact h.irr.1 _ (mem_erase.mp old).2
  · omega
  · omega

lemma Display.card (h : Display D A E a c b) : (output D A E).card = D.card + 1 := by
  have lt : A < A*E := by simpa using Nat.mul_lt_mul_of_pos_left h.large h.pos
  have dj : Disjoint (D.erase (A*E)) ({2*A,2*(A*E)} : Finset ℕ) := by
    refine disjoint_left.mpr ?_
    intro n old new
    simp only [mem_insert,mem_singleton] at new
    rcases new with rfl|rfl
    · exact h.shortFresh old
    · exact h.longFresh old
  have dc := card_pos.mpr (show D.Nonempty from ⟨_,h.member⟩)
  rw [output,card_union_of_disjoint dj,card_erase_of_mem h.member,card_pair (by omega)]
  omega

lemma Display.small (h : Display D A E a c b) (sz : D.card ≤ 7) :
    IRR (output D A E) := by
  obtain ⟨w,eq⟩ := (show A*E ∣ D.lcm id from dvd_lcm h.member)
  have en : 1 ≠ E := h.large.ne
  have cols : splitRows A 2 {1,E} = ({2*A,2*(A*E)} : Finset ℕ) := by
    simp [splitRows,Nat.mul_comm 2]
  have dj : Disjoint (D.erase (A*E)) (splitRows A 2 {1,E}) := by
    rw [cols]
    refine disjoint_left.mpr ?_
    intro n old new
    simp only [mem_insert,mem_singleton] at new
    rcases new with rfl|rfl
    · exact h.shortFresh old
    · exact h.longFresh old
  have ans := smallSplit h.irr sz eq h.member (by decide : 1 < 2) h.odd
    (H:={1,E}) (by simp [en]) (by simp) (by simp) dj
  rw [cols] at ans
  exact ans.2

def Occurs (k r s : ℕ) : Prop :=
  ∃ D : Finset ℕ, D.card = k ∧ ∃ A E a c b, Display D A E a c b ∧
    Sizes (output D A E) c r s

theorem smallOnly (h : Occurs k r s) (sz : k ≤ 7) :
    r = k+1 ∧ s = k+1 := by
  obtain ⟨D,rfl,A,E,a,c,b,disp,p⟩ := h
  have irr := disp.small sz
  obtain ⟨U,sub1,sz1,d,cd⟩ := p.free
  obtain ⟨V,sub2,sz2,cv⟩ := p.fixed
  have ue : U = output D A E := by
    by_contra ne
    exact irr.2.2 ⟨U,Finset.ssubset_iff_subset_ne.mpr ⟨sub1,ne⟩,d,cd⟩
  have ve : V = output D A E := by
    by_contra ne
    exact irr.2.2 ⟨V,Finset.ssubset_iff_subset_ne.mpr ⟨sub2,ne⟩,c,cv⟩
  rw [ue,disp.card] at sz1
  rw [ve,disp.card] at sz2
  exact ⟨sz1.symm,sz2.symm⟩

#print axioms doubleIrr
#print axioms atLeastFive
#print axioms Display.small
#print axioms smallOnly
end Deletion.BinarySizes
