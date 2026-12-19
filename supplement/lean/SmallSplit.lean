import Capacity
import FourPeriods
import SplitBound
import SplitEight

namespace Deletion
set_option autoImplicit false
open Finset Digit
variable {D H : Finset ℕ} {A E u w : ℕ}

/-- An input of size at most seven with distinct resulting moduli has
coprime split parameters. Minimality of the input suffices. -/
theorem smallSplitCoprime (g : Good D) (mi : MIN D) (small : D.card ≤ 7)
    (lc : D.lcm id = A*E*w) (he : A*E ∈ D)
    (many : 1 < u) (part : u.Coprime E)
    (size : H.card = u) (labels : ∀ h ∈ H, h ∣ E)
    (fresh : Disjoint (D.erase (A*E)) (splitRows A u H)) :
    u.Coprime w := by
  by_contra no
  have ep : 0 < A*E := Nat.zero_lt_of_lt (g _ he)
  have ap : 0 < A := Nat.pos_of_ne_zero (fun ez => ep.ne' (by rw [ez,zero_mul]))
  have pos : 0 < E := Nat.pos_of_ne_zero (fun ez => ep.ne' (by rw [ez,mul_zero]))
  have wp : 1 < w := by
    have nz : w ≠ 0 := fun ez => nonzero g (by rw [lc,ez,mul_zero])
    have ne : w ≠ 1 := fun ez => no (ez.symm ▸ Nat.coprime_one_right u)
    omega
  obtain ⟨screen,sub,bound⟩ := seven g mi small
  have bad := allFour screen (A*E) (sub he)
  have eq : D.lcm id / (A*E) = w := by rw [lc,Nat.mul_div_cancel_left _ ep]
  rw [eq] at bad
  have aa : A ∈ factors (A*E) := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd ep (dvd_mul_right _ _))),ap,dvd_mul_right _ _⟩
  have test := bad wp A aa
  rw [Nat.mul_div_cancel_left _ ap] at test
  have hs : H ∈ (factors E).powerset := by
    apply mem_powerset.mpr
    intro h hh
    have d := labels h hh
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd pos d)),
      Nat.pos_of_dvd_of_pos d pos,d⟩
  subst u
  have inc : D ⊆ allowed (D.lcm id) A H := by
    intro n hn
    refine mem_sdiff.mpr ⟨sub hn,?_⟩
    intro mem
    have ne : n ≠ A*E := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      intro h
      rw [Nat.mul_assoc] at h
      have dv : H.card ∣ E := by rw [← Nat.mul_left_cancel ap h];exact dvd_mul_left _ _
      have self := Nat.Coprime.of_dvd_right dv part
      have := (Nat.coprime_self _).mp self
      omega
    exact disjoint_left.mp fresh (mem_erase.mpr ⟨ne,hn⟩) mem
  rcases test H hs many part no with tooFew|tooSmall
  · exact tooFew.not_ge (bound.trans (card_le_card inc))
  · have h := capacityMin mi ep wp lc
    have bigger : w ≤ ∑ m ∈ allowed (D.lcm id) A H, cap (A*E) w m :=
      h.trans (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => Nat.zero_le _))
    exact tooSmall.not_ge bigger

/-- The universal half of Theorem 17(3). -/
theorem smallSplit (irr : IRR D) (small : D.card ≤ 7)
    (lc : D.lcm id = A*E*w) (he : A*E ∈ D)
    (many : 1 < u) (part : u.Coprime E)
    (size : H.card = u) (top : E ∈ H) (labels : ∀ h ∈ H, h ∣ E)
    (fresh : Disjoint (D.erase (A*E)) (splitRows A u H)) :
    u.Coprime w ∧ IRR (D.erase (A*E) ∪ splitRows A u H) := by
  have cop := smallSplitCoprime irr.1 irr.minimal small lc he many part size labels fresh
  have old : ∀ m ∈ D, m ∣ A*E*w := by rw [← lc]; exact fun _ hm => dvd_lcm hm
  exact ⟨cop,(coprimeSplit irr he old many cop part size top labels).2.2.1⟩

#print axioms smallSplitCoprime
#print axioms smallSplit
end Deletion
