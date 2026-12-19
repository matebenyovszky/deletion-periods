import OddStrip
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {a n j : ℕ} {S D : Finset ℕ} {r : ℕ → ℤ}

lemma topPure (sub : S ⊆ range a) (pos : 0 < a) : 2^a ∈ family n a S := by
  refine mem_union.mpr (Or.inr (mem_image.mpr
    ⟨a,mem_filter.mpr ⟨mem_range.mpr (by omega),pos,Or.inl ?_⟩,rfl⟩))
  exact fun ha => (lt_irrefl a) (mem_range.mp (sub ha))

theorem privateCovers (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) (pr : Private (family n a S) r) :
    Covers (family n a S) r := by
  intro x
  by_contra miss
  have room := strip hn odd pr (le_refl a)
  have last : n-1 ≤ rank S a := by
    rwa [rank,inter_eq_left.mpr sub]
  have pos : 0 < a := by
    have := card_le_card sub
    rw [card_range] at this
    omega
  have top := (mixed (a:=a) (S:=S) (i:=a) hn odd).mpr (Or.inl rfl)
  obtain ⟨z,hz,hit,free⟩ := privateMixed hn odd pr top
  have avoid (m : ℕ) (hm : m ∈ family n a S) : ¬ Hits r m x :=
    fun t => miss ⟨m,hm,t⟩
  have hx : Unhit S n a r a x := fun _ _ => ⟨avoid _,avoid _⟩
  have pin := room.afterPure hn odd pr (Or.inr (topPure sub pos)) z x hz hx free (avoid _)
  exact avoid _ top (hitMixed hn odd hit pin (room.lastTag last z x hz hx))

theorem saturated (hn : 1 < n) (odd : Odd n) (g : Good D)
    (u : Allowed D n) (mi : MIN D) (pr : Private D r) : Covers D r := by
  have per : ∀ m ∈ D, m ∣ n * 2^(D.lcm id) := by
    intro m hm
    obtain ⟨i,hi⟩ := u m hm
    have lp := Nat.pos_of_ne_zero (Digit.nonzero g)
    have le := Nat.le_of_dvd lp (show m ∣ D.lcm id from dvd_lcm hm)
    have two : 2^i ∣ m := by
      rcases hi with e|e
      · exact dvd_of_eq e.symm
      · exact e.symm ▸ (dvd_mul_left _ _)
    have sz := Nat.le_of_dvd (by have := g m hm;omega : 0 < m) two
    have lt := Nat.lt_pow_self (n:=i) (by decide : 1 < (2:ℕ))
    have pow := Nat.pow_dvd_pow 2 (show i ≤ D.lcm id by omega)
    rcases hi with e|e
    · exact dvd_trans (dvd_of_eq e) (dvd_mul_of_dvd_right pow _)
    · exact dvd_trans (dvd_of_eq e) (mul_dvd_mul (dvd_refl n) pow)
  obtain ⟨b,_,_,_,many,eq⟩ := describe u hn odd g mi per
  have sub : selected D n b ⊆ range b := filter_subset _ _
  rw [← eq] at pr ⊢
  exact privateCovers hn odd sub many pr

#print axioms privateCovers
#print axioms saturated
end Deletion.Extremal.TwoShapes
