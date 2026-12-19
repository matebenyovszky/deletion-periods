import PinTwelve

namespace Deletion.Pin
open Finset
set_option autoImplicit false

def Clear (D : Finset ℕ) : Prop :=
  Base D → ¬ ((8 ∈ D ∧ 24 ∈ D) ∨ (9 ∈ D ∧ 18 ∈ D ∧ 36 ∈ D))

theorem clearOfMin {D : Finset ℕ} (mi : MIN D) (size : 9 ≤ D.card) : Clear D := by
  obtain ⟨b,s⟩ := existsSeparate mi
  intro base block
  have pin := @twelve D b s base
  have extra (A : Finset ℕ) (less : A.card < 9) : ∃ w ∈ D, w ∉ A := by
    by_contra! h
    have le := card_le_card (show D ⊆ A from fun _ hm => h _ hm)
    omega
  rcases block with ⟨h8,h24⟩|⟨h9,h18,h36⟩
  · obtain ⟨w,hw,nw⟩ := extra (Five.D ∪ {8,24}) (by decide)
    have ow : w ∉ Five.D := fun c => nw (mem_union_left _ c)
    have n8 : 8 ≠ w := by rintro rfl; exact nw (by decide)
    have n24 : 24 ≠ w := by rintro rfl; exact nw (by decide)
    have dv : (↑(8:ℕ):ℤ) ∣ 24 := by decide
    have p := alternate24 (b 24) (b 8) (pin h24 (by decide) h8 (by decide))
      (fun c => s 8 h8 24 h24 (by decide) (c.symm.of_dvd dv))
    have q := alternate24 (b w) (b 8) (pin hw ow h8 (by decide))
      (fun c => s 8 h8 w hw n8 (c.symm.of_dvd dv))
    exact s 24 h24 w hw n24 (p.trans q.symm)
  · obtain ⟨w,hw,nw⟩ := extra (Five.D ∪ {9,18,36}) (by decide)
    have ow : w ∉ Five.D := fun c => nw (mem_union_left _ c)
    have n9 : 9 ≠ w := by rintro rfl; exact nw (by decide)
    have n18 : 18 ≠ w := by rintro rfl; exact nw (by decide)
    have n36 : 36 ≠ w := by rintro rfl; exact nw (by decide)
    have d9 : (↑(9:ℕ):ℤ) ∣ 12*3 := by decide
    have d18 : (↑(18:ℕ):ℤ) ∣ 12*3 := by decide
    apply s 36 h36 w hw n36
    exact liftThree (pin h9 (by decide) h18 (by decide))
      (pin h9 (by decide) h36 (by decide)) (pin h9 (by decide) hw ow)
      (fun c => s 9 h9 18 h18 (by decide) (c.of_dvd d9))
      (fun c => s 9 h9 36 h36 (by decide) (c.of_dvd d9))
      (fun c => s 9 h9 w hw n9 (c.of_dvd d9))
      (fun c => s 18 h18 36 h36 (by decide) (c.of_dvd d18))
      (fun c => s 18 h18 w hw n18 (c.of_dvd d18))

#print axioms clearOfMin
end Deletion.Pin
