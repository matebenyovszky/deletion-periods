import Base144
namespace Deletion.Digit.Tree
open Finset
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem top (a : ℕ → ℤ) : ∃ t : ℤ, 0 ≤ t ∧ t < 8 ∧ ∀ u : ℤ, ∃ b : ℤ,
    b %8 = u %8 ∧ row 16 9 b a 16 + row 16 9 b a 48 + row 16 9 b a 144 ≤ chip (u%8) t 4 := by
  let t := if a 16 %8 = a 48 %8 then a 16 %8 else a 144 %8
  refine ⟨t,by unfold t;split <;> omega,by unfold t;split <;> omega,?_⟩
  intro u
  change ∃ b : ℤ, b%8 = u%8 ∧ chip (b%16) (a 16%16) 9 + chip (b%16) (a 48%16) 3 +
    chip (b%16) (a 144%16) 1 ≤ chip (u%8) t 4
  by_cases h : u%8 = t
  · have hh : chip (u %8) t 4 = 4 := if_pos h
    rw [hh]
    by_cases q : u%16 = a 16%16
    · refine ⟨u+8,by omega,?_⟩
      unfold chip
      split_ifs <;> omega
    · refine ⟨u,rfl,?_⟩
      unfold chip
      split_ifs <;> omega
  · have one : ¬ (u%8 = a 16%8 ∧ u%8 = a 48%8) ∧ ¬ (u%8 = a 16%8 ∧ u%8 = a 144%8) ∧
        ¬ (u%8 = a 48%8 ∧ u%8 = a 144%8) := by
      unfold t at h
      split at h <;> omega
    have choose : ∃ b : ℤ, b%8 = u%8 ∧ b%16 ≠ a 16%16 ∧ b%16 ≠ a 48%16 ∧ b%16 ≠ a 144%16 := by
      by_cases good : u%16 ≠ a 16%16 ∧ u%16 ≠ a 48%16 ∧ u%16 ≠ a 144%16
      · exact ⟨u,rfl,good⟩
      exact ⟨u+8,by omega,by omega,by omega,by omega⟩
    obtain ⟨b,hb,x,y,z⟩ := choose
    exact ⟨b,hb,by simp [chip,x,y,z]⟩


/-- After choosing the cheaper lift, the largest contribution with this
parent can always be avoided. The diagram has four possible parents. -/
def budget (u x y z t : ℤ) : ℕ :=
  if u = x then chip u y 3 + chip u z 1 + chip u t 4
  else if u = t then chip u y 3 + chip u z 1
  else if u = y then chip u z 1 else 0

def middle (v x y z t : ℤ) : ℕ :=
  chip (v%8) (x%8) 9 + chip (v%8) (y%8) 3 + chip (v%8) (z%8) 1 + chip (v%8) (t%8) 4

theorem chooseMiddle (u x y z t : ℤ) : ∃ v : ℤ, v%4 = u%4 ∧
    middle v x y z t ≤ budget (u%4) (x%4) (y%4) (z%4) (t%4) := by
  have avoid (r : ℤ) : ∃ v : ℤ, v%4 = u%4 ∧ v%8 ≠ r%8 := by
    by_cases h : u%8 = r%8
    · exact ⟨u+4,by omega,by omega⟩
    · exact ⟨u,rfl,h⟩
  have le {v : ℤ} (e : v%4 = u%4) (r : ℤ) (w : ℕ) :
      chip (v%8) (r%8) w ≤ chip (u%4) (r%4) w := by
    unfold chip
    split_ifs <;> omega
  unfold budget
  split
  · obtain ⟨v,e,h⟩ := avoid x
    refine ⟨v,e,?_⟩
    unfold middle
    rw [show chip (v%8) (x%8) 9 = 0 from if_neg h,zero_add]
    exact Nat.add_le_add (Nat.add_le_add (le e y 3) (le e z 1)) (le e t 4)
  next hx =>
    split
    · obtain ⟨v,e,h⟩ := avoid t
      refine ⟨v,e,?_⟩
      have nx : v%8 ≠ x%8 := by omega
      unfold middle
      rw [show chip (v%8) (x%8) 9 = 0 from if_neg nx,zero_add,
        show chip (v%8) (t%8) 4 = 0 from if_neg h,add_zero]
      exact Nat.add_le_add (le e y 3) (le e z 1)
    next ht =>
      split
      · obtain ⟨v,e,h⟩ := avoid y
        refine ⟨v,e,?_⟩
        have nx : v%8 ≠ x%8 := by omega
        have nt : v%8 ≠ t%8 := by omega
        unfold middle
        rw [show chip (v%8) (x%8) 9 = 0 from if_neg nx,zero_add,
          show chip (v%8) (y%8) 3 = 0 from if_neg h,zero_add,
          show chip (v%8) (t%8) 4 = 0 from if_neg nt,add_zero]
        exact le e z 1
      next hy =>
        obtain ⟨v,e,h⟩ := avoid z
        refine ⟨v,e,?_⟩
        have nx : v%8 ≠ x%8 := by omega
        have nt : v%8 ≠ t%8 := by omega
        have ny : v%8 ≠ y%8 := by omega
        simp [middle,chip,nx,nt,ny,h]

private def R : Finset ℤ := {0,1,2,3}

theorem profiles (x y z t : ℤ) :
    (∃ p : ℤ, ∀ u : ℤ, u%4 ≠ p%4 → budget (u%4) (x%4) (y%4) (z%4) (t%4) = 0) ∨
    (∃ p q : ℤ, ∀ u : ℤ, budget (u%4) (x%4) (y%4) (z%4) (t%4) ≤
      chip (u%4) (p%4) 4 + chip (u%4) (q%4) 1) := by
  have test : ∀ i ∈ R, ∀ j ∈ R, ∀ k ∈ R, ∀ l ∈ R,
      (∃ p ∈ R, ∀ u ∈ R, u ≠ p%4 → budget u i j k l = 0) ∨
      (∃ p ∈ R, ∃ q ∈ R, ∀ u ∈ R, budget u i j k l ≤ chip u (p%4) 4 + chip u (q%4) 1) := by
    decide +kernel
  have mem (r : ℤ) : r%4 ∈ R := by simp only [R,mem_insert,mem_singleton]; omega
  rcases test _ (mem x) _ (mem y) _ (mem z) _ (mem t) with ⟨p,_,h⟩|⟨p,_,q,_,h⟩
  · exact .inl ⟨p,fun u => h _ (mem u)⟩
  · exact .inr ⟨p,q,fun u => h _ (mem u)⟩

#print axioms top
#print axioms chooseMiddle
#print axioms profiles
end Deletion.Digit.Tree
