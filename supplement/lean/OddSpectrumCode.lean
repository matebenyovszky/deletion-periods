import OddSpectrumLevels
import OddSpectrumCounts
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {a x y z b i j : ℕ} {S T U V : Finset ℕ}

theorem levelsIndex (lt : y < x) (hi : x < a) (sub : U ⊆ range y) :
    gridIndex a (levels a x y U) =
      (2:ℤ)^x + 2^y - 2 * (bitSum U : ℤ) := by
  obtain ⟨_,lateEq,earlyEq⟩ := levelsFacts lt hi sub
  have reverse : Set.InjOn (fun i : ℕ => a-1-i) ↑U := by
    intro i hi' j hj' eq
    have := mem_range.mp (sub hi')
    have := mem_range.mp (sub hj')
    dsimp at eq
    omega
  have tail : (∑ i ∈ flipLevels a U, (2:ℤ)^(a-i)) = 2 * (bitSum U : ℤ) := by
    rw [flipLevels,sum_image reverse,bitSum]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i hi'
    have := mem_range.mp (sub hi')
    rw [show a-(a-1-i) = i+1 by omega,pow_succ,mul_comm]
  rw [gridIndex,earlyEq,lateEq,tail,sum_pair (by omega : a-1-x ≠ a-1-y),
    show a-1-(a-1-x) = x by omega,show a-1-(a-1-y) = y by omega]

lemma levelsValue (lt : y < x) (hi : x < a) (sub : U ⊆ range y) :
    gridPoint a (family 3 a (levels a x y U)) = (b : ℚ) ↔
      b + 2 * bitSum U = 2^x + 2^y := by
  have inc := mem_powerset.mp (mem_filter.mp (levelsFacts lt hi sub).1).1
  rw [gridIdentity inc,levelsIndex lt hi sub]
  push_cast
  rw [sub_eq_iff_eq_add',add_comm,eq_comm]
  norm_cast
  omega

theorem pairUnique {x' y' : ℕ} (lt : y < x) (hi : x < a) (sub : U ⊆ range y)
    (lt' : y' < x') (hi' : x' < a) (sub' : V ⊆ range y')
    (eq : family 3 a (levels a x y U) = family 3 a (levels a x' y' V)) :
    x = x' ∧ y = y' := by
  obtain ⟨p,_,e⟩ := levelsFacts lt hi sub
  obtain ⟨q,_,f⟩ := levelsFacts lt' hi' sub'
  have r := recover (by decide : 1 < 3) (by decide : Odd 3)
    (mem_powerset.mp (mem_filter.mp p).1)
  rw [eq,recover (by decide : 1 < 3) (by decide : Odd 3)
    (mem_powerset.mp (mem_filter.mp q).1)] at r
  rw [r,e] at f
  have m : a-1-x ∈ ({a-1-x',a-1-y'} : Finset ℕ) := f ▸ mem_insert_self _ _
  have n : a-1-y ∈ ({a-1-x',a-1-y'} : Finset ℕ) :=
    f ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at m n
  omega

theorem bitBound (sub : U ⊆ range y) : bitSum U < 2^y := by
  have h : bitSum U ∈ (range y).powerset.image bitSum :=
    mem_image.mpr ⟨U,mem_powerset.mpr sub,rfl⟩
  rw [bitImage,mem_range] at h
  exact h

#print axioms levelsIndex
#print axioms levelsValue
#print axioms pairUnique
#print axioms bitBound
end Deletion.Extremal
