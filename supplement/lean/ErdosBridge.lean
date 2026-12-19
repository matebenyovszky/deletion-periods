/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Adaptation for Lean 4.33.1. Only the three definitions below are retained.
-- Source google-deepmind/formal-conjectures at 4213cf8f302872563b52c1c41ef806256cebddb3,
-- FormalConjectures/ErdosProblems/1189.lean. See LICENSE-formal-conjectures.
import PeriodBound
import Maximum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos1189
def IsCoveringSet (M : Finset ℕ) : Prop :=
  (∀ m ∈ M, 1 < m) ∧ ∃ a : ℕ → ℤ, ∀ z : ℤ, ∃ m ∈ M, z ≡ a m [ZMOD m]

def IsIrreducibleCoveringSet (M : Finset ℕ) : Prop :=
  IsCoveringSet M ∧ ∀ N : Finset ℕ, N ⊂ M → ¬ IsCoveringSet N

noncomputable def maxReciprocalSum (k : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k ∧
    s = ∑ m ∈ M, (m : ℝ)⁻¹}

open Deletion
set_option autoImplicit false

theorem irreducible_iff (M : Finset ℕ) : IsIrreducibleCoveringSet M ↔ IRR M := by
  constructor
  · rintro ⟨⟨good,cov⟩,irr⟩
    refine ⟨good,cov,?_⟩
    rintro ⟨T,ts,c⟩
    exact irr T ts ⟨fun n hn => good n (ts.1 hn),c⟩
  · rintro ⟨g,c,no⟩
    exact ⟨⟨g,c⟩,fun T ts h => no ⟨T,ts,h.2⟩⟩

theorem reciprocal_cast (D : Finset ℕ) :
    (reciprocal D : ℝ) = ∑ m ∈ D, (m:ℝ)⁻¹ := by
  simp only [reciprocal,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]

theorem maximum_eq {k : ℕ} {s : ℚ} (a : Maximum k s) : maxReciprocalSum k = (s:ℝ) := by
  unfold maxReciprocalSum
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨D,h,sz,eq⟩ := a.1
    exact ⟨D,(irreducible_iff D).mpr h,sz,by rw [← eq,reciprocal_cast]⟩
  · rintro t ⟨D,h,sz,rfl⟩
    rw [← reciprocal_cast]
    exact Rat.cast_le.mpr (a.2 D ((irreducible_iff D).mp h) sz)

theorem monoStrong {k : ℕ} (hk : 5 ≤ k) :
    maxReciprocalSum k < maxReciprocalSum (k+1) := by
  obtain ⟨s,t,a,b,lt⟩ := proposition23 k hk
  rw [maximum_eq a,maximum_eq b]
  exact Rat.cast_lt.mpr lt

theorem tiny {k : ℕ} (hk : k ≤ 4) : maxReciprocalSum k = 0 := by
  have no (M : Finset ℕ) (h : IsIrreducibleCoveringSet M) (len : M.card = k) : False := by
    have irr := (irreducible_iff M).mp h
    have l := Digit.jenkinSimpson irr.1 irr.minimal
    have nz := Digit.nonzero irr.1
    have p : M.lcm id ≤ 8 := (Digit.periodBound nz).trans
      (Nat.pow_le_pow_right (by decide) (by omega : Digit.F (M.lcm id) ≤ 3))
    have sub : M ⊆ Digit.divisors (M.lcm id) := by
      intro m hm
      have dv : m ∣ M.lcm id := Finset.dvd_lcm hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv)),irr.1 _ hm,dv⟩
    have check : ∀ i : Fin 9, 0 < i.val → (Digit.divisors i.val).card ≤ Digit.F i.val := by
      decide +kernel
    have ct := (Finset.card_le_card sub).trans
      (check ⟨M.lcm id,by omega⟩ (Nat.pos_of_ne_zero nz))
    change M.card ≤ Digit.F (M.lcm id) at ct
    omega
  unfold maxReciprocalSum
  rw [← Real.sSup_empty]
  apply congrArg sSup
  apply Set.eq_empty_of_forall_notMem
  rintro t ⟨M,h,sz,_⟩
  exact no M h sz

#print axioms irreducible_iff
#print axioms maximum_eq
#print axioms monoStrong
#print axioms tiny
end Erdos1189
