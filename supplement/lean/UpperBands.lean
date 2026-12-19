import UpperMertens

namespace Erdos1189.Upper
open Finset Real
set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable def cut (x : ℝ) : Finset ℕ := Nat.primesLE ⌊exp x⌋₊
noncomputable def band (x : ℝ) (i : ℕ) := cut (((i:ℝ)+1)*x) \ cut ((i:ℝ)*x)

theorem cutMem {p : ℕ} {x : ℝ} : p ∈ cut x ↔ p.Prime ∧ log (p:ℝ) ≤ x := by
  constructor
  · intro h
    have pr := Nat.prime_of_mem_primesLE h
    exact ⟨pr,(log_le_iff_le_exp (Nat.cast_pos.mpr pr.pos)).mpr
      ((Nat.le_floor_iff (exp_pos x).le).mp (Nat.le_of_mem_primesLE h))⟩
  rintro ⟨pr,h⟩
  have le := (Nat.le_floor_iff (exp_pos x).le).mpr ((log_le_iff_le_exp (Nat.cast_pos.mpr pr.pos)).mp h)
  simp [cut,Nat.mem_primesLE,pr,le]

theorem bandMem {x : ℝ} {i p : ℕ} :
    p ∈ band x i ↔ p.Prime ∧ (i:ℝ)*x < log (p:ℝ) ∧ log (p:ℝ) ≤ ((i:ℝ)+1)*x := by
  rw [band,mem_sdiff,cutMem,cutMem]
  constructor
  · rintro ⟨⟨pr,u⟩,no⟩
    exact ⟨pr,lt_of_not_ge (fun h => no ⟨pr,h⟩),u⟩
  rintro ⟨pr,l,u⟩
  exact ⟨⟨pr,u⟩, fun h => (not_le_of_gt l) h.2⟩

theorem cutW {x : ℝ} (hx : 0 ≤ x) :
    x - 4 ≤ ∑ p ∈ cut x, log (p:ℝ) / p ∧
    ∑ p ∈ cut x, log (p:ℝ) / p ≤ x + 2 := by
  let t := ⌊exp x⌋₊
  have one : 1 ≤ t := (Nat.le_floor_iff (exp_pos x).le).mpr (by simpa using one_le_exp hx)
  have a : (1:ℝ) ≤ t := by exact_mod_cast one
  have pos : (0:ℝ) < t := by linarith
  have l : exp x < (t:ℝ)+1 := Nat.lt_floor_add_one (exp x)
  have b := log_le_log (exp_pos x) (show exp x ≤ 2*(t:ℝ) by linarith)
  have c := log_le_log pos (show (t:ℝ) ≤ exp x from Nat.floor_le (exp_pos x).le)
  rw [log_exp,log_mul (by norm_num) pos.ne'] at b
  rw [log_exp] at c
  change x - 4 ≤ W t ∧ W t ≤ x+2
  constructor
  · linarith [lowerW t one,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · linarith [upperW t one]

theorem bandW {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    x - 6 ≤ ∑ p ∈ band x i, log (p:ℝ) / p := by
  have sub : cut ((i:ℝ)*x) ⊆ cut (((i:ℝ)+1)*x) := by
    intro p h
    obtain ⟨pr,t⟩ := cutMem.mp h
    exact cutMem.mpr ⟨pr,by linarith⟩
  rw [band,sum_sdiff_eq_sub sub]
  linarith only [(cutW (show 0 ≤ (i:ℝ)*x by positivity)).2,
    (cutW (show 0 ≤ ((i:ℝ)+1)*x by positivity)).1]
#print axioms cutMem
#print axioms bandMem
#print axioms cutW
#print axioms bandW
end Erdos1189.Upper
