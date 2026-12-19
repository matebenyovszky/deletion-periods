import BinaryPropagate

namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def start (m : ℕ) : ℤ := if m = 8 then 7 else if m = 24 then 19 else Five.res m

theorem fiveSplit : Occurs 5 6 6 := by
  have h : Display Five.D 4 3 Five.res start 0 := by
    refine ⟨Five.irr,⟨2,rfl⟩,by decide,by decide,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide,Five.cover,?_,?_,?_⟩
    · decide +kernel
    · unfold Int.ModEq
      decide +kernel
    · unfold Int.ModEq
      decide +kernel
  have sz : Five.D.card = 5 := by decide +kernel
  have cv : Covers (output Five.D 4 3) start := by
    have test : ∀ i : Fin 24, ∃ m ∈ output Five.D 4 3, m ∣ 24 ∧
        (i.val:ℤ) % m = start m % m := by decide +kernel
    intro x
    have lo := Int.emod_nonneg x (by decide : (24:ℤ) ≠ 0)
    have hi := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 24)
    obtain ⟨m,hm,dv,hit⟩ := test ⟨(x%24).toNat,by omega⟩
    have eq : x ≡ ((x%24).toNat:ℤ) [ZMOD 24] := by
      rw [Int.toNat_of_nonneg lo]
      exact (Int.emod_emod _ _).symm
    exact ⟨m,hm,(Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr dv) eq).trans hit⟩
  have p := irrSizes (h.small (by omega)) cv
  rw [h.card,sz] at p
  exact ⟨Five.D,sz,_,_,_,_,_,h,p⟩

theorem fullDiagonal (k : ℕ) (hk : 5 ≤ k) : Occurs k (k+1) (k+1) := by
  have h := fiveSplit.iterate (k-5)
  rwa [show 5+(k-5)=k by omega,show 6+(k-5)=k+1 by omega] at h

/-- Theorem 18(1), with both existence and uniqueness. -/
theorem partOne {k r s : ℕ} (lo : 5 ≤ k) (hi : k ≤ 7) :
    Occurs k r s ↔ r = k+1 ∧ s = k+1 := by
  refine ⟨fun h => smallOnly h hi,?_⟩
  rintro ⟨rfl,rfl⟩
  exact fullDiagonal k lo

theorem eightFive : Occurs 8 5 5 := by
  have h : Display SplitEight.D 2 9 SplitEight.a SplitEight.a 0 := by
    refine ⟨SplitEight.irreducible,⟨1,rfl⟩,by decide,by decide,
      by decide +kernel,by decide +kernel,by decide +kernel,by decide,
      SplitEight.minimal.1,fun _ _ => rfl,?_,?_⟩
    · unfold Int.ModEq
      decide +kernel
    · unfold Int.ModEq
      decide +kernel
  have eq : output SplitEight.D 2 9 = SplitEight.out := by decide +kernel
  have g := h.good
  rw [eq] at g
  have low : ∀ T ⊆ SplitEight.out, ∀ b, Covers T b → 5 ≤ T.card :=
    fun T sub _ cv => atLeastFive (fun m hm => g m (sub hm)) cv
  obtain ⟨sub,cv⟩ := SplitEight.fiveRows
  refine ⟨SplitEight.D,by decide +kernel,_,_,_,_,_,h,?_⟩
  rw [eq]
  exact ⟨⟨_,sub.1,by decide +kernel,_,cv⟩,⟨_,sub.1,by decide +kernel,cv⟩,low,
    fun T ts => low T ts _⟩

theorem deficitThree (k : ℕ) (hk : 8 ≤ k) : Occurs k (k-3) (k-3) := by
  have h := eightFive.iterate (k-8)
  rwa [show 8+(k-8)=k by omega,show 5+(k-8)=k-3 by omega] at h

#print axioms fiveSplit
#print axioms fullDiagonal
#print axioms partOne
#print axioms eightFive
#print axioms deficitThree
end Deletion.BinarySizes
