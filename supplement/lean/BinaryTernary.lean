import BinaryChildren
import Mathlib.Data.Nat.GCD.BigOperators

namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {D T : Finset ℕ} {a c : ℕ → ℤ} {m E b s : ℕ} {x y : ℤ}

/-- Change the ternary coordinate only, preserving all moduli in V
which are prime to three, as well as the binary coordinate mod four. -/
lemma moveThird (V : Finset ℕ) (x t : ℤ) :
    ∃ z : ℤ, z%3 = t%3 ∧ z%4 = x%4 ∧
      ∀ n ∈ V, ¬ 3 ∣ n → x ≡ z [ZMOD (n:ℤ)] := by
  let W := V.filter (fun m => ¬ 3 ∣ m)
  let N := 4 * W.prod id
  have cop : Nat.Coprime 3 N := by
    refine Nat.Coprime.mul_right (by decide : Nat.Coprime 3 4) ?_
    apply Nat.coprime_prod_right_iff.mpr
    intro m hm
    exact (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (mem_filter.mp hm).2
  obtain ⟨q,h1,h0⟩ := Nat.chineseRemainder cop 1 0
  have h : (q:ℤ) ≡ 1 [ZMOD 3] := Int.natCast_modEq_iff.mpr h1
  have dv : N ∣ q := by
    have := Nat.modEq_zero_iff_dvd.mp h0
    exact this
  let z := x + (q:ℤ)*(t-x)
  have keep (m : ℕ) (d : m ∣ N) : x ≡ z [ZMOD (m:ℤ)] := by
    rw [Int.modEq_iff_dvd,show z-x = (q:ℤ)*(t-x) by unfold z; omega]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (dvd_trans d dv)) _
  have tri := (h.mul_right (t-x)).add_left x
  rw [one_mul,show x+(t-x)=t by omega] at tri
  refine ⟨z,tri,Int.ModEq.symm (keep 4 (dvd_mul_right _ _)),?_⟩
  intro n hn nd
  exact keep n (dvd_mul_of_dvd_right
    (show n ∣ W.prod id from dvd_prod_of_mem id (mem_filter.mpr ⟨hn,nd⟩)) _)

/-- No extra row divisible by 3 can hit a point whose ternary label
differs from that of the old row 12. -/
lemma extraLabel (irr : IRR D) (cov : Covers D a) (sub : core ⊆ D)
    (hm : m ∈ D) (off : m ∉ core) (dv : 3 ∣ m) (hit : Hits a m x) :
    x%3 = a 12%3 := by
  obtain ⟨z,hz⟩ := witness irr cov hm
  have eq : x%3 = z%3 := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr dv)
    (Int.ModEq.trans hit (Int.ModEq.symm hz.1))
  exact eq.trans (common sub irr cov off hz).1

lemma away (irr : IRR D) (cov : Covers D a) (sub : core ⊆ D)
    (kind : m = 3 ∨ m = 6) (priv : Private D a m x) :
    x%2 ≠ a 2%2 ∧ x%3 ≠ a 12%3 := by
  obtain ⟨v,hv⟩ := witness irr cov (sub (show 12 ∈ core by decide))
  have miss := priv.avoid sub (n:=2) (by decide) (by omega)
  have vv : v%12 = a 12%12 := hv.1
  have v2 := hv.avoid sub (n:=2) (by decide) (by decide)
  have v3 := hv.avoid sub (n:=3) (by decide) (by decide)
  have v6 := hv.avoid sub (n:=6) (by decide) (by decide)
  simp only [Nat.cast_ofNat] at miss v2 v3 v6
  refine ⟨miss,?_⟩
  rcases kind with rfl|rfl
  · have hh : x%3 = a 3%3 := priv.1
    omega
  · have hh : x%6 = a 6%6 := priv.1
    omega

#print axioms moveThird
#print axioms extraLabel
#print axioms away
end Deletion.BinarySizes
