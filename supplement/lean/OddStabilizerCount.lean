import OddStabilizer

namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {n a u : ℕ} {S D : Finset ℕ} {r : ℕ → ℤ}

/-- Multipliers are reduced modulo the exact period. For each of them
the top row determines the translation uniquely modulo that period. -/
def fixes (D : Finset ℕ) (r : ℕ → ℤ) (N u : ℕ) :=
  N.Coprime u ∧ ∃ t : ℤ, Match D (fun m => (u:ℤ)*r m + t) r

theorem fixesIff (hn : 1 < n) (odd : Odd n) (ha : 0 < a) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) (cr : Covers (family n a S) r) :
    fixes (family n a S) r (n*2^a) u ↔ u ≡ 1 [MOD 2*n] := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr odd)]
  constructor
  · rintro ⟨unit,t,h⟩
    have two : 2 ∣ n*2^a := dvd_mul_of_dvd_right (dvd_pow_self _ ha.ne') _
    have o := Nat.coprime_two_left.mp (unit.of_dvd_left two)
    refine ⟨?_,((stabilizer hn odd sub many cr unit t).mp h).1⟩
    change u%2 = 1%2
    exact Nat.odd_iff.mp o
  rintro ⟨h2,h⟩
  have one {m : ℕ} (e : u ≡ 1 [MOD m]) : m.Coprime u :=
    (Nat.coprime_of_mul_modEq_one 1 (by simpa using e : u*1 ≡ 1 [MOD m])).symm
  have unit := (one h).mul_left ((one h2).pow_left a)
  let t := r (n*2^a) - (u:ℤ)*r (n*2^a)
  exact ⟨unit,t,(stabilizer hn odd sub many cr unit t).mpr ⟨h,by
    unfold t
    rw [add_comm,sub_add_cancel]⟩⟩

theorem fixesCount (hn : 1 < n) (odd : Odd n) (ha : 0 < a) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) (cr : Covers (family n a S) r) :
    ∃ U : Finset ℕ, U.card = 2^(a-1) ∧
      ∀ u, u ∈ U ↔ u < n*2^a ∧ fixes (family n a S) r (n*2^a) u := by
  let d := 2*n
  let M := 2^(a-1)
  have dp : 0 < d := by unfold d;omega
  have lo : 1 < d := by unfold d;omega
  have per : n*2^a = d*M := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    unfold d M
    rw [Nat.succ_sub_one,pow_succ]
    ring
  refine ⟨(range M).image (fun j => 1+d*j),?_,?_⟩
  · rw [card_image_of_injective _ (fun i j e => Nat.mul_left_cancel dp (Nat.add_left_cancel e)),card_range]
  intro u
  rw [fixesIff hn odd ha sub many cr,per]
  change _ ↔ u < d*M ∧ u ≡ 1 [MOD d]
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    refine ⟨?_,?_⟩
    · have h := Nat.mul_le_mul_left d (show j+1 ≤ M from mem_range.mp hj)
      rw [Nat.mul_add,mul_one] at h
      omega
    · change (1+d*j)%d = 1%d
      simp [Nat.add_mul_mod_self_left]
  rintro ⟨le,e⟩
  have rem : u%d = 1 := Eq.trans e (Nat.mod_eq_of_lt lo)
  have eq := Nat.mod_add_div u d
  rw [rem] at eq
  refine mem_image.mpr ⟨u/d,mem_range.mpr ?_,eq⟩
  by_contra! h
  have := Nat.mul_le_mul_left d h
  omega
#print axioms fixesIff
#print axioms fixesCount
end Deletion.Extremal.TwoShapes
