import DigitBound

namespace Deletion.SplitEight
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def D : Finset ℕ := {2,3,6,8,9,12,18,72}
def H : Finset ℕ := {1,9}
def B : Finset ℕ := splitRows 2 2 H
def out : Finset ℕ := D.erase 18 ∪ B
def small : Finset ℕ := {2,3,4,6,12}

/-- One function encodes both assignments. The two new rows are fresh,
    so the residues on every retained row are literally unchanged. -/
def a : ℕ → ℤ
  | 4 => 1
  | 6 => 1
  | 8 => 1
  | 9 => 2
  | 12 => 11
  | 18 => 5
  | 36 => 23
  | 72 => 53
  | _ => 0

def witness : ℕ → ℤ
  | 2 => 4
  | 3 => 3
  | 6 => 7
  | 8 => 17
  | 9 => 29
  | 12 => 35
  | 18 => 5
  | 72 => 53
  | _ => 0

private theorem finiteCover (T : Finset ℕ) {N : ℕ} (p : 0 < N)
    (test : ∀ i : Fin N, ∃ m ∈ T, m ∣ N ∧ (i.val:ℤ) % m = a m % m) :
    Covers T a := by
  intro z
  have pos := Int.natCast_pos.mpr p
  have lo := Int.emod_nonneg z pos.ne'
  have hi := Int.emod_lt_of_pos z pos
  obtain ⟨m,hm,dv,hit⟩ := test ⟨(z%(N:ℤ)).toNat,by omega⟩
  have eq : z ≡ ((z%(N:ℤ)).toNat:ℤ) [ZMOD (N:ℤ)] := by
    rw [Int.toNat_of_nonneg lo]
    exact (Int.emod_emod _ _).symm
  exact ⟨m,hm,(Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr dv) eq).trans hit⟩

theorem minimal : Minimal D a := by
  refine ⟨finiteCover D (N:=72) (by decide) (by decide +kernel),?_⟩
  have priv : ∀ m ∈ D, Hits a m (witness m) ∧
      ∀ n ∈ D, Hits a n (witness m) → n = m := by
    unfold Hits Int.ModEq
    decide +kernel
  exact fun m hm => ⟨witness m,priv m hm⟩

theorem period : D.lcm id = 72 := by decide +kernel

theorem irreducible : IRR D := by
  apply Digit.tight (by unfold Good;decide +kernel) ⟨a,minimal⟩
  rw [period]
  decide +kernel

/-- Here 18 = 2·9 with 2-part 2. Use b = 0 for the short row,
    b = 1 for the long row. -/
theorem binary :
    18 ∈ D ∧ 18 = 2*9 ∧ Nat.Coprime 2 9 ∧ (∀ h ∈ H, h ∣ 9) ∧
    B = {4,36} ∧ (∀ m ∈ B, m ∉ D) ∧ a 18 = 5 ∧
    a 4 ≡ a 18 + 18*0 [ZMOD 4] ∧ a 36 ≡ a 18 + 18*1 [ZMOD 36] ∧
    out = {2,3,4,6,8,9,12,36,72} := by
  unfold Int.ModEq
  decide +kernel

theorem fiveRows : small ⊂ out ∧ Covers small a :=
  ⟨by decide +kernel,finiteCover small (N:=12) (by decide) (by decide +kernel)⟩

/-- The concrete failure in Theorem 17(3). The universal lower threshold
    for smaller inputs is a separate assertion. -/
theorem counterexample :
    D.card = 8 ∧ IRR D ∧ Minimal D a ∧
    out.card = 9 ∧ Good out ∧ Covers out a ∧ ¬ IRR out ∧
    small.card = 5 ∧ small ⊂ out ∧ Covers small a := by
  obtain ⟨sub,cover⟩ := fiveRows
  refine ⟨by decide +kernel,irreducible,minimal,by decide +kernel,
    by unfold Good;decide +kernel,?_,?_,by decide +kernel,sub,cover⟩
  · intro z
    obtain ⟨m,hm,h⟩ := cover z
    exact ⟨m,sub.1 hm,h⟩
  · exact fun irr => irr.2.2 ⟨small,sub,a,cover⟩

#print axioms minimal
#print axioms irreducible
#print axioms binary
#print axioms counterexample
end Deletion.SplitEight
