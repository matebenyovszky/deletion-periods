import OddOrbitTable

namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {n a u : ℕ} {S D : Finset ℕ} {r : ℕ → ℤ}

/-- An affine map fixes a classified assignment precisely when its multiplier
is 1 modulo the odd part and it fixes the residue on the top row. -/
theorem stabilizer (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) (cr : Covers (family n a S) r)
    (unit : (n*2^a).Coprime u) (t : ℤ) :
    Match (family n a S) (fun m => (u:ℤ)*r m + t) r ↔
      u ≡ 1 [MOD n] ∧ (u:ℤ)*r (n*2^a)+t ≡ r (n*2^a) [ZMOD ((n*2^a:ℕ):ℤ)] := by
  have top := (mixed (i:=a) (a:=a) (S:=S) hn odd).mpr (Or.inl rfl)
  have one : scale 1 r = r := by funext m; simp [scale]
  constructor
  · intro h
    refine ⟨multiplierUnique hn odd sub many cr ?_,h _ top⟩
    rw [one]
    exact ⟨t,h⟩
  rintro ⟨hu,fix⟩
  have rel := scaleSame hn odd sub many cr unit (Nat.coprime_one_right _) hu
  rw [one] at rel
  obtain ⟨s,hs⟩ := rel
  have eq : t ≡ s [ZMOD ((n*2^a:ℕ):ℤ)] :=
    Int.ModEq.add_left_cancel' ((u:ℤ)*r (n*2^a)) (fix.trans (Int.ModEq.symm (hs _ top)))
  intro m hm
  have dv : m ∣ n*2^a := by rw [← familyPeriod hn odd sub];exact dvd_lcm hm
  exact ((eq.of_dvd (Int.natCast_dvd_natCast.mpr dv)).add_left ((u:ℤ)*r m)).trans (hs _ hm)

theorem extremalStabilizer (k : ℕ) (hk : 5 ≤ k)
    (irr : Erdos1189.IsIrreducibleCoveringSet D) (size : D.card = k)
    (maximal : 3 * 2^(k-3) ∈ D) (cr : Covers D r)
    (unit : (3*2^(k-3)).Coprime u) (t : ℤ) :
    Match D (fun m => (u:ℤ)*r m + t) r ↔
      u ≡ 1 [MOD 3] ∧ (u:ℤ)*r (3*2^(k-3))+t ≡ r (3*2^(k-3)) [ZMOD ((3*2^(k-3):ℕ):ℤ)] := by
  have h : D ∈ candidates 3 (k-3) :=
    (classification Nat.prime_three (by decide : Odd 3)).mpr
      ⟨(Erdos1189.irreducible_iff D).mp irr,by omega,maximal⟩
  obtain ⟨S,hs,rfl⟩ := mem_image.mp h
  obtain ⟨incl,many⟩ := mem_filter.mp hs
  exact stabilizer (by decide : 1 < (3:ℕ)) (by decide) (mem_powerset.mp incl) many cr unit t

#print axioms stabilizer
#print axioms extremalStabilizer
end Deletion.Extremal.TwoShapes
