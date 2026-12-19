import OddStabilizerCount
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {n a : ℕ} {S : Finset ℕ} {r s : ℕ → ℤ}

/-- The entire affine stabilizer, with translations retained. -/
def holdsAt (D : Finset ℕ) (N : ℕ) (r : ℕ → ℤ) (u : ℕ) (t : ℤ) :=
  N.Coprime u ∧ Match D (fun m => (u:ℤ)*r m + t) r

lemma holdsForm (hn : 1 < n) (odd : Odd n) (ha : 0 < a) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) (cr : Covers (family n a S) r) (u : ℕ) (t : ℤ) :
    holdsAt (family n a S) (n*2^a) r u t ↔ u ≡ 1 [MOD 2*n] ∧
      ((n*2^a:ℕ):ℤ) ∣ (1-(u:ℤ))*r (n*2^a)-t := by
  have E := fixesIff (u:=u) hn odd ha sub many cr
  constructor
  · rintro ⟨unit,mt⟩
    refine ⟨E.mp ⟨unit,t,mt⟩,?_⟩
    have q := ((stabilizer hn odd sub many cr unit t).mp mt).2
    rw [show (1-(u:ℤ))*r (n*2^a)-t = r (n*2^a)-((u:ℤ)*r (n*2^a)+t) by ring]
    exact Int.modEq_iff_dvd.mp q
  rintro ⟨e,d⟩
  have unit := (E.mpr e).1
  refine ⟨unit,(stabilizer hn odd sub many cr unit t).mpr ⟨e.of_dvd (dvd_mul_left _ _),?_⟩⟩
  apply Int.modEq_iff_dvd.mpr
  convert d using 1
  ring

/-- Two assignments have the very same stabilizer iff their top residues
agree modulo the penultimate binary level. -/
theorem equalStabilizers (hn : 1 < n) (odd : Odd n) (ha : 0 < a) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) (cr : Covers (family n a S) r) (cs : Covers (family n a S) s) :
    holdsAt (family n a S) (n*2^a) r = holdsAt (family n a S) (n*2^a) s ↔
      r (n*2^a) ≡ s (n*2^a) [ZMOD ((2^(a-1):ℕ):ℤ)] := by
  let N := n*2^a
  let B : ℤ := ((2^(a-1):ℕ):ℤ)
  let d : ℤ := 2*n
  have pos : 0 < d := by unfold d; omega
  have per : (N:ℤ) = d*B := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    unfold N d B
    rw [Nat.succ_sub_one,pow_succ]
    push_cast
    ring
  change _ ↔ r N ≡ s N [ZMOD B]
  rw [Int.modEq_iff_dvd]
  constructor
  · intro eq
    let u := 1+2*n
    have one : u ≡ 1 [MOD 2*n] := by unfold u; exact Nat.add_mod_right 1 _
    have cast : 1-(u:ℤ) = -d := by unfold u d; push_cast; ring
    let t := (1-(u:ℤ))*r N
    have h := (holdsForm hn odd ha sub many cr u t).mpr ⟨one,by
      change (N:ℤ) ∣ t-t
      simp⟩
    rw [eq] at h
    have dv := ((holdsForm hn odd ha sub many cs u t).mp h).2
    change (N:ℤ) ∣ (1-(u:ℤ))*s N-(1-(u:ℤ))*r N at dv
    rw [per,cast,← mul_sub,neg_mul, dvd_neg] at dv
    exact (mul_dvd_mul_iff_left pos.ne').mp dv
  intro dv
  funext u t
  apply propext
  rw [holdsForm hn odd ha sub many cr,holdsForm hn odd ha sub many cs]
  refine and_congr_right fun e => ?_
  have du : d ∣ 1-(u:ℤ) := by
    have q := Nat.modEq_iff_dvd.mp e
    simpa [d] using q
  have diff : (N:ℤ) ∣ (1-(u:ℤ))*(s N-r N) := per.symm ▸ mul_dvd_mul du dv
  change (N:ℤ) ∣ (1-(u:ℤ))*r N-t ↔ (N:ℤ) ∣ (1-(u:ℤ))*s N-t
  constructor
  · intro h
    rw [show (1-(u:ℤ))*s N-t = (1-(u:ℤ))*r N-t + (1-(u:ℤ))*(s N-r N) by ring]
    exact dvd_add h diff
  · intro h
    rw [show (1-(u:ℤ))*r N-t = (1-(u:ℤ))*s N-t - (1-(u:ℤ))*(s N-r N) by ring]
    exact dvd_sub h diff

#print axioms holdsForm
#print axioms equalStabilizers
end Deletion.Extremal.TwoShapes
