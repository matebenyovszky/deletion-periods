import OddAffineThree
import Mathlib.Data.Nat.Totient
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {N n a u v : ℕ} {S D : Finset ℕ} {r s b : ℕ → ℤ}

def scale (u : ℕ) (r : ℕ → ℤ) := fun m => (u:ℤ)*r m

/-- A natural unit representative and an arbitrary integral translation.
All row equalities are congruences modulo their own moduli. -/
def Affine (D : Finset ℕ) (N : ℕ) (r s : ℕ → ℤ) :=
  ∃ u : ℕ, N.Coprime u ∧ Translates D (scale u r) s

lemma Translates.affine (h : Translates D r s) : Affine D N r s :=
  ⟨1,by simp,by rw [show scale 1 r = r by funext m; simp [scale]];exact h⟩

lemma Affine.refl (D : Finset ℕ) (N : ℕ) (r : ℕ → ℤ) : Affine D N r r := by
  apply Translates.affine
  exact ⟨0,fun m _ => by simp [Hits,Int.ModEq]⟩

lemma Affine.trans (h : Affine D N r s) (k : Affine D N s b) : Affine D N r b := by
  obtain ⟨u,hu,t,f⟩ := h
  obtain ⟨v,hv,z,g⟩ := k
  refine ⟨v*u,hv.mul_right hu,(v:ℤ)*t+z,?_⟩
  intro m hm
  have e := Int.ModEq.add_right z (Int.ModEq.mul_left (v:ℤ) (f m hm))
  change ((v*u:ℕ):ℤ)*r m + ((v:ℤ)*t+z) ≡ b m [ZMOD (m:ℤ)]
  rw [Nat.cast_mul,mul_assoc,← add_assoc,← mul_add]
  exact e.trans (g m hm)

lemma scaleCovers (per : ∀ m ∈ D, m ∣ N) (hu : N.Coprime u) (cr : Covers D r) :
    Covers D (scale u r) := by
  obtain ⟨v,hv⟩ := Int.mod_coprime hu.symm
  intro x
  obtain ⟨m,hm,hit⟩ := cr (v*x)
  have e := (Int.ModEq.mul_right x hv).of_dvd (Int.natCast_dvd_natCast.mpr (per m hm))
  rw [one_mul,mul_assoc] at e
  exact ⟨m,hm,e.symm.trans (Int.ModEq.mul_left (u:ℤ) hit)⟩

lemma scaleSame (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) (cr : Covers (family n a S) r)
    (hu : (n*2^a).Coprime u) (hv : (n*2^a).Coprime v) (eq : u ≡ v [MOD n]) :
    Translates (family n a S) (scale u r) (scale v r) := by
  let t := (v:ℤ)*r (n*2^a) - (u:ℤ)*r (n*2^a)
  have per : ∀ m ∈ family n a S, m ∣ n*2^a := by
    rw [← familyPeriod hn odd sub];exact fun _ hm => dvd_lcm hm
  have left := coverPrivate hn odd sub many (shiftCover (scaleCovers per hu cr) t)
  have right := coverPrivate hn odd sub many (scaleCovers per hv cr)
  refine ⟨t,(coordinates hn odd sub left right).mpr ⟨?_,?_⟩⟩
  · unfold scale t
    rw [show (u:ℤ)*r (n*2^a) + ((v:ℤ)*r (n*2^a)-(u:ℤ)*r (n*2^a)) =
      (v:ℤ)*r (n*2^a) by omega]
    exact Int.ModEq.refl _
  · intro i _
    have same := Int.natCast_modEq_iff.mpr eq
    have zero : t ≡ 0 [ZMOD (n:ℤ)] := by
      unfold t
      simpa using (same.symm.mul_right (r (n*2^a))).sub (Int.ModEq.refl ((u:ℤ)*r (n*2^a)))
    have e := (same.mul_right (r (n*2^i))).add zero
    rw [add_zero] at e
    exact congrArg Int.toNat e

#print axioms Affine.trans
#print axioms scaleCovers
#print axioms scaleSame
end Deletion.Extremal.TwoShapes

