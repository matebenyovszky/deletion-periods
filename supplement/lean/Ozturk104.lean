import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Nodup

/- Private certificate for Problem 10.4 in E. Ozturk (2026).
   @matebenyovszky with Codex, including the Sol search.
   The original residue choices are minimal. A proper subset of the
   moduli admits a different covering assignment. This proves existence
   at k=11. The separate lower bound on k is not used. -/
namespace Ozturk104
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Row where
  d : ℕ
  a : ℕ
  w : ℕ
  deriving DecidableEq, Repr

def big : List Row :=
  [⟨2,0,2⟩,⟨3,0,15⟩,⟨8,1,17⟩,⟨9,1,37⟩,⟨12,11,11⟩,⟨18,7,7⟩,
   ⟨24,5,5⟩,⟨36,13,13⟩,⟨72,31,31⟩,⟨16,3,67⟩,⟨144,139,139⟩]

def small : List Row :=
  [⟨2,0,0⟩,⟨3,0,0⟩,⟨8,1,0⟩,⟨9,1,0⟩,⟨12,11,0⟩,⟨18,7,0⟩,
   ⟨24,5,0⟩,⟨36,31,0⟩,⟨72,13,0⟩]

def Hit (z : ℤ) (r : Row) : Prop := z % (r.d : ℤ) = (r.a : ℤ)
def Covers (L : List Row) : Prop := ∀ z : ℤ, ∃ r ∈ L, Hit z r
def Minimal (L : List Row) : Prop :=
  Covers L ∧ ∀ r ∈ L, ∃ z : ℤ, Hit z r ∧ ∀ s ∈ L, Hit z s → s = r
def Proper (L K : List Row) : Prop :=
  (∀ r ∈ L, r.d ∈ K.map Row.d) ∧ (∃ r ∈ K, r.d ∉ L.map Row.d)
def Valid (L : List Row) : Prop :=
  (L.map Row.d).Nodup ∧ ∀ r ∈ L, 1 < r.d ∧ r.a < r.d

def FiniteCheck (L : List Row) : Prop :=
  (∀ r ∈ L, r.d ∣ 144) ∧
  ∀ x ∈ List.range 144, ∃ r ∈ L, x % r.d = r.a

theorem sound (L : List Row) (h : FiniteCheck L) : Covers L := by
  intro z
  have hn := Int.emod_nonneg z (show (144 : ℤ) ≠ 0 by decide)
  have hl := Int.emod_lt_of_pos z (show (0 : ℤ) < 144 by decide)
  have hlt : (z % 144).toNat < 144 := by omega
  obtain ⟨r, hr, hm⟩ := h.2 _ (List.mem_range.mpr hlt)
  refine ⟨r,hr,?_⟩
  have hd : (r.d : ℤ) ∣ 144 := Int.natCast_dvd_natCast.mpr (h.1 r hr)
  have hz := congrArg (fun x : ℕ => (x : ℤ)) hm
  change (↑((z % 144).toNat % r.d) : ℤ) = ↑r.a at hz
  rw [Int.natCast_emod, Int.toNat_of_nonneg hn, Int.emod_emod_of_dvd z hd] at hz
  exact hz

theorem minimal_big : Minimal big := by
  refine ⟨sound _ (by unfold FiniteCheck; decide +kernel), ?_⟩
  have hw : ∀ r ∈ big, Hit (r.w : ℤ) r ∧
      ∀ s ∈ big, Hit (r.w : ℤ) s → s = r := by unfold Hit; decide +kernel
  exact fun r hr => ⟨r.w, hw r hr⟩

theorem covers_small : Covers small :=
  sound _ (by unfold FiniteCheck; decide +kernel)

theorem counterexample :
    ∃ B S : List Row, B.length = 11 ∧ S.length = 9 ∧
      Valid B ∧ Valid S ∧ Minimal B ∧ Proper S B ∧ Covers S := by
  exact ⟨big,small,rfl,rfl,by unfold Valid; decide +kernel,
    by unfold Valid; decide +kernel, minimal_big, by unfold Proper; decide +kernel, covers_small⟩

#print axioms minimal_big
#print axioms covers_small
#print axioms counterexample
end Ozturk104
