import Axes
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
namespace Deletion.Digit
set_option autoImplicit false
open Finset
variable {D : Finset ℕ}

theorem nonzero (g : Good D) : D.lcm id ≠ 0 :=
  lcm_ne_zero_iff.mpr (fun _ hn => (Nat.zero_lt_of_lt (g _ hn)).ne')

theorem arithmetic (g : Good D) : Escape slots D := by
  intro T V sub lt f inj h a z
  let I := ↥(T \ V)
  have old (m : ℕ) (hm : m ∈ D) : m ∣ D.lcm id := dvd_lcm hm
  have inside (i : I) := sub (mem_sdiff.mp i.property).1
  have use (i : I) : (f i).1.Prime ∧ (f i).1^((f i).2.1+1) ∣ i.val ∧
      (f i).2.2 < (f i).1-1 :=
    (mem_slots (Nat.zero_lt_of_lt (g _ (inside i))).ne').mp (mem_sdiff.mp (h i)).1
  have free (i : I) (m : ℕ) (hm : m ∈ V) : ¬ (f i).1^((f i).2.1+1) ∣ m := by
    intro dv
    have nz := (Nat.zero_lt_of_lt (g _ (sub (lt.1 hm)))).ne'
    exact (mem_sdiff.mp (h i)).2 (mem_biUnion.mpr ⟨m,hm,
      (mem_slots nz).mpr ⟨(use i).1,dv,(use i).2.2⟩⟩)
  obtain ⟨y,stay,miss⟩ := avoid (V:=V) (nonzero g) (fun m hm => old m (sub (lt.1 hm)))
    f inj (fun i => (use i).1) (fun i => (use i).2.2)
    (fun i => dvd_trans (use i).2.1 (old _ (inside i))) free (fun i => a i.val) z univ
  refine ⟨y,stay,fun m hm hit => ?_⟩
  let i : I := ⟨m,hm⟩
  exact miss i (mem_univ _) (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (use i).2.1) hit)

theorem unionSlots (g : Good D) : D.biUnion slots = slots (D.lcm id) := by
  ext ⟨p,j,i⟩
  rw [mem_biUnion,mem_slots (nonzero g)]
  constructor
  · rintro ⟨m,hm,hit⟩
    obtain ⟨hp,dv,lt⟩ := (mem_slots (Nat.zero_lt_of_lt (g _ hm)).ne').mp hit
    exact ⟨hp,dvd_trans dv (dvd_lcm hm),lt⟩
  · rintro ⟨hp,dv,lt⟩
    by_contra no
    have d : D.lcm id ∣ D.lcm id / p := by
      apply Finset.lcm_dvd
      intro m hm
      apply dropPrime hp dv (dvd_lcm hm)
      intro pow
      exact no ⟨m,hm,(mem_slots (Nat.zero_lt_of_lt (g _ hm)).ne').mpr ⟨hp,pow,lt⟩⟩
    have le := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (nonzero g))
      (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero j)) dv)) hp.pos) d
    exact (not_le_of_gt (Nat.div_lt_self (Nat.pos_of_ne_zero (nonzero g)) hp.one_lt)) le

def F (N : ℕ) : ℕ := ∑ p ∈ N.primeFactors, N.factorization p * (p-1)

theorem count (N : ℕ) : (slots N).card = F N := by
  let r (p : ℕ) := ((range (N.factorization p)).product (range (p-1))).image (Prod.mk p)
  have dis : Set.PairwiseDisjoint (↑N.primeFactors : Set ℕ) r := by
    intro p _ q _ ne
    apply disjoint_left.mpr
    intro m hm hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    obtain ⟨k,_,eq⟩ := mem_image.mp hn
    exact ne (congrArg Prod.fst eq.symm)
  change (N.primeFactors.biUnion r).card = _
  rw [card_biUnion dis,F]
  apply sum_congr rfl
  intro p _
  unfold r
  rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  erw [card_product,card_range,card_range]

theorem total (g : Good D) : (D.biUnion slots).card = F (D.lcm id) := by
  rw [unionSlots g,count]

theorem jenkinSimpson (g : Good D) (mi : MIN D) : F (D.lcm id) + 1 ≤ D.card := by
  rw [← total g]
  exact bound (arithmetic g) (Subset.refl _) mi

theorem reducibleBound (g : Good D) (mi : MIN D) (red : Reducible D) :
    F (D.lcm id) + 2 ≤ D.card := by
  rw [← total g]
  exact slack (arithmetic g) mi red

theorem tight (g : Good D) (mi : MIN D) (eq : F (D.lcm id) + 1 = D.card) : IRR D := by
  rw [← total g] at eq
  exact equality (arithmetic g) g mi eq

/-- Every proper subfamily loses more rows than digit slots. -/
theorem heights (g : Good D) (mi : MIN D) {V : Finset ℕ} (lt : V ⊂ D) :
    V.card + F (D.lcm id) < D.card + F (V.lcm id) := by
  have gv : Good V := fun m hm => g m (lt.1 hm)
  have h := strictDeficit (arithmetic g) (Subset.refl _) mi lt
  unfold deficit at h
  rw [total g,total gv] at h
  omega

#print axioms heights
#print axioms arithmetic
#print axioms jenkinSimpson
#print axioms reducibleBound
#print axioms tight
end Deletion.Digit
