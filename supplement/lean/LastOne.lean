import SixtyGaps
namespace Deletion.Digit
set_option autoImplicit false
open Finset
set_option maxHeartbeats 6000000

private def outside : Finset ℕ := {5,10,15,20,30,60}
private instance (D : Finset ℕ) : Decidable (Pin.Base D) := by
  unfold Pin.Base
  infer_instance

/-- Six private points in a single class mod 12 cannot be distinct mod 60. -/
theorem noTen60 {D : Finset ℕ} (sub : D ⊆ divisors 60) (sz : D.card = 10)
    (mi : MIN D) : False := by
  have two := needTwo60 sub mi
  have ns : ¬ Five.D ⊆ D := by
    intro inc
    rw [fiveObstruction mi inc] at sz
    revert sz
    decide +kernel
  have cnt : (divisors 60 \ D).card = 1 := by
    rw [card_sdiff_of_subset sub,sz]; decide +kernel
  obtain ⟨i,e⟩ := card_eq_one.mp cnt
  have hi : i ∈ divisors 60 := (mem_sdiff.mp (show i ∈ divisors 60 \ D by rw [e];simp)).1
  have eq : D = (divisors 60).erase i := by
    rw [← sdiff_singleton_eq_erase,← e,Finset.sdiff_sdiff_eq_self sub]
  have test : ∀ m ∈ divisors 60, 2 ∈ (divisors 60).erase m → ¬ Five.D ⊆ (divisors 60).erase m →
      Pin.Base ((divisors 60).erase m) ∧ outside ⊆ (divisors 60).erase m := by decide +kernel
  have both : Pin.Base D ∧ outside ⊆ D := by
    rw [eq] at two ns ⊢
    exact test i hi two ns
  obtain ⟨b,s⟩ := Pin.existsSeparate mi
  have out : ∀ m ∈ outside, m ∉ Five.D := by decide +kernel
  have bound : outside.card ≤ (range 5).card := by
    apply card_le_card_of_injOn (fun i => (b i % 5).toNat)
    · intro i hi
      apply mem_range.mpr
      change (b i % 5).toNat < 5
      omega
    · intro i hi j hj he
      change (b i % 5).toNat = (b j % 5).toNat at he
      have h5 : b i ≡ b j [ZMOD 5] := by unfold Int.ModEq; omega
      have h12 := Pin.twelve s both.1 (both.2 hi) (out i hi) (both.2 hj) (out j hj)
      have full : b i ≡ b j [ZMOD (12:ℤ)*5] :=
        (Int.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨h12,h5⟩
      have dv : i ∣ 60 := (mem_filter.mp (sub (both.2 hi))).2.2
      by_contra ne
      exact s i (both.2 hi) j (both.2 hj) ne
        (full.of_dvd (Int.natCast_dvd_natCast.mpr dv))
  exact (by decide +kernel : ¬ outside.card ≤ (range 5).card) bound

def Last144 : Prop :=
  ∀ D ∈ (divisors 144).powerset, D.card = 10 → D.lcm id = 144 →
    ¬ Five.D ⊆ D → passes 144 D → Pin.Clear D → ¬ Bad 144 D

theorem finalOne : (∀ D : Finset ℕ, Good D → D.card ≤ 10 → MIN D → IRR D) ↔ Last144 := by
  rw [finalTwo]
  constructor
  · intro test D sub
    exact test 144 (by decide) D sub (by decide +kernel)
  · intro test n hn D sub _ sz lc ns p c bad
    simp only [mem_insert,mem_singleton] at hn
    rcases hn with rfl|rfl
    · have incl := mem_powerset.mp sub
      have mi := (restore bad (by decide) (fun _ hm => (mem_filter.mp (incl hm)).2.2)).1
      exact noTen60 incl sz mi
    · exact test D sub sz lc ns p c bad

#print axioms noTen60
#print axioms finalOne
end Deletion.Digit
