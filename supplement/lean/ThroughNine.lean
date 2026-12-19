import TwoPairs
namespace Deletion.Digit
set_option autoImplicit false
open Finset GridCover
set_option maxHeartbeats 3000000

def fee (m : ℕ) : ℕ :=
  if m = 2 ∨ m = 8 then 0 else
    (if m.gcd 8 = 8 then 1 else if m.gcd 8 = 4 then 2 else 3) * (9 / period 8 m)

private theorem feeBound (a : ℕ → ℤ) (b : ℤ)
    (miss : b%2 ≠ a 2%2) (x : b%8 ≠ a 8%8) (y : (b+2)%8 ≠ a 8%8)
    (z : (b+4)%8 ≠ a 8%8) (m : ℕ) :
    row 8 9 b a m + row 8 9 (b+2) a m + row 8 9 (b+4) a m ≤ fee m := by
  by_cases h : m = 2 ∨ m = 8
  · rcases h with rfl|rfl
    · change chip (b%2) (a 2%2) 9 + chip ((b+2)%2) (a 2%2) 9 +
        chip ((b+4)%2) (a 2%2) 9 ≤ 0
      unfold chip
      split_ifs <;> omega
    · change chip (b%8) (a 8%8) 9 + chip ((b+2)%8) (a 8%8) 9 +
        chip ((b+4)%8) (a 8%8) 9 ≤ 0
      simp [chip,x,y,z]
  unfold row fee
  rw [if_neg h]
  generalize 9 / period 8 m = r
  by_cases u : m.gcd 8 = 8
  · simp only [u,if_true,Nat.cast_ofNat,one_mul]
    unfold chip
    split_ifs <;> omega
  by_cases v : m.gcd 8 = 4
  · simp only [v,show ¬ (4:ℕ) = 8 by decide,if_false,if_true,Nat.cast_ofNat]
    unfold chip
    split_ifs <;> omega
  rw [if_neg u,if_neg v]
  unfold chip
  split_ifs <;> omega

/-- After avoiding 2 and 8, three columns of nine points remain.
Their joint capacity is exactly 27 before any positive-fee deletion. -/
theorem feeLower {V : Finset ℕ} {a : ℕ → ℤ} (cov : Covers V a)
    (dv : ∀ m ∈ V, m ∣ 72) : 27 ≤ ∑ m ∈ V, fee m := by
  have pick : ∃ b : ℤ, b%2 ≠ a 2%2 ∧ b%8 ≠ a 8%8 ∧
      (b+2)%8 ≠ a 8%8 ∧ (b+4)%8 ≠ a 8%8 := by
    by_cases h : a 8%2 = a 2%2
    · exact ⟨a 8+1,by omega,by omega,by omega,by omega⟩
    · exact ⟨a 8+2,by omega,by omega,by omega,by omega⟩
  obtain ⟨b,miss,x,y,z⟩ := pick
  have low := column (e:=8) (w:=9) cov (Subset.refl _) (by decide) (by decide) dv
  have sum := Nat.add_le_add (Nat.add_le_add (low b) (low (b+2))) (low (b+4))
  rw [← sum_add_distrib,← sum_add_distrib] at sum
  exact sum.trans (sum_le_sum (fun m _ => feeBound a b miss x y z m))

def halfFee (m : ℕ) := if m = 2 then 0 else 36 / period 2 m

theorem halfLower {V : Finset ℕ} {a : ℕ → ℤ} (cov : Covers V a)
    (dv : ∀ m ∈ V, m ∣ 72) : 36 ≤ ∑ m ∈ V, halfFee m := by
  have low := column (e:=2) (w:=36) cov (Subset.refl _) (by decide) (by decide) dv (a 2+1)
  apply low.trans
  apply sum_le_sum
  intro m _
  by_cases h : m = 2
  · subst m
    change chip ((a 2+1)%2) (a 2%2) 36 ≤ 0
    unfold chip
    split <;> omega
  unfold halfFee row chip
  rw [if_neg h]
  split
  · exact le_rfl
  · exact Nat.zero_le _

theorem pairSafe (d : ℕ) (which : d=3 ∨ d=6) : ¬ Bad 72 (insert d core) := by
  intro bad
  have sub : insert d core ⊆ divisors 72 := by rcases which with rfl|rfl <;> decide +kernel
  have divides : ∀ m ∈ insert d core, m ∣ 72 := fun _ h => (mem_filter.mp (sub h)).2.2
  obtain ⟨V,lt,a,cov⟩ := (restore bad (by decide) divides).2
  have dv : ∀ m ∈ V, m ∣ 72 := fun _ h => divides _ (lt.1 h)
  obtain ⟨W,sw,mw⟩ := extractMinimal cov
  have two := sw (needTwo72 (sw.trans (lt.1.trans sub)) ⟨a,mw⟩)
  have eight : 8 ∈ V := by
    by_contra no
    have incl : V ⊆ (insert d core).erase 8 :=
      fun m hm => mem_erase.mpr ⟨fun h => no (h ▸ hm),lt.1 hm⟩
    have small : (∑ m ∈ (insert d core).erase 8, halfFee m) = 32 := by
      rcases which with rfl|rfl <;> decide +kernel
    have h := (halfLower cov dv).trans
      (sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _))
    omega
  obtain ⟨m,hm,no⟩ := Set.not_subset.mp lt.2
  have n2 : m ≠ 2 := fun h => no (h.symm ▸ two)
  have n8 : m ≠ 8 := fun h => no (h.symm ▸ eight)
  have pos : 0 < fee m := by
    have test : ∀ i ∈ insert d core, i ≠ 2 → i ≠ 8 → 0 < fee i := by
      rcases which with rfl|rfl <;> decide +kernel
    exact test m hm n2 n8
  have incl : V ⊆ (insert d core).erase m :=
    fun i hi => mem_erase.mpr ⟨fun h => no (h ▸ hi),lt.1 hi⟩
  have h := (feeLower cov dv).trans
    (sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _))
  have total : (∑ i ∈ insert d core, fee i) = 27 := by
    rcases which with rfl|rfl <;> decide +kernel
  have add := add_sum_erase (insert d core) fee hm
  omega

theorem nineComplete : FivePairs := twoPairs pairSafe

theorem throughNine : ∀ D : Finset ℕ, Good D → D.card ≤ 9 → MIN D → IRR D := by
  intro D g size mi
  by_cases small : D.card ≤ 8
  · exact throughEight g mi small
  obtain ⟨a,ma⟩ := mi
  refine ⟨g,⟨a,ma.1⟩,?_⟩
  intro red
  have mi' : MIN D := ⟨a,ma⟩
  obtain ⟨mem,sub,b⟩ := periods g mi' red (by omega)
  have ns : ¬ Five.D ⊆ D := by
    intro inc
    have eq := fiveObstruction mi' inc
    rw [eq] at small
    exact small (by decide)
  have test := reduce mi' red (Nat.pos_of_ne_zero (nonzero g)) (fun _ hm => dvd_lcm hm)
  have ok := (passesOfMin mi')
  have sz : D.card = 9 := by omega
  have rem : D.lcm id ∈ remaining := by
    have count := card_le_card sub
    have cl : D.lcm id = 24 ∨ D.lcm id = 36 ∨ D.lcm id = 48 ∨ D.lcm id ∈ remaining := by
      simpa only [nine,remaining,mem_insert,mem_singleton] using mem
    rcases cl with h|h|h|h
    · rw [h,show (divisors 24).card = 7 by decide +kernel] at count
      omega
    · rw [h,show (divisors 36).card = 8 by decide +kernel] at count
      omega
    · rw [h] at sub
      have eq := eq_of_subset_of_card_le sub (by
        rw [show (divisors 48).card = 9 by decide +kernel]
        omega)
      exact (ns (by rw [eq];decide +kernel)).elim
    · exact h
  rcases ninePeriods rem (by omega) with per|per
  · have full : SixPairs := by
      intro S hs bad
      by_cases h : S = {4,12}
      · subst S
        have m := (restore bad (by decide)
          (fun _ hm => (mem_filter.mp (mem_sdiff.mp hm).1).2.2)).1
        exact Pin.blockNine m (by decide +kernel)
      exact nineComplete S (mem_erase.mpr ⟨h,hs⟩) bad
    rw [per] at sub test
    have shape := (nineShape sub sz mi').resolve_left (not_not.mpr (needTwo72 sub mi'))
    have cnt : (divisors 72 \ D).card = 2 := by rw [card_sdiff_of_subset sub,sz]; decide +kernel
    have goal := full _ (mem_powersetCard.mpr ⟨shape,cnt⟩)
    rw [Finset.sdiff_sdiff_eq_self sub] at goal
    exact goal test
  · rw [per] at sub b ok test
    exact nine96 96 (by decide) D (mem_powerset.mpr sub) (by omega) sz per ns ok test

theorem finalTwo : (∀ D : Finset ℕ, Good D → D.card ≤ 10 → MIN D → IRR D) ↔ LastTen := by
  rw [fiveAndTwo]
  exact and_iff_right nineComplete

#print axioms feeLower
#print axioms halfLower
#print axioms pairSafe
#print axioms throughNine
#print axioms finalTwo
end Deletion.Digit
