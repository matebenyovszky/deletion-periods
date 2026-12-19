import BinaryCertificate

namespace Deletion.BinarySizes
open Finset Digit
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

/-- A small covering subfamily would have period dividing the
display period. Test only divisors, using the digit bound. -/
theorem periodLower {D : Finset ℕ} (g : Good D) (N r : ℕ)
    (divs : ∀ m ∈ D, m ∣ N) (pos : 0 < N)
    (check : ∀ i : Fin (N+1), 0 < i.val → i.val ∣ N → F i.val+1 < r →
      ((divisors i.val) ∩ D).card < F i.val+1) :
    ∀ T ⊆ D, ∀ b, Covers T b → r ≤ T.card := by
  intro T ts b cv
  by_contra less
  obtain ⟨U,us,mi⟩ := extractMinimal cv
  have sub := Subset.trans us ts
  have good : Good U := fun _ h => g _ (sub h)
  have size := card_le_card us
  have wt := jenkinSimpson good ⟨b,mi⟩
  have p := Nat.pos_of_ne_zero (nonzero good)
  have dv : U.lcm id ∣ N := lcm_dvd fun m hm => divs m (sub hm)
  have le := Nat.le_of_dvd pos dv
  have inc : U ⊆ divisors (U.lcm id) := by
    intro m hm
    have d : m ∣ U.lcm id := dvd_lcm hm
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd p d)),good m hm,d⟩
  have cost := check ⟨U.lcm id,by omega⟩ p dv (show F (U.lcm id)+1 < r by omega)
  exact cost.not_ge (wt.trans (card_le_card (subset_inter inc sub)))

#print axioms periodLower

namespace Seed9_9

def D : Finset ℕ := {2,3,5,6,10,15,20,30,60}
def a : ℕ → ℤ := fun m => if m = 6 then 1 else if m = 10 then 1 else if m = 15 then 2 else if m = 20 then 3 else if m = 30 then 29 else if m = 60 then 53 else 0
def w : ℕ → ℤ := fun m => if m = 2 then 4 else if m = 3 then 9 else if m = 5 then 5 else if m = 6 then 7 else if m = 10 then 11 else if m = 15 then 17 else if m = 20 then 23 else if m = 30 then 29 else if m = 60 then 53 else 0

theorem original : IRR D ∧ Covers D a :=
  certificate D a w 60 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def c0 : ℕ → ℤ := fun m => if m = 6 then 1 else if m = 10 then 1 else if m = 15 then 2 else if m = 20 then 3 else if m = 30 then 29 else if m = 60 then 53 else if m = 4 then 1 else if m = 12 then 7 else 0
def T0 : Finset ℕ := {2,3,4,5,10,12,15,20,30}

theorem cv0 : Covers T0 c0 :=
  finiteCover T0 c0 60 (by decide) (by decide +kernel)

theorem pair9_9_9 : Occurs 9 9 9 := by
  have d : Display D 2 3 a c0 0 := by
    refine ⟨original.1,⟨1,rfl⟩,by decide,by decide,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide,original.2,?_,?_,?_⟩
    · decide +kernel
    · unfold Int.ModEq
      decide +kernel
    · unfold Int.ModEq
      decide +kernel
  have low := periodLower d.good 60 9 (by decide +kernel) (by decide) (by decide +kernel)
  refine ⟨D,by decide +kernel,_,_,_,_,_,d,⟨⟨T0,by decide +kernel,by decide +kernel,c0,cv0⟩,
    ⟨T0,by decide +kernel,by decide +kernel,cv0⟩,low,?_⟩⟩
  exact fun T sub => low T sub _

#print axioms pair9_9_9

end Seed9_9

end Deletion.BinarySizes

