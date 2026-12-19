import AuditEleven
import ErdosBridge
namespace Deletion.Rho
open Finset AuditData
set_option autoImplicit false
variable {D S : Finset ℕ} {r k : ℕ}

def Least (D : Finset ℕ) (r : ℕ) : Prop :=
  (∃ T ⊆ D, T.card = r ∧ ∃ a, Covers T a) ∧
  ∀ T ⊆ D, (∃ a, Covers T a) → r ≤ T.card

def Occurs (k r : ℕ) : Prop := ∃ D : Finset ℕ, Good D ∧ MIN D ∧ D.card = k ∧ Least D r

theorem shortSub (g : Good D) (mi : MIN D) (sub : S ⊂ D)
    (cov : ∃ a, Covers S a) (le : S.card ≤ 9) : S ∈ small ∧ S.card = 9 := by
  obtain ⟨c,cc⟩ := cov
  obtain ⟨V,vs,vm⟩ := extractMinimal cc
  have vsub : V ⊂ D := ⟨Subset.trans vs sub.1,fun h => sub.2 (Subset.trans h vs)⟩
  obtain ⟨a,ma⟩ := mi
  have mem := catNine V (fun n hn => g n (vsub.1 hn)) ((card_le_card vs).trans le)
    ⟨c,vm⟩ ⟨a,restrict ma vsub.1,incomplete ma vsub⟩
  have sz := smallSize V mem
  have eq := eq_of_subset_of_card_le vs (le.trans sz.ge)
  rwa [← eq, and_iff_right mem]

theorem leastNine (g : Good D) (mi : MIN D) (sub : S ⊆ D)
    (cov : ∃ a, Covers S a) (size : S.card = 9) : Least D 9 := by
  refine ⟨⟨S,sub,size,cov⟩,?_⟩
  intro T ts c
  by_contra! h
  have bound := card_le_card sub
  have prop : T ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨ts,fun eq => by rw [eq] at h;omega⟩
  have := (shortSub g mi prop c (by omega)).2
  omega

theorem five (g : Good D) (mi : MIN D) : 5 ≤ D.card := by
  by_contra! h
  have l := Digit.jenkinSimpson g mi
  have nz := Digit.nonzero g
  have p : D.lcm id ≤ 8 := (Digit.periodBound nz).trans
    (Nat.pow_le_pow_right (by decide) (by omega : Digit.F (D.lcm id) ≤ 3))
  have sub : D ⊆ Digit.divisors (D.lcm id) := by
    intro m hm
    have dv : m ∣ D.lcm id := dvd_lcm hm
    exact mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv)),g _ hm,dv⟩
  have check : ∀ i : Fin 9, 0 < i.val → (Digit.divisors i.val).card ≤ Digit.F i.val := by
    decide +kernel
  have ct := (card_le_card sub).trans (check ⟨D.lcm id,by omega⟩ (Nat.pos_of_ne_zero nz))
  change D.card ≤ Digit.F (D.lcm id) at ct
  omega

theorem necessary (h : Occurs k r) : 5 ≤ k ∧ r ≤ k ∧ (r = k ∨ (11 ≤ k ∧ 9 ≤ r)) := by
  obtain ⟨D,g,mi,rfl,⟨S,sub,rfl,c⟩,_⟩ := h
  refine ⟨five g mi,card_le_card sub,?_⟩
  by_cases eq : S = D
  · exact Or.inl (congrArg Finset.card eq)
  have ss := Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩
  have lb : 10 < D.card := lt_of_not_ge (fun le => noShortDirect g le mi ⟨S,ss,c⟩)
  exact Or.inr ⟨lb,by
    by_contra! h
    have := (shortSub g mi ss c h.le).2
    omega⟩

theorem diagonal (hk : 5 ≤ k) : Occurs k k := by
  obtain ⟨D,irr,sz⟩ := allSizes k hk
  refine ⟨D,irr.1,irr.minimal,sz,⟨D,Subset.refl _,sz,irr.2.1⟩,?_⟩
  intro T ts c
  by_contra! h
  exact irr.2.2 ⟨T,Finset.ssubset_iff_subset_ne.mpr ⟨ts,fun eq => by rw [eq] at h;omega⟩,c⟩

theorem throughTen (hk : k ≤ 10) : Occurs k r ↔ 5 ≤ k ∧ r = k := by
  constructor
  · intro h
    have := necessary h
    omega
  · rintro ⟨lo,rfl⟩
    exact diagonal lo

theorem high (hr : 11 ≤ r) (hk : r < k) : Occurs k r := by
  obtain ⟨D,S,g,ld,ls,sub,cl,cv⟩ := exactPairs k r hr hk
  refine ⟨D,g,(cl D (Subset.refl _)).mpr (Or.inr rfl),ld,
    ⟨S,sub.1,ls,(cv _ sub.1).mpr (Subset.refl _)⟩,?_⟩
  intro T ts c
  exact ls.ge.trans (card_le_card ((cv _ ts).mp c))

#print axioms shortSub
#print axioms leastNine
#print axioms necessary
#print axioms throughTen
#print axioms high
end Deletion.Rho

