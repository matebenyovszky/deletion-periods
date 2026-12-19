import RhoWitness
namespace Deletion.Rho
open Finset AuditData
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def six : Finset (Finset ℕ) := {row5,row6,row7,row8,row9,row10}

theorem sixPositive : six.card = 6 ∧ ∀ D ∈ six,
    Good D ∧ D.card = 11 ∧ MIN D ∧ Reducible D ∧ Least D 9 := by
  refine ⟨by decide +kernel,?_⟩
  have check : ∀ D ∈ six, Good D ∧ D.card = 11 ∧ (row0 ⊂ D ∨ row1 ⊂ D) := by
    unfold Good
    decide +kernel
  intro D h
  obtain ⟨g,sz,c⟩ := check D h
  have mi : MIN D := by
    simp only [six,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact witness5
    · exact witness6
    · exact witness7
    · exact witness8
    · exact witness9
    · exact witness10
  refine ⟨g,sz,mi,?_⟩
  rcases c with sub|sub
  · obtain ⟨a,ma⟩ := witness0
    exact ⟨⟨_,sub,a,ma.1⟩,leastNine g mi sub.1 ⟨a,ma.1⟩ (by decide +kernel)⟩
  · obtain ⟨a,ma⟩ := witness1
    exact ⟨⟨_,sub,a,ma.1⟩,leastNine g mi sub.1 ⟨a,ma.1⟩ (by decide +kernel)⟩

def initial (S : Finset ℕ) := if S.lcm id = 72 then 11 else 13

theorem seeds (S : Finset ℕ) (h : S ∈ small) :
    MIN S ∧ Extends S (initial S) := by
  have c : ∀ V ∈ small, V = row0 ∨ V = row1 ∨ V = row2 ∨ V = row3 ∨ V = row4 := by
    decide +kernel
  rcases c S h with rfl|rfl|rfl|rfl|rfl
  · refine ⟨witness0,row6,16,?_,witness6,?_,?_,by decide,?_,?_,?_⟩
    all_goals try unfold Good
    all_goals decide +kernel
  · refine ⟨witness1,row9,16,?_,witness9,?_,?_,by decide,?_,?_,?_⟩
    all_goals try unfold Good
    all_goals decide +kernel
  · refine ⟨witness2,row11,32,?_,witness11,?_,?_,by decide,?_,?_,?_⟩
    all_goals try unfold Good
    all_goals decide +kernel
  · refine ⟨witness3,row12,32,?_,witness12,?_,?_,by decide,?_,?_,?_⟩
    all_goals try unfold Good
    all_goals decide +kernel
  · refine ⟨witness4,row13,32,?_,witness13,?_,?_,by decide,?_,?_,?_⟩
    all_goals try unfold Good
    all_goals decide +kernel

theorem embed {S : Finset ℕ} (h : S ∈ small) (k : ℕ) (hk : initial S ≤ k) :
    ∃ D : Finset ℕ, Good D ∧ MIN D ∧ D.card = k ∧ S ⊂ D ∧ Least D 9 := by
  obtain ⟨⟨a,ma⟩,start⟩ := seeds S h
  have e : Extends S k := by
    induction k,hk using Nat.le_induction with
    | base => exact start
    | succ k _ ih => exact extend ih
  obtain ⟨D,v,g,mi,sz,sub,_,hv,hv',_⟩ := e
  exact ⟨D,g,mi,sz,⟨sub,fun t => hv' (t hv)⟩,leastNine g mi sub ⟨a,ma.1⟩ (smallSize S h)⟩

theorem exactlyFive : small.toFinset.card = 5 ∧
    ∀ S : Finset ℕ, S ∈ small ↔ S.card = 9 ∧ (∃ a, Covers S a) ∧
      ∃ D, Good D ∧ MIN D ∧ S ⊂ D := by
  refine ⟨by decide +kernel,?_⟩
  intro S
  constructor
  · intro h
    obtain ⟨D,g,mi,_,sub,_⟩ := embed h (initial S) le_rfl
    obtain ⟨a,ma⟩ := (seeds S h).1
    exact ⟨smallSize S h,⟨a,ma.1⟩,D,g,mi,sub⟩
  · rintro ⟨size,c,D,g,mi,sub⟩
    exact (shortSub g mi sub c size.le).1

#print axioms sixPositive
#print axioms seeds
#print axioms embed
#print axioms exactlyFive
end Deletion.Rho

