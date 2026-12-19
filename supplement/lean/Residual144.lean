import PairFee144
namespace Deletion.Digit
set_option autoImplicit false
open Finset

def shortPair (D : Finset ℕ) : Prop :=
  4 ∈ D ∧ 16 ∈ D ∧ 24 ∈ D ∧ 48 ∈ D ∧ (72 ∈ D ∨ 144 ∈ D) ∧ (∑ i ∈ D, pairFee i) < 8

def remains (D : Finset ℕ) : Prop :=
  D ⊆ divisors 144 ∧ D.card = 10 ∧ D.lcm id = 144 ∧
  passes 144 D ∧ 2 ∈ D ∧ ¬ Pin.Base D ∧
  ((3 ∈ D ∧ 6 ∈ D) ∨ (9 ∈ D ∧ 18 ∈ D)) ∧
  ¬ ({2,3,6,9,18,36} : Finset ℕ) ⊆ D ∧
  ¬ ({2,4,8,16} : Finset ℕ) ⊆ D ∧
  ¬ (({2,4,8,9,18,24} : Finset ℕ) ⊆ D ∧ (3 ∈ D ∨ 6 ∈ D ∨ 12 ∈ D)) ∧
  ¬ shortPair D

theorem residual144 :
    (∀ D : Finset ℕ, Good D → D.card ≤ 10 → MIN D → IRR D) ↔
      ∀ D, remains D → ¬ Bad 144 D := by
  rw [repeatedThreshold]
  constructor
  · intro test D h
    obtain ⟨inc,sz,lc,ps,h2,nb,dup,_⟩ := h
    exact test D (mem_powerset.mpr inc) sz lc ps h2 nb dup
  · intro test D hd sz lc ps h2 nb dup bad
    have sub := mem_powerset.mp hd
    have mi := (restore bad (by decide) (fun _ hm => (mem_filter.mp (sub hm)).2.2)).1
    refine test D ⟨sub,sz,lc,ps,h2,nb,dup,Pin.noChain36 mi sub sz,
      Pin.noChain16 mi sub sz lc,?_,?_⟩ bad
    · rintro ⟨chain,h|h|h⟩
      · exact Pin.noChain24 mi sub sz chain ⟨3,h,by decide⟩
      · exact Pin.noChain24 mi sub sz chain ⟨6,h,by decide⟩
      · exact Pin.noChain24 mi sub sz chain ⟨12,h,by decide⟩
    · rintro ⟨h4,h16,h24,h48,e,low⟩
      apply noPair144 mi sub h2 h4 h16 h24 h48 _ low
      rcases e with h|h
      · exact ⟨72,h,by decide⟩
      · exact ⟨144,h,by decide⟩

/-- Sufficient final arithmetic test. The removed modulus z may be chosen
after arbitrary reassignment. Removing 2 is already impossible. -/
theorem finish144
    (test : ∀ D, remains D → ∀ z ∈ D, z ≠ 2 → ∀ a, ¬ Covers (D.erase z) a) :
    ∀ D : Finset ℕ, Good D → D.card ≤ 10 → MIN D → IRR D := by
  apply residual144.mpr
  intro D h bad
  have sub := h.1
  obtain ⟨_,V,lt,a,c⟩ := restore bad (by decide) (fun _ hm => (mem_filter.mp (sub hm)).2.2)
  have two := Tree.needTwo144 (lt.1.trans sub) ((card_le_card lt.1).trans h.2.1.le) c
  obtain ⟨z,hz,nz⟩ := Set.not_subset.mp lt.2
  apply test D h z hz (fun e => nz (e.symm ▸ two)) a
  intro x
  obtain ⟨m,hm,hit⟩ := c x
  exact ⟨m,mem_erase.mpr ⟨fun e => nz (e ▸ hm),lt.1 hm⟩,hit⟩

#print axioms residual144
#print axioms finish144
end Deletion.Digit
