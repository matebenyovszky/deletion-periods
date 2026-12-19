import AuditPeriod
namespace Deletion.AuditData
open Finset
set_option autoImplicit false

theorem singleOfLarge {D : Finset ℕ}
    (h : ∃ V, V ⊂ D ∧ MIN V ∧ D.card ≤ V.card + 1) :
    ∃ m ∈ D, MIN (D.erase m) := by
  obtain ⟨V,sub,mi,sz⟩ := h
  obtain ⟨m,hm,miss⟩ := not_subset.mp sub.2
  have eq : V = D.erase m := by
    apply eq_of_subset_of_card_le
    · intro v hv
      exact mem_erase.mpr ⟨fun e => miss (e ▸ hv),sub.1 hv⟩
    · rw [card_erase_of_mem hm]
      omega
  exact ⟨m,hm,eq ▸ mi⟩

theorem leastConditional (cat : Complete 10 starts) (pr : Projections) (k : ℕ) :
    (∃ D : Finset ℕ, D.card = k ∧ Good D ∧ MIN D ∧ Reducible D ∧
        ∀ m ∈ D, ¬ MIN (D.erase m)) ↔ 13 ≤ k := by
  constructor
  · rintro ⟨D,rfl,g,mi,red,none⟩
    by_contra! small
    have big : 10 < D.card := lt_of_not_ge (fun h => noShortDirect g h mi red)
    have large : ∃ V, V ⊂ D ∧ MIN V ∧ D.card ≤ V.card + 1 := by
      by_cases last : 12 ≤ D.card
      · obtain ⟨V,sub,mv,lb⟩ :=
          largeSubset (largeAudit cat pr exclusions) g last mi red
        exact ⟨V,sub,mv,by omega⟩
      · obtain ⟨V,sub,mv,lb⟩ :=
          largeSubset (auditNine (subCatalogue cat)) g (by omega) mi red
        exact ⟨V,sub,mv,by omega⟩
    obtain ⟨m,hm,mv⟩ := singleOfLarge large
    exact none m hm mv
  · intro h
    obtain ⟨D,len,g,mi,red,_,none⟩ := adenwalla k h
    exact ⟨D,len,g,mi,red,none⟩

#print axioms singleOfLarge
#print axioms leastConditional
end Deletion.AuditData
