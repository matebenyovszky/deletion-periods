import FiveObstruction
namespace Deletion
set_option autoImplicit false
open Finset

theorem alternate12 (x y : ℤ) (h : x ≡ y [ZMOD 6]) (no : ¬ x ≡ y [ZMOD 12]) :
    x ≡ y+6 [ZMOD 12] := by
  rw [Int.modEq_iff_dvd] at h no ⊢
  omega

theorem alternate24 (x y : ℤ) (h : x ≡ y [ZMOD 12]) (no : ¬ x ≡ y [ZMOD 24]) :
    x ≡ y+12 [ZMOD 24] := by
  rw [Int.modEq_iff_dvd] at h no ⊢
  omega

/-- After 2,3,6 there is one free class mod 6. A row of modulus 4
or 12 leaves one free class mod 12. The two rows 8,24 exhaust it. -/
theorem sixObstruction {D : Finset ℕ} (mi : MIN D)
    (h2 : 2 ∈ D) (h3 : 3 ∈ D) (h6 : 6 ∈ D)
    (h8 : 8 ∈ D) (h24 : 24 ∈ D) (h16 : 16 ∈ D)
    (either : 4 ∈ D ∨ 12 ∈ D) : False := by
  obtain ⟨a,ma⟩ := mi
  have pick : ∃ d ∈ D, d = 4 ∨ d = 12 := by
    rcases either with h|h
    · exact ⟨4,h,.inl rfl⟩
    · exact ⟨12,h,.inr rfl⟩
  obtain ⟨d,hd,which⟩ := pick
  obtain ⟨z,hz,pz⟩ := ma.2 d hd
  have dv : (d:ℤ) ∣ 12 := by rcases which with rfl|rfl <;> decide
  have other (m : ℕ) (hm : m ∈ D) (big : m = 8 ∨ m = 16 ∨ m = 24) :
      ∃ x : ℤ, Hits a m x ∧ (∀ n ∈ D, Hits a n x → n = m) ∧ x ≡ z+6 [ZMOD 12] := by
    obtain ⟨x,hx,px⟩ := ma.2 m hm
    have away (n : ℕ) (hn : n ∈ D) (ne : n ≠ m) : ¬ Hits a n x :=
      fun h => ne (px _ hn h)
    have zaway (n : ℕ) (hn : n ∈ D) (ne : n ≠ d) : ¬ Hits a n z :=
      fun h => ne (pz _ hn h)
    have xo := oneClass ma h2 h3 h6 (away 2 h2 (by omega)) (away 3 h3 (by omega))
      (away 6 h6 (by omega)) (zaway 2 h2 (by omega)) (zaway 3 h3 (by omega))
      (zaway 6 h6 (by omega))
    exact ⟨x,hx,px,alternate12 _ _ xo (fun h => away d hd (by omega) ((h.of_dvd dv).trans hz))⟩
  obtain ⟨p,hp,_,ep⟩ := other 8 h8 (by omega)
  obtain ⟨q,hq,pq,eq⟩ := other 24 h24 (by omega)
  obtain ⟨r,_,pr,er⟩ := other 16 h16 (by omega)
  have cq := alternate24 q p (eq.trans ep.symm)
    (fun h => (by decide : (8:ℕ) ≠ 24) (pq 8 h8 ((h.of_dvd (by decide : (8:ℤ) ∣ 24)).trans hp)))
  have cr := alternate24 r p (er.trans ep.symm)
    (fun h => (by decide : (8:ℕ) ≠ 16) (pr 8 h8 ((h.of_dvd (by decide : (8:ℤ) ∣ 24)).trans hp)))
  exact (by decide : (24:ℕ) ≠ 16) (pr 24 h24 ((cr.trans cq.symm).trans hq))

#print axioms sixObstruction
end Deletion
