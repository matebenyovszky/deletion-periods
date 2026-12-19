import RhoExtension
namespace Deletion.Rho
open Finset AuditData Digit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def Late (N : ℕ) (cuts : List ℕ) : Prop :=
  (∀ m ∈ divisors N, Valid N m) ∧
  (∀ e ∈ cuts, 0 < e ∧ e ∣ N ∧ 1 < N/e) ∧
  ∀ S ∈ small, S.lcm id = 144 →
    ∀ B ∈ powersetCard 3 (divisors N \ S),
      critical N cuts (S ∪ B) → pass N (S ∪ B)
instance (N : ℕ) (cuts : List ℕ) : Decidable (Late N cuts) := by unfold Late;infer_instance

theorem lateCases : ∀ i : Fin 1025, 144 ∣ i.val → 0 < i.val → F i.val ≤ 10 →
    i.val = 144 ∨ i.val = 288 ∨ i.val = 432 ∨ i.val = 576 := by decide +kernel

theorem noEarly (a : Late 144 []) (b : Late 288 [144]) (c : Late 432 [144])
    (d : Late 576 [288,144]) {S D : Finset ℕ}
    (mem : S ∈ small) (lc : S.lcm id = 144) (sub : S ⊂ D)
    (g : Good D) (mi : MIN D) (sz : D.card = 12) : False := by
  let N := D.lcm id
  have pos : 0 < N := Nat.pos_of_ne_zero (nonzero g)
  have dv : 144 ∣ N := by
    rw [← lc]; exact Finset.lcm_dvd (fun m hm => dvd_lcm (sub.1 hm))
  obtain ⟨r,mr⟩ := (seeds S mem).1
  have wt : F N ≤ 10 := by
    have le := reducibleBound g mi ⟨S,sub,r,mr.1⟩
    unfold N
    omega
  have bound : N ≤ 1024 := (periodBound pos.ne').trans (Nat.pow_le_pow_right (by decide) wt)
  have cases : N = 144 ∨ N = 288 ∨ N = 432 ∨ N = 576 :=
    lateCases ⟨N,by omega⟩ dv pos wt
  obtain ⟨cuts,proof⟩ : ∃ cuts, Late N cuts := by
    rcases cases with eq|eq|eq|eq <;> rw [eq]
    · exact ⟨_,a⟩
    · exact ⟨_,b⟩
    · exact ⟨_,c⟩
    · exact ⟨_,d⟩
  have ss : D ⊆ divisors N := by
    intro m hm
    have f : m ∣ N := dvd_lcm hm
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd pos f)),g m hm,f⟩
  have set : D \ S ∈ powersetCard 3 (divisors N \ S) := by
    refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff ss (Subset.refl _),?_⟩
    rw [card_sdiff_of_subset sub.1,sz,smallSize S mem]
  have test := proof.2.2 S mem lc _ set
  rw [union_sdiff_of_subset sub.1] at test
  have ok := passed pos proof.1 ss mi (test (eligible proof.2.1 mi rfl))
  have := (sixPositive.2 D ok).2.1
  omega

#print axioms lateCases
#print axioms noEarly
end Deletion.Rho

