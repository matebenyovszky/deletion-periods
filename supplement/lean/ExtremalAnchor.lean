import ExtremalScheme
namespace Deletion.Extremal
open Finset BinaryTail
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {n a j : ℕ} {S D : Finset ℕ} {x : ℤ} {r : ℕ → ℤ}

def selected (D : Finset ℕ) (n a : ℕ) := (range a).filter (fun j => n*2^j ∈ D)

/-- Count the odd coordinates in a binary cylinder with no pure hits. -/
theorem cylinder (hp : n.Prime) (odd : Odd n) (y : ℤ)
    (all : ∀ z : ℤ, z ≡ y [ZMOD ((2^j:ℕ):ℤ)] →
      ∃ m ∈ D, m ∣ n*2^j ∧ Hits r m z)
    (no : ∀ i ≤ j, 2^i ∈ D → ¬ Hits r (2^i) y) :
    n ≤ (selected D n (j+1)).card := by
  let f (i : ℕ) := tag n (r (n*2^i))
  have sub : range n ⊆ (selected D n (j+1)).image f := by
    intro l hl
    have pos := Int.natCast_pos.mpr (Nat.two_pow_pos j)
    obtain ⟨z,t,h⟩ := crt odd l j (y % ((2^j:ℕ):ℤ)).toNat
    have same : z ≡ y [ZMOD ((2^j:ℕ):ℤ)] := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')] at h
      exact h.trans (show y % ((2^j:ℕ):ℤ) ≡ y [ZMOD ((2^j:ℕ):ℤ)] from Int.emod_emod _ _)
    obtain ⟨m,hm,d,hit⟩ := all z same
    obtain ⟨i,le,eq⟩ := shape hp d
    rcases eq with rfl|rfl
    · exact (no i le hm ((same.symm.of_dvd
        (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 le))).trans hit)).elim
    · have lab := (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right n (2^i))) hit).symm.trans t
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩,
        (tagIff hp.one_lt (mem_range.mp hl)).mpr lab⟩
  have := (card_le_card sub).trans card_image_le
  rwa [card_range] at this

structure Anchor (D : Finset ℕ) (n a : ℕ) (r : ℕ → ℤ) (x : ℤ) : Prop where
  prime : n.Prime
  odd : Odd n
  period : ∀ m ∈ D, m ∣ n*2^a
  cover : Covers D r
  hit : Hits r (n*2^a) x
  only : ∀ m ∈ D, Hits r m x → m = n*2^a

lemma Anchor.opened (h : Anchor D n a r x) (lt : j < a) : OpenAt D r n j x := by
  intro m hm dv hit
  rw [h.only _ hm hit] at dv
  have le := Nat.le_of_dvd (Nat.two_pow_pos j) (Nat.dvd_of_mul_dvd_mul_left h.prime.pos dv)
  exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) lt).not_ge le

lemma Anchor.noPure (h : Anchor D n a r x) (i : ℕ) (mem : 2^i ∈ D) : ¬ Hits r (2^i) x := by
  intro hit
  have dv : n ∣ 2^i := ⟨_,h.only _ mem hit⟩
  exact h.prime.ne_one (((Nat.coprime_two_right.mpr h.odd).pow_right i).eq_one_of_dvd dv)

lemma Anchor.many (h : Anchor D n a r x) : n-1 ≤ (selected D n a).card := by
  have count := cylinder (D:=D) (j:=a) (r:=r) h.prime h.odd x (by
    intro z _
    obtain ⟨m,hm,hit⟩ := h.cover z
    exact ⟨m,hm,h.period _ hm,hit⟩) (fun i _ => h.noPure i)
  have sub : selected D n (a+1) ⊆ insert a (selected D n a) := by
    intro i hi
    obtain ⟨le,mem⟩ := mem_filter.mp hi
    have := mem_range.mp le
    by_cases eq : i = a
    · exact mem_insert.mpr (Or.inl eq)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega),mem⟩))
  have := count.trans ((card_le_card sub).trans (card_insert_le _ _))
  omega

#print axioms cylinder
#print axioms Anchor.opened
#print axioms Anchor.many
end Deletion.Extremal
