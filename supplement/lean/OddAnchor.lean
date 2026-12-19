import ExtremalClassification
namespace Deletion.Extremal.TwoShapes
open Finset BinaryTail
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {n a j : ℕ} {S D : Finset ℕ} {x : ℤ} {r : ℕ → ℤ}

/-- Explicit restriction when the odd part is composite. -/
def Allowed (D : Finset ℕ) (n : ℕ) : Prop :=
  ∀ m ∈ D, ∃ i : ℕ, m = 2^i ∨ m = n*2^i

lemma Allowed.level (u : Allowed D n) (odd : Odd n) {m : ℕ} (hm : m ∈ D)
    (div : m ∣ n*2^j) :
    ∃ i ≤ j, m = 2^i ∨ m = n*2^i := by
  obtain ⟨i,hi⟩ := u m hm
  have two : 2^i ∣ m := by
    rcases hi with e|e
    · exact dvd_of_eq e.symm
    · rw [e];exact dvd_mul_left _ _
  have dv := ((Nat.coprime_two_left.mpr odd).pow_left i).dvd_of_dvd_mul_left (two.trans div)
  have le := Nat.le_of_dvd (Nat.two_pow_pos j) dv
  refine ⟨i,?_,hi⟩
  by_contra! h
  exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) h).not_ge le

lemma Allowed.step (u : Allowed D n) (odd : Odd n) {m : ℕ} (hm : m ∈ D)
    (div : m ∣ n*2^(j+1)) (nd : ¬ m ∣ n*2^j) :
    m = 2^(j+1) ∨ m = n*2^(j+1) := by
  obtain ⟨i,le,hi⟩ := u.level odd hm div
  have eq : i = j+1 := by
    by_contra ne
    have d := Nat.pow_dvd_pow 2 (show i ≤ j by omega)
    apply nd
    rcases hi with rfl|rfl
    · exact dvd_mul_of_dvd_right d _
    · exact mul_dvd_mul (dvd_refl n) d
  rwa [← eq]

/-- Count the odd coordinates in a binary cylinder with no pure hits. -/
theorem cylinder (u : Allowed D n) (hp : 1 < n) (odd : Odd n) (y : ℤ)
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
    obtain ⟨i,le,eq⟩ := u.level odd hm d
    rcases eq with rfl|rfl
    · exact (no i le hm ((same.symm.of_dvd
        (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 le))).trans hit)).elim
    · have lab := (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right n (2^i))) hit).symm.trans t
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩,
        (tagIff hp (mem_range.mp hl)).mpr lab⟩
  have := (card_le_card sub).trans card_image_le
  rwa [card_range] at this

structure Anchor (D : Finset ℕ) (n a : ℕ) (r : ℕ → ℤ) (x : ℤ) : Prop where
  allowed : Allowed D n
  big : 1 < n
  odd : Odd n
  period : ∀ m ∈ D, m ∣ n*2^a
  cover : Covers D r
  hit : Hits r (n*2^a) x
  only : ∀ m ∈ D, Hits r m x → m = n*2^a

lemma Anchor.opened (h : Anchor D n a r x) (lt : j < a) : OpenAt D r n j x := by
  intro m hm dv hit
  rw [h.only _ hm hit] at dv
  have le := Nat.le_of_dvd (Nat.two_pow_pos j) (Nat.dvd_of_mul_dvd_mul_left (Nat.zero_lt_of_lt h.big) dv)
  exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) lt).not_ge le

lemma Anchor.noPure (h : Anchor D n a r x) (i : ℕ) (mem : 2^i ∈ D) : ¬ Hits r (2^i) x := by
  intro hit
  have dv : n ∣ 2^i := ⟨_,h.only _ mem hit⟩
  exact h.big.ne' (((Nat.coprime_two_right.mpr h.odd).pow_right i).eq_one_of_dvd dv)

lemma Anchor.many (h : Anchor D n a r x) : n-1 ≤ (selected D n a).card := by
  have count := cylinder (D:=D) (j:=a) (r:=r) h.allowed h.big h.odd x (by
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

/-- Flipping the last binary bit while keeping the odd label
forces a new hit. An omitted pure row must be replaced by a mixed
one and all odd labels must be covered on the sibling. -/
theorem Anchor.missing (h : Anchor D n a r x) (le : j+1 ≤ a)
    (miss : 2^(j+1) ∉ D) :
    j+1 < a ∧ n*2^(j+1) ∈ D ∧ n-1 ≤ rank (selected D n a) (j+1) := by
  let y := x + ((n*2^j:ℕ):ℤ)
  have old : x ≡ y [ZMOD ((n*2^j:ℕ):ℤ)] := by
    rw [Int.modEq_iff_dvd,show y-x = ((n*2^j:ℕ):ℤ) by unfold y;omega]
  have sep : ¬ x ≡ y [ZMOD ((2^(j+1):ℕ):ℤ)] := by
    intro eq
    have d := Int.modEq_iff_dvd.mp eq
    rw [show y-x = ((n*2^j:ℕ):ℤ) by unfold y;omega] at d
    have dv := Int.natCast_dvd_natCast.mp d
    rw [pow_succ,Nat.mul_comm n] at dv
    have d2 := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos j) dv
    exact (Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr h.odd)) d2
  have all : ∀ z : ℤ, z ≡ y [ZMOD ((2^(j+1):ℕ):ℤ)] →
      ∃ m ∈ D, m ∣ n*2^(j+1) ∧ Hits r m z := by
    intro z eq
    by_contra! no
    have op : OpenAt D r n (j+1) z := fun m hm d => no m hm d
    rcases le.eq_or_lt with same|lt
    · obtain ⟨m,hm,hit⟩ := h.cover z
      rw [same] at op
      exact op m hm (h.period _ hm) hit
    · have hq := unique h.odd h.period h.cover
        (fun _ _ hm dv nd => h.allowed.step h.odd hm dv nd) (h.opened lt) op
      exact sep (hq.trans eq)
  obtain ⟨m,hm,dv,hit⟩ := all y .rfl
  have nd : ¬ m ∣ n*2^j := by
    intro div
    exact h.opened le m hm div ((old.of_dvd (Int.natCast_dvd_natCast.mpr div)).trans hit)
  have eq := (h.allowed.step h.odd hm dv nd).resolve_left (fun e => miss (e ▸ hm))
  subst m
  have lt : j+1 < a := by
    by_contra! ge
    have same := le_antisymm le ge
    have xt := h.hit
    rw [← same] at xt
    exact sep (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ n))
      (Int.ModEq.trans xt (Int.ModEq.symm hit)))
  refine ⟨lt,hm,?_⟩
  have count := cylinder (D:=D) (j:=j+1) (r:=r) h.allowed h.big h.odd y all (by
    intro i hi mem hh
    have l : i ≤ j := by
      by_contra! no
      exact miss ((show i = j+1 by omega) ▸ mem)
    have div : 2^i ∣ n*2^j := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 l) _
    exact h.noPure i mem ((old.of_dvd (Int.natCast_dvd_natCast.mpr div)).trans hh))
  have sub : selected D n (j+1+1) ⊆ insert (j+1) (selected D n a ∩ range (j+1)) := by
    intro i hi
    obtain ⟨lim,mem⟩ := mem_filter.mp hi
    have := mem_range.mp lim
    by_cases same : i = j+1
    · exact mem_insert.mpr (Or.inl same)
    · exact mem_insert.mpr (Or.inr (mem_inter.mpr ⟨mem_filter.mpr
        ⟨mem_range.mpr (by omega),mem⟩,mem_range.mpr (by omega)⟩))
  have := count.trans ((card_le_card sub).trans (card_insert_le _ _))
  unfold rank
  omega


theorem Anchor.subset (h : Anchor D n a r x) (top : n*2^a ∈ D) :
    family n a (selected D n a) ⊆ D := by
  intro m hm
  rcases mem_union.mp hm with hm|hm
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    rcases mem_insert.mp hi with eq|u
    · rwa [eq]
    · exact (mem_filter.mp u).2
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    obtain ⟨le,pos,ok⟩ := mem_filter.mp hi
    have := mem_range.mp le
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    by_contra miss
    obtain ⟨lt,mem,high⟩ := h.missing (by omega : j+1 ≤ a) miss
    have hit : j+1 ∈ selected D n a := mem_filter.mpr ⟨mem_range.mpr lt,mem⟩
    exact (ok.resolve_left (not_not.mpr hit)).not_ge high


#print axioms Anchor.many
#print axioms Anchor.subset
end Deletion.Extremal.TwoShapes
