import FixedLifts
namespace Deletion.Pin
open Finset Digit
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {D : Finset ℕ}

theorem noChain36 (mi : MIN D) (sub : D ⊆ divisors 144) (sz : D.card = 10)
    (chain : ({2,3,6,9,18,36} : Finset ℕ) ⊆ D) : False := by
  obtain ⟨b,s⟩ := existsSeparate mi
  let T := D \ {2,3,6,9,18,36}
  have rem : T ⊆ D := sdiff_subset
  have p : Fixed b T 36 := fun _ hi _ hj =>
    thirtySix s chain (rem hi) (mem_sdiff.mp hi).2 (rem hj) (mem_sdiff.mp hj).2
  have size : T.card = 4 := by
    unfold T
    rw [card_sdiff_of_subset chain,sz]
    decide
  have ex : ∃ i ∈ T, i ∣ 72 := by
    by_contra! h
    have test : ∀ i ∈ divisors 144, ¬ i ∣ 72 → i ∈ ({16,48,144} : Finset ℕ) := by
      decide +kernel
    have le := card_le_card (show T ⊆ ({16,48,144} : Finset ℕ) from
      fun _ hi => test _ (sub (rem hi)) (h _ hi))
    rw [size] at le
    exact (by decide : ¬ 4 ≤ ({16,48,144} : Finset ℕ).card) le
  obtain ⟨i,hi,di⟩ := ex
  have small := (p.binary s rem hi di).count (w:=2) s ((erase_subset i T).trans rem)
    (by decide) (fun _ hm => (mem_filter.mp (sub (rem (mem_erase.mp hm).2))).2.2)
  rw [card_erase_of_mem hi,size] at small
  omega

private def rest (D : Finset ℕ) := ((D.erase 2).erase 4).erase 8

private theorem startEight {b : ℕ → ℤ} (s : Separate D b)
    (h2 : 2 ∈ D) (h4 : 4 ∈ D) (h8 : 8 ∈ D) (sz : D.card = 10) :
    Fixed b (rest D) 8 ∧ rest D ⊆ D ∧ (rest D).card = 7 := by
  have u := (Fixed.start b D).binary s (Subset.refl _) h2 (by decide)
  have f : 4 ∈ D.erase 2 := mem_erase.mpr ⟨by decide,h4⟩
  have v := u.binary s (erase_subset _ _) f (by decide)
  have e : 8 ∈ (D.erase 2).erase 4 := by simp [h8]
  have sub := (erase_subset 4 (D.erase 2)).trans (erase_subset _ _)
  refine ⟨v.binary s sub e (by decide),(erase_subset _ _).trans sub,?_⟩
  unfold rest
  rw [card_erase_of_mem e,card_erase_of_mem f,card_erase_of_mem h2,sz]

theorem noChain24 (mi : MIN D) (sub : D ⊆ divisors 144) (sz : D.card = 10)
    (chain : ({2,4,8,9,18,24} : Finset ℕ) ⊆ D)
    (pick : ∃ d ∈ D, d=3 ∨ d=6 ∨ d=12) : False := by
  obtain ⟨b,s⟩ := existsSeparate mi
  obtain ⟨p,rem,size⟩ := startEight s (chain (by decide)) (chain (by decide)) (chain (by decide)) sz
  obtain ⟨d,hd,which⟩ := pick
  have md : d ∈ rest D := by rcases which with rfl|rfl|rfl <;> simp [rest,hd]
  have dv : d ∣ 8*3 := by rcases which with rfl|rfl|rfl <;> decide
  have h24 : 24 ∈ D := chain (by decide)
  have m24 : 24 ∈ (rest D).erase d := mem_erase.mpr ⟨by omega,by simp [rest,h24]⟩
  have q := p.ternary s rem md (mem_erase.mp m24).2 (by omega) dv (by decide)
  let A := ((rest D).erase d).erase 24
  have inc : A ⊆ D := (erase_subset _ _).trans ((erase_subset _ _).trans rem)
  have h9 : 9 ∈ D := chain (by decide)
  have h18 : 18 ∈ D := chain (by decide)
  have m9 : 9 ∈ A := by simp [A,rest,h9,show 9 ≠ d by omega]
  have m18 : 18 ∈ A.erase 9 := by simp [A,rest,h18,show 18 ≠ d by omega]
  have t := q.ternary s inc m9 (mem_erase.mp m18).2 (by decide) (by decide) (by decide)
  have small := t.count (w:=2) s ((erase_subset _ _).trans ((erase_subset _ _).trans inc))
    (by decide) (fun _ hm =>
      (mem_filter.mp (sub (inc (mem_erase.mp (mem_erase.mp hm).2).2))).2.2)
  have cnt : A.card = 5 := by
    unfold A
    rw [card_erase_of_mem m24,card_erase_of_mem md,size]
  have num : ((A.erase 9).erase 18).card ≤ 2 := small
  rw [card_erase_of_mem m18,card_erase_of_mem m9,cnt] at num
  omega

private def pure : Finset ℕ := {2,4,8,16}
private def tern : Finset ℕ := {3,6,12,24,48}
private def high : Finset ℕ := {9,18,36,72,144}

theorem noChain16 (mi : MIN D) (sub : D ⊆ divisors 144) (sz : D.card = 10)
    (lc : D.lcm id = 144) (chain : ({2,4,8,16} : Finset ℕ) ⊆ D) : False := by
  obtain ⟨b,s⟩ := existsSeparate mi
  obtain ⟨p,rem,size⟩ := startEight s (chain (by decide)) (chain (by decide)) (chain (by decide)) sz
  have h16 : 16 ∈ D := chain (by decide)
  have m16 : 16 ∈ rest D := by simp [rest,h16]
  let T := (rest D).erase 16
  have inc : T ⊆ D := (erase_subset _ _).trans rem
  have cnt : T.card = 6 := by unfold T;rw [card_erase_of_mem m16,size]
  have q : Fixed b T 16 := p.binary s rem m16 (by decide)
  have split : ∀ i ∈ divisors 144, i ∈ pure ∨ i ∈ tern ∨ i ∈ high := by decide +kernel
  have pick : ∃ i ∈ tern, i ∈ D := by
    by_contra! h
    have incl : D ⊆ pure ∪ high := by
      intro i hi
      rcases split i (sub hi) with a|a|a
      · exact mem_union_left _ a
      · exact (h i a hi).elim
      · exact mem_union_right _ a
    have le := card_le_card incl
    rw [sz] at le
    exact (by decide +kernel : ¬ 10 ≤ (pure ∪ high).card) le
  obtain ⟨i,it,idm⟩ := pick
  have other : ∃ j ∈ tern, j ∈ D ∧ j ≠ i := by
    by_contra! h
    have incl : D ⊆ insert i (pure ∪ high) := by
      intro j hj
      rcases split j (sub hj) with a|a|a
      · exact mem_insert_of_mem (mem_union_left _ a)
      · exact mem_insert.mpr (.inl (h j a hj))
      · exact mem_insert_of_mem (mem_union_right _ a)
    have low := capacityMin (e:=16) (w:=9) mi (by decide) (by decide) lc
    have le := low.trans (sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _))
    have test : ∀ d ∈ tern, (∑ m ∈ insert d (pure ∪ high), cap 16 9 m) = 8 := by decide +kernel
    rw [test i it] at le
    omega
  obtain ⟨j,jt,jdm,ne⟩ := other
  have aux (k : ℕ) (kt : k ∈ tern) (kd : k ∈ D) : k ∈ T ∧ k ∣ 16*3 := by
    have test : ∀ m ∈ tern, m ∉ pure ∧ m ∣ 16*3 := by decide +kernel
    obtain ⟨no,dv⟩ := test k kt
    simp only [pure,mem_insert,mem_singleton] at no
    exact ⟨by simp only [T,rest,mem_erase];exact ⟨by omega,by omega,by omega,by omega,kd⟩,dv⟩
  obtain ⟨ih,di⟩ := aux i it idm
  obtain ⟨jh,dj⟩ := aux j jt jdm
  have t := q.ternary s inc ih jh ne.symm di dj
  have small := t.count (w:=3) s ((erase_subset _ _).trans ((erase_subset _ _).trans inc))
    (by decide) (fun _ hm =>
      (mem_filter.mp (sub (inc (mem_erase.mp (mem_erase.mp hm).2).2))).2.2)
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne,jh⟩),card_erase_of_mem ih,cnt] at small
  omega

#print axioms noChain36
#print axioms noChain24
#print axioms noChain16
end Deletion.Pin
