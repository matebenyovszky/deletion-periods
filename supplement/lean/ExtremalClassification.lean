import ExtremalAnchor
import ExtremalMinimal

namespace Deletion.Extremal
open Finset BinaryTail
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {n a j : ℕ} {S D : Finset ℕ} {x : ℤ} {r : ℕ → ℤ}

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
        (fun _ _ _ dv nd => atLevel h.prime dv nd) (h.opened lt) op
      exact sep (hq.trans eq)
  obtain ⟨m,hm,dv,hit⟩ := all y .rfl
  have nd : ¬ m ∣ n*2^j := by
    intro div
    exact h.opened le m hm div ((old.of_dvd (Int.natCast_dvd_natCast.mpr div)).trans hit)
  have eq := (atLevel h.prime dv nd).resolve_left (fun e => miss (e ▸ hm))
  subst m
  have lt : j+1 < a := by
    by_contra! ge
    have same := le_antisymm le ge
    have xt := h.hit
    rw [← same] at xt
    exact sep (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ n))
      (Int.ModEq.trans xt (Int.ModEq.symm hit)))
  refine ⟨lt,hm,?_⟩
  have count := cylinder (D:=D) (j:=j+1) (r:=r) h.prime h.odd y all (by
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

theorem classification (hp : n.Prime) (odd : Odd n) :
    D ∈ candidates n a ↔ IRR D ∧ D.card = a+n ∧ n*2^a ∈ D := by
  constructor
  · intro h
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    obtain ⟨sub,many⟩ := mem_filter.mp hs
    have hf := primeFamily hp odd (mem_powerset.mp sub) many
    exact ⟨hf.2,hf.1,mixedMem (mem_insert_self _ _)⟩
  · rintro ⟨irr,sz,top⟩
    have dv : n*2^a ∣ D.lcm id := dvd_lcm top
    have period : D.lcm id = n*2^a := by
      have js := Digit.jenkinSimpson irr.1 irr.minimal
      have wt := BinaryTail.weight (a:=a) hp
      by_contra ne
      obtain ⟨u,eu⟩ := dv
      have pos := Nat.pos_of_ne_zero (Digit.nonzero irr.1)
      have np := hp.pos
      have pp := Nat.two_pow_pos a
      have up : 0 < u := Nat.pos_of_ne_zero (fun e => by rw [eu,e,mul_zero] at pos;omega)
      have big : 1 < u := by
        by_contra! h
        rw [show u=1 by omega,mul_one] at eu
        exact ne eu
      have ub := Digit.periodBound up.ne'
      have f : 0 < Digit.F u := by
        by_contra! lo
        rw [show Digit.F u = 0 by omega,pow_zero] at ub
        omega
      rw [eu,Prefix.F_mul (Nat.mul_pos np pp) up] at js
      omega
    obtain ⟨r,mi⟩ := irr.minimal
    obtain ⟨x,hit,only⟩ := mi.2 _ top
    have h : Anchor D n a r x := ⟨hp,odd,fun m hm => by rw [← period];exact dvd_lcm hm,
      mi.1,hit,only⟩
    have sub : selected D n a ⊆ range a := filter_subset _ _
    have size := (primeFamily hp odd sub h.many).1
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_powerset.mpr sub,h.many⟩,
      eq_of_subset_of_card_le (h.subset top) (by omega)⟩

#print axioms Anchor.missing
#print axioms Anchor.subset
#print axioms classification
end Deletion.Extremal
