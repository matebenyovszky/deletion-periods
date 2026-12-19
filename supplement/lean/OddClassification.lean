import OddTop
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {n a j : ℕ} {S T D : Finset ℕ}

theorem describe (u : Allowed D n) (hn : 1 < n) (odd : Odd n)
    (g : Good D) (mi : MIN D) (all : ∀ m ∈ D, m ∣ n*2^a) :
    ∃ b ≤ a, n*2^b ∈ D ∧ 2^b ∈ D ∧ n-1 ≤ (selected D n b).card ∧
      family n b (selected D n b) = D := by
  classical
  have ex : ∃ b : ℕ, ∀ m ∈ D, m ∣ n*2^b := ⟨a,all⟩
  let b := Nat.find ex
  have atb : ∀ m ∈ D, m ∣ n*2^b := Nat.find_spec ex
  have first : ∀ i < b, ¬ ∀ m ∈ D, m ∣ n*2^i := fun _ h => Nat.find_min ex h
  obtain ⟨mixedTop,pureTop⟩ := top u hn odd g mi atb first
  have le := rowBound u hn odd mi atb mixedTop
  obtain ⟨r,cov,priv⟩ := mi
  obtain ⟨x,hit,only⟩ := priv _ mixedTop
  have h : Anchor D n b r x := ⟨u,hn,odd,atb,cov,hit,only⟩
  have sub : selected D n b ⊆ range b := filter_subset _ _
  have eq := familyCard hn odd sub h.many
  exact ⟨b,Nat.find_min' ex all,mixedTop,pureTop,h.many,
    eq_of_subset_of_card_le (h.subset mixedTop) (le.trans eq.ge)⟩

theorem allowedFamily (n a : ℕ) (S : Finset ℕ) : Allowed (family n a S) n := by
  intro m hm
  rcases mem_union.mp hm with hm|hm
  · obtain ⟨i,_,e⟩ := mem_image.mp hm
    exact ⟨i,Or.inr e.symm⟩
  · obtain ⟨i,_,e⟩ := mem_image.mp hm
    exact ⟨i,Or.inl e.symm⟩

theorem noEarlierTop (hn : 1 < n) (odd : Odd n) (lt : j < a)
    (mix : n*2^j ∈ family n a S) (pure : 2^j ∈ family n a S) :
    rank S j < n-1 := by
  have mem := ((mixed hn odd).mp mix).resolve_left lt.ne
  rcases mem_union.mp pure with left|right
  · obtain ⟨i,_,e⟩ := mem_image.mp left
    exact (hn.ne' (((Nat.coprime_two_right.mpr odd).pow_right j).eq_one_of_dvd ⟨_,e.symm⟩)).elim
  · obtain ⟨i,hi,e⟩ := mem_image.mp right
    have eq := (Nat.pow_right_inj (by decide : 1 < (2:ℕ))).mp e
    subst i
    exact (mem_filter.mp hi).2.2.resolve_left (not_not.mpr mem)

/-- Smaller-period subcovers are impossible. This includes all odd
composite factors, for the two specified shapes only. -/
theorem irreducible (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) : IRR (family n a S) := by
  have g : Good (family n a S) := familyGood hn
  refine ⟨g,(minimalFamily hn odd sub many).imp (fun _ m => m.1),?_⟩
  rintro ⟨V,lt,r,cov⟩
  obtain ⟨D,vs,mi⟩ := extractMinimal cov
  have ds := Subset.trans vs lt.1
  have gd : Good D := fun m hm => g m (ds hm)
  have allow : Allowed D n := fun m hm => allowedFamily n a S m (ds hm)
  have all : ∀ m ∈ D, m ∣ n*2^a := by
    rw [← familyPeriod hn odd sub]
    exact fun m hm => dvd_lcm (ds hm)
  obtain ⟨b,le,mt,pt,high,eq⟩ := describe allow hn odd gd ⟨r,mi⟩ all
  rcases le.eq_or_lt with same|below
  · have st : selected D n b ⊆ range b := filter_subset _ _
    have size := familyCard hn odd st high
    rw [eq] at size
    have less := (card_le_card vs).trans_lt (card_lt_card lt)
    rw [familyCard hn odd sub many] at less
    omega
  · have lo := noEarlierTop hn odd below (ds mt) (ds pt)
    have inc : selected D n b ⊆ S ∩ range b := by
      intro i hi
      obtain ⟨l,m⟩ := mem_filter.mp hi
      exact mem_inter.mpr ⟨((mixed hn odd).mp (ds m)).resolve_left
        ((mem_range.mp l).trans below).ne,l⟩
    exact lo.not_ge (high.trans (card_le_card inc))

theorem exactFamilies (hn : 1 < n) (odd : Odd n) :
    D ∈ candidates n a ↔ Allowed D n ∧ Good D ∧ MIN D ∧ D.lcm id = n*2^a := by
  constructor
  · intro h
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    obtain ⟨incl,many⟩ := mem_filter.mp hs
    have sub := mem_powerset.mp incl
    exact ⟨allowedFamily _ _ _,familyGood hn,minimalFamily hn odd sub many,familyPeriod hn odd sub⟩
  · rintro ⟨u,g,mi,lc⟩
    have all : ∀ m ∈ D, m ∣ n*2^a := by rw [← lc];exact fun _ hm => dvd_lcm hm
    obtain ⟨b,le,mt,pt,high,eq⟩ := describe u hn odd g mi all
    have sub : selected D n b ⊆ range b := filter_subset _ _
    have per := familyPeriod hn odd sub
    rw [eq,lc] at per
    have same := (Nat.pow_right_inj (by decide : 1 < (2:ℕ))).mp
      (Nat.mul_left_cancel (by omega : 0 < n) per)
    rw [same]
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_powerset.mpr sub,high⟩,eq⟩

theorem rigidity (hn : 1 < n) (odd : Odd n) (u : Allowed D n) (g : Good D)
    (mi : MIN D) (lc : D.lcm id = n*2^a) : D.card = a+n ∧ IRR D := by
  obtain ⟨S,hs,rfl⟩ := mem_image.mp ((exactFamilies hn odd).mpr ⟨u,g,mi,lc⟩)
  obtain ⟨incl,many⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp incl
  exact ⟨familyCard hn odd sub many,irreducible hn odd sub many⟩

#print axioms describe
#print axioms irreducible
#print axioms exactFamilies
#print axioms rigidity
end Deletion.Extremal.TwoShapes
