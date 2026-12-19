import BinaryHole
namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {D T : Finset ℕ} {a c : ℕ → ℤ} {m n E b s : ℕ} {x y : ℤ}

lemma holes (sub : core ⊆ D) (irr : IRR D) (cov : Covers D a)
    (miss : Hole core a x) :
    x%3 = a 12%3 ∧ x%4 ≠ a 12%4 ∧ x%2 = a 12%2 ∧ x%2 ≠ a 2%2 := by
  obtain ⟨u,hu⟩ := witness irr cov (sub (show 6 ∈ core by decide))
  obtain ⟨v,hv⟩ := witness irr cov (sub (show 12 ∈ core by decide))
  have a2 : x%2 ≠ a 2%2 := fun z => miss ⟨2,by decide,z⟩
  have a3 : x%3 ≠ a 3%3 := fun z => miss ⟨3,by decide,z⟩
  have a6 : x%6 ≠ a 6%6 := fun z => miss ⟨6,by decide,z⟩
  have a12 : x%12 ≠ a 12%12 := fun z => miss ⟨12,by decide,z⟩
  have v2 : v%2 ≠ a 2%2 := hv.avoid sub (n:=2) (by decide) (by decide)
  have v3 : v%3 ≠ a 3%3 := hv.avoid sub (n:=3) (by decide) (by decide)
  have v6 : v%6 ≠ a 6%6 := hv.avoid sub (n:=6) (by decide) (by decide)
  have ve : v%12 = a 12%12 := hv.1
  have tri := third sub hu a2 v2 a3 v3 a6 v6
  have eq : x%3 = a 12%3 := by omega
  exact ⟨eq,fun f => a12 (eqTwelve f eq),by omega,a2⟩

lemma Display.old (d : Display D 2 E a c b) (hm : m ∈ D.erase (2*E)) :
    Hits c m x ↔ Hits a m x := by unfold Hits; rw [d.retained _ hm]

lemma Display.subset (d : Display D 2 E a c b) (p : Sizes (output D 2 E) c 5 s) :
    core ⊆ D.erase (2*E) := (d.slice p (dvd_mul_right _ _)).2

lemma Display.parity (d : Display D 2 E a c b) (p : Sizes (output D 2 E) c 5 s) :
    c 4%2 = a 12%2 ∧ c 4%2 ≠ a 2%2 := by
  have sub := d.subset p
  have miss : 2*E ∉ core := fun j => notMem_erase _ _ (sub j)
  obtain ⟨z,priv⟩ := witness d.irr d.original d.member
  have q := common (Subset.trans sub (erase_subset _ _)) d.irr d.original miss priv
  have ze : z%2 = a (2*E)%2 := Parity.project priv.1
  have sh : c 4 ≡ a (2*E) + ((2*E:ℕ):ℤ)*b [ZMOD 4] := d.short
  have u : c 4%2 = (a (2*E) + ((2*E:ℕ):ℤ)*b)%2 :=
    Int.ModEq.of_dvd (show (2:ℤ) ∣ 4 by decide) sh
  rw [Int.natCast_mul,mul_assoc] at u
  simp only [Nat.cast_ofNat] at u
  omega

/-- If the short row meets the open binary child, the four old rows
and the short row suffice, independently of the size of the input. -/
theorem Display.openChild (d : Display D 2 E a c b) (p : Sizes (output D 2 E) c 5 s)
    (diff : c 4%4 ≠ a 12%4) : s = 5 := by
  have sub := d.subset p
  have co : core ⊆ D := Subset.trans sub (erase_subset _ _)
  have cv : Covers Five.D c := by
    intro x
    by_cases h : Hole core a x
    · obtain ⟨_,ne,par,_⟩ := holes co d.irr d.original h
      have := (d.parity p).1
      refine ⟨4,by decide,?_⟩
      change x%4 = c 4%4
      omega
    · unfold Hole at h
      obtain ⟨m,hm,hit⟩ := not_not.mp h
      have small : core ⊆ Five.D := by decide +kernel
      exact ⟨m,small hm,(d.old (sub hm)).mpr hit⟩
  have hi := p.displayed _ ((p.five d.good).mp rfl) cv
  rw [show Five.D.card = 5 by decide +kernel] at hi
  obtain ⟨V,vs,sz,cover⟩ := p.fixed
  have := p.lower V vs c cover
  omega

theorem Display.closedChild (d : Display D 2 E a c b) (p : Sizes (output D 2 E) c 5 s)
    (eq : c 4%4 = a 12%4) : s ≤ D.card := by
  have m12 := d.subset p (show 12 ∈ core by decide)
  have m4 : 4 ∈ output D 2 E := mem_union.mpr (Or.inr (mem_insert_self _ _))
  have present : 12 ∈ output D 2 E := mem_union_left _ m12
  obtain ⟨T,ts,_,cv⟩ := p.fixed
  have short : Covers ((output D 2 E).erase 12) c := by
    intro x
    obtain ⟨m,hm,hx⟩ := cv x
    by_cases same : m = 12
    · subst m
      have z : x%12 = a 12%12 := (d.old m12).mp hx
      exact ⟨4,mem_erase.mpr ⟨by decide,m4⟩,show x%4 = c 4%4 by omega⟩
    · exact ⟨m,mem_erase.mpr ⟨same,ts hm⟩,hx⟩
  have hi := p.displayed _ (erase_subset _ _) short
  rwa [card_erase_of_mem present,d.card,Nat.add_sub_cancel] at hi

#print axioms holes
#print axioms Display.parity
#print axioms Display.openChild
#print axioms Display.closedChild
end Deletion.BinarySizes
