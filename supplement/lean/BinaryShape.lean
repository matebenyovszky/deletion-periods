import BinaryRestriction
namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {D T : Finset ℕ} {a c : ℕ → ℤ} {m E b s A : ℕ} {x : ℤ}

lemma Display.cover (d : Display D A E a c b) : Covers (output D A E) c := by
  intro x
  obtain ⟨m,hm,hit⟩ := d.original x
  by_cases e : m = A*E
  · subst m
    obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp (Int.ModEq.symm hit)
    have h (i : ℕ) (hi : t%2 = (i:ℤ)%2) :
        x ≡ a (A*E) + ((A*E:ℕ):ℤ)*i [ZMOD ((2*(A*E):ℕ):ℤ)] := by
      have z := ((show t ≡ (i:ℤ) [ZMOD 2] from hi).mul_left' (c:=((A*E:ℕ):ℤ))).add_left (a (A*E))
      rw [Int.natCast_mul,Nat.cast_ofNat,mul_comm (2:ℤ),
        show x = a (A*E) + ((A*E:ℕ):ℤ)*t by omega]
      exact z
    by_cases q : t%2 = (b:ℤ)%2
    · have dv : 2*A ∣ 2*(A*E) := Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
      exact ⟨_,mem_union.mpr (Or.inr (mem_insert_self _ _)),
        (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr dv) (h b q)).trans d.short.symm⟩
    · have := d.bit
      exact ⟨2*(A*E),mem_union.mpr (Or.inr (by simp)),(h (1-b) (by omega)).trans d.long.symm⟩
  · have old := mem_erase.mpr ⟨e,hm⟩
    refine ⟨m,mem_union.mpr (Or.inl old),?_⟩
    unfold Hits
    rwa [d.retained _ old]

def setBit (a : ℕ → ℤ) (E b m : ℕ) : ℤ :=
  if m = 4 then a (2*E) + ((2*E:ℕ):ℤ)*b
  else if m = 2*(2*E) then a (2*E) + ((2*E:ℕ):ℤ)*((1-b:ℕ):ℤ)
  else a m

structure Shape (D : Finset ℕ) (E : ℕ) : Prop where
  irr : IRR D
  odd : Nat.Coprime 2 E
  large : 1 < E
  member : 2*E ∈ D
  shortFresh : 4 ∉ D
  longFresh : 2*(2*E) ∉ D
  sub : core ⊆ D.erase (2*E)

theorem Shape.display (h : Shape D E) (cov : Covers D a) (bit : b ≤ 1) :
    Display D 2 E a (setBit a E b) b := by
  have gt := h.large
  refine ⟨h.irr,⟨1,rfl⟩,h.odd,gt,h.member,
    fun z => h.shortFresh (mem_erase.mp z).2,fun z => h.longFresh (mem_erase.mp z).2,
    bit,cov,?_,?_,?_⟩
  · intro m hm
    have old := (mem_erase.mp hm).2
    have n4 : m ≠ 4 := fun z => h.shortFresh (z ▸ old)
    have nl : m ≠ 2*(2*E) := fun z => h.longFresh (z ▸ old)
    simp [setBit,n4,nl]
  · exact Int.ModEq.refl _
  · rw [setBit,if_neg (by omega : 2*(2*E) ≠ 4),if_pos rfl]

theorem Shape.sizes (h : Shape D E) (cov : Covers D a) (bit : b ≤ 1) :
    ∃ s, Sizes (output D 2 E) (setBit a E b) 5 s := by
  classical
  have d := h.display cov bit
  let V := output D 2 E
  let c := setBit a E b
  have ex : ∃ n : ℕ, ∃ U ⊆ V, U.card = n ∧ Covers U c :=
    ⟨_,V,Subset.refl _,rfl,d.cover⟩
  have sub : Five.D ⊆ V := by
    intro m hm
    by_cases eq : m = 4
    · subst m
      exact mem_union.mpr (Or.inr (mem_insert_self _ _))
    have off : m ∈ core := by
      simp only [Five.D,core,mem_insert,mem_singleton] at hm ⊢
      omega
    exact mem_union.mpr (Or.inl (h.sub off))
  refine ⟨Nat.find ex,⟨Five.D,sub,by decide +kernel,Five.res,Five.cover⟩,Nat.find_spec ex,?_,?_⟩
  · intro U us b' cv
    exact atLeastFive (fun m hm => d.good _ (us hm)) cv
  · intro U us cv
    exact Nat.find_min' ex ⟨U,us,rfl,cv⟩

#print axioms Display.cover
#print axioms Shape.display
#print axioms Shape.sizes
end Deletion.BinarySizes
