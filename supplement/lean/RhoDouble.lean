import RhoBounds
namespace Deletion.Rho
open Finset Parity
set_option autoImplicit false
variable {D : Finset ℕ} {r k : ℕ}

theorem doubleLeast (g : Good D) (h : Least D r) : Least (double D) (r+1) := by
  obtain ⟨⟨S,sub,sz,c,cc⟩,lo⟩ := h
  obtain ⟨V,vs,vm⟩ := extractMinimal cc
  have vd := Subset.trans vs sub
  have size := le_antisymm ((card_le_card vs).trans sz.le) (lo V vd ⟨c,vm.1⟩)
  have gv : Good V := fun m hm => g m (vd hm)
  obtain ⟨a,ma⟩ := forward gv ⟨c,vm⟩
  refine ⟨⟨double V,?_,by rw [cardDouble gv,size],a,ma.1⟩,?_⟩
  · intro n hn
    rcases memDouble.mp hn with rfl|⟨m,hm,rfl⟩
    · exact memDouble.mpr (Or.inl rfl)
    · exact memDouble.mpr (Or.inr ⟨m,vd hm,rfl⟩)
  rintro T ts ⟨b,bc⟩
  obtain ⟨j,hj,h2⟩ : ∃ j ∈ T, (2 ∈ T → j = 2) := by
    by_cases two : 2 ∈ T
    · exact ⟨2,two,fun _ => rfl⟩
    obtain ⟨j,hj,_⟩ := bc 0
    exact ⟨j,hj,fun hj => (two hj).elim⟩
  let p := b j + 1
  have pc := projectCover (p:=p) ts bc (fun two => by unfold p; rw [h2 two];omega)
  have lower := lo _ (filter_subset _ _) ⟨_,pc⟩
  have prop : (side D T b p).image (fun m => 2*m) ⊂ T := by
    constructor
    · intro n hn
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
      exact (mem_filter.mp hm).2.1
    · intro inc
      obtain ⟨m,hm,eq⟩ := mem_image.mp (inc hj)
      have mod := (mem_filter.mp hm).2.2
      rw [eq] at mod
      unfold p at mod
      omega
  have lt := card_lt_card prop
  rw [card_image_of_injective _ (fun i j h => by omega)] at lt
  exact Nat.lt_of_le_of_lt lower lt

theorem increase (h : Occurs k r) : Occurs (k+1) (r+1) := by
  obtain ⟨D,g,mi,rfl,l⟩ := h
  exact ⟨double D,goodDouble g,forward g mi,cardDouble g,doubleLeast g l⟩
#print axioms doubleLeast
#print axioms increase
end Deletion.Rho

