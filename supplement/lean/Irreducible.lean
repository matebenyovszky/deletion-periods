import Spectrum
namespace Deletion
set_option autoImplicit false

def IRR (D : Finset ℕ) := Good D ∧ (∃ r, Covers D r) ∧ ¬ Reducible D

theorem IRR.minimal {D : Finset ℕ} (h : IRR D) : MIN D := by
  obtain ⟨a,ma⟩ := h.2.1
  obtain ⟨V,sub,mv⟩ := extractMinimal ma
  have eq : V = D := by
    by_contra ne
    exact h.2.2 ⟨V,Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩,a,mv.1⟩
  subst V
  exact ⟨a,mv⟩

theorem IRR.eq {D V : Finset ℕ} (h : IRR D) (sub : V ⊆ D) (mi : MIN V) : V = D := by
  by_contra neq
  obtain ⟨a,ma⟩ := mi
  exact h.2.2 ⟨V,Finset.ssubset_iff_subset_ne.mpr ⟨sub,neq⟩,a,ma.1⟩

theorem Block.preserves {D B : Finset ℕ} {e u w : ℕ} (b : Block e u w B)
    (old : ∀ m ∈ D, m ∣ e*w) (he : e ∈ D) (irr : IRR D) :
    IRR (Block.expand e B D) ∧ (Block.expand e B D).card = D.card - 1 + u := by
  have g : Good (Block.expand e B D) := by
    intro m hm
    rcases (Block.memExpand e B D m).mp hm with ⟨md,_⟩|⟨mb,_⟩
    · exact irr.1 m md
    · obtain ⟨d,t,ed,rfl,_⟩ := b.shape m mb
      have hd : 0 < d := Nat.pos_of_ne_zero (by
        intro h
        have := b.pos
        rw [ed,h,zero_mul] at this
        exact (Nat.lt_irrefl _ this))
      exact lt_of_lt_of_le b.many (Nat.le_mul_of_pos_left u hd)
  obtain ⟨a,ma⟩ := b.imageMin old (Finset.Subset.refl D) irr.minimal
  refine ⟨⟨g,⟨a,ma.1⟩,?_⟩,?_⟩
  · rintro ⟨T,ts,c,ct⟩
    obtain ⟨V,vs,vm⟩ := extractMinimal ct
    obtain ⟨W,ws,wm,eq⟩ := (b.correspondence old he V).mp
      ⟨Finset.Subset.trans vs ts.1,c,vm⟩
    rw [irr.eq ws wm] at eq
    exact ts.2 (eq.symm ▸ vs)
  · have dis : Disjoint (D.erase e) B := Finset.disjoint_left.mpr
      (fun m md mb => b.fresh mb (old m (Finset.mem_erase.mp md).2))
    rw [Block.expand,if_pos he,Finset.card_union_of_disjoint dis,
        Finset.card_erase_of_mem he,b.size]

def splitRows (A u : ℕ) (H : Finset ℕ) := H.image (fun h => A*h*u)

/-- The hypotheses on the divisor labels in the manuscript imply the
    structural hypotheses of the block theorem. -/
theorem labelledBlock {A E u w : ℕ} {H : Finset ℕ}
    (a : 0 < A) (ep : 0 < E) (many : 1 < u) (cop : u.Coprime w)
    (part : u.Coprime E) (size : H.card = u) (top : E ∈ H) (labels : ∀ h ∈ H, h ∣ E) :
    Block (A*E) u w (splitRows A u H) := by
  refine ⟨Nat.mul_pos a ep,many,cop,?_,Finset.mem_image.mpr ⟨E,top,rfl⟩,?_⟩
  · have inj : Function.Injective (fun h : ℕ => A*h*u) :=
      fun _ _ h => Nat.mul_left_cancel a (Nat.mul_right_cancel (Nat.zero_lt_of_lt many) h)
    rw [splitRows,Finset.card_image_of_injective _ inj,size]
  · intro m hm
    obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨t,eq⟩ := labels h hh
    have dt : t ∣ E := eq.symm ▸ (dvd_mul_left t h)
    exact ⟨A*h,t,by rw [eq,Nat.mul_assoc],rfl,Nat.Coprime.of_dvd_right dt part⟩

#print axioms Block.preserves
#print axioms labelledBlock
end Deletion
