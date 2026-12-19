import Irreducible
namespace Deletion
set_option autoImplicit false
open Block

theorem reducedCancel {u w : ℕ} (up : 0 < u) {i j : Fin (u / u.gcd w)}
    (h : w*i.val ≡ w*j.val [MOD u]) : i = j := by
  let g := u.gcd w
  have gp : 0 < g := Nat.gcd_pos_of_pos_left w up
  have h' : g * (w/g*i.val) ≡ g * (w/g*j.val) [MOD g*(u/g)] := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right u w),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left u w)]
    exact h
  have eq := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_div_gcd_div_gcd gp)
    (Nat.ModEq.mul_left_cancel' gp.ne' h')
  exact Fin.ext ((Nat.mod_eq_of_lt i.isLt).symm.trans (Eq.trans eq (Nat.mod_eq_of_lt j.isLt)))

/-- The selected old and new rows may use unrelated residues even when their
    moduli coincide. H indexes just the selected new rows. -/
theorem splitLower {D V H : Finset ℕ} {A E u w : ℕ}
    (irr : IRR D) (he : A*E ∈ D) (old : ∀ m ∈ D, m ∣ A*E*w)
    (up : 0 < u) (part : u.Coprime E) (labels : ∀ h ∈ H, h ∣ E)
    (sub : V ⊆ D.erase (A*E)) (a b : ℕ → ℤ)
    (cov : ∀ x : ℤ, (∃ m ∈ V, Hits a m x) ∨ (∃ h ∈ H, x ≡ b h [ZMOD ((A*h*u:ℕ):ℤ)])) :
    u / u.gcd w ≤ H.card := by
  classical
  have hole : ¬ Covers (D.erase (A*E)) a :=
    fun c => irr.2.2 ⟨_,Finset.erase_ssubset he,a,c⟩
  obtain ⟨x,hx⟩ := not_forall.mp hole
  let I := Fin (u / u.gcd w)
  have every (i : I) : ∃ h ∈ H, shift (A*E*w) x i ≡ b h [ZMOD ((A*h*u:ℕ):ℤ)] := by
    rcases cov (shift (A*E*w) x i) with ⟨m,hm,hit⟩ | rows
    · have stay := stays (old m (Finset.mem_erase.mp (sub hm)).2) x i
      exact (hx ⟨m,sub hm,stay.symm.trans hit⟩).elim
    · exact rows
  let f (i : I) : H := ⟨(every i).choose,(every i).choose_spec.1⟩
  have hit (i : I) : shift (A*E*w) x i ≡ b (f i) [ZMOD ((A*(f i).val*u:ℕ):ℤ)] :=
    (every i).choose_spec.2
  have inj : Function.Injective f := by
    intro i j eq
    have hi := hit i
    rw [eq] at hi
    have hh : A*E*w*i.val ≡ A*E*w*j.val [MOD A*(f j).val*u] :=
      Int.natCast_modEq_iff.mp (Int.ModEq.add_left_cancel' x (hi.trans (hit j).symm))
    obtain ⟨t,et⟩ := labels _ (f j).property
    have ct := Nat.Coprime.of_dvd_right (show t ∣ E from ⟨(f j).val,by rw [et,Nat.mul_comm]⟩) part
    have nz : A*(f j).val ≠ 0 := by
      intro hz
      have gt := irr.1 _ he
      rw [et,← Nat.mul_assoc,hz,zero_mul] at gt
      omega
    rw [et,← Nat.mul_assoc A, Nat.mul_assoc _ w, Nat.mul_assoc _ w,
      Nat.mul_assoc _ t, Nat.mul_assoc _ t] at hh
    exact reducedCancel up (Nat.ModEq.cancel_left_of_coprime ct (Nat.ModEq.mul_left_cancel' nz hh))
  simpa [I] using Fintype.card_le_of_injective f inj

#print axioms reducedCancel
#print axioms splitLower
/-- The displayed residues themselves cover for every labelling onto
    the residue classes mod u, including non-coprime splits. -/
theorem displayed {D H : Finset ℕ} {A E u : ℕ}
    (up : 0 < u) (labels : ∀ h ∈ H, h ∣ E)
    (a : ℕ → ℤ) (ca : Covers D a)
    (b : ℕ → ℤ) (onto : ∀ i : Fin u, ∃ h ∈ H, b h ≡ (i.val:ℤ) [ZMOD (u:ℤ)]) :
    ∀ x : ℤ, (∃ m ∈ D.erase (A*E), Hits a m x) ∨
      (∃ h ∈ H, x ≡ a (A*E) + ((A*E:ℕ):ℤ)*b h [ZMOD ((A*h*u:ℕ):ℤ)]) := by
  intro x
  obtain ⟨m,hm,hit⟩ := ca x
  by_cases eq : m = A*E
  · subst m
    right
    obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp (Int.ModEq.symm hit)
    have hu : 0 < (u:ℤ) := by omega
    have lo := Int.emod_nonneg t hu.ne'
    have hi := Int.emod_lt_of_pos t hu
    obtain ⟨h,hh,bh⟩ := onto ⟨(t%(u:ℤ)).toNat,by omega⟩
    have bt : b h ≡ t [ZMOD (u:ℤ)] := by
      apply bh.trans
      simp only [Int.ModEq,Int.toNat_of_nonneg lo,Int.emod_emod]
    refine ⟨h,hh,?_⟩
    have dv : A*h*u ∣ A*E*u := mul_dvd_mul (mul_dvd_mul (dvd_refl A) (labels h hh)) (dvd_refl u)
    apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr dv)
    rw [Int.natCast_mul (A*E) u,show x = a (A*E) + ((A*E:ℕ):ℤ)*t by omega]
    exact (bt.symm.mul_left' (c:=((A*E:ℕ):ℤ))).add_left _
  · exact Or.inl ⟨m,Finset.mem_erase.mpr ⟨eq,hm⟩,hit⟩

theorem coprimeSplit {D H : Finset ℕ} {A E u w : ℕ}
    (irr : IRR D) (he : A*E ∈ D) (old : ∀ m ∈ D, m ∣ A*E*w)
    (many : 1 < u) (cop : u.Coprime w) (part : u.Coprime E)
    (size : H.card = u) (top : E ∈ H) (labels : ∀ h ∈ H, h ∣ E) :
    let B := splitRows A u H
    B.card = u ∧ Disjoint D B ∧ IRR (D.erase (A*E) ∪ B) ∧
      (D.erase (A*E) ∪ B).card = D.card - 1 + u := by
  have p := Nat.pos_of_ne_zero (show A*E ≠ 0 from (Nat.zero_lt_of_lt (irr.1 _ he)).ne')
  have ap : 0 < A := Nat.pos_of_ne_zero (fun e => p.ne' (by rw [e,zero_mul]))
  have ep : 0 < E := Nat.pos_of_ne_zero (fun e => p.ne' (by rw [e,mul_zero]))
  have bl := labelledBlock ap ep many cop part size top labels
  have res := bl.preserves old he irr
  rw [Block.expand,if_pos he] at res
  exact ⟨bl.size,Finset.disjoint_left.mpr (fun n hd hb => bl.fresh hb (old n hd)),res⟩

#print axioms displayed
#print axioms coprimeSplit
end Deletion
