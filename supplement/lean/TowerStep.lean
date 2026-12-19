import GridModuli
import Irreducible

namespace Deletion.GridCover
set_option autoImplicit false
open Finset

/-- Expand a zero-labelled row while keeping the top of the new block
    at zero and leaving every surviving old residue unchanged. -/
theorem expandZero {e R w : ℕ} {D B : Finset ℕ} {a : ℕ → ℤ}
    (b : Block e R w B) (irr : IRR D) (lc : D.lcm id = e*w)
    (top : e ∈ D) (cov : Covers D a) (zero : a e = 0) :
    ∃ D' : Finset ℕ, ∃ a' : ℕ → ℤ, IRR D' ∧ D'.card = D.card + (R-1) ∧
      D'.lcm id = e*R*w ∧ e*R ∈ D' ∧ Covers D' a' ∧ a' (e*R) = 0 ∧
      (∀ n ∈ D.erase e, n ∈ D'.erase (e*R) ∧ a' n = a n) ∧
      (∀ n ∈ D', n ∈ D ∨ n ∣ e*R) := by
  classical
  let D' := Block.expand e B D
  have old (n : ℕ) (hn : n ∈ D) : n ∣ e*w := lc ▸ (dvd_lcm (f:=id) hn)
  have incl (n : ℕ) (hn : n ∈ D.erase e) : n ∈ D' :=
    (Block.memExpand e B D n).mpr (Or.inl ⟨(mem_erase.mp hn).2,(mem_erase.mp hn).1⟩)
  have fresh (n : ℕ) (hn : n ∈ B) : n ∈ D' :=
    (Block.memExpand e B D n).mpr (Or.inr ⟨hn,top⟩)
  have top' := fresh _ b.top
  have shape (n : ℕ) (hn : n ∈ D') : n ∈ D ∨ n ∣ e*R := by
    rcases (Block.memExpand e B D n).mp hn with ⟨nd,_⟩|⟨nb,_⟩
    · exact Or.inl nd
    · exact Or.inr (b.divides nb)
  have period' : D'.lcm id = e*R*w := by
    apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro n hn
      rcases shape n hn with nd|dv
      · rw [Nat.mul_right_comm]
        exact dvd_mul_of_dvd_left (old n nd) _
      · exact dvd_mul_of_dvd_left dv _
    · have dd : e*R ∣ D'.lcm id := dvd_lcm top'
      have dv : e*w ∣ D'.lcm id := by
        rw [← lc]
        apply Finset.lcm_dvd
        intro n hn
        by_cases eq : n = e
        · subst n
          exact dvd_trans (dvd_mul_right e R) dd
        exact dvd_lcm (incl _ (mem_erase.mpr ⟨eq,hn⟩))
      obtain ⟨c,eq⟩ := dd
      rw [eq,Nat.mul_assoc] at dv
      have wc := b.cop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left b.pos dv)
      rw [eq]
      exact mul_dvd_mul (dvd_refl _) wc
  let z : Fin R := ⟨0,Nat.zero_lt_of_lt b.many⟩
  let f : Fin R ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,b.size])
  let g := f.trans (Equiv.swap (f z) (⟨e*R,b.top⟩ : B))
  have gz : g z = (⟨e*R,b.top⟩ : B) := by
    unfold g
    rw [Equiv.trans_apply,Equiv.swap_apply_left]
  let a' (n : ℕ) := if h : n ∈ B then Block.shift (e*w) (a e) (g.symm ⟨n,h⟩) else a n
  have ro (n : ℕ) (hn : n ∈ D) : a' n = a n := dif_neg (fun nb => b.fresh nb (old n hn))
  have rn (i : Fin R) : a' (g i) = Block.shift (e*w) (a e) i := by
    unfold a'
    rw [dif_pos (g i).property]
    simp
  obtain ⟨irr',size⟩ := b.preserves old top irr
  refine ⟨D',a',irr',?_,period',top',?_,?_,?_,shape⟩
  · have hs : 0 < D.card := card_pos.mpr ⟨e,top⟩
    have := b.many
    unfold D'
    omega
  · intro x
    obtain ⟨n,nd,hit⟩ := cov x
    by_cases eq : n = e
    · subst n
      obtain ⟨i,hi⟩ := b.lifts hit
      refine ⟨g i,fresh _ (g i).property,?_⟩
      unfold Hits
      rw [rn]
      exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (b.divides (g i).property)) hi
    · refine ⟨n,incl _ (mem_erase.mpr ⟨eq,nd⟩),?_⟩
      unfold Hits
      rwa [ro n nd]
  · have h := rn z
    rw [gz] at h
    simpa [Block.shift,z,zero] using h
  · intro n hn
    have nd := (mem_erase.mp hn).2
    exact ⟨mem_erase.mpr ⟨fun eq => b.fresh b.top (eq ▸ old n nd),incl _ hn⟩,ro n nd⟩

/-- Add one prime layer to the distinguished modulus, with no need for
    coprimality between T and R. -/
theorem towerStep {M R w ℓ T : ℕ} {D : Finset ℕ} {a : ℕ → ℤ}
    (s : Suitable M R w ℓ) (tp : 0 < T) (irr : IRR D) (lc : D.lcm id = M*T*w)
    (top : M*T ∈ D) (cov : Covers D a) (zero : a (M*T) = 0) :
    ∃ D' : Finset ℕ, ∃ a' : ℕ → ℤ, IRR D' ∧ D'.card = D.card + (R-1) ∧
      D'.lcm id = M*T*R*w ∧ M*T*R ∈ D' ∧ Covers D' a' ∧ a' (M*T*R) = 0 ∧
      (∀ n ∈ D.erase (M*T), n ∈ D'.erase (M*T*R) ∧ a' n = a n) ∧
      (∀ n ∈ D', n ∈ D ∨ n ∣ M*T*R) := by
  let H := insert M (Ico 1 R)
  have size : H.card = R := by
    have ne : M ∉ Ico 1 R := fun h => (not_lt_of_ge s.large) (mem_Ico.mp h).2
    unfold H
    rw [card_insert_of_notMem ne,Nat.card_Ico]
    have := s.rp.pos
    omega
  have div (h : ℕ) (hh : h ∈ H) : h ∣ M := by
    rcases mem_insert.mp hh with eq|lt
    · exact eq ▸ dvd_refl _
    exact s.div h (mem_Ico.mp lt).1 (mem_Ico.mp lt).2
  have b := labelledBlock tp s.mp s.rp.one_lt s.co s.rm size (mem_insert_self _ _) div
  rw [Nat.mul_comm T M] at b
  exact expandZero b irr lc top cov zero

#print axioms expandZero
#print axioms towerStep
end Deletion.GridCover

