import Prescribed
import Mathlib.NumberTheory.PrimesCongruentOne

namespace Deletion.GridCover
set_option autoImplicit false
open Finset Residues

variable {u w k e B R ℓ M : ℕ} {D : Finset ℕ} {m : ℕ → ℕ}

theorem towerParameters (u w : ℕ) (hu : 2 ≤ u) :
    ∃ ℓ R L : ℕ, Frame.Period (R-1) L ∧ R.Prime ∧ ℓ.Prime ∧
      w < ℓ ∧ u < ℓ ∧ ℓ < R ∧ R ≡ 1 [MOD u] := by
  obtain ⟨ℓ,_,_,_,_,hl,lw,lu,_⟩ := parameters u w
  obtain ⟨R,hp,lr,one⟩ := Nat.exists_prime_gt_modEq_one ℓ (by omega : u ≠ 0)
  let A := Ico 1 R
  refine ⟨ℓ,R,A.lcm id,⟨?_,?_,?_⟩,hp,hl,lw,lu,lr,one⟩
  · apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro m hm
    exact (show 0 < m from (mem_Ico.mp hm).1).ne'
  · intro m mp mr
    exact dvd_lcm (f:=id) (show m ∈ A from mem_Ico.mpr ⟨mp,by omega⟩)
  · intro n h
    apply Finset.lcm_dvd
    intro m hm
    obtain ⟨mp,mr⟩ := mem_Ico.mp hm
    exact h m mp (by omega)

/-- A split with a small covering subfamily in its displayed residues.
V consists of retained old moduli. J consists of retained new labels. -/
structure Short (u w e B : ℕ) (D : Finset ℕ) (a : ℕ → ℤ) (m : ℕ → ℕ)
    (V J : Finset ℕ) : Prop where
  irr : IRR D
  period_eq : D.lcm id = e*w
  top : e ∈ D
  cov : Covers D a
  zero : a e = 0
  legal : Legal D e u m
  sub : V ⊆ D.erase e
  small : V.card ≤ B
  count : J.card = u / u.gcd w
  nonlast : ∀ b ∈ J, b < u-1
  covers : ∀ x : ℤ, (∃ n ∈ V, Hits a n x) ∨ ∃ b ∈ J, Hit e m b x

theorem startShort (p : Prescribed u w k 1 D e m) (hu : 2 ≤ u) (wp : 0 < w)
    (bad : 1 < u.gcd w) (big : k ≤ B) :
    ∃ a V J, Short u w e B D a m V J := by
  classical
  have up : 0 < u := by omega
  have sub : ({0} : Finset ℕ) ⊆ range w := singleton_subset_iff.mpr (mem_range.mpr wp)
  obtain ⟨a,cov,zero,priv,all,count⟩ := p.realize {0} sub (card_singleton _)
  let old := fun x => ∃ n ∈ D.erase e, Hits a n x
  let J := essentialRows old e u m
  have h : Split old e u w m {0} := toSplit cov zero priv up p.legal.shape
  have crit (b : ℕ) (hb : b ∈ J) : b < u ∧ u.gcd w ∣ b := by
    obtain ⟨lt,ess⟩ := mem_filter.mp hb
    have bu := mem_range.mp lt
    obtain ⟨y,hy,c⟩ := (h.criterion bu).mp ess
    rw [mem_singleton.mp hy,Nat.gcd_comm] at c
    exact ⟨bu,Nat.dvd_of_mod_eq_zero (Eq.trans c.symm (Nat.zero_mod _))⟩
  refine ⟨a,D.erase e,J,p.irr,p.period_eq,p.distinguished,cov,zero,p.legal,
    Subset.rfl,le_trans (card_le_card (erase_subset _ _)) (p.size.le.trans big),?_,?_,?_⟩
  · simpa [classes,J,old] using count
  · intro b hb
    obtain ⟨bu,db⟩ := crit b hb
    have dvd := Nat.dvd_sub (Nat.gcd_dvd_left u w) db
    by_contra no
    rw [show u-b=1 by omega] at dvd
    have := Nat.eq_one_of_dvd_one dvd
    omega
  · intro x
    by_cases has : old x
    · exact Or.inl has
    obtain ⟨t,rfl⟩ := h.outside x has
    obtain ⟨b,hb,c⟩ := h.existsLabel t
    refine Or.inr ⟨b,mem_filter.mpr ⟨mem_range.mpr hb,_,has,?_⟩,(h.onRow hb t).mpr c⟩
    intro d hd ne hit
    have eq := Int.natCast_modEq_iff.mp (((h.onRow hd t).mp hit).symm.trans c)
    exact ne ((Nat.mod_eq_of_lt hd).symm.trans (Eq.trans eq (Nat.mod_eq_of_lt hb)))

/-- When R is one modulo u, the displayed subcover survives another expansion. -/
theorem moveHit (h : Legal D e u m) (one : R ≡ 1 [MOD u]) {m' : ℕ → ℕ}
    (same : ∀ b, b < u-1 → m' b = m b) {b : ℕ} (hb : b < u-1)
    {x : ℤ} (hit : Hit e m b x) : Hit (e*R) m' b x := by
  obtain ⟨d,c,_,eq,md,_⟩ := h.shape b (by omega)
  have dv : m b ∣ e*u := by
    rw [eq,md]
    exact mul_dvd_mul (dvd_mul_right _ _) (dvd_refl _)
  have step : e ≡ e*R [MOD e*u] := by simpa using one.symm.mul_left' (c:=e)
  have step' := (Int.natCast_modEq_iff.mpr step).mul_right (b:ℤ)
  rw [Hit,same b hb]
  exact Int.ModEq.trans hit (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr dv) step')

#print axioms towerParameters
#print axioms startShort
#print axioms moveHit
end Deletion.GridCover
