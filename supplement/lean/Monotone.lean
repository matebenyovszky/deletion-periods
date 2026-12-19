import Irreducible
import Mathlib.Algebra.Order.Field.Rat

namespace Deletion
set_option autoImplicit false

/-- If every row but one has a common period L, so does the last row. -/
theorem lastPeriod {D : Finset ℕ} (h : MIN D) (A L : ℕ)
    (others : ∀ m ∈ D, m ≠ A → m ∣ L) : ∀ m ∈ D, m ∣ L := by
  intro m hm
  by_cases eq : m=A
  · subst m
    obtain ⟨r,mr⟩ := h
    obtain ⟨x,hx,only⟩ := mr.2 A hm
    obtain ⟨n,hn,hh⟩ := mr.1 (x+(L:ℤ))
    by_cases ne : n=A
    · subst n
      have z := Int.modEq_iff_dvd.mp (Int.ModEq.trans hx (Int.ModEq.symm hh))
      rw [add_sub_cancel_left] at z
      exact Int.natCast_dvd_natCast.mp z
    · have z : x ≡ x + (L:ℤ) [ZMOD (n:ℤ)] := by
        rw [Int.modEq_iff_dvd,add_sub_cancel_left]
        exact Int.natCast_dvd_natCast.mpr (others n hn ne)
      exact (ne (only n hn (z.trans hh))).elim
  · exact others m hm eq

theorem carrier {D : Finset ℕ} (h : IRR D) :
    ∃ A E w : ℕ, 0 < A ∧ 2 < E ∧ (2:ℕ).Coprime E ∧ (2:ℕ).Coprime w ∧
      A*E ∈ D ∧ ∀ m ∈ D, m ∣ A*E*w := by
  classical
  have ex : ∃ N : ℕ, 0 < N ∧ ∀ m ∈ D, m ∣ N :=
    ⟨D.prod id,Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr
      (fun m hm => Nat.ne_of_gt (Nat.zero_lt_of_lt (h.1 m hm)))),
     fun _ hm => Finset.dvd_prod_of_mem id hm⟩
  let N := Nat.find ex
  have facts : 0 < N ∧ ∀ m ∈ D, m ∣ N := Nat.find_spec ex
  obtain ⟨k,t,odd,decomp⟩ := Nat.exists_eq_two_pow_mul_odd facts.1.ne'
  let A := 2^k
  have ap : 0 < A := Nat.pow_pos (by decide)
  have f : ∃ e ∈ D, e ≠ A ∧ ∃ w, N=e*w ∧ Odd w := by
    by_cases even : 2 ∣ N
    · by_contra no
      have others : ∀ m ∈ D, m ≠ A → m ∣ N/2 := by
        intro m hm ne
        obtain ⟨w,eq⟩ := facts.2 m hm
        have notodd : ¬ Odd w := fun hw => no ⟨m,hm,ne,w,eq,hw⟩
        rw [Nat.odd_iff] at notodd
        have dv : 2 ∣ w := by omega
        rw [Nat.dvd_div_iff_mul_dvd even,eq,Nat.mul_comm 2 m]
        exact Nat.mul_dvd_mul_left m dv
      have low := Nat.le_of_dvd facts.1 even
      have le : N ≤ N/2 := Nat.find_min' ex
        ⟨by omega,lastPeriod h.minimal A (N/2) others⟩
      omega
    · have a1 : A = 1 := by
        cases k with
        | zero => rfl
        | succ k =>
          exact (even (by rw [decomp,pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).elim
      obtain ⟨r,c⟩ := h.2.1
      obtain ⟨m,hm,_⟩ := c 0
      obtain ⟨w,eq⟩ := facts.2 m hm
      have gt := h.1 m hm
      have nw : ¬ 2 ∣ w := fun dv => even (eq.symm ▸ dvd_mul_of_dvd_right dv m)
      exact ⟨m,hm,by omega,w,eq,Nat.odd_iff.mpr (by omega)⟩
  obtain ⟨e,he,ne,w,eq,ow⟩ := f
  have cw := Nat.coprime_two_left.mpr ow
  have dv : A ∣ e := (cw.pow_left k).dvd_of_dvd_mul_right
    (by rw [← eq,decomp]; exact dvd_mul_right _ _)
  obtain ⟨E,ee⟩ := dv
  have et : E ∣ t := ⟨w,Nat.mul_left_cancel ap
    (by rw [← Nat.mul_assoc,← ee,← eq]; exact decomp.symm)⟩
  have oe := Nat.Coprime.of_dvd_right et (Nat.coprime_two_left.mpr odd)
  have en : E ≠ 1 := fun h1 => ne (by rw [ee,h1,mul_one])
  have em := Nat.odd_iff.mp (Nat.coprime_two_left.mp oe)
  refine ⟨A,E,w,ap,by omega,oe,cw,ee ▸ he,?_⟩
  rw [← ee,← eq]
  exact facts.2

def reciprocal (D : Finset ℕ) : ℚ := ∑ m ∈ D, (m:ℚ)⁻¹

/-- Proposition 23, without assuming that maximisers have already been found. -/
theorem increase {D : Finset ℕ} (h : IRR D) :
    ∃ V : Finset ℕ, IRR V ∧ V.card = D.card + 1 ∧ reciprocal D < reciprocal V := by
  obtain ⟨A,E,w,ap,gt,ce,cw,he,old⟩ := carrier h
  let e := A*E
  have ep : 0 < E := by omega
  have en : 1 ≠ E := by omega
  have ea : A*2 < e := Nat.mul_lt_mul_of_pos_left gt ap
  have sep : A*2 ≠ e*2 := by omega
  have bl : Block e 2 w {A*2,e*2} := by
    have hh := labelledBlock (H:={1,E}) ap ep (by decide : 1 < 2) cw ce
      (by simp [en]) (by simp) (by simp)
    simpa [splitRows,e] using hh
  obtain ⟨irr,sz⟩ := bl.preserves old he h
  have dc := Finset.card_pos.mpr (show D.Nonempty from ⟨e,he⟩)
  refine ⟨Block.expand e {A*2,e*2} D,irr,by omega,?_⟩
  have dis : Disjoint (D.erase e) ({A*2,e*2} : Finset ℕ) :=
    Finset.disjoint_left.mpr
      (fun m md mb => bl.fresh mb (old m (Finset.mem_erase.mp md).2))
  have p1 : 0 < ((A*2 : ℕ):ℚ) := Nat.cast_pos.mpr (by omega)
  have p2 : 0 < (e:ℚ) := Nat.cast_pos.mpr (by omega)
  have p3 : 0 < ((e*2 : ℕ):ℚ) := Nat.cast_pos.mpr (by omega)
  have lt : (e:ℚ)⁻¹ < ((A*2 : ℕ):ℚ)⁻¹ := (inv_lt_inv₀ p2 p1).mpr (Nat.cast_lt.mpr ea)
  have mem : e ∈ D := he
  unfold reciprocal
  rw [Block.expand,if_pos mem,Finset.sum_union dis,Finset.sum_pair sep,
    ← Finset.sum_erase_add D (fun m : ℕ => (m:ℚ)⁻¹) mem]
  exact add_lt_add_right (lt.trans (lt_add_of_pos_right _ (inv_pos.mpr p3))) _

def Maximum (k : ℕ) (s : ℚ) : Prop :=
  (∃ D, IRR D ∧ D.card = k ∧ reciprocal D = s) ∧
  ∀ D, IRR D → D.card = k → reciprocal D ≤ s

theorem strict {k : ℕ} {s t : ℚ} (a : Maximum k s) (b : Maximum (k+1) t) : s < t := by
  obtain ⟨D,h,len,rfl⟩ := a.1
  obtain ⟨V,irr,sz,lt⟩ := increase h
  exact lt.trans_le (b.2 V irr (by omega))

#print axioms carrier
#print axioms increase
#print axioms strict
end Deletion
