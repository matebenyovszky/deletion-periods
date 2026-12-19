import Digit
namespace Deletion.Digit
set_option autoImplicit false
open Finset
abbrev Slot := ℕ × ℕ × ℕ

def slots (m : ℕ) : Finset Slot := m.primeFactors.biUnion fun p =>
  ((range (m.factorization p)).product (range (p-1))).image (Prod.mk p)

theorem mem_slots {m p j i : ℕ} (nz : m ≠ 0) :
    (p,j,i) ∈ slots m ↔ p.Prime ∧ p^(j+1) ∣ m ∧ i < p-1 := by
  constructor
  · intro h
    obtain ⟨q,hq,hb⟩ := mem_biUnion.mp h
    obtain ⟨⟨k,l⟩,hp,eq⟩ := mem_image.mp hb
    cases eq
    have pr := (Nat.mem_primeFactors.mp hq).1
    exact ⟨pr,(pr.pow_dvd_iff_le_factorization nz).mpr (mem_range.mp (mem_product.mp hp).1),
      mem_range.mp (mem_product.mp hp).2⟩
  · rintro ⟨pr,dv,lt⟩
    exact mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr
      ⟨pr,dvd_trans (dvd_pow_self p (Nat.succ_ne_zero j)) dv,nz⟩,
      mem_image.mpr ⟨(j,i),mem_product.mpr ⟨mem_range.mpr
        ((pr.pow_dvd_iff_le_factorization nz).mp dv),mem_range.mpr lt⟩,rfl⟩⟩

def step (N p j : ℕ) := p^j * (N / p^N.factorization p)

theorem fixed {m N p j : ℕ} (nz : N ≠ 0) (hp : p.Prime) (dv : m ∣ N)
    (miss : ¬ p^(j+1) ∣ m) : m ∣ step N p j := by
  have mn : m ≠ 0 := by intro h; rw [h,zero_dvd_iff] at dv; exact nz dv
  have le : m.factorization p ≤ j := by
    by_contra h
    exact miss ((hp.pow_dvd_iff_le_factorization mn).mpr (by omega))
  have a := mul_dvd_mul (pow_dvd_pow p le) (Nat.ordCompl_dvd_ordCompl_of_dvd dv p)
  rwa [Nat.ordProj_mul_ordCompl_eq_self] at a

theorem separate {N p j : ℕ} (nz : N ≠ 0) (hp : p.Prime) (x : ℤ)
    {i k : Fin p} (h : Block.shift (step N p j) x i ≡ Block.shift (step N p j) x k
       [ZMOD ((p^(j+1):ℕ):ℤ)]) : i = k := by
  have hh : step N p j*i.val ≡ step N p j*k.val [MOD p^(j+1)] :=
    Int.natCast_modEq_iff.mp (Int.ModEq.add_left_cancel' x h)
  rw [step,pow_succ,Nat.mul_assoc,Nat.mul_assoc] at hh
  have eq := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_ordCompl hp nz)
    (Nat.ModEq.mul_left_cancel' (pow_pos hp.pos j).ne' hh)
  exact Fin.ext ((Nat.mod_eq_of_lt i.isLt).symm.trans (Eq.trans eq (Nat.mod_eq_of_lt k.isLt)))

#print axioms separate
variable {ι : Type}

/-- Choose the highest still outstanding level and solve it last.
    Its lifts preserve the misses already obtained on lower levels. -/
theorem avoid {V : Finset ℕ} {N : ℕ} (nz : N ≠ 0)
    (per : ∀ m ∈ V, m ∣ N) (f : ι → Slot) (inj : Function.Injective f)
    (pr : ∀ i, (f i).1.Prime) (sz : ∀ i, (f i).2.2 < (f i).1 - 1)
    (dv : ∀ i, (f i).1^((f i).2.1+1) ∣ N)
    (free : ∀ i, ∀ m ∈ V, ¬ (f i).1^((f i).2.1+1) ∣ m)
    (a : ι → ℤ) (z : ℤ) (A : Finset ι) :
    ∃ y : ℤ, (∀ m ∈ V, y ≡ z [ZMOD (m:ℤ)]) ∧
      ∀ i ∈ A, ¬ y ≡ a i [ZMOD (((f i).1^((f i).2.1+1):ℕ):ℤ)] := by
  classical
  by_cases ne : A.Nonempty
  · obtain ⟨r,hr,mx⟩ := exists_max_image A (fun i => (f i).2.1) ne
    let p := (f r).1
    let j := (f r).2.1
    have hp : p.Prime := pr r
    let C := A.filter (fun i => (f i).1 = p ∧ (f i).2.1 = j)
    have mem : r ∈ C := mem_filter.mpr ⟨hr,rfl,rfl⟩
    have lt : (A \ C).card < A.card := card_lt_card
      ⟨sdiff_subset,fun rev => (mem_sdiff.mp (rev hr)).2 mem⟩
    obtain ⟨x,stay,miss⟩ := avoid nz per f inj pr sz dv free a z (A \ C)
    have avail : ∃ t : Fin p, ∀ i ∈ C, ¬ Block.shift (step N p j) x t ≡ a i
        [ZMOD ((p^(j+1):ℕ):ℤ)] := by
      by_contra! h
      let g (t : Fin p) := (h t).choose
      have gmem (t : Fin p) : g t ∈ C := (h t).choose_spec.1
      have hg (t : Fin p) := (mem_filter.mp (gmem t)).2
      have hit (t : Fin p) : Block.shift (step N p j) x t ≡ a (g t)
          [ZMOD ((p^(j+1):ℕ):ℤ)] := (h t).choose_spec.2
      let b (t : Fin p) : Fin (p-1) := ⟨(f (g t)).2.2,by rw [← (hg t).1]; exact sz _⟩
      have bi : Function.Injective b := by
        intro t u e
        have eq : g t = g u := inj (Prod.ext ((hg t).1.trans (hg u).1.symm)
          (Prod.ext ((hg t).2.trans (hg u).2.symm) (congrArg Fin.val e)))
        have h1 := hit t
        rw [eq] at h1
        exact separate nz hp x (h1.trans (hit u).symm)
      have := Fintype.card_le_of_injective b bi
      rw [Fintype.card_fin,Fintype.card_fin] at this
      have := hp.pos
      omega
    obtain ⟨t,ht⟩ := avail
    refine ⟨Block.shift (step N p j) x t,fun m hm =>
      (Block.stays (fixed nz hp (per m hm) (free r m hm)) x t).trans (stay m hm),?_⟩
    intro i hi
    by_cases ci : i ∈ C
    · obtain ⟨e,l⟩ := (mem_filter.mp ci).2
      rw [e,l]
      exact ht i ci
    have no : ¬ p^(j+1) ∣ (f i).1^((f i).2.1+1) := by
      intro d
      have pe := (Nat.prime_dvd_prime_iff_eq hp (pr i)).mp
        (hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero j)) d))
      rw [← pe] at d
      have hi' : j+1 ≤ (f i).2.1+1 := by
        have h := (hp.pow_dvd_iff_le_factorization (pow_pos hp.pos _).ne').mp d
        simpa [hp.factorization_pow] using h
      have lo : (f i).2.1 ≤ j := mx i hi
      exact ci (mem_filter.mpr ⟨hi,pe.symm,by omega⟩)
    exact fun hit => miss i (mem_sdiff.mpr ⟨hi,ci⟩)
      ((Block.stays (fixed nz hp (dv i) no) x t).symm.trans hit)
  · exact ⟨z,fun _ _ => Int.ModEq.refl _,fun i hi => (ne ⟨i,hi⟩).elim⟩
termination_by A.card

#print axioms avoid
end Deletion.Digit
