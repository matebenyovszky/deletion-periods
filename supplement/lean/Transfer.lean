import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Card

/- Exact deletion spectrum, transfer between residue fibres.
   All positions are integers and all moduli are natural numbers. -/
namespace Deletion
set_option autoImplicit false

theorem byPrime {d x y : ℕ}
    (h : ∀ p k : ℕ, Nat.Prime p → p^k ∣ d → x ≡ y [MOD p^k]) :
    x ≡ y [MOD d] := by
  rw [Nat.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast,
      Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hd
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  exact Nat.modEq_iff_dvd.mp (h p k hp hd)

theorem coordinates (L N : ℕ) :
    ∃ f : ℕ → ℕ, ∀ x p : ℕ, p ∈ N.primeFactors →
      f x ≡ x % (p ^ L.factorization p) [MOD p ^ N.factorization p] := by
  have nz : ∀ p ∈ N.primeFactors, p ^ N.factorization p ≠ 0 :=
    fun p hp => pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero
  have co : ∀ p ∈ N.primeFactors, ∀ q ∈ N.primeFactors, p ≠ q →
      (p ^ N.factorization p).Coprime (q ^ N.factorization q) := by
    intro p hp q hq h
    exact Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hq).1 h
  let c (x : ℕ) := Nat.chineseRemainderOfFinset
      (fun p => x % (p ^ L.factorization p)) (fun p => p ^ N.factorization p)
      N.primeFactors nz (fun {p} hp {q} hq h => co p hp q hq h)
  exact ⟨fun x => (c x).val, fun x => (c x).property⟩

theorem liftSection {L N : ℕ} (hN : N ≠ 0) (hL : L ∣ N) :
    ∃ f : ℕ → ℕ, (∀ x, f x ≡ x [MOD L]) ∧
      ∀ m : ℕ, m ∣ N → ∀ x y, x ≡ y [MOD m.gcd L] → f x ≡ f y [MOD m] := by
  have lpos : L ≠ 0 := by intro hl; rw [hl, zero_dvd_iff] at hL; exact hN hL
  obtain ⟨f,hf⟩ := coordinates L N
  have coord (x p k : ℕ) (hp : Nat.Prime p) (hk : k ≠ 0) (d : p^k ∣ N) :
      f x ≡ x % (p ^ L.factorization p) [MOD p ^ k] := by
    have mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp,dvd_trans (dvd_pow_self p hk) d,hN⟩
    exact Nat.ModEq.of_dvd (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hN).mp d)) (hf x p mem)
  refine ⟨f, ?_, ?_⟩
  · intro x
    apply byPrime
    intro p k hp hd
    by_cases hk : k = 0
    · rw [hk, pow_zero]; exact Nat.modEq_one
    exact (coord x p k hp hk (dvd_trans hd hL)).trans
      (Nat.ModEq.of_dvd (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization lpos).mp hd))
        (Nat.mod_modEq x _))
  · intro m hm x y hxy
    apply byPrime
    intro p k hp hd
    by_cases hk : k = 0
    · rw [hk, pow_zero]; exact Nat.modEq_one
    refine (coord x p k hp hk (dvd_trans hd hm)).trans
      (Nat.ModEq.trans ?_ (coord y p k hp hk (dvd_trans hd hm)).symm)
    rcases le_total k (L.factorization p) with h | h
    · have hq : p^k ∣ p ^ L.factorization p := pow_dvd_pow p h
      have hh := Nat.ModEq.of_dvd (Nat.dvd_gcd hd
        ((hp.pow_dvd_iff_le_factorization lpos).mpr h)) hxy
      exact (Nat.ModEq.of_dvd hq (Nat.mod_modEq x _)).trans
        (hh.trans (Nat.ModEq.of_dvd hq (Nat.mod_modEq y _)).symm)
    · have he : x % (p ^ L.factorization p) = y % (p ^ L.factorization p) :=
        Nat.ModEq.of_dvd (Nat.dvd_gcd (dvd_trans (pow_dvd_pow p h) hd)
          (Nat.ordProj_dvd L p)) hxy
      rw [he]

theorem dropPrime {p L a d : ℕ} (hp : Nat.Prime p)
    (hpL : p^a ∣ L) (hd : d ∣ L) (miss : ¬ p^a ∣ d) : d ∣ L / p := by
  obtain ⟨c, rfl⟩ := hd
  have hc : p ∣ c := by
    by_contra hn
    exact miss (((hp.coprime_iff_not_dvd.mpr hn).pow_left a).dvd_of_dvd_mul_right hpL)
  apply Nat.dvd_div_of_mul_dvd
  rw [mul_comm p d]
  exact Nat.mul_dvd_mul_left d hc
end Deletion



namespace Deletion
set_option autoImplicit false
variable {ι : Type} {L N : ℕ}

def Compatible (L : ℕ) (s t : ι → ℕ) : Prop :=
  ∀ (d : ℕ), d ∣ L → ∀ i j, s i ≡ s j [MOD d] → t i ≡ t j [MOD d]

theorem primeCase {p a : ℕ} (hp : Nat.Prime p) (hpa : p^a ∣ L)
    (s t : ι → ℕ) (sep : ∀ i j, s i ≡ s j [MOD p^a] → i = j)
    (close : ∀ i j, t i ≡ t j [MOD L/p]) :
    Compatible L s t := by
  intro d hd i j h
  by_cases same : i = j
  · subst j; exact Nat.ModEq.refl _
  have hn : ¬ p^a ∣ d := fun he => same (sep i j (Nat.ModEq.of_dvd he h))
  exact Nat.ModEq.of_dvd (dropPrime hp hpa hd hn) (close i j)

theorem oneCase [Subsingleton ι] (s t : ι → ℕ) : Compatible L s t := by
  intro d _ i j _
  rw [Subsingleton.elim i j]

def Hits (r : ℕ → ℤ) (m : ℕ) (x : ℤ) : Prop := x ≡ r m [ZMOD (m : ℤ)]
def Above (B : Finset ℕ) (L : ℕ) (u : ι → ℕ) (r : ℕ → ℤ) : Prop :=
  ∀ (i : ι) (x : ℤ), x ≡ (u i : ℤ) [ZMOD (L : ℤ)] → ∃ m ∈ B, Hits r m x

theorem moveFibres (B : Finset ℕ) (s t : ι → ℕ) (r : ℕ → ℤ)
    (hN : N ≠ 0) (hL : L ∣ N) (hm : ∀ m ∈ B, m ∣ N)
    (hc : Compatible L s t) (ha : Above B L s r) :
    ∃ r' : ℕ → ℤ, Above B L t r' := by
  classical
  obtain ⟨f,sec,lift⟩ := liftSection hN hL
  let shift (i : ι) : ℤ := (f (t i) : ℤ) - (f (s i) : ℤ)
  let touch (m : ℕ) (i : ι) : Prop :=
    r m ≡ (s i : ℤ) [ZMOD (↑(m.gcd L) : ℤ)]
  have heq (m : ℕ) (mb : m ∈ B) (i j : ι) (hi : touch m i) (hj : touch m j) :
      shift i ≡ shift j [ZMOD (m : ℤ)] := by
    have hs : s i ≡ s j [MOD m.gcd L] :=
      Int.natCast_modEq_iff.mp (Int.ModEq.trans (Int.ModEq.symm hi) hj)
    have ht := hc (m.gcd L) (Nat.gcd_dvd_right _ _) i j hs
    exact (Int.natCast_modEq_iff.mpr (lift m (hm m mb) _ _ ht)).sub
      (Int.natCast_modEq_iff.mpr (lift m (hm m mb) _ _ hs))
  let r' (m : ℕ) : ℤ := if h : ∃ i, touch m i then r m + shift h.choose else r m
  refine ⟨r', ?_⟩
  intro i x hx
  have ht := (Int.natCast_modEq_iff.mpr (sec (t i))).sub
    (Int.natCast_modEq_iff.mpr (sec (s i)))
  have hh : x - shift i ≡ (s i : ℤ) [ZMOD (L : ℤ)] := by
    have w := hx.sub ht
    rw [sub_sub_cancel] at w
    exact w
  obtain ⟨m,mb,hit⟩ := ha i (x - shift i) hh
  unfold Hits at hit
  have hi : touch m i :=
    (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m L)) hit.symm).trans
      (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m L)) hh)
  have ex : ∃ j, touch m j := ⟨i,hi⟩
  refine ⟨m,mb,?_⟩
  unfold Hits r'
  rw [dif_pos ex]
  have z := hit.add (heq m mb i ex.choose hi ex.choose_spec)
  rw [sub_add_cancel] at z
  exact z


def Covers (D : Finset ℕ) (r : ℕ → ℤ) : Prop :=
  ∀ x : ℤ, ∃ m ∈ D, Hits r m x

def Minimal (D : Finset ℕ) (r : ℕ → ℤ) : Prop :=
  Covers D r ∧ ∀ m ∈ D, ∃ x : ℤ, Hits r m x ∧ ∀ n ∈ D, Hits r n x → n = m

theorem extractMinimal {D : Finset ℕ} {r : ℕ → ℤ} (hc : Covers D r) :
    ∃ V ⊆ D, Minimal V r := by
  classical
  let F := D.powerset.filter (fun T => Covers T r)
  have he : D ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hc⟩
  obtain ⟨V,hV,small⟩ := Finset.exists_min_image F Finset.card ⟨D,he⟩
  obtain ⟨hsub,cov⟩ := Finset.mem_filter.mp hV
  have sub := Finset.mem_powerset.mp hsub
  refine ⟨V,sub,cov,?_⟩
  intro m hm
  by_contra hn
  have c : Covers (V.erase m) r := by
    intro x
    by_contra hnone
    obtain ⟨n,hv,hit⟩ := cov x
    have only : ∀ i ∈ V, Hits r i x → i = m := by
      intro i hi hx
      by_contra ine
      exact hnone ⟨i,Finset.mem_erase.mpr ⟨ine,hi⟩,hx⟩
    exact hn ⟨x, (only n hv hit) ▸ hit, only⟩
  have hin : V.erase m ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset _ _) sub),c⟩
  exact (not_le_of_gt (Finset.card_lt_card (Finset.erase_ssubset hm))) (small _ hin)

/-- The target holes are the fibres indexed by t, and at least one exists.
    Source holes need only be missed by U. No assumption on the size of B. -/
theorem transfer (U B T : Finset ℕ) (s t : ι → ℕ) (a b : ℕ → ℤ)
    (hN : N ≠ 0) (hL : L ∣ N) (hm : ∀ m ∈ B, m ∣ N)
    (disj : ∀ m ∈ B, m ∉ U) (proper : T ⊂ U)
    (cover : Covers (U ∪ B) a)
    (source : ∀ (i : ι) (x : ℤ), x ≡ (s i : ℤ) [ZMOD (L : ℤ)] →
      ∀ m ∈ U, ¬ Hits a m x)
    (target : ∀ x : ℤ, (¬ ∃ m ∈ T, Hits b m x) →
      ∃ i : ι, x ≡ (t i : ℤ) [ZMOD (L : ℤ)])
    (hole : ¬ Covers T b) (hc : Compatible L s t) :
    ∃ V : Finset ℕ, V ⊂ U ∪ B ∧ (∃ m ∈ V, m ∈ B) ∧ ∃ c, Minimal V c := by
  classical
  have h : Above B L s a := by
    intro i x hx
    obtain ⟨m,hm',hit⟩ := cover x
    rcases Finset.mem_union.mp hm' with hu|hb
    · exact (source i x hx m hu hit).elim
    · exact ⟨m,hb,hit⟩
  obtain ⟨f,hf⟩ := moveFibres B s t a hN hL hm hc h
  let c (m : ℕ) := if m ∈ B then f m else b m
  have old (m : ℕ) (mt : m ∈ T) : c m = b m :=
    if_neg (fun mb => disj m mb (proper.1 mt))
  have cov : Covers (T ∪ B) c := by
    intro x
    by_cases ex : ∃ m ∈ T, Hits b m x
    · obtain ⟨m,mt,hit⟩ := ex
      refine ⟨m,Finset.mem_union_left _ mt,?_⟩
      unfold Hits
      rw [old m mt]
      exact hit
    obtain ⟨i,hi⟩ := target x ex
    obtain ⟨m,mb,hit⟩ := hf i x hi
    refine ⟨m,Finset.mem_union_right _ mb,?_⟩
    unfold Hits c
    rw [if_pos mb]
    exact hit
  obtain ⟨V,sub,mini⟩ := extractMinimal cov
  have sub' : V ⊆ U ∪ B := by
    intro m mv
    rcases Finset.mem_union.mp (sub mv) with mt|mb
    · exact Finset.mem_union_left _ (proper.1 mt)
    · exact Finset.mem_union_right _ mb
  refine ⟨V,⟨sub',?_⟩,?_,c,mini⟩
  · intro reverse
    apply proper.2
    intro m mu
    rcases Finset.mem_union.mp (sub (reverse (Finset.mem_union_left _ mu))) with mt|mb
    · exact mt
    · exact (disj m mb mu).elim
  · by_contra none
    apply hole
    intro x
    obtain ⟨m,mv,hit⟩ := mini.1 x
    rcases Finset.mem_union.mp (sub mv) with mt|mb
    · unfold Hits at hit
      rw [old m mt] at hit
      exact ⟨m,mt,hit⟩
    · exact (none ⟨m,mv,mb⟩).elim

#print axioms liftSection
#print axioms primeCase
#print axioms oneCase
#print axioms moveFibres
#print axioms extractMinimal
#print axioms transfer

end Deletion
