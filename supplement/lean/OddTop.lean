import OddAnchor
import OddRows
import OddFamilyCard
namespace Deletion.Extremal.TwoShapes
open Finset BinaryTail
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {n a j : ℕ} {S D : Finset ℕ} {x : ℤ} {r : ℕ → ℤ}

/-- At the least bounding exponent, both possible top rows are forced.
The proof also rules out all-pure coverings. -/
theorem top (u : Allowed D n) (hn : 1 < n) (odd : Odd n)
    (g : Good D) (mi : MIN D)
    (all : ∀ m ∈ D, m ∣ n*2^a)
    (first : ∀ i < a, ¬ ∀ m ∈ D, m ∣ n*2^i) : n*2^a ∈ D ∧ 2^a ∈ D := by
  obtain ⟨r,cov,priv⟩ := mi
  cases a with
  | zero =>
    obtain ⟨m,hm,hit⟩ := cov (r n+1)
    obtain ⟨i,le,sh⟩ := u.level odd hm (all m hm)
    rw [show i=0 by omega,pow_zero,mul_one] at sh
    have e := sh.resolve_left (g m hm).ne'
    subst m
    have bad : (n:ℤ) ∣ -1 := by
      have hh := Int.modEq_iff_dvd.mp hit
      rwa [show r n - (r n+1) = -1 by omega] at hh
    have div : n ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using bad)
    exact (hn.ne' (Nat.eq_one_of_dvd_one div)).elim
  | succ a =>
    have ex := first a (by omega)
    push Not at ex
    obtain ⟨m,hm,nd⟩ := ex
    obtain ⟨x,hit,only⟩ := priv m hm
    let y := x + ((n*2^a:ℕ):ℤ)
    have old : x ≡ y [ZMOD ((n*2^a:ℕ):ℤ)] := by
      rw [Int.modEq_iff_dvd,show y-x = ((n*2^a:ℕ):ℤ) by unfold y;omega]
    obtain ⟨k,hk,hity⟩ := cov y
    have nk : ¬ k ∣ n*2^a := by
      intro div
      have eq := only _ hk ((old.of_dvd (Int.natCast_dvd_natCast.mpr div)).trans hity)
      exact nd (eq ▸ div)
    have ne : k ≠ m := by
      rintro rfl
      have e := Int.ModEq.trans hit (Int.ModEq.symm hity)
      have div := Int.modEq_iff_dvd.mp e
      rw [show y-x = ((n*2^a:ℕ):ℤ) by unfold y;omega] at div
      exact nk (Int.natCast_dvd_natCast.mp div)
    have ms := u.step odd hm (all _ hm) nd
    have ks := u.step odd hk (all _ hk) nk
    rcases ms with e|e <;> rcases ks with f|f
    · exact (ne (f.trans e.symm)).elim
    · exact ⟨f ▸ hk,e ▸ hm⟩
    · exact ⟨e ▸ hm,f ▸ hk⟩
    · exact (ne (f.trans e.symm)).elim

theorem rowBound (u : Allowed D n) (hn : 1 < n) (odd : Odd n)
    (mi : MIN D) (all : ∀ m ∈ D, m ∣ n*2^a) (ht : n*2^a ∈ D) :
    D.card ≤ a+n := by
  classical
  have info (m : ℕ) (hm : m ∈ D) := u.level odd hm (all m hm)
  let lev (m : ℕ) := if h : m ∈ D then (info m h).choose else 0
  have sh : ∀ m ∈ D, lev m ≤ a ∧ (m = 2^(lev m) ∨ m = n*2^(lev m)) := by
    intro m hm
    unfold lev
    rw [dif_pos hm]
    exact (info m hm).choose_spec
  obtain ⟨r,ma⟩ := mi
  let b (m : ℕ) := if h : m ∈ D then (ma.2 m h).choose else 0
  have priv : ∀ i ∈ D, Hits r i (b i) ∧ ∀ j ∈ D, Hits r j (b i) → j = i := by
    intro i hi
    unfold b
    rw [dif_pos hi]
    exact (ma.2 i hi).choose_spec
  have cp := Nat.coprime_two_right.mpr odd
  have active (m : ℕ) (hm : m ∈ D) (j : ℕ) (lt : j < lev m) :
      OpenAt D r n j (b m) := by
    intro k hk d hit
    have eq := (priv m hm).2 k hk hit
    subst k
    have factor : 2^lev m ∣ m := by
      rcases (sh m hm).2 with h|h
      · exact dvd_of_eq h.symm
      · exact dvd_trans (dvd_mul_left _ _) (dvd_of_eq h.symm)
    have h := (cp.symm.pow_left (lev m)).dvd_of_dvd_mul_left (dvd_trans factor d)
    have low := Nat.le_of_dvd (Nat.two_pow_pos j) h
    exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) lt).not_ge low
  have anchor : Anchor D n a r (b (n*2^a)) :=
    ⟨u,hn,odd,all,ma.1,(priv _ ht).1,(priv _ ht).2⟩
  apply OddRows.countRows (Nat.zero_lt_of_lt hn) cp sh priv (b (n*2^a))
  intro m hm j hj
  have le := (sh m hm).1
  exact unique odd all ma.1 (fun _ _ h d nd => u.step odd h d nd)
    (anchor.opened (by omega)) (active m hm j (by omega))

#print axioms top
#print axioms rowBound
end Deletion.Extremal.TwoShapes
