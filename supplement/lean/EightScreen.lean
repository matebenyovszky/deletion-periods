import BinaryRanges
import ThroughNine
import NeedTwo
namespace Deletion.BinarySizes
open Finset Digit
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
variable {D : Finset ℕ} {a c : ℕ → ℤ} {A E b r s : ℕ}

def periods8 : Finset ℕ := {36,48,72,96}

theorem screen8 : ∀ i : Fin 129, 0 < i.val → F i.val + 1 ≤ 8 →
    8 ≤ (divisors i.val).card → i.val ∈ periods8 := by decide +kernel

def room (N e A : ℕ) := divisors N \ ({2*A,2*e} : Finset ℕ)

theorem choices8 : ∀ N ∈ periods8, ∀ e ∈ divisors N,
    1 < N/e → ¬ Nat.Coprime 2 (N/e) → ∀ A ∈ factors e, Nat.Coprime 3 A →
    1 < e/A → Nat.Coprime 2 (e/A) → 8 ≤ (room N e A).card →
    N/e ≤ ∑ m ∈ room N e A, cap e (N/e) m →
    N = 72 ∧ (A=1 ∨ (A=2 ∧ e=6) ∨ (A=4 ∧ e=12) ∨ (A=2 ∧ e=18)) := by
  decide +kernel

theorem Display.shrink (d : Display D A E a c b) (sz : D.card = 8)
    (p : Sizes (output D A E) c r s) (lt : r < 9) :
    D.lcm id = 72 ∧ D ⊆ divisors 72 ∧ 2 ∈ D ∧
    ((A=2 ∧ E=3) ∨ (A=4 ∧ E=3) ∨ (A=2 ∧ E=9)) := by
  let N := D.lcm id
  have g := d.irr.1
  have mi := d.irr.minimal
  have pos : 0 < N := Nat.pos_of_ne_zero (nonzero g)
  have ss : D ⊆ divisors N := by
    intro m hm
    have div : m ∣ N := dvd_lcm hm
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd pos div)),g _ hm,div⟩
  have wt : F N + 1 ≤ 8 := (jenkinSimpson g mi).trans sz.le
  have bound : N ≤ 128 := (periodBound pos.ne').trans
    (Nat.pow_le_pow_right (by decide) (by omega : F N ≤ 7))
  have per : N ∈ periods8 := screen8 ⟨N,by omega⟩ pos wt (sz.ge.trans (card_le_card ss))
  have ep : 0 < A*E := Nat.zero_lt_of_lt (g _ d.member)
  have ap := d.pos
  have en : 1 ≠ E := d.large.ne
  obtain ⟨w,lc⟩ := (show A*E ∣ N from dvd_lcm d.member)
  have no : ¬ Nat.Coprime 2 w := by
    intro cop
    have all : ∀ m ∈ D, m ∣ A*E*w := by rw [← lc]; exact fun _ hm => dvd_lcm hm
    have irr := (coprimeSplit d.irr d.member all (by decide : 1 < 2) cop d.odd
      (H:={1,E}) (by simp [en]) (by simp) (by simp)).2.2.1
    rw [show splitRows A 2 {1,E} = ({2*A,2*(A*E)} : Finset ℕ) by
      simp [splitRows,Nat.mul_comm 2]] at irr
    change IRR (output D A E) at irr
    obtain ⟨U,sub,card,f,cov⟩ := p.free
    exact irr.2.2 ⟨U,Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => by
      rw [eq,d.card,sz] at card; omega⟩,f,cov⟩
  have wp : 1 < w := by
    have nz : w ≠ 0 := by intro ez;rw [lc,ez,mul_zero] at pos; omega
    have ne : w ≠ 1 := fun ez => no (ez.symm ▸ Nat.coprime_one_right 2)
    omega
  have odd3 : Nat.Coprime 3 A := by
    obtain ⟨i,eq⟩ := d.power
    rw [eq]
    exact (by decide : Nat.Coprime 3 2).pow_right i
  have af : A ∈ factors (A*E) := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd ep (dvd_mul_right _ _))),ap,dvd_mul_right _ _⟩
  have incl : D ⊆ room N (A*E) A := by
    intro m hm
    refine mem_sdiff.mpr ⟨ss hm,?_⟩
    simp only [mem_insert,mem_singleton]
    have ne : 2*A ≠ A*E := by
      intro eq
      have e := Nat.mul_left_cancel ap ((Nat.mul_comm A 2).trans eq)
      exact (by decide : ¬ Nat.Coprime 2 2) (e.symm ▸ d.odd)
    rintro (rfl|rfl)
    · exact d.shortFresh (mem_erase.mpr ⟨ne,hm⟩)
    · exact d.longFresh (mem_erase.mpr ⟨by omega,hm⟩)
  have low := capacityMin mi ep wp lc
  have caplow := low.trans (sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _))
  have ch := choices8 N per _ (ss d.member)
  rw [show N/(A*E) = w by rw [lc,Nat.mul_div_cancel_left _ ep]] at ch
  have h := ch wp no A af odd3
  rw [Nat.mul_div_cancel_left _ ap] at h
  obtain ⟨eq,options⟩ := h d.large d.odd (sz.ge.trans (card_le_card incl)) caplow
  rw [eq] at ss
  have two := needTwo72 ss mi
  refine ⟨eq,ss,two,?_⟩
  rcases options with rfl|⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩
  · have ne : 2 ≠ E := by rintro rfl; exact (by decide : ¬ Nat.Coprime 2 2) d.odd
    exact (d.shortFresh (mem_erase.mpr ⟨by omega,by simpa using two⟩)).elim
  · omega
  · omega
  · omega

#print axioms screen8
#print axioms choices8
#print axioms Display.shrink
end Deletion.BinarySizes

