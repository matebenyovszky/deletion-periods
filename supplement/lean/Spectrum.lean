import Parity
import Ozturk104

namespace Deletion
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Eleven
open Ozturk104 (Row)

def big : Finset ℕ := {2,3,8,9,12,16,18,24,36,72,144}
def ten : Finset ℕ := big.erase 72

def rows : List Row :=
  [⟨2,0,2⟩,⟨3,0,3⟩,⟨8,1,17⟩,⟨9,1,19⟩,⟨12,11,11⟩,⟨16,5,85⟩,
   ⟨18,7,7⟩,⟨24,5,29⟩,⟨36,31,31⟩,⟨144,13,13⟩]

theorem minimalTen : Ozturk104.Minimal rows := by
  refine ⟨Ozturk104.sound _ (by unfold Ozturk104.FiniteCheck; decide +kernel),?_⟩
  have hw : ∀ r ∈ rows, Ozturk104.Hit (r.w : ℤ) r ∧
      ∀ s ∈ rows, Ozturk104.Hit (r.w : ℤ) s → s = r := by
    unfold Ozturk104.Hit
    decide +kernel
  exact fun r hr => ⟨r.w,hw r hr⟩

theorem ofRows (D : Finset ℕ) (L : List Row) (a : ℕ → ℕ)
    (mi : Ozturk104.Minimal L)
    (h : (∀ m ∈ D, ∃ t ∈ L, t.d = m) ∧
      ∀ t ∈ L, t.d ∈ D ∧ a t.d = t.a ∧ t.a < t.d) : MIN D := by
  let r (m : ℕ) := (a m : ℤ)
  have iffHit (x : ℤ) (t : Row) (ht : t ∈ L) :
      Hits r t.d x ↔ Ozturk104.Hit x t := by
    obtain ⟨_,eq,lt⟩ := h.2 t ht
    unfold Hits r Int.ModEq Ozturk104.Hit
    rw [eq,← Int.natCast_emod,Nat.mod_eq_of_lt lt]
  refine ⟨r,?_,?_⟩
  · intro x
    obtain ⟨t,ht,hh⟩ := mi.1 x
    exact ⟨t.d,(h.2 t ht).1,(iffHit x t ht).mpr hh⟩
  intro m hm
  obtain ⟨t,ht,rfl⟩ := h.1 m hm
  obtain ⟨x,hx,only⟩ := mi.2 t ht
  refine ⟨x,(iffHit x t ht).mpr hx,?_⟩
  intro n hn hit
  obtain ⟨s,hs,rfl⟩ := h.1 n hn
  exact congrArg Row.d (only s hs ((iffHit x s hs).mp hit))

def a11 : ℕ → ℕ
  | 2 => 0
  | 3 => 0
  | 8 => 1
  | 9 => 1
  | 12 => 11
  | 16 => 3
  | 18 => 7
  | 24 => 5
  | 36 => 13
  | 72 => 31
  | 144 => 139
  | _ => 0

def a10 : ℕ → ℕ
  | 2 => 0
  | 3 => 0
  | 8 => 1
  | 9 => 1
  | 12 => 11
  | 16 => 5
  | 18 => 7
  | 24 => 5
  | 36 => 31
  | 72 => 0
  | 144 => 13
  | _ => 0

theorem min11 : MIN big := ofRows big _ a11 Ozturk104.minimal_big (by decide +kernel)
theorem min10 : MIN ten := ofRows ten _ a10 minimalTen (by decide +kernel)
end Eleven

def Reducible (D : Finset ℕ) := ∃ T, T ⊂ D ∧ ∃ c, Covers T c

def HasEta (D : Finset ℕ) (d : ℕ) : Prop :=
  Good D ∧ MIN D ∧ (∃ V, V ⊂ D ∧ MIN V ∧ d = D.card - V.card) ∧
    ∀ T, T ⊂ D → MIN T → d ≤ D.card - T.card

def Realised (k d : ℕ) := ∃ D : Finset ℕ, D.card = k ∧ HasEta D d

theorem oneAtEleven : Realised 11 1 := by
  refine ⟨Eleven.big,by decide +kernel,by unfold Good; decide +kernel,Eleven.min11,
    ⟨Eleven.ten,Finset.erase_ssubset (by decide +kernel),Eleven.min10,by decide +kernel⟩,?_⟩
  intro T ts _
  have := Finset.card_lt_card ts
  omega

theorem realise (k d : ℕ) (pos : 1 ≤ d) (le : d ≤ k-11) : Realised k d := by
  obtain ⟨D,S,g,ld,ls,sub,cl,_⟩ := exactPairs k (k-d) (by omega) (by omega)
  refine ⟨D,ld,g,(cl D (Finset.Subset.refl _)).mpr (Or.inr rfl),
    ⟨S,sub,(cl S sub.1).mpr (Or.inl rfl),by omega⟩,?_⟩
  intro T ts tm
  rcases (cl T ts.1).mp tm with rfl|eq
  · omega
  · exact (ts.2 (eq.symm ▸ Finset.Subset.refl D : D ⊆ T)).elim

theorem HasEta.reducible {D : Finset ℕ} {d : ℕ} (h : HasEta D d) : Reducible D := by
  obtain ⟨V,sub,⟨a,ma⟩,_⟩ := h.2.2.1
  exact ⟨V,sub,a,ma.1⟩

/-- The positive half of the threshold theorem, for every k >= 11. -/
theorem ozturk104 (k : ℕ) (hk : 11 ≤ k) :
    ∃ D : Finset ℕ, D.card = k ∧ Good D ∧ MIN D ∧ Reducible D := by
  have one : Realised k 1 := by
    by_cases h : k=11
    · exact h.symm ▸ oneAtEleven
    · exact realise k 1 (by decide) (by omega)
  obtain ⟨D,len,eta⟩ := one
  exact ⟨D,len,eta.1,eta.2.1,eta.reducible⟩

/-- No single deletion works in the example, even with arbitrary new residues. -/
theorem adenwalla (k : ℕ) (hk : 13 ≤ k) :
    ∃ D : Finset ℕ, D.card = k ∧ Good D ∧ MIN D ∧ Reducible D ∧
      HasEta D (k-11) ∧ ∀ m ∈ D, ¬ MIN (D.erase m) := by
  obtain ⟨D,len,eta⟩ := realise k (k-11) (by omega) (by omega)
  refine ⟨D,len,eta.1,eta.2.1,eta.reducible,eta,?_⟩
  intro m hm mi
  have le := eta.2.2.2 _ (Finset.erase_ssubset hm) mi
  rw [Finset.card_erase_of_mem hm] at le
  omega

theorem upper {b k : ℕ} {C R : Finset (Finset ℕ)} (audit : Audit b k C R)
    {D : Finset ℕ} {d : ℕ} (size : k ≤ D.card) (eta : HasEta D d) :
    d ≤ D.card - (b+1) := by
  obtain ⟨V,sub,vm,gt⟩ := largeSubset audit eta.1 size eta.2.1 eta.reducible
  have := eta.2.2.2 V sub vm
  omega

/-- Conditional only on the two explicit audits and a size check of the
first catalogue. No concrete instance of those audits is assumed here. -/
theorem spectrum {C R F G : Finset (Finset ℕ)} (a : Audit 9 10 C R)
    (small : ∀ T ∈ C, 9 ≤ T.card) (b : Audit 10 12 F G) (k d : ℕ) :
    Realised k d ↔ (k = 11 ∧ d = 1) ∨ (12 ≤ k ∧ 1 ≤ d ∧ d ≤ k-11) := by
  constructor
  · rintro ⟨D,rfl,h⟩
    obtain ⟨T,ts,tm,eq⟩ := h.2.2.1
    have lt := Finset.card_lt_card ts
    by_cases sz : 10 ≤ D.card
    · by_cases hi : 12 ≤ D.card
      · exact Or.inr ⟨hi,by omega,upper b hi h⟩
      · have := upper a sz h
        left
        omega
    · obtain ⟨r,mr⟩ := h.2.1
      have mem := a.catalogue T (fun m hm => h.1 m (ts.1 hm)) (by omega) tm
        ⟨r,restrict mr ts.1,incomplete mr ts⟩
      have := small T mem
      omega
  · rintro (⟨rfl,rfl⟩|⟨_,pos,le⟩)
    · exact oneAtEleven
    · exact realise k d pos le

#print axioms oneAtEleven
#print axioms realise
#print axioms ozturk104
#print axioms adenwalla
#print axioms spectrum
end Deletion
