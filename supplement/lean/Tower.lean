import ShortCover
import TowerLegal
import TowerStep

namespace Deletion.GridCover
set_option autoImplicit false
open Finset Residues

variable {u w T R ℓ M B : ℕ} {D V J : Finset ℕ} {m : ℕ → ℕ} {a : ℕ → ℤ}

/-- The retained old moduli V and the retained new labels J stay fixed. -/
theorem climb (s : Suitable M R w ℓ) (hu : 2 ≤ u) (cr : R.Coprime u)
    (one : R ≡ 1 [MOD u]) (tp : 0 < T) (h : Short u w (M*T) B D a m V J) (n : ℕ) :
    ∃ D' : Finset ℕ, ∃ a' m', D'.card = D.card + n*(R-1) ∧
      Short u w (M*(T*R^n)) B D' a' m' V J := by
  induction n with
  | zero => exact ⟨D,a,m,by simp,by simpa using h⟩
  | succ n ih =>
    obtain ⟨S,f,r,sz,p⟩ := ih
    have pos := Nat.mul_pos tp (pow_pos s.rp.pos n)
    obtain ⟨W,f',irr,len,lc,top,cov,zero,stay,types⟩ :=
      towerStep s pos p.irr p.period_eq p.top p.cov p.zero
    have old : ∀ i ∈ S, i ∣ M*(T*R^n)*w := by
      rw [← p.period_eq]
      exact fun _ hi => dvd_lcm hi
    obtain ⟨r',legal,same⟩ := p.legal.step hu s.rp cr old s.co types
    rw [pow_succ,← Nat.mul_assoc T,← Nat.mul_assoc M]
    refine ⟨W,f',r',by rw [len,sz,Nat.succ_mul,Nat.add_assoc],irr,lc,top,cov,zero,legal,
      fun i hi => (stay i (p.sub hi)).1,p.small,p.count,p.nonlast,?_⟩
    intro x
    rcases p.covers x with ⟨i,hi,hit⟩|⟨b,hb,hit⟩
    · exact Or.inl ⟨i,hi,by rw [Hits,(stay i (p.sub hi)).2];exact hit⟩
    · exact Or.inr ⟨b,hb,moveHit p.legal one same (p.nonlast b hb) hit⟩

/-- Theorem 17(2). For each large k use one of R-1 base sizes and
expand only the distinguished row. Neither the old budget nor the
number of new rows retained in the displayed subcover grows with k. -/
theorem shortSplit (u w : ℕ) (hu : 2 ≤ u) (wp : 0 < w) (bad : 1 < u.gcd w) :
    ∃ k₀ C : ℕ, ∀ k ≥ k₀, ∃ D : Finset ℕ, ∃ e a m V J, D.card = k ∧
      Short u w e C D a m V J ∧ V.card + J.card ≤ C := by
  obtain ⟨ℓ,R,L,per,hp,hl,lw,lu,lr,one⟩ := towerParameters u w hu
  have cr := hp.coprime_iff_not_dvd.mpr (show ¬ R ∣ u from
    fun dv => (lu.trans lr).not_ge (Nat.le_of_dvd (by omega) dv))
  let K := Prefix.threshold R L u w
  let B := K + (R-1)
  let C := B + u / u.gcd w
  refine ⟨K,C,?_⟩
  intro k hk
  let n := (k-K)/(R-1)
  let t := K + (k-K)%(R-1)
  have kt : K ≤ t := Nat.le_add_right _ _
  have tb : t ≤ B := Nat.add_le_add_left (Nat.mod_lt _ (by omega : 0 < R-1)).le K
  have kn : t + n*(R-1) = k := by
    unfold t n
    rw [Nat.add_assoc,Nat.mul_comm _ (R-1),Nat.mod_add_div]
    omega
  let M := Prefix.period R L u w t
  have s := paperSuitable per hp hl hu wp lw lu lr (show M = _ from rfl)
  obtain ⟨D,m,p⟩ := prescribedAt per hp hl hu wp lw lu lr kt (le_refl 1) wp
  obtain ⟨a,V,J,h⟩ := startShort p hu wp bad tb
  obtain ⟨W,f,r,sz,q⟩ := climb s hu cr one hp.pos h n
  have bound : V.card + J.card ≤ C := by rw [q.count];exact Nat.add_le_add_right q.small _
  exact ⟨W,M*(R*R^n),f,r,V,J,by rw [sz,p.size,kn],
    ⟨q.irr,q.period_eq,q.top,q.cov,q.zero,q.legal,q.sub,
     q.small.trans (Nat.le_add_right _ _),q.count,q.nonlast,q.covers⟩,bound⟩

#print axioms climb
#print axioms shortSplit
end Deletion.GridCover
