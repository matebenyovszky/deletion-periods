import BinaryCertificate
namespace Deletion.AuditData
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {U T G : Finset ℕ} {a b : ℕ → ℤ} {L p e q : ℕ}

/-- Only the source-side projection remains to be verified if q > 1. -/
def Source (U : Finset ℕ) (a : ℕ → ℤ) (p e q : ℕ) :=
  q = 1 ∨ ∃ H : Finset ℕ, (∀ h ∈ H, Hole U a (h:ℤ)) ∧
    q ≤ (H.image (fun x => x % (p^e))).card

def Ready (U : Finset ℕ) (p e q : ℕ) :=
  ∀ a, ¬ Covers U a → Source U a p e q → Target U a

lemma norm (pos : 0 < L) (x : ℤ) :
    (x%(L:ℤ)).toNat < L ∧ x ≡ ((x%(L:ℤ)).toNat:ℤ) [ZMOD (L:ℤ)] := by
  have lp := Int.natCast_pos.mpr pos
  have nn := Int.emod_nonneg x lp.ne'
  have lt := Int.emod_lt_of_pos x lp
  refine ⟨by omega,?_⟩
  rw [Int.toNat_of_nonneg nn]
  exact (Int.emod_emod _ _).symm

theorem ready (U T G : Finset ℕ) (b : ℕ → ℤ) (L p e q : ℕ)
    (pos : 0 < L) (per : ∀ m ∈ U, m ∣ L)
    (prop : T ⊂ U) (hole : ∀ m ∈ T, (0:ℤ) % m ≠ b m % m)
    (test : ∀ i : Fin L, i.val ∈ G ∨ ∃ m ∈ T, (i.val:ℤ) % m = b m % m)
    (count : G.card = q)
    (rule : q = 1 ∨ Nat.Prime p ∧ p^e ∣ L ∧ ∀ i ∈ G, ∀ j ∈ G, i % (L/p) = j % (L/p)) :
    Ready U p e q := by
  intro a no src
  have tgt : ∀ x : ℤ, Hole T b x → ∃ g ∈ G, x ≡ (g:ℤ) [ZMOD (L:ℤ)] := by
    intro x h
    obtain ⟨lt,eq⟩ := norm pos x
    rcases test ⟨_,lt⟩ with mem|⟨m,hm,hit⟩
    · exact ⟨_,mem,eq⟩
    · exact (h ⟨m,hm,(eq.of_dvd (Int.natCast_dvd_natCast.mpr (per m (prop.1 hm)))).trans hit⟩).elim
  have miss : ¬ Covers T b := by
    intro cov
    obtain ⟨m,hm,h⟩ := cov 0
    exact hole m hm h
  by_cases one : q=1
  · unfold Covers at no
    push Not at no
    obtain ⟨x,hx⟩ := no
    obtain ⟨_,eq⟩ := norm pos x
    refine ⟨T,{(x%(L:ℤ)).toNat},G,b,L,pos.ne',per,prop,?_,tgt,miss,
      Or.inl ⟨singleton_nonempty _,count.trans one⟩⟩
    intro h hh
    rw [mem_singleton] at hh
    subst h
    rintro ⟨m,hm,hit⟩
    exact hx m hm ((eq.of_dvd (Int.natCast_dvd_natCast.mpr (per m hm))).trans hit)
  · obtain ⟨H,hs,sz⟩ := src.resolve_left one
    obtain ⟨prime,dvd,same⟩ := rule.resolve_left one
    exact ⟨T,H,G,b,L,pos.ne',per,prop,hs,tgt,miss,Or.inr
      ⟨p,e,prime,dvd,same,count.le.trans sz⟩⟩

theorem positive (U : Finset ℕ) (a w : ℕ → ℤ) (L : ℕ)
    (pos : 0 < L)
    (test : ∀ i : Fin L, ∃ m ∈ U, m ∣ L ∧ (i.val:ℤ) % m = a m % m)
    (priv : ∀ m ∈ U, w m % m = a m % m ∧ ∀ n ∈ U, w m % n = a n % n → n = m) : MIN U :=
  ⟨a,BinarySizes.finiteCover U a L pos test,fun m hm => ⟨w m,priv m hm⟩⟩

#print axioms ready
#print axioms positive
end Deletion.AuditData
