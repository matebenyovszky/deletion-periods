import BinarySlice

namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

def core : Finset ℕ := {2,3,6,12}
def Private (D : Finset ℕ) (a : ℕ → ℤ) (m : ℕ) (x : ℤ) :=
  Hits a m x ∧ ∀ n ∈ D, Hits a n x → n = m
variable {D T : Finset ℕ} {a c : ℕ → ℤ} {m n E b s : ℕ} {x y : ℤ}

lemma witness (irr : IRR D) (cov : Covers D a) (hm : m ∈ D) :
    ∃ x, Private D a m x := by
  obtain ⟨V,sub,mi⟩ := extractMinimal cov
  have eq := irr.eq sub ⟨a,mi⟩
  subst V
  exact mi.2 m hm

lemma Private.avoid (h : Private D a m x) (sub : core ⊆ D) (hn : n ∈ core) (ne : n ≠ m) :
    x % n ≠ a n % n := fun z => ne (h.2 _ (sub hn) z)

lemma Private.force (h : Private D a m x) (sub : T ⊆ D) (cov : Covers T a) : m ∈ T := by
  obtain ⟨n,hn,hit⟩ := cov x
  exact h.2 n (sub hn) hit ▸ hn

lemma eqSix (p : x%2 = y%2) (q : x%3 = y%3) : x%6 = y%6 := by omega
lemma eqTwelve (p : x%4 = y%4) (q : x%3 = y%3) : x%12 = y%12 := by omega

/-- At the parity missed by row 2 the rows 3 and 6 already consume
two different ternary labels. -/
lemma third (sub : core ⊆ D) {u : ℤ} (priv : Private D a 6 u)
    (hx : x%2 ≠ a 2%2) (hy : y%2 ≠ a 2%2)
    (px : x%3 ≠ a 3%3) (py : y%3 ≠ a 3%3)
    (qx : x%6 ≠ a 6%6) (qy : y%6 ≠ a 6%6) : x%3 = y%3 := by
  have h2 : u%2 ≠ a 2%2 := priv.avoid sub (n:=2) (by decide) (by decide)
  have h3 : u%3 ≠ a 3%3 := priv.avoid sub (n:=3) (by decide) (by decide)
  have h6 : u%6 = a 6%6 := priv.1
  have t1 : x%3 ≠ u%3 := fun e => qx ((eqSix (by omega) e).trans h6)
  have t2 : y%3 ≠ u%3 := fun e => qy ((eqSix (by omega) e).trans h6)
  omega

/-- Every extra row has all its private points on the same residue
modulo 12. This also records the opposite binary child at row 12. -/
lemma common (sub : core ⊆ D) (irr : IRR D) (cov : Covers D a) (miss : m ∉ core)
    (priv : Private D a m x) :
    x%3 = a 12%3 ∧ x%4 ≠ a 12%4 ∧ x%2 = a 12%2 ∧ x%2 ≠ a 2%2 := by
  obtain ⟨u,hu⟩ := witness irr cov (sub (show 6 ∈ core by decide))
  obtain ⟨v,hv⟩ := witness irr cov (sub (show 12 ∈ core by decide))
  have a2 : x%2 ≠ a 2%2 := priv.avoid sub (n:=2) (by decide) (by rintro rfl; exact miss (by decide))
  have a3 : x%3 ≠ a 3%3 := priv.avoid sub (n:=3) (by decide) (by rintro rfl; exact miss (by decide))
  have a6 : x%6 ≠ a 6%6 := priv.avoid sub (n:=6) (by decide) (by rintro rfl; exact miss (by decide))
  have a12 : x%12 ≠ a 12%12 := priv.avoid sub (n:=12) (by decide) (by rintro rfl; exact miss (by decide))
  have v2 : v%2 ≠ a 2%2 := hv.avoid sub (n:=2) (by decide) (by decide)
  have v3 : v%3 ≠ a 3%3 := hv.avoid sub (n:=3) (by decide) (by decide)
  have v6 : v%6 ≠ a 6%6 := hv.avoid sub (n:=6) (by decide) (by decide)
  have ve : v%12 = a 12%12 := hv.1
  have tri := third sub hu a2 v2 a3 v3 a6 v6
  have eq : x%3 = a 12%3 := by omega
  exact ⟨eq,fun f => a12 (eqTwelve f eq),by omega,a2⟩

lemma commonTwelve (sub : core ⊆ D) (irr : IRR D) (cov : Covers D a)
    (mx : m ∉ core) (my : n ∉ core) (px : Private D a m x) (py : Private D a n y) :
    x%12 = y%12 := by
  obtain ⟨x3,x4,x2,_⟩ := common sub irr cov mx px
  obtain ⟨y3,y4,y2,_⟩ := common sub irr cov my py
  exact eqTwelve (by omega) (x3.trans y3.symm)

#print axioms witness
#print axioms third
#print axioms common
#print axioms commonTwelve
end Deletion.BinarySizes
