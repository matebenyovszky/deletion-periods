import PeriodBound
import Five

namespace Deletion
set_option autoImplicit false
open Finset

theorem join23 {x y : ℤ} (h : x ≡ y [ZMOD 2]) (j : x ≡ y [ZMOD 3]) :
    x ≡ y [ZMOD 6] :=
  (Int.modEq_and_modEq_iff_modEq_mul (m:=2) (n:=3) (by decide)).mp ⟨h,j⟩

theorem twoAvoid {x y z : ℤ} (a : ¬ x ≡ z [ZMOD 2]) (b : ¬ y ≡ z [ZMOD 2]) :
    x ≡ y [ZMOD 2] := by
  unfold Int.ModEq at *
  omega

theorem threeAvoid {x y z t : ℤ} (a : ¬ x ≡ z [ZMOD 3]) (b : ¬ y ≡ z [ZMOD 3])
    (c : ¬ t ≡ z [ZMOD 3]) (d : ¬ x ≡ t [ZMOD 3]) (e : ¬ y ≡ t [ZMOD 3]) :
    x ≡ y [ZMOD 3] := by
  unfold Int.ModEq at *
  omega

/-- In a minimal display containing 2,3,6, all points outside these
three rows agree modulo six. A private point of the 6-row rules out
a redundant choice of its residue. -/
theorem oneClass {D : Finset ℕ} {a : ℕ → ℤ} (ma : Minimal D a)
    (h2 : 2 ∈ D) (h3 : 3 ∈ D) (h6 : 6 ∈ D)
    {x y : ℤ} (x2 : ¬ Hits a 2 x) (x3 : ¬ Hits a 3 x) (x6 : ¬ Hits a 6 x)
    (y2 : ¬ Hits a 2 y) (y3 : ¬ Hits a 3 y) (y6 : ¬ Hits a 6 y) :
    x ≡ y [ZMOD 6] := by
  obtain ⟨z,z6,priv⟩ := ma.2 6 h6
  have z2 : ¬ Hits a 2 z := fun h => (by decide : (2:ℕ) ≠ 6) (priv _ h2 h)
  have z3 : ¬ Hits a 3 z := fun h => (by decide : (3:ℕ) ≠ 6) (priv _ h3 h)
  have xz : ¬ x ≡ z [ZMOD 3] := fun c => x6 ((join23 (twoAvoid x2 z2) c).trans z6)
  have yz : ¬ y ≡ z [ZMOD 3] := fun c => y6 ((join23 (twoAvoid y2 z2) c).trans z6)
  exact join23 (twoAvoid x2 y2) (threeAvoid x3 y3 z3 xz yz)

/-- Five.D cannot be a proper subset of any MIN family. No bound on
the period, family size, or the additional modulus is required. -/
theorem fiveObstruction {D : Finset ℕ} (mi : MIN D) (sub : Five.D ⊆ D) :
    D = Five.D := by
  obtain ⟨a,ma⟩ := mi
  have h2 := sub (by decide : 2 ∈ Five.D)
  have h3 := sub (by decide : 3 ∈ Five.D)
  have h4 := sub (by decide : 4 ∈ Five.D)
  have h6 := sub (by decide : 6 ∈ Five.D)
  have h12 := sub (by decide : 12 ∈ Five.D)
  refine Subset.antisymm ?_ sub
  intro m hm
  by_contra mn
  obtain ⟨x,hit,only⟩ := ma.2 m hm
  obtain ⟨y,hy,py⟩ := ma.2 4 h4
  obtain ⟨z,hz,pz⟩ := ma.2 12 h12
  have skip (n : ℕ) (hn : n ∈ Five.D) : ¬ Hits a n x :=
    fun h => mn ((only n (sub hn) h) ▸ hn)
  have sx := skip 2 (by decide)
  have tx := skip 3 (by decide)
  have ux := skip 6 (by decide)
  have xy := oneClass ma h2 h3 h6 sx tx ux
    (fun h => (by decide : (2:ℕ) ≠ 4) (py _ h2 h))
    (fun h => (by decide : (3:ℕ) ≠ 4) (py _ h3 h))
    (fun h => (by decide : (6:ℕ) ≠ 4) (py _ h6 h))
  have xz := oneClass ma h2 h3 h6 sx tx ux
    (fun h => (by decide : (2:ℕ) ≠ 12) (pz _ h2 h))
    (fun h => (by decide : (3:ℕ) ≠ 12) (pz _ h3 h))
    (fun h => (by decide : (6:ℕ) ≠ 12) (pz _ h6 h))
  have x4 := skip 4 (by decide)
  have x12 := skip 12 (by decide)
  have z4 : ¬ Hits a 4 z := fun h => (by decide : (4:ℕ) ≠ 12) (pz _ h4 h)
  have xyn : ¬ x ≡ y [ZMOD 4] := fun c => x4 (c.trans hy)
  have zyn : ¬ z ≡ y [ZMOD 4] := fun c => z4 (c.trans hy)
  have xy2 : x ≡ y [ZMOD 2] := xy.of_dvd (by decide)
  have zy2 : z ≡ y [ZMOD 2] := (xz.symm.trans xy).of_dvd (by decide)
  have xz4 : x ≡ z [ZMOD 4] := by
    have alt (p q : ℤ) (same : p ≡ q [ZMOD 2]) (dif : ¬ p ≡ q [ZMOD 4]) :
        p ≡ q+2 [ZMOD 4] := by
      rw [Int.modEq_iff_dvd] at same dif ⊢
      omega
    exact (alt _ _ xy2 xyn).trans (alt _ _ zy2 zyn).symm
  have xz3 : x ≡ z [ZMOD 3] := xz.of_dvd (by decide)
  have xz12 : x ≡ z [ZMOD 12] :=
    (Int.modEq_and_modEq_iff_modEq_mul (m:=4) (n:=3) (by decide)).mp ⟨xz4,xz3⟩
  exact x12 (xz12.trans hz)

#print axioms oneClass
#print axioms fiveObstruction
end Deletion
