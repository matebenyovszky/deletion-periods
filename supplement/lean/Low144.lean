import Base144
namespace Deletion.Digit.Tree
open Finset
set_option autoImplicit false
set_option maxHeartbeats 6000000

def L : Finset ℕ := {3,9,6,18,4,12,36}
def H : Finset ℕ := {8,24,72,16,48,144}
def B : Finset ℕ := {3,9,6,18,4,12}
def load (A : Finset ℕ) (a : ℕ → ℤ) (x : ℤ) := ∑ m ∈ A, row 16 9 x a m

theorem lower {D : Finset ℕ} {a : ℕ → ℤ} (cov : Covers D a)
    {A J : Finset ℕ} (al : A ⊆ L) (jh : J ⊆ H) (sub : D ⊆ A ∪ J) (x : ℤ) :
    9 ≤ load A a x + load J a x := by
  have dv : ∀ i ∈ L ∪ H, i ∣ 16*9 := by decide +kernel
  have dis : Disjoint A J := Disjoint.mono al jh (by decide +kernel : Disjoint L H)
  have le := column (e:=16) (w:=9) cov sub (by decide) (by decide)
    (fun m h => dv m ((union_subset_union al jh) h)) x
  rw [sum_union dis] at le
  exact le

theorem load_mono {A J : Finset ℕ} (h : A ⊆ J) (a : ℕ → ℤ) (x : ℤ) :
    load A a x ≤ load J a x := sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

theorem lowForm (a : ℕ → ℤ) (x : ℤ) :
    load B a x = 4 + chip (x%2) (a 6%2) 3 + chip (x%2) (a 18%2) 1 +
      chip (x%4) (a 4%4) 9 + chip (x%4) (a 12%4) 3 := by
  simp [load,B,Finset.sum_insert]
  change chip (x%1) (a 3%1) 3 + (chip (x%1) (a 9%1) 1 +
    (chip (x%2) (a 6%2) 3 + (chip (x%2) (a 18%2) 1 +
    (chip (x%4) (a 4%4) 9 + chip (x%4) (a 12%4) 3)))) = _
  have one (y : ℤ) (k : ℕ) : chip (x%1) (y%1) k = k := by simp [chip]
  simp only [one]
  omega

theorem lowSame (a : ℕ → ℤ) {x y : ℤ} (h : x%4 = y%4) : load B a x = load B a y := by
  rw [lowForm,lowForm,h,show x%2 = y%2 by omega]

/-- Every missing low row can be replaced by a row of modulus 36,
in the sense of upper bounds for the column counts. -/
theorem smaller {m : ℕ} (hm : m ∈ L) (a : ℕ → ℤ) :
    ∃ c : ℕ → ℤ, ∀ x : ℤ, load (L.erase m) a x ≤ load B c x := by
  by_cases eq : m = 36
  · subst m
    rw [show L.erase 36 = B by decide +kernel]
    exact ⟨a,fun _ => le_rfl⟩
  let c (i : ℕ) := if i=m then a 36 else a i
  refine ⟨c,fun x => ?_⟩
  have mb : m ∈ B := by
    rw [show B = L.erase 36 by decide +kernel]
    exact mem_erase.mpr ⟨eq,hm⟩
  have rem : L.erase m = insert 36 (B.erase m) := by
    rw [show B = L.erase 36 by decide +kernel,erase_right_comm,insert_erase
      (mem_erase.mpr ⟨Ne.symm eq,(by decide : 36 ∈ L)⟩)]
  unfold load
  rw [rem,sum_insert (by simp [B]),← add_sum_erase B (row 16 9 x c) mb]
  apply Nat.add_le_add
  · change chip (x%4) (a 36%4) 1 ≤ chip (x%↑(m.gcd 16)) (c m%↑(m.gcd 16))
      (9 / GridCover.period 16 m)
    have h : m.gcd 16 ∣ 4 ∧ 1 ≤ 9 / GridCover.period 16 m := by
      have test : ∀ i ∈ B, i.gcd 16 ∣ 4 ∧ 1 ≤ 9 / GridCover.period 16 i := by decide +kernel
      exact test _ mb
    by_cases same : x%4 = a 36%4
    · have e : x % (↑(m.gcd 16):ℤ) = c m % (↑(m.gcd 16):ℤ) := by
        rw [show c m = a 36 by simp [c]]
        exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr h.1) (show x ≡ a 36 [ZMOD 4] from same)
      unfold chip
      rw [if_pos same,if_pos e]
      exact h.2
    · simp [chip,same]
  · apply sum_le_sum
    intro i hi
    simp [row,c,(mem_erase.mp hi).1]

private theorem table
    (x6 : ℤ) (x6l : 0 ≤ x6) (x6h : x6 < 2)
    (x18 : ℤ) (x18l : 0 ≤ x18) (x18h : x18 < 2)
    (x4 : ℤ) (x4l : 0 ≤ x4) (x4h : x4 < 4)
    (x12 : ℤ) (x12l : 0 ≤ x12) (x12h : x12 < 4)
    (x36 : ℤ) (x36l : 0 ≤ x36) (x36h : x36 < 4)
    (t : ℤ) (tl : 0 ≤ t) (th : t < 4) :
    ∃ u : ℤ, 4 + chip (u%2) x6 3 + chip (u%2) x18 1
      + chip (u%4) x4 9 + chip (u%4) x12 3 + chip (u%4) x36 1 + chip (u%4) t 4 < 9 := by
  have test : ∀ x6 ∈ ({0,1} : Finset ℤ),
      ∀ x18 ∈ ({0,1} : Finset ℤ),
      ∀ x4 ∈ ({0,1,2,3} : Finset ℤ),
      ∀ x12 ∈ ({0,1,2,3} : Finset ℤ),
      ∀ x36 ∈ ({0,1,2,3} : Finset ℤ),
      ∀ t ∈ ({0,1,2,3} : Finset ℤ),
      ∃ u ∈ ({0,1,2,3} : Finset ℤ), 4 + chip (u%2) x6 3 + chip (u%2) x18 1
      + chip (u%4) x4 9 + chip (u%4) x12 3 + chip (u%4) x36 1 + chip (u%4) t 4 < 9 := by decide +kernel
  obtain ⟨u,_,h⟩ := test x6 (by simp only [mem_insert,mem_singleton]; omega)
    x18 (by simp only [mem_insert,mem_singleton]; omega)
    x4 (by simp only [mem_insert,mem_singleton]; omega)
    x12 (by simp only [mem_insert,mem_singleton]; omega)
    x36 (by simp only [mem_insert,mem_singleton]; omega) t (by simp only [mem_insert,mem_singleton]; omega)
  exact ⟨u,h⟩


theorem lowPair (a : ℕ → ℤ) (p q : ℤ) :
    ∃ u : ℤ, load B a u + chip (u%4) (p%4) 4 + chip (u%4) (q%4) 1 < 9 := by
  obtain ⟨u,h⟩ := table (a 6%2) (by omega) (by omega) (a 18%2) (by omega) (by omega)
    (a 4%4) (by omega) (by omega) (a 12%4) (by omega) (by omega)
    (q%4) (by omega) (by omega) (p%4) (by omega) (by omega)
  exact ⟨u,by rw [lowForm];omega⟩

theorem lowSingle (a : ℕ → ℤ) (p : ℤ) :
    ∃ u : ℤ, u%4 ≠ p%4 ∧ load B a u < 9 := by
  have hole : ∃ u : ℤ, u%4 ≠ p%4 ∧ u%4 ≠ a 4%4 ∧ u%4 ≠ a 12%4 := by
    by_contra! h
    have a0 := h 0
    have a1 := h 1
    have a2 := h 2
    have a3 := h 3
    omega
  obtain ⟨u,hp,h4,h12⟩ := hole
  refine ⟨u,hp,?_⟩
  rw [lowForm]
  simp only [chip,if_neg h4,if_neg h12]
  split_ifs <;> omega

#print axioms lower
#print axioms smaller
#print axioms lowPair
#print axioms lowSingle
end Deletion.Digit.Tree
