import Column
namespace Deletion.Digit
set_option autoImplicit false
open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private theorem low72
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

theorem needTwo72 {D : Finset ℕ} (sub : D ⊆ divisors 72) (mi : MIN D) : 2 ∈ D := by
  by_contra no
  obtain ⟨a,cov,_⟩ := mi
  let A : Finset ℕ := {3,9,6,18,4,12,36,8,24,72}
  have incl : D ⊆ A := by
    rw [show A = (divisors 72).erase 2 by unfold A;decide +kernel]
    exact fun m hm => mem_erase.mpr ⟨fun h => no (h ▸ hm),sub hm⟩
  obtain ⟨t,ht,ht2,lift⟩ := liftColumn a
  obtain ⟨u,h⟩ := low72 (a 6 % 2) (by omega) (by omega)
    (a 18 % 2) (by omega) (by omega)
    (a 4 % 4) (by omega) (by omega)
    (a 12 % 4) (by omega) (by omega)
    (a 36 % 4) (by omega) (by omega) t ht ht2
  obtain ⟨b,hb,hb8⟩ := lift u
  have le := column (e:=8) (w:=9) cov incl (by decide) (by decide) (by unfold A; decide +kernel) b
  simp [A,Finset.sum_insert] at le
  change 9 ≤ chip (b%1) (a 3%1) 3 +
    (chip (b%1) (a 9%1) 1 +
    (chip (b%2) (a 6%2) 3 +
    (chip (b%2) (a 18%2) 1 +
    (chip (b%4) (a 4%4) 9 +
    (chip (b%4) (a 12%4) 3 +
    (chip (b%4) (a 36%4) 1 +
    (chip (b%8) (a 8%8) 9 +
    (chip (b%8) (a 24%8) 3 +
    (chip (b%8) (a 72%8) 1))))))))) at le
  have one (x : ℤ) (k : ℕ) : chip (b%1) (x%1) k = k := by simp [chip]
  simp only [one] at le
  have hb2 : b%2 = u%2 := by omega
  rw [hb,hb2] at le
  change chip (b%8) (a 8%8) 9 + chip (b%8) (a 24%8) 3 +
    chip (b%8) (a 72%8) 1 ≤ chip (u%4) t 4 at hb8
  omega

#print axioms needTwo72

private theorem low108
    (x6 : ℤ) (x6l : 0 ≤ x6) (x6h : x6 < 2)
    (x18 : ℤ) (x18l : 0 ≤ x18) (x18h : x18 < 2)
    (x54 : ℤ) (x54l : 0 ≤ x54) (x54h : x54 < 2)
    (x4 : ℤ) (x4l : 0 ≤ x4) (x4h : x4 < 4)
    (x12 : ℤ) (x12l : 0 ≤ x12) (x12h : x12 < 4)
    (x36 : ℤ) (x36l : 0 ≤ x36) (x36h : x36 < 4)
    (x108 : ℤ) (x108l : 0 ≤ x108) (x108h : x108 < 4) :
    ∃ u : ℤ, 13 + chip (u%2) x6 9 + chip (u%2) x18 3 + chip (u%2) x54 1
      + chip (u%4) x4 27 + chip (u%4) x12 9 + chip (u%4) x36 3 + chip (u%4) x108 1 < 27 := by
  have test : ∀ x6 ∈ ({0,1} : Finset ℤ),
      ∀ x18 ∈ ({0,1} : Finset ℤ),
      ∀ x54 ∈ ({0,1} : Finset ℤ),
      ∀ x4 ∈ ({0,1,2,3} : Finset ℤ),
      ∀ x12 ∈ ({0,1,2,3} : Finset ℤ),
      ∀ x36 ∈ ({0,1,2,3} : Finset ℤ),
      ∀ x108 ∈ ({0,1,2,3} : Finset ℤ),
      ∃ u ∈ ({0,1,2,3} : Finset ℤ), 13 + chip (u%2) x6 9 + chip (u%2) x18 3 + chip (u%2) x54 1
      + chip (u%4) x4 27 + chip (u%4) x12 9 + chip (u%4) x36 3 + chip (u%4) x108 1 < 27 := by decide +kernel
  obtain ⟨u,_,h⟩ := test x6 (by simp only [mem_insert,mem_singleton]; omega)
    x18 (by simp only [mem_insert,mem_singleton]; omega)
    x54 (by simp only [mem_insert,mem_singleton]; omega)
    x4 (by simp only [mem_insert,mem_singleton]; omega)
    x12 (by simp only [mem_insert,mem_singleton]; omega)
    x36 (by simp only [mem_insert,mem_singleton]; omega)
    x108 (by simp only [mem_insert,mem_singleton]; omega)
  exact ⟨u,h⟩

theorem needTwo108 {D : Finset ℕ} (sub : D ⊆ divisors 108) (mi : MIN D) : 2 ∈ D := by
  by_contra no
  obtain ⟨a,cov,_⟩ := mi
  let A : Finset ℕ := {3,9,27,6,18,54,4,12,36,108}
  have incl : D ⊆ A := by
    rw [show A = (divisors 108).erase 2 by unfold A;decide +kernel]
    exact fun m hm => mem_erase.mpr ⟨fun h => no (h ▸ hm),sub hm⟩

  obtain ⟨u,h⟩ := low108 (a 6 % 2) (by omega) (by omega)
    (a 18 % 2) (by omega) (by omega)
    (a 54 % 2) (by omega) (by omega)
    (a 4 % 4) (by omega) (by omega)
    (a 12 % 4) (by omega) (by omega)
    (a 36 % 4) (by omega) (by omega)
    (a 108 % 4) (by omega) (by omega)
  let b := u
  have le := column (e:=4) (w:=27) cov incl (by decide) (by decide) (by unfold A; decide +kernel) b
  simp [A,Finset.sum_insert] at le
  change 27 ≤ chip (b%1) (a 3%1) 9 +
    (chip (b%1) (a 9%1) 3 +
    (chip (b%1) (a 27%1) 1 +
    (chip (b%2) (a 6%2) 9 +
    (chip (b%2) (a 18%2) 3 +
    (chip (b%2) (a 54%2) 1 +
    (chip (b%4) (a 4%4) 27 +
    (chip (b%4) (a 12%4) 9 +
    (chip (b%4) (a 36%4) 3 +
    (chip (b%4) (a 108%4) 1))))))))) at le
  have one (x : ℤ) (k : ℕ) : chip (b%1) (x%1) k = k := by simp [chip]
  simp only [one] at le
  unfold b at le
  omega

#print axioms needTwo108

end Deletion.Digit
