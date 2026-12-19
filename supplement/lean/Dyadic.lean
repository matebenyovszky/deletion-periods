import GridCover

namespace Deletion
set_option autoImplicit false
open Finset

private theorem otherHalf {n x y z : ℤ} (hx : z ≡ x [ZMOD n]) (hy : z ≡ y [ZMOD n])
    (nx : ¬ z ≡ x [ZMOD n*2]) (ny : ¬ z ≡ y [ZMOD n*2]) :
    x ≡ y [ZMOD n*2] := by
  obtain ⟨i,hi⟩ := hx.dvd
  obtain ⟨j,hj⟩ := hy.dvd
  have oi : ¬ 2 ∣ i := fun h =>
    nx (Int.modEq_iff_dvd.mpr (hi ▸ (mul_dvd_mul_left n h) : n*2 ∣ x-z))
  have oj : ¬ 2 ∣ j := fun h =>
    ny (Int.modEq_iff_dvd.mpr (hj ▸ (mul_dvd_mul_left n h) : n*2 ∣ y-z))
  rw [Int.modEq_iff_dvd,show y-x = (y-z)-(x-z) by omega,hj,hi,← Int.mul_sub]
  exact mul_dvd_mul_left n (by omega : 2 ∣ j-i)

private def Pinned (D S : Finset ℕ) (b : ℕ → ℤ) (n : ℕ) : Prop :=
  ∀ i ∈ D \ S, ∀ j ∈ D \ S, b i ≡ b j [ZMOD (n:ℤ)]

private theorem pin {D S : Finset ℕ} {n : ℕ} {a b : ℕ → ℤ}
    (priv : ∀ i ∈ D, Hits a i (b i) ∧ ∀ j ∈ D, Hits a j (b i) → j = i)
    (last : Pinned D S b n) (hd : n*2 ∈ D \ S) :
    Pinned D (insert (n*2) S) b (n*2) := by
  have aux : ∀ i ∈ D \ insert (n*2) S, b (n*2) ≡ b i [ZMOD (n:ℤ)] ∧
      ¬ b (n*2) ≡ b i [ZMOD (n:ℤ)*2] := by
    intro i hi
    obtain ⟨h,hh⟩ := mem_sdiff.mp hi
    refine ⟨last _ hd _ (mem_sdiff.mpr ⟨h,fun he => hh (mem_insert_of_mem he)⟩),?_⟩
    intro eq
    have d := (mem_sdiff.mp hd).1
    have ne : n*2 ≠ i := fun e => hh (e ▸ mem_insert_self _ _)
    apply ne
    apply (priv _ h).2 _ d
    have eq' : b (n*2) ≡ b i [ZMOD ((↑(n*2 : ℕ)):ℤ)] := by simpa using eq
    exact eq'.symm.trans (priv _ d).1
  intro i hi j hj
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact otherHalf (aux _ hi).1 (aux _ hj).1 (aux _ hi).2 (aux _ hj).2

theorem dyadic16 {D : Finset ℕ} (mi : MIN D)
    (sub : ({2,4,8,16} : Finset ℕ) ⊆ D) (dv : ∀ m ∈ D, m ∣ 48) : D.card ≤ 7 := by
  classical
  obtain ⟨a,_,priv⟩ := mi
  let b (m : ℕ) := if h : m ∈ D then (priv m h).choose else 0
  have pr : ∀ i ∈ D, Hits a i (b i) ∧ ∀ j ∈ D, Hits a j (b i) → j = i := by
    intro i hi
    unfold b
    rw [dif_pos hi]
    exact (priv i hi).choose_spec
  have one : Pinned D ∅ b 1 := by intro i hi j hj; simp [Int.ModEq]
  have two := pin pr one (mem_sdiff.mpr ⟨sub (by decide),by decide⟩)
  have four := pin pr two (mem_sdiff.mpr ⟨sub (by decide),by decide⟩)
  have eight := pin pr four (mem_sdiff.mpr ⟨sub (by decide),by decide⟩)
  have last := pin pr eight (mem_sdiff.mpr ⟨sub (by decide),by decide⟩)
  let S : Finset ℕ := {16,8,4,2}
  have hs : S = {2,4,8,16} := by decide
  have sub' : S ⊆ D := hs ▸ sub
  have cnt : (D \ S).card ≤ (range 3).card := by
    apply card_le_card_of_injOn (fun i => (b i % 3).toNat)
    · intro i hi
      apply mem_range.mpr
      change (b i % 3).toNat < 3
      omega
    · intro i hi j hj he
      change (b i % 3).toNat = (b j % 3).toNat at he
      have h3 : b i ≡ b j [ZMOD 3] := by unfold Int.ModEq; omega
      have h16 : b i ≡ b j [ZMOD 16] := last i hi j hj
      have full : b i ≡ b j [ZMOD (16:ℤ)*3] :=
        (Int.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨h16,h3⟩
      have ii := (mem_sdiff.mp hi).1
      have jj := (mem_sdiff.mp hj).1
      have e : b i ≡ b j [ZMOD (i:ℤ)] :=
        Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dv i ii) : (i:ℤ) ∣ (↑(48:ℕ):ℤ)) full
      exact (pr j jj).2 i ii (e.symm.trans (pr i ii).1)
  rw [card_sdiff_of_subset sub',card_range,show S.card = 4 by decide] at cnt
  omega

#print axioms dyadic16
end Deletion
