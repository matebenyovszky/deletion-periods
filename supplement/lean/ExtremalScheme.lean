import ExtremalRank
import Mathlib.Data.Nat.Log
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {n a i j : ℕ} {S : Finset ℕ} {x : ℤ}

def tag (n : ℕ) (x : ℤ) := (x % (n:ℤ)).toNat

lemma tagLT (hn : 1 < n) (x : ℤ) : tag n x < n := by
  have pn := Int.natCast_pos.mpr (by omega : 0 < n)
  have := Int.emod_lt_of_pos x pn
  unfold tag
  omega

lemma tagIff (hn : 1 < n) (hi : i < n) :
    tag n x = i ↔ x ≡ (i:ℤ) [ZMOD (n:ℤ)] := by
  have pn := Int.natCast_pos.mpr (by omega : 0 < n)
  have := Int.emod_nonneg x pn.ne'
  unfold tag Int.ModEq
  rw [Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ i) (by omega : (i:ℤ) < n)]
  omega

lemma crt (odd : Odd n) (i j b : ℕ) :
    ∃ z : ℤ, z ≡ (i:ℤ) [ZMOD (n:ℤ)] ∧ z ≡ (b:ℤ) [ZMOD ((2^j:ℕ):ℤ)] := by
  obtain ⟨z,h,t⟩ := Nat.chineseRemainder ((Nat.coprime_two_right.mpr odd).pow_right j) i b
  exact ⟨z,Int.natCast_modEq_iff.mpr h,Int.natCast_modEq_iff.mpr t⟩

def Active (S : Finset ℕ) (n a j : ℕ) (x : ℤ) :=
  if j = a then tag n x = n-1 ∧ ZeroAt j x
  else if rank S j < n-1 then tag n x = rank S j ∧ ZeroAt j x
  else tag n x = n-1 ∧ Side j x

structure Scheme (S : Finset ℕ) (n a : ℕ) (r : ℕ → ℤ) : Prop where
  pure : ∀ j, 0 < j → ∀ x, Hits r (2^j) x ↔ Side j x
  mix : ∀ j, j ∈ insert a S → ∀ x, Hits r (n*2^j) x ↔ Active S n a j x

theorem scheme (hn : 1 < n) (odd : Odd n) (S : Finset ℕ) (a : ℕ) :
    ∃ r, Scheme S n a r := by
  classical
  let u := fun j => if j = a then n-1 else if rank S j < n-1 then rank S j else n-1
  let v := fun j => if j = a then 0 else if rank S j < n-1 then 0 else 2^(j-1)
  choose w hw using (fun j => crt odd (u j) j (v j))
  let r (m : ℕ) : ℤ := if n ∣ m then w (Nat.log 2 (m/n)) else ((2^(Nat.log 2 m-1):ℕ):ℤ)
  refine ⟨r,?_,?_⟩
  · intro j hj x
    have nd : ¬ n ∣ 2^j := fun d =>
      hn.ne' (((Nat.coprime_two_right.mpr odd).pow_right j).eq_one_of_dvd d)
    unfold Hits r
    rw [if_neg nd,Nat.log_pow (by decide : 1 < (2:ℕ)),sideIff hj]
  · intro j hj x
    unfold Hits r
    rw [if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (by omega : 0 < n),
      Nat.log_pow (by decide : 1 < (2:ℕ)),Nat.cast_mul]
    have eq : x ≡ w j [ZMOD (n:ℤ) * ((2^j:ℕ):ℤ)] ↔
        tag n x = u j ∧ x ≡ (v j:ℤ) [ZMOD ((2^j:ℕ):ℤ)] := by
      have low : u j < n := by unfold u;split_ifs <;> omega
      rw [← Int.modEq_and_modEq_iff_modEq_mul (by simpa using ((Nat.coprime_two_right.mpr odd).pow_right j)),tagIff hn low]
      exact ⟨fun h => ⟨h.1.trans (hw j).1,h.2.trans (hw j).2⟩,
        fun h => ⟨h.1.trans (hw j).1.symm,h.2.trans (hw j).2.symm⟩⟩
    rw [eq]
    by_cases top : j = a
    · simp [u,v,Active,top,ZeroAt]
    by_cases early : rank S j < n-1
    · simp [u,v,Active,top,early,ZeroAt]
    have pos : 0 < j := by
      by_contra! h
      rw [show j = 0 by omega] at early
      simp [rank] at early
      omega
    simp [u,v,Active,top,early,sideIff pos]

lemma mixedMem (h : j ∈ insert a S) : n*2^j ∈ family n a S :=
  mem_union.mpr (Or.inl (mem_image.mpr ⟨j,h,rfl⟩))

lemma sideMem (hj : 0 < j) (le : j ≤ a) (h : j ∉ S ∨ rank S j < n-1) :
    2^j ∈ family n a S :=
  mem_union.mpr (Or.inr (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),hj,h⟩,rfl⟩))

theorem Scheme.cover {r : ℕ → ℤ} (sch : Scheme S n a r) (hn : 1 < n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) : Covers (family n a S) r := by
  intro x
  have lab := tagLT hn x
  have small (lt : tag n x < n-1) (u : ℕ) (h : ZeroAt u x) (le : tag n x < rank S (u+1)) :
      ∃ m ∈ family n a S, Hits r m x := by
    obtain ⟨j,hj,e⟩ := rankExists S (show tag n x < S.card by omega)
    have ja := mem_range.mp (sub hj)
    have ju : j ≤ u := by
      by_contra! no
      have := rankMono S (show u+1 ≤ j by omega)
      omega
    have mem : j ∈ insert a S := mem_insert.mpr (Or.inr hj)
    refine ⟨_,mixedMem mem,(sch.mix j mem x).mpr ?_⟩
    rw [Active,if_neg ja.ne,if_pos (show rank S j < n-1 by omega)]
    exact ⟨e.symm,h.down ju⟩
  rcases sideOrZero x a with zero|⟨j,pos,le,side⟩
  · by_cases eq : tag n x = n-1
    · have h := mem_insert_self a S
      exact ⟨_,mixedMem h,(sch.mix a h x).mpr (by simp only [Active]; exact ⟨eq,zero⟩)⟩
    · apply small (by omega) a zero
      unfold rank
      rw [inter_eq_left.mpr (Subset.trans sub (range_mono (Nat.le_succ a)))]
      omega
  · by_cases ok : j ∉ S ∨ rank S j < n-1
    · exact ⟨_,sideMem pos le ok,(sch.pure j pos x).mpr side⟩
    push Not at ok
    have ja := mem_range.mp (sub ok.1)
    by_cases eq : tag n x = n-1
    · have h : j ∈ insert a S := mem_insert.mpr (Or.inr ok.1)
      refine ⟨_,mixedMem h,(sch.mix j h x).mpr ?_⟩
      rw [Active,if_neg ja.ne,if_neg (not_lt.mpr ok.2)]
      exact ⟨eq,side⟩
    · apply small (by omega) (j-1) side.1
      rw [Nat.sub_add_cancel pos]
      omega

#print axioms Scheme.cover

#print axioms crt
#print axioms scheme
end Deletion.Extremal

