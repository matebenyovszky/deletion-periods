import OddScaling
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {n a u v : ℕ} {S D : Finset ℕ} {r s b : ℕ → ℤ}

lemma Translates.reverse (h : Translates D r s) : Translates D s r := by
  have self : Translates D s s := ⟨0,fun _ _ => by simp [Hits,Int.ModEq]⟩
  exact self.join h

lemma Translates.chain (h : Translates D r s) (k : Translates D s b) : Translates D r b :=
  h.join k.reverse

lemma multiplierUnique (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) (cr : Covers (family n a S) r)
    (h : Translates (family n a S) (scale u r) (scale v r)) : u ≡ v [MOD n] := by
  have all := (permutation hn odd sub many (coverPrivate hn odd sub many cr)).2
  obtain ⟨t,h⟩ := h
  have forced (l : ℕ) (hl : l < n) :
      (u:ℤ)*(l:ℤ) + t ≡ (v:ℤ)*(l:ℤ) [ZMOD (n:ℤ)] := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp (show l ∈ (indices n a S).image (label n r) by
      rw [all];exact mem_range.mpr hl)
    have mem : n*2^i ∈ family n a S :=
      (mixed hn odd).mpr ((mem_insert.mp hi).imp_right (fun w => (mem_sdiff.mp w).1))
    have tagEq := (tagIff hn hl).mp eq
    have same := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right n (2^i))) (h _ mem)
    exact ((tagEq.symm.mul_left (u:ℤ)).add_right t).trans
      (same.trans (tagEq.mul_left (v:ℤ)))
  have z : t ≡ 0 [ZMOD (n:ℤ)] := by simpa using forced 0 (by omega)
  have f : (u:ℤ) + t ≡ (v:ℤ) [ZMOD (n:ℤ)] := by simpa using forced 1 hn
  apply Int.natCast_modEq_iff.mp
  simpa using (z.symm.add_left (u:ℤ)).trans f

lemma unitLift (odd : Odd n) (a i : ℕ) (hi : n.Coprime i) :
    ∃ u, (n*2^a).Coprime u ∧ u ≡ i [MOD n] := by
  by_cases o : Odd i
  · exact ⟨i,hi.mul_left ((Nat.coprime_two_left.mpr o).pow_left a),Nat.ModEq.refl _⟩
  have oi : Odd (i+n) := by
    obtain ⟨k,hk⟩ := odd
    have ev := Nat.not_odd_iff_even.mp o
    obtain ⟨j,hj⟩ := ev
    exact ⟨j+k,by omega⟩
  refine ⟨i+n,(Nat.coprime_add_self_right.mpr hi).mul_left
    ((Nat.coprime_two_left.mpr oi).pow_left a),?_⟩
  exact Nat.add_mod_right i n

lemma unitReduce (hu : (n*2^a).Coprime u) : n.Coprime (u%n) := by
  have h := hu.of_dvd_left (dvd_mul_right _ _)
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec]
  exact h

#print axioms multiplierUnique
#print axioms unitLift
#print axioms unitReduce
end Deletion.Extremal.TwoShapes

