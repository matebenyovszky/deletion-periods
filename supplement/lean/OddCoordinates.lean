import OddLabels
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {a n i : ℕ} {S : Finset ℕ} {r s : ℕ → ℤ} {x y : ℤ}

lemma Same.down (h : Same a x y) (le : i ≤ a) : Same i x y :=
  Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 le)) h

lemma topPoint (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (pr : Private (family n a S) r) :
    Unhit S n a r a (r (n*2^a)) ∧
    ∀ m ∈ family n a S, Hits r m (r (n*2^a)) → m = n*2^a := by
  obtain ⟨x,hit,only⟩ := pr _ ((mixed (i:=a) hn odd).mpr (Or.inl rfl))
  have o (m : ℕ) (hm : m ∈ family n a S) (h : Hits r m (r (n*2^a))) : m = n*2^a := by
    have d : m ∣ n*2^a := by rw [← familyPeriod hn odd sub];exact dvd_lcm hm
    exact only m hm ((Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr d) hit).trans h)
  exact ⟨beforeRow hn odd (Or.inr rfl) o,o⟩

lemma pureCoord (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (pr : Private (family n a S) r) (le : i ≤ a) (mem : 2^i ∈ family n a S) :
    Same (i-1) (r (n*2^a)) (r (2^i)) ∧ ¬ Same i (r (n*2^a)) (r (2^i)) := by
  obtain ⟨x,hit,only⟩ := pr _ mem
  have p := topPoint hn odd sub pr
  have eq := (strip hn odd pr le).pin _ _ (p.1.down le) (beforeRow hn odd (Or.inl rfl) only)
  refine ⟨Int.ModEq.trans eq (Same.down (show Same i x (r (2^i)) from hit) (by omega)),?_⟩
  intro same
  have d : n ∣ 2^i := ⟨_,p.2 _ mem same⟩
  exact hn.ne' (((Nat.coprime_two_right.mpr odd).pow_right i).eq_one_of_dvd d)

lemma mixCoord (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (pr : Private (family n a S) r) (mem : i ∈ S) :
    Same (i-1) (r (n*2^a)) (r (n*2^i)) ∧
    (Same i (r (n*2^a)) (r (n*2^i)) ↔ rank S i < n-1) := by
  have lt := mem_range.mp (sub mem)
  have im := (mixed (a:=a) hn odd).mpr (Or.inr mem)
  obtain ⟨z,hz,hit,free⟩ := privateMixed hn odd pr im
  have p := topPoint hn odd sub pr
  have h := strip hn odd pr lt.le
  have b : Same i z (r (n*2^i)) :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ n)) hit
  refine ⟨Int.ModEq.trans (h.pin _ _ (p.1.down lt.le) hz) (b.down (by omega)),?_,?_⟩
  · intro e
    by_contra! hi
    have lab := lateLabel hn odd sub pr (mem_filter.mpr ⟨mem,hi⟩)
    have m := p.2 _ im (hitMixed hn odd (show Hits r (n*2^i) (r (n*2^i)) from Int.ModEq.refl _)
      (Int.ModEq.symm e) lab)
    exact lt.ne ((Nat.pow_right_inj (by decide : 1 < (2:ℕ))).mp
      (Nat.mul_left_cancel (by omega : 0 < n) m))
  · intro low
    have pure : i = 0 ∨ 2^i ∈ family n a S := by
      by_cases z : i = 0
      · exact Or.inl z
      exact Or.inr (mem_union.mpr (Or.inr (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,Or.inr low⟩,rfl⟩)))
    exact Int.ModEq.trans (h.afterPure hn odd pr pure _ _ (p.1.down lt.le) hz
      (p.1 i lt).1 free) b
#print axioms pureCoord
#print axioms mixCoord
end Deletion.Extremal.TwoShapes
