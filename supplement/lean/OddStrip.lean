import OddPath

namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {a n j : ℕ} {S : Finset ℕ} {r : ℕ → ℤ}

structure Strip (S : Finset ℕ) (n a : ℕ) (r : ℕ → ℤ) (j : ℕ) : Prop where
  pin : ∀ x y, Unhit S n a r j x → Unhit S n a r j y → Same (j-1) x y
  labels : ∃ T : Finset ℕ, T.card + min (rank S j) (n-1) ≤ n ∧
    ∀ x, Unhit S n a r j x → tag n x ∈ T

lemma Strip.lastTag (h : Strip S n a r j) (high : n-1 ≤ rank S j)
    (x y : ℤ) (hx : Unhit S n a r j x) (hy : Unhit S n a r j y) :
    tag n x = tag n y := by
  obtain ⟨T,sz,mem⟩ := h.labels
  exact card_le_one_iff.mp (by omega : T.card ≤ 1) (mem x hx) (mem y hy)

lemma Strip.afterPure (h : Strip S n a r j) (hn : 1 < n) (odd : Odd n)
    (pr : Private (family n a S) r) (pure : j = 0 ∨ 2^j ∈ family n a S)
    (x y : ℤ) (hx : Unhit S n a r j x) (hy : Unhit S n a r j y)
    (nx : 2^j ∈ family n a S → ¬ Hits r (2^j) x)
    (ny : 2^j ∈ family n a S → ¬ Hits r (2^j) y) : Same j x y := by
  rcases pure with rfl|pure
  · simp [Same,Int.ModEq]
  obtain ⟨z,hz,only⟩ := pr _ pure
  have before := beforeRow hn odd (Or.inl rfl) only
  exact sameHalf (h.pin z x before hx) (h.pin z y before hy)
    (fun e => nx pure (Int.ModEq.trans (Int.ModEq.symm e) hz))
    (fun e => ny pure (Int.ModEq.trans (Int.ModEq.symm e) hz))

theorem strip (hn : 1 < n) (odd : Odd n) (pr : Private (family n a S) r)
    (le : j ≤ a) : Strip S n a r j := by
  induction j with
  | zero =>
    refine ⟨fun _ _ _ _ => by simp [Same,Int.ModEq],range n,by simp [rank],
      fun x _ => mem_range.mpr (tagLT hn x)⟩
  | succ j ih =>
    have prev := ih (by omega)
    have down {x : ℤ} (h : Unhit S n a r (j+1) x) := h.down (Nat.le_succ j)
    have avoid {x : ℤ} (h : Unhit S n a r (j+1) x) := h j (Nat.lt_succ_self j)
    have pure (v : j ∉ S ∨ rank S j < n-1) : j = 0 ∨ 2^j ∈ family n a S := by
      by_cases z : j = 0
      · exact Or.inl z
      exact Or.inr (mem_union.mpr (Or.inr (mem_image.mpr
        ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,v⟩,rfl⟩)))
    obtain ⟨T,sz,mem⟩ := prev.labels
    by_cases low : j ∉ S ∨ rank S j < n-1
    · have join := prev.afterPure hn odd pr (pure low)
      refine ⟨fun x y hx hy => join x y (down hx) (down hy) (avoid hx).1 (avoid hy).1,?_⟩
      by_cases sj : j ∈ S
      · have row := (mixed (a:=a) hn odd).mpr (Or.inr sj)
        obtain ⟨z,hz,hit,free⟩ := privateMixed hn odd pr row
        have inc : rank S (j+1) ≤ rank S j + 1 := by
          unfold rank
          rw [range_add_one,inter_insert_of_mem sj]
          exact card_insert_le _ _
        have lt := low.resolve_left (not_not.mpr sj)
        refine ⟨T.erase (tag n z),?_,?_⟩
        · rw [card_erase_of_mem (mem z hz)];omega
        · intro x hx
          refine mem_erase.mpr ⟨?_,mem x (down hx)⟩
          intro eq
          exact (avoid hx).2 row (hitMixed hn odd hit
            (join z x hz (down hx) free (avoid hx).1) eq.symm)
      · have eq : rank S (j+1) = rank S j := by
          unfold rank
          rw [range_add_one,inter_insert_of_notMem sj]
        exact ⟨T,eq.symm ▸ sz,fun x hx => mem x (down hx)⟩
    · push Not at low
      have row := (mixed (a:=a) hn odd).mpr (Or.inr low.1)
      obtain ⟨z,hz,hit,_⟩ := privateMixed hn odd pr row
      have sep (x : ℤ) (hx : Unhit S n a r (j+1) x) : ¬ Same j z x := by
        intro e
        exact (avoid hx).2 row (hitMixed hn odd hit e (prev.lastTag low.2 z x hz (down hx)))
      refine ⟨fun x y hx hy => sameHalf (prev.pin z x hz (down hx)) (prev.pin z y hz (down hy))
        (sep x hx) (sep y hy),T,by omega,fun x hx => mem x (down hx)⟩

#print axioms strip
end Deletion.Extremal.TwoShapes
