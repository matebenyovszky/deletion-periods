import AuditDeny
namespace Deletion.AuditData
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
def bits (N h : ℕ) := (range N).filter fun i => h.testBit i
def Bounded (N h : ℕ) := ∀ i, h.testBit i = true → i < N
def pop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, h => if h = 0 then 0 else pop k (h &&& (h-1)) + 1

lemma popLower (N h k : ℕ) (bd : Bounded N h) : pop k h ≤ (bits N h).card := by
  induction k generalizing h with
  | zero => simp [pop]
  | succ k ih =>
    by_cases hz : h = 0
    · simp [pop,hz]
    rw [pop,if_neg hz]
    let y := h &&& (h-1)
    have sub (i : ℕ) (b : y.testBit i = true) : h.testBit i = true := by
      exact (Bool.and_eq_true _ _ |>.mp ((Nat.testBit_and ..) ▸ b)).1
    have ss : bits N y ⊂ bits N h := by
      constructor
      · intro i hi
        obtain ⟨le,t⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨le,sub i t⟩
      · intro rev
        have eq : h = y := by
          apply Nat.eq_of_testBit_eq
          intro i
          by_cases b : h.testBit i = true
          · exact b.trans (mem_filter.mp (rev (mem_filter.mpr ⟨mem_range.mpr (bd i b),b⟩))).2.symm
          · cases t : y.testBit i with
            | true => exact (b (sub i t)).elim
            | false => simpa using b
        have le : y ≤ h-1 := Nat.and_le_right
        omega
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih y (fun i t => bd i (sub i t)))
      (card_lt_card ss))

def budget (N : ℕ) (ms : List ℕ) : ℕ := (ms.map (N / ·)).sum
def Fits (N : ℕ) (a : ℕ → ℤ) (ms : List ℕ) (h : ℕ) :=
  ∀ i < N, h.testBit i = true → ∃ m ∈ ms, Hits a m (i:ℤ)

lemma fitBound (N : ℕ) (a : ℕ → ℤ) (ms : List ℕ) (h : ℕ)
    (ok : ∀ m ∈ ms, Valid N m) (cov : Fits N a ms h) :
    (bits N h).card ≤ budget N ms := by
  induction ms generalizing h with
  | nil =>
    have e : bits N h = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨lt,b⟩ := mem_filter.mp hi
      obtain ⟨d,hd,_⟩ := cov i (mem_range.mp lt) b
      exact List.not_mem_nil hd
    simp [e]
  | cons m ms ih =>
    have vm := ok m List.mem_cons_self
    let r := (a m % (m:ℤ)).toNat
    obtain ⟨lt,eq⟩ := norm vm.1 (a m)
    let v := mask N m r
    have row : (bits N v).card ≤ N/m := by
      rw [← card_range (N/m)]
      apply card_le_card_of_injOn (fun i => i/m)
      · intro i hi
        apply mem_range.mpr
        exact (Nat.div_lt_iff_lt_mul vm.1).mpr
          (by rw [Nat.div_mul_cancel vm.2.1]; exact mem_range.mp (mem_filter.mp hi).1)
      · have val (i : ℕ) (hi : i ∈ bits N v) : i % m = r := by
          obtain ⟨le,b⟩ := mem_filter.mp hi
          have rel := Int.natCast_modEq_iff.mp ((bitMask vm (mem_range.mp le) lt).mp b)
          exact Eq.trans rel (Nat.mod_eq_of_lt lt)
        intro i hi j hj same
        have x := Nat.mod_add_div i m
        rw [val i hi,show i / m = j / m from same] at x
        have y := Nat.mod_add_div j m
        rw [val j hj] at y
        exact x.symm.trans y
    have left : Fits N a ms (cut h v) := by
      intro i hi hb
      obtain ⟨b,abs⟩ := (bitCut ..).mp hb
      obtain ⟨d,hd,hit⟩ := cov i hi b
      rcases List.mem_cons.mp hd with rfl|hd
      · exact (abs ((bitMask vm hi lt).mpr (Int.ModEq.trans hit eq))).elim
      exact ⟨d,hd,hit⟩
    have sub : bits N h ⊆ bits N v ∪ bits N (cut h v) := by
      intro i hi
      obtain ⟨le,t⟩ := mem_filter.mp hi
      by_cases yes : v.testBit i = true
      · exact mem_union_left _ (mem_filter.mpr ⟨le,yes⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨le,(bitCut ..).mpr ⟨t,yes⟩⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add row (ih _ (fun d hd => ok d (List.mem_cons_of_mem _ hd)) left)))

#print axioms popLower
#print axioms fitBound
end Deletion.AuditData
