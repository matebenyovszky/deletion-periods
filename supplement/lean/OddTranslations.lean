import OddAssignments
import Search
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {D : Finset ℕ} {R : Finset (ℕ → ℤ)} {N : ℕ}

def Translates (D : Finset ℕ) (r s : ℕ → ℤ) :=
  ∃ t : ℤ, Match D (fun m => r m + t) s

def fibre (R : Finset (ℕ → ℤ)) (N i : ℕ) :=
  R.filter (fun r => tag N (r N) = i)

lemma moveFibre (big : 1 < N) (top : N ∈ D)
    (rep : Representatives D (Match D) R)
    {i j : ℕ} (hi : i < N) (hj : j < N) :
    (fibre R N i).card ≤ (fibre R N j).card := by
  classical
  let t : ℤ := (j:ℤ)-i
  have moveOne (r : ℕ → ℤ) (hr : r ∈ fibre R N i) :
      ∃ s ∈ fibre R N j, Match D (fun m => r m + t) s := by
    obtain ⟨mem,lab⟩ := mem_filter.mp hr
    obtain ⟨s,hs,h⟩ := rep.2.2 _ (shiftCover (rep.1 _ mem).1 t)
    refine ⟨s,mem_filter.mpr ⟨hs,(tagIff big hj).mpr ?_⟩,h⟩
    have e := Int.ModEq.add_right t ((tagIff big hi).mp lab)
    rw [show (i:ℤ)+t = j by unfold t;omega] at e
    exact Int.ModEq.trans (Int.ModEq.symm (h _ top)) e
  choose! f hf eq using moveOne
  apply card_le_card_of_injOn f hf
  intro r hr s hs same
  apply rep.2.1 r (mem_filter.mp hr).1 s (mem_filter.mp hs).1
  intro m hm
  have a := eq r hr m hm
  have b := eq s hs m hm
  unfold Hits at a b
  rw [same] at a
  exact Int.ModEq.add_right_cancel' t (a.trans b.symm)

theorem origin (big : 1 < N) (top : N ∈ D) (per : ∀ m ∈ D, m ∣ N)
    (rep : Representatives D (Match D) R) :
    R.card = N * (fibre R N 0).card ∧ Representatives D (Translates D) (fibre R N 0) := by
  have z : 0 < N := by omega
  constructor
  · have all : ∀ r ∈ R, tag N (r N) ∈ range N := fun r _ => mem_range.mpr (tagLT big _)
    have sum : R.card = ∑ i ∈ range N, (fibre R N i).card :=
      card_eq_sum_card_fiberwise (s:=R) (t:=range N) (f:=fun r : ℕ → ℤ => tag N (r N)) (fun {r} hr => all r hr)
    rw [sum]
    calc
      _ = ∑ _i ∈ range N, (fibre R N 0).card := by
        apply sum_congr rfl
        intro i hi
        exact le_antisymm (moveFibre big top rep (mem_range.mp hi) z)
          (moveFibre big top rep z (mem_range.mp hi))
      _ = _ := by rw [sum_const,card_range,smul_eq_mul]
  refine ⟨fun _ h => rep.1 _ (mem_filter.mp h).1,?_,?_⟩
  · rintro r hr s hs ⟨t,mt⟩
    obtain ⟨rr,ir⟩ := mem_filter.mp hr
    obtain ⟨ss,is⟩ := mem_filter.mp hs
    have b := ((tagIff big z).mp is).trans ((tagIff big z).mp ir).symm
    have zero := Int.ModEq.trans (mt _ top) b
    have tz : t ≡ 0 [ZMOD (N:ℤ)] :=
      Int.ModEq.add_left_cancel' (r N) (by rwa [add_zero])
    apply rep.2.1 r rr s ss
    intro m hm
    have e := Int.ModEq.add_left (r m)
      (tz.of_dvd (Int.natCast_dvd_natCast.mpr (per m hm)))
    rw [add_zero] at e
    exact e.symm.trans (mt _ hm)
  · intro r cov
    obtain ⟨s,hs,h⟩ := rep.2.2 _ (shiftCover cov (-r N))
    refine ⟨s,mem_filter.mpr ⟨hs,(tagIff big z).mpr ?_⟩,-r N,h⟩
    have eq := Int.ModEq.symm (h _ top)
    simpa using eq

theorem translations {n a : ℕ} {S : Finset ℕ}
    (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a) (many : n-1 ≤ S.card) :
    ∃ R : Finset (ℕ → ℤ), R.card = (n-1).factorial ∧
      Representatives (family n a S) (Translates (family n a S)) R := by
  obtain ⟨R,size,rep⟩ := assignments hn odd sub many
  have b : 1 < n*2^a := hn.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a))
  have top := (mixed (i:=a) (a:=a) (S:=S) hn odd).mpr (Or.inl rfl)
  have per : ∀ m ∈ family n a S, m ∣ n*2^a := by
    rw [← familyPeriod hn odd sub];exact fun _ hm => dvd_lcm hm
  obtain ⟨eq,ok⟩ := origin b top per rep
  refine ⟨_,?_,ok⟩
  apply Nat.mul_left_cancel (show 0 < n*2^a by omega)
  rw [← eq,size]
  have fact : n.factorial = n * (n-1).factorial := by
    cases n with
    | zero => omega
    | succ k => rw [Nat.factorial_succ,Nat.succ_sub_one]
  rw [fact,← Nat.mul_assoc,Nat.mul_comm (2^a) n]

#print axioms translations
#print axioms moveFibre
#print axioms origin
end Deletion.Extremal.TwoShapes
