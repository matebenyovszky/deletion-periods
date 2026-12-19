import Parity
import SmallSplit

namespace Deletion.BinarySizes
set_option autoImplicit false
open Finset Parity

/-- Least size with fresh residues, and least size with the given residues. -/
structure Sizes (D : Finset ℕ) (a : ℕ → ℤ) (r s : ℕ) : Prop where
  free : ∃ T ⊆ D, T.card = r ∧ ∃ c, Covers T c
  fixed : ∃ T ⊆ D, T.card = s ∧ Covers T a
  lower : ∀ T ⊆ D, ∀ c, Covers T c → r ≤ T.card
  displayed : ∀ T ⊆ D, Covers T a → s ≤ T.card

def lift (a : ℕ → ℤ) (m : ℕ) : ℤ :=
  if m = 2 then 0 else 1 + 2 * a (m/2)

variable {D T V : Finset ℕ} {a c : ℕ → ℤ} {r s : ℕ}

lemma row (a : ℕ → ℤ) {m : ℕ} (hm : 1 < m) :
    lift a (2*m) = 1 + 2 * a m := by
  unfold lift
  rw [if_neg (by omega : 2*m ≠ 2),show 2*m/2=m by omega]

lemma ascend (g : Good T) (h : Covers T a) : Covers (double T) (lift a) := by
  intro x
  by_cases e : x%2=0
  · exact ⟨2,memDouble.mpr (Or.inl rfl),e⟩
  obtain ⟨m,hm,hx⟩ := h ((x-1)/2)
  refine ⟨2*m,memDouble.mpr (Or.inr ⟨m,hm,rfl⟩),?_⟩
  unfold Hits at *
  rw [row a (g _ hm),Int.natCast_mul]
  have z := (hx.mul_left' (c:=(2:ℤ))).add_left 1
  rwa [show 1+2*((x-1)/2)=x by omega] at z

lemma mono (sub : T ⊆ D) : double T ⊆ double D := by
  intro n hn
  rcases memDouble.mp hn with rfl|⟨m,hm,rfl⟩
  · exact memDouble.mpr (Or.inl rfl)
  · exact memDouble.mpr (Or.inr ⟨m,sub hm,rfl⟩)

/-- Choose a parity opposite to a row of V. Prefer the row 2 if present.
Even if it is absent, at least one row is lost in projection. -/
lemma descend (sub : V ⊆ double D) (h : Covers V c) :
    ∃ T ⊆ D, T.card < V.card ∧ ∃ b, Covers T b := by
  have ex : ∃ m ∈ V, 2 ∈ V → m = 2 := by
    by_cases two : 2 ∈ V
    · exact ⟨2,two,fun _ => rfl⟩
    obtain ⟨m,hm,_⟩ := h 0
    exact ⟨m,hm,fun t => (two t).elim⟩
  obtain ⟨m,hm,priority⟩ := ex
  let p := c m + 1
  let S := side D V c p
  have cv := projectCover (p:=p) sub h (fun t => by unfold p; rw [priority t]; omega)
  refine ⟨S,filter_subset _ _,?_,pull c p,cv⟩
  have lt : S.image (fun i => 2*i) ⊂ V := by
    constructor
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact (mem_filter.mp hi).2.1
    · intro le
      obtain ⟨i,hi,eq⟩ := mem_image.mp (le hm)
      have bad := (mem_filter.mp hi).2.2
      unfold p at bad
      rw [eq] at bad
      omega
  have sz := card_lt_card lt
  rwa [card_image_of_injective _ (fun i j e => by omega)] at sz

lemma descendFixed (g : Good D) (sub : V ⊆ double D) (h : Covers V (lift a)) :
    ∃ T ⊆ D, T.card < V.card ∧ Covers T a := by
  have two : 2 ∈ V := by
    obtain ⟨m,hm,hh⟩ := h 0
    rcases memDouble.mp (sub hm) with rfl|⟨n,hn,rfl⟩
    · exact hm
    · have eq := project hh
      rw [row _ (g _ hn)] at eq
      omega
  let T := side D V (lift a) 1
  have pc := projectCover (p:=1) sub h (fun _ => by simp [lift])
  have incl : double T ⊆ V := by
    intro m hm
    rcases memDouble.mp hm with rfl|⟨n,hn,rfl⟩
    · exact two
    · exact (mem_filter.mp hn).2.1
  have subT : T ⊆ D := filter_subset _ _
  have bound := card_le_card incl
  rw [cardDouble (fun n hn => g n (subT hn))] at bound
  refine ⟨T,subT,bound,?_⟩
  intro x
  obtain ⟨n,hn,hx⟩ := pc x
  refine ⟨n,hn,?_⟩
  have eq : pull (lift a) 1 n = a n := by
    unfold pull
    rw [row _ (g _ (subT hn))]
    omega
  unfold Hits at hx
  rwa [eq] at hx

theorem Sizes.doubleStep (h : Sizes D a r s) (g : Good D) :
    Sizes (double D) (lift a) (r+1) (s+1) := by
  constructor
  · obtain ⟨T,sub,sz,c,hc⟩ := h.free
    have gt : Good T := fun m hm => g m (sub hm)
    exact ⟨double T,mono sub,by rw [cardDouble gt,sz],lift c,ascend gt hc⟩
  · obtain ⟨T,sub,sz,hc⟩ := h.fixed
    have gt : Good T := fun m hm => g m (sub hm)
    exact ⟨double T,mono sub,by rw [cardDouble gt,sz],ascend gt hc⟩
  · intro V sub c hc
    obtain ⟨T,ts,lt,b,hb⟩ := descend sub hc
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (h.lower T ts b hb) lt)
  · intro V sub hc
    obtain ⟨T,ts,lt,hb⟩ := descendFixed g sub hc
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (h.displayed T ts hb) lt)

#print axioms descend
#print axioms descendFixed
#print axioms Sizes.doubleStep
end Deletion.BinarySizes
