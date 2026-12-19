import OddStabilizerVariety
namespace Deletion.Extremal.TwoShapes
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {n a : ℕ} {S : Finset ℕ} {R : Finset (ℕ → ℤ)}

noncomputable def piece (R : Finset (ℕ → ℤ)) (D : Finset ℕ) (N : ℕ) (g : ℕ → ℤ → Prop) :=
  R.filter (fun r => holdsAt D N r = g)

theorem shiftPiece (hn : 1 < n) (odd : Odd n) (ha : 0 < a) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) (rep : Representatives (family n a S) (Match (family n a S)) R)
    {r s : ℕ → ℤ} (cr : Covers (family n a S) r) (cs : Covers (family n a S) s) :
    (piece R (family n a S) (n*2^a) (holdsAt (family n a S) (n*2^a) r)).card ≤
      (piece R (family n a S) (n*2^a) (holdsAt (family n a S) (n*2^a) s)).card := by
  let D := family n a S
  let N := n*2^a
  let B := 2^(a-1)
  have bd : B ∣ N := dvd_mul_of_dvd_right (pow_dvd_pow 2 (Nat.sub_le a 1)) _
  have top : N ∈ D := (mixed (i:=a) (a:=a) (S:=S) hn odd).mpr (Or.inl rfl)
  let t := s N - r N
  have move (x : ℕ → ℤ) (hx : x ∈ piece R D N (holdsAt D N r)) :
      ∃ y ∈ piece R D N (holdsAt D N s), Match D (fun m => x m+t) y := by
    obtain ⟨rx,eq⟩ := mem_filter.mp hx
    have cx := (rep.1 _ rx).1
    obtain ⟨y,ry,h⟩ := rep.2.2 _ (shiftCover cx t)
    refine ⟨y,mem_filter.mpr ⟨ry,?_⟩,h⟩
    apply (equalStabilizers hn odd ha sub many (rep.1 _ ry).1 cs).mpr
    have hit : x N + t ≡ y N [ZMOD (N:ℤ)] := h _ top
    have rel := Int.ModEq.add_right t ((equalStabilizers hn odd ha sub many cx cr).mp eq)
    rw [show r (n*2^a) + t = s N by change r N + (s N - r N) = s N; omega] at rel
    exact (hit.symm.of_dvd (Int.natCast_dvd_natCast.mpr bd)).trans rel
  choose! f hf eq using move
  apply card_le_card_of_injOn f hf
  intro x hx y hy same
  apply rep.2.1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  intro m hm
  have l := eq x hx m hm
  have h := eq y hy m hm
  unfold Hits at l h
  rw [same] at l
  exact Int.ModEq.add_right_cancel' t (l.trans h.symm)

/-- Exactly 2*n! assignments modulo row moduli have each possible stabilizer. -/
theorem uniformStabilizers (hn : 1 < n) (odd : Odd n) (ha : 0 < a) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) :
    ∃ T : Finset (ℕ → ℤ), Representatives (family n a S) (Match (family n a S)) T ∧
      ∀ r, Covers (family n a S) r →
        (piece T (family n a S) (n*2^a) (holdsAt (family n a S) (n*2^a) r)).card =
          2*n.factorial := by
  obtain ⟨T,sz,rep⟩ := assignments hn odd sub many
  obtain ⟨G,num,spec⟩ := stabilizerVariety hn odd ha sub many
  let D := family n a S
  let N := n*2^a
  refine ⟨T,rep,?_⟩
  intro r cr
  have total : T.card = ∑ g ∈ G, (piece T D N g).card :=
    card_eq_sum_card_fiberwise (s:=T) (t:=G) (f:=holdsAt D N)
      (fun {x} hx => (spec _).mpr ⟨x,(rep.1 _ hx).1,rfl⟩)
  have unif (g) (hg : g ∈ G) :
      (piece T D N g).card = (piece T D N (holdsAt D N r)).card := by
    obtain ⟨s,cs,rfl⟩ := (spec g).mp hg
    exact le_antisymm (shiftPiece hn odd ha sub many rep cs cr)
      (shiftPiece hn odd ha sub many rep cr cs)
  rw [sum_congr rfl unif,sum_const,smul_eq_mul,num,sz] at total
  apply Nat.mul_left_cancel (Nat.two_pow_pos (a-1))
  rw [← total,← mul_assoc,← pow_succ,Nat.sub_add_cancel ha]

#print axioms shiftPiece
#print axioms uniformStabilizers
end Deletion.Extremal.TwoShapes
