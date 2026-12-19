import AuditData
import Search
namespace Deletion.AuditData
open Finset Residues
set_option autoImplicit false
set_option maxHeartbeats 2200000

def baseMask (N m : ℕ) := (2^N-1)/(2^m-1)
def mask (N m r : ℕ) := baseMask N m <<< r
def cut (u v : ℕ) := u ^^^ (u &&& v)

def Valid (N m : ℕ) : Prop :=
  0 < m ∧ m ∣ N ∧ ∀ i : Fin N, (baseMask N m).testBit i = decide (i.val % m = 0)
instance (N m : ℕ) : Decidable (Valid N m) := by unfold Valid; infer_instance

variable {N m i r P : ℕ} {a : ℕ → ℤ}

lemma bitMask (valid : Valid N m) (lt : i < N) (small : r < m) :
    (mask N m r).testBit i = true ↔ (i:ℤ) ≡ (r:ℤ) [ZMOD (m:ℤ)] := by
  rw [Int.natCast_modEq_iff,mask,Nat.testBit_shiftLeft,valid.2.2 ⟨i-r,by omega⟩,
    Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  change i ≥ r ∧ (i-r)%m=0 ↔ i % m = r % m
  rw [Nat.mod_eq_of_lt small]
  constructor
  · rintro ⟨le,h⟩
    rw [← Nat.sub_add_cancel le,Nat.add_mod,h,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt small]
  · intro eq
    have le : r ≤ i := eq ▸ Nat.mod_le _ _
    have same : i ≡ r [MOD m] := by unfold Nat.ModEq;rw [Nat.mod_eq_of_lt small,eq]
    exact ⟨le,Nat.modEq_zero_iff_dvd.mpr ((Nat.modEq_iff_dvd' le).mp same.symm)⟩

lemma bitCut (u v i : ℕ) : (cut u v).testBit i = true ↔
    u.testBit i = true ∧ v.testBit i ≠ true := by
  rw [cut,Nat.testBit_xor,Nat.testBit_and]
  cases u.testBit i <;> cases v.testBit i <;> decide

lemma nonemptyBit (x i : ℕ) (h : x.testBit i = true) : x ≠ 0 := by
  rintro rfl
  simp at h

/-- Each row still waiting to be processed has a private witness in holes.
Each previously processed row has its own mask of surviving witnesses. -/
def Live (N : ℕ) (a : ℕ → ℤ) (ms : List ℕ) (holes : ℕ) (pr : List ℕ) : Prop :=
  (∀ m ∈ ms, ∃ i < N, holes.testBit i = true ∧ Hits a m (i:ℤ) ∧
    ∀ d ∈ ms, Hits a d (i:ℤ) → d = m) ∧
  ∀ x ∈ pr, ∃ i < N, x.testBit i = true ∧ ∀ d ∈ ms, ¬ Hits a d (i:ℤ)

def deny (N : ℕ) : List ℕ → ℕ → ℕ → List ℕ → Bool
  | [], _, _, _ => false
  | m::ms, P, holes, pr =>
    (List.range (Nat.gcd P m)).all fun r =>
      let v := mask N m r
      let fresh := holes &&& v
      let rest := pr.map (fun x => cut x v)
      if fresh = 0 ∨ 0 ∈ rest then true
      else deny N ms (Nat.lcm P m) (cut holes v) (fresh::rest)

theorem denySound (ms : List ℕ) (ok : ∀ m ∈ ms, Valid N m) (nd : ms.Nodup)
    (can : Canonical P a ms) (h : ℕ) (pr : List ℕ) (live : Live N a ms h pr) :
    deny N ms P h pr ≠ true := by
  induction ms generalizing P h pr with
  | nil => simp [deny]
  | cons m ms ih =>
    obtain ⟨nm,dist⟩ := List.nodup_cons.mp nd
    obtain ⟨⟨r,rr⟩,next⟩ := can
    have valid := ok m List.mem_cons_self
    have lt := r.isLt.trans_le (Nat.le_of_dvd valid.1 (Nat.gcd_dvd_right P m))
    let v := mask N m r.val
    have matchRow (i : ℕ) (hi : i < N) : v.testBit i = true ↔ Hits a m (i:ℤ) := by
      rw [show v = mask N m r.val from rfl,bitMask valid hi lt]
      exact ⟨fun z => z.trans rr.symm,fun z => Int.ModEq.trans z rr⟩
    let fresh := h &&& v
    let rest := pr.map (fun x => cut x v)
    have cont : Live N a ms (cut h v) (fresh::rest) := by
      constructor
      · intro d hd
        obtain ⟨i,hi,hb,hit,only⟩ := live.1 d (List.mem_cons_of_mem _ hd)
        refine ⟨i,hi,(bitCut _ _ _).mpr ⟨hb,?_⟩,hit,
          fun j hj => only j (List.mem_cons_of_mem _ hj)⟩
        intro bit
        exact nm ((only m List.mem_cons_self ((matchRow i hi).mp bit)).symm ▸ hd)
      · intro x hx
        rcases List.mem_cons.mp hx with eq|tail
        · subst x
          obtain ⟨i,hi,hb,hit,only⟩ := live.1 m List.mem_cons_self
          refine ⟨i,hi,?_,?_⟩
          · rw [show fresh = h &&& v from rfl,Nat.testBit_and,hb,(matchRow i hi).mpr hit]
            rfl
          · intro j hj row
            exact nm ((only j (List.mem_cons_of_mem _ hj) row) ▸ hj)
        · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp tail
          obtain ⟨i,hi,hb,avoid⟩ := live.2 y hy
          exact ⟨i,hi,(bitCut _ _ _).mpr ⟨hb,fun t => avoid m List.mem_cons_self
              ((matchRow i hi).mp t)⟩,fun j hj => avoid j (List.mem_cons_of_mem _ hj)⟩
    have liveNZ (y : ℕ) (hy : y ∈ fresh::rest) : y ≠ 0 := by
      obtain ⟨i,_,hit,_⟩ := cont.2 y hy
      exact nonemptyBit _ i hit
    intro good
    rw [deny,List.all_eq_true] at good
    have step := good r.val (List.mem_range.mpr r.isLt)
    change (if fresh = 0 ∨ 0 ∈ rest then true else
      deny N ms (Nat.lcm P m) (cut h v) (fresh::rest)) = true at step
    rw [if_neg (show ¬ (fresh = 0 ∨ 0 ∈ rest) from
      fun t => t.elim (liveNZ _ List.mem_cons_self)
        (fun z => liveNZ 0 (List.mem_cons_of_mem _ z) rfl))] at step
    exact ih (fun i hi => ok i (List.mem_cons_of_mem _ hi)) dist next _ _ cont step

theorem impossible (ms : List ℕ) (N : ℕ) (pos : 0 < N) (nd : ms.Nodup)
    (ok : ∀ m ∈ ms, Valid N m)
    (full : ∀ i : Fin N, (2^N-1 : ℕ).testBit i = true)
    (check : deny N ms 1 (2^N-1) [] = true) :
    ¬ ∃ a, Private ms.toFinset a := by
  rintro ⟨a,priv⟩
  obtain ⟨t,can,_⟩ := normalizeAll ms (fun m hm => (ok m hm).1) a 1
  apply denySound ms ok nd can _ _ _ check
  refine ⟨?_,by simp⟩
  intro m hm
  obtain ⟨x,hit,only⟩ := priv m (List.mem_toFinset.mpr hm)
  obtain ⟨lt,eq⟩ := norm pos (x+t)
  refine ⟨_,lt,full ⟨_,lt⟩,?_,?_⟩
  · exact (eq.symm.of_dvd (Int.natCast_dvd_natCast.mpr (ok _ hm).2.1)).trans
      (Int.ModEq.add_right t hit)
  · intro d hd h
    exact only d (List.mem_toFinset.mpr hd) (Int.ModEq.add_right_cancel' t
      ((eq.of_dvd (Int.natCast_dvd_natCast.mpr (ok _ hd).2.1)).trans h))

#print axioms denySound
#print axioms impossible
end Deletion.AuditData
