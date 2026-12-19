import AuditSpread
namespace Deletion.AuditData
open Finset Residues
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {N P d q : ℕ} {a : ℕ → ℤ}

def Tracks (N : ℕ) (a : ℕ → ℤ) (ms : List ℕ) (U : Finset ℕ) (h : ℕ) :=
  ∀ i < N, (h.testBit i = true ∧ ∀ m ∈ ms, ¬ Hits a m (i:ℤ)) ↔ Hole U a (i:ℤ)

def certify (N d q : ℕ) : List ℕ → ℕ → ℕ → List ℕ → Bool
  | [], _, h, _ => h == 0 || spread N d q h
  | m::ms, P, holes, pr =>
    (List.range (Nat.gcd P m)).all fun r =>
      let v := mask N m r
      let fresh := holes &&& v
      let rest := pr.map (fun x => cut x v)
      if fresh = 0 ∨ 0 ∈ rest then true
      else certify N d q ms (Nat.lcm P m) (cut holes v) (fresh::rest)

theorem certifySound (ms : List ℕ) (ok : ∀ m ∈ ms, Valid N m) (nd : ms.Nodup)
    (can : Canonical P a ms) (h : ℕ) (pr : List ℕ) (live : Live N a ms h pr)
    {U : Finset ℕ} (bound : Bounded N h) (tr : Tracks N a ms U h)
    (miss : ∃ i < N, Hole U a (i:ℤ)) (vd : Valid N d)
    (good : certify N d q ms P h pr = true) :
    ∃ y : ℕ, (∀ i < N, y.testBit i = true → Hole U a (i:ℤ)) ∧
      q ≤ ((bits N y).image (fun i => i % d)).card := by
  induction ms generalizing P h pr with
  | nil =>
    obtain ⟨i,hi,abs⟩ := miss
    have nz := nonemptyBit h i ((tr i hi).mpr abs).1
    simp only [certify,Bool.or_eq_true,beq_iff_eq] at good
    exact ⟨h,fun j hj b => (tr j hj).mp ⟨b,by simp⟩,spreadSound vd q h bound
      (good.resolve_left nz)⟩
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
    rw [certify,List.all_eq_true] at good
    have step := good r.val (List.mem_range.mpr r.isLt)
    change (if fresh = 0 ∨ 0 ∈ rest then true else
      certify N d q ms (Nat.lcm P m) (cut h v) (fresh::rest)) = true at step
    rw [if_neg (show ¬ (fresh = 0 ∨ 0 ∈ rest) from
      fun t => t.elim (liveNZ _ List.mem_cons_self)
        (fun z => liveNZ 0 (List.mem_cons_of_mem _ z) rfl))] at step
    have track : Tracks N a ms U (cut h v) := by
      intro i hi
      rw [← tr i hi,bitCut,ne_eq,matchRow i hi]
      simp only [List.forall_mem_cons,and_assoc,ne_eq]
    exact ih (fun i hi => ok i (List.mem_cons_of_mem _ hi)) dist next _ _ cont
      (fun i hb => bound i ((bitCut ..).mp hb).1) track step

theorem verified (ms : List ℕ) (N p e q : ℕ) (pos : 0 < N) (nd : ms.Nodup)
    (ok : ∀ m ∈ ms, Valid N m) (vd : Valid N (p^e))
    (check : certify N (p^e) q ms 1 (2^N-1) [] = true) :
    Projects ms.toFinset p e q := by
  intro a priv no
  obtain ⟨t,can,_⟩ := normalizeAll ms (fun m hm => (ok m hm).1) a 1
  let b := fun m => a m + t
  have full (i : ℕ) (hi : i < N) : (2^N-1 : ℕ).testBit i = true := by
    rw [Nat.testBit_two_pow_sub_one];exact decide_eq_true hi
  have live : Live N b ms (2^N-1) [] := by
    refine ⟨?_,by simp⟩
    intro m hm
    obtain ⟨x,hit,only⟩ := priv m (List.mem_toFinset.mpr hm)
    obtain ⟨lt,eq⟩ := norm pos (x+t)
    refine ⟨_,lt,full _ lt,?_,?_⟩
    · exact (eq.symm.of_dvd (Int.natCast_dvd_natCast.mpr (ok _ hm).2.1)).trans
        (Int.ModEq.add_right t hit)
    · intro d hd h
      exact only d (List.mem_toFinset.mpr hd) (Int.ModEq.add_right_cancel' t
        ((eq.of_dvd (Int.natCast_dvd_natCast.mpr (ok _ hd).2.1)).trans h))
  have bd : Bounded N (2^N-1) := by
    intro i hi
    rw [Nat.testBit_two_pow_sub_one] at hi
    exact of_decide_eq_true hi
  have tr : Tracks N b ms ms.toFinset (2^N-1) := by
    intro i hi
    simp [Hole,full i hi]
  have miss : ∃ i < N, Hole ms.toFinset b (i:ℤ) := by
    unfold Covers at no
    push Not at no
    obtain ⟨x,hx⟩ := no
    obtain ⟨lt,eq⟩ := norm pos (x+t)
    refine ⟨_,lt,?_⟩
    rintro ⟨m,hm,hit⟩
    exact hx m hm (Int.ModEq.add_right_cancel' t
      ((eq.of_dvd (Int.natCast_dvd_natCast.mpr (ok _ (List.mem_toFinset.mp hm)).2.1)).trans hit))
  obtain ⟨y,holes,size⟩ := certifySound ms ok nd can _ _ live bd tr miss vd check
  exact transport pos vd.2.1 (fun m hm => (ok m (List.mem_toFinset.mp hm)).2.1) t holes size
#print axioms certifySound
#print axioms verified
end Deletion.AuditData
