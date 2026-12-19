import Converse

/- The coprime block theorem. N = e*w is any common multiple of the
   original rows. The new block has u rows d*u with d | e, and the
   complementary divisor e/d is coprime to u. One row is e*u. -/
namespace Deletion
set_option autoImplicit false

structure Block (e u w : ℕ) (B : Finset ℕ) : Prop where
  pos : 0 < e
  many : 1 < u
  cop : u.Coprime w
  size : B.card = u
  top : e*u ∈ B
  shape : ∀ m ∈ B, ∃ d t : ℕ, e = d*t ∧ m = d*u ∧ u.Coprime t

namespace Block
variable {e u w m : ℕ} {B A : Finset ℕ}

def shift (N : ℕ) (x : ℤ) (i : ℕ) : ℤ := x + ↑(N*i)

theorem stays {N : ℕ} (dv : m ∣ N) (x : ℤ) (i : ℕ) :
    shift N x i ≡ x [ZMOD (m:ℤ)] := by
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, shift, add_sub_cancel_left]
  exact Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left dv i)

theorem divides (b : Block e u w B) (hm : m ∈ B) : m ∣ e*u := by
  obtain ⟨d,t,he,rfl,_⟩ := b.shape m hm
  rw [he]
  exact ⟨t,by rw [Nat.mul_right_comm]⟩

theorem separate (b : Block e u w B) (hm : m ∈ B) (x : ℤ) {i j : Fin u}
    (h : shift (e*w) x i ≡ shift (e*w) x j [ZMOD (m:ℤ)]) : i = j := by
  have hh : e*w*i.val ≡ e*w*j.val [MOD m] :=
    Int.natCast_modEq_iff.mp (Int.ModEq.add_left_cancel' x h)
  obtain ⟨d,t,he,hm',ct⟩ := b.shape m hm
  have nz : d ≠ 0 := by
    intro hd
    have := b.pos
    rw [he,hd,zero_mul] at this
    exact (Nat.lt_irrefl _ this)
  rw [hm',he, Nat.mul_assoc d t w, Nat.mul_assoc d (t*w), Nat.mul_assoc d (t*w)] at hh
  have eq := Nat.ModEq.cancel_left_of_coprime (ct.mul_right b.cop)
    (Nat.ModEq.mul_left_cancel' nz hh)
  exact Fin.ext ((Nat.mod_eq_of_lt i.isLt).symm.trans (Eq.trans eq (Nat.mod_eq_of_lt j.isLt)))

theorem fresh (b : Block e u w B) (hm : m ∈ B) : ¬ m ∣ e*w := by
  intro dv
  have e01 : (⟨0,by have := b.many; omega⟩ : Fin u) = ⟨1,b.many⟩ :=
    b.separate hm 0 ((stays dv 0 0).trans (stays dv 0 1).symm)
  exact Nat.zero_ne_one (congrArg Fin.val e01)

theorem lifts (b : Block e u w B) {x y : ℤ} (h : y ≡ x [ZMOD (e:ℤ)]) :
    ∃ i : Fin u, y ≡ shift (e*w) x i [ZMOD ((e*u:ℕ):ℤ)] := by
  have pos : 0 < u := Nat.zero_lt_of_lt b.many
  let f : Fin u → Fin u := fun i => ⟨(w*i.val)%u,Nat.mod_lt _ pos⟩
  have inj : Function.Injective f := by
    intro i j he
    have hh : w*i.val ≡ w*j.val [MOD u] := congrArg Fin.val he
    have eq := Nat.ModEq.cancel_left_of_coprime b.cop hh
    exact Fin.ext ((Nat.mod_eq_of_lt i.isLt).symm.trans (Eq.trans eq (Nat.mod_eq_of_lt j.isLt)))
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp h.symm
  have hu : 0 < (u:ℤ) := by omega
  have lo := Int.emod_nonneg t hu.ne'
  have hi := Int.emod_lt_of_pos t hu
  obtain ⟨i,hi'⟩ := Finite.surjective_of_injective inj
    ⟨(t%(u:ℤ)).toNat,by omega⟩
  have eq : ((w*i.val:ℕ):ℤ) ≡ t [ZMOD (u:ℤ)] := by
    unfold Int.ModEq
    rw [← Int.natCast_emod,show (w*i.val)%u = (t%(u:ℤ)).toNat from congrArg Fin.val hi',
        Int.toNat_of_nonneg lo]
  refine ⟨i,?_⟩
  rw [shift, Nat.mul_assoc, Int.natCast_mul e u, Int.natCast_mul e (w*i.val),
    show y = x + (e:ℤ)*t by omega]
  exact (eq.symm.mul_left' (c:=(e:ℤ))).add_left x

/-- If every lift is hit by some row of a subblock, then every row
of the full block is present and owns one lift, even after reassignment. -/
theorem force (b : Block e u w B) {V : Finset ℕ} (sub : V ⊆ B)
    (r : ℕ → ℤ) (x : ℤ)
    (all : ∀ i : Fin u, ∃ n ∈ V, Hits r n (shift (e*w) x i)) :
    ∀ n ∈ B, n ∈ V ∧ ∃ i : Fin u, Hits r n (shift (e*w) x i) ∧
        ∀ l ∈ B, Hits r l (shift (e*w) x i) → l=n := by
  classical
  let f (i : Fin u) : B := ⟨(all i).choose, sub (all i).choose_spec.1⟩
  have hits (i : Fin u) : Hits r (f i) (shift (e*w) x i) := (all i).choose_spec.2
  have inj : Function.Injective f := by
    intro i j eq
    have h := hits i
    rw [eq] at h
    exact b.separate (f j).property x (Int.ModEq.trans h (Int.ModEq.symm (hits j)))
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_fin,Fintype.card_coe,b.size]⟩).2
  intro n hn
  obtain ⟨i,hi⟩ := sur ⟨n,hn⟩
  have en : (f i).val = n := congrArg Subtype.val hi
  rw [← en]
  refine ⟨(all i).choose_spec.1,i,hits i,?_⟩
  intro l hl hh
  obtain ⟨j,hj⟩ := sur ⟨l,hl⟩
  have el : (f j).val = l := congrArg Subtype.val hj
  rw [← el] at hh ⊢
  have eq : i = j := b.separate (f j).property x (Int.ModEq.trans hh (Int.ModEq.symm (hits j)))
  rw [eq]

theorem topHit (b : Block e u w B) {V : Finset ℕ} (sub : V ⊆ B)
    (r : ℕ → ℤ) (x : ℤ)
    (all : ∀ i : Fin u, ∃ n ∈ V, Hits r n (shift (e*w) x i)) :
    x ≡ r (e*u) [ZMOD (e:ℤ)] := by
  obtain ⟨i,hi,_⟩ := (b.force sub r x all _ b.top).2
  exact (stays (dvd_mul_right e w) x i).symm.trans
    (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right e u)) hi)

theorem forward (b : Block e u w B) (old : ∀ m ∈ A, m ∣ e*w)
    (freshE : e ∉ A) (mi : MIN (insert e A)) : MIN (A ∪ B) := by
  classical
  obtain ⟨a,ma⟩ := mi
  let f : Fin u ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,b.size])
  let r (m : ℕ) := if h : m ∈ B then shift (e*w) (a e) (f.symm ⟨m,h⟩) else a m
  have ro (m : ℕ) (hm : m ∈ A) : r m = a m :=
    dif_neg (fun mb => b.fresh mb (old m hm))
  have rn (i : Fin u) : r (f i) = shift (e*w) (a e) i := by
    unfold r
    rw [dif_pos (f i).property]
    simp
  have top : r (e*u) ≡ a e [ZMOD (e:ℤ)] := by
    unfold r
    rw [dif_pos b.top]
    exact stays (dvd_mul_right e w) _ _
  have splitHit (x : ℤ) (hx : Hits a e x) : ∃ n ∈ B, Hits r n x := by
    obtain ⟨i,hi⟩ := b.lifts hx
    refine ⟨(f i).val,(f i).property,?_⟩
    unfold Hits
    rw [rn]
    exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (b.divides (f i).property)) hi
  refine ⟨r,?_,?_⟩
  · intro x
    obtain ⟨m,hm,hit⟩ := ma.1 x
    rcases Finset.mem_insert.mp hm with rfl|mo
    · obtain ⟨n,hn,hh⟩ := splitHit x hit
      exact ⟨n,Finset.mem_union_right _ hn,hh⟩
    · refine ⟨m,Finset.mem_union_left _ mo,?_⟩
      unfold Hits
      rw [ro m mo]
      exact hit
  intro m hm
  rcases Finset.mem_union.mp hm with mo|mb
  · obtain ⟨x,hx,only⟩ := ma.2 m (Finset.mem_insert_of_mem mo)
    have miss : ∃ i : Fin u, ¬ ∃ n ∈ B, Hits r n (shift (e*w) x i) := by
      by_contra hn
      have all : ∀ i : Fin u, ∃ n ∈ B, Hits r n (shift (e*w) x i) := by
        intro i
        by_contra h
        exact hn ⟨i,h⟩
      have eq := only e (Finset.mem_insert_self _ _)
        ((b.topHit (Finset.Subset.refl _) r x all).trans top)
      exact freshE (eq.symm ▸ mo)
    obtain ⟨i,hi⟩ := miss
    refine ⟨shift (e*w) x i,?_,?_⟩
    · unfold Hits
      rw [ro m mo]
      exact (stays (old m mo) x i).trans hx
    · intro n hn hit
      rcases Finset.mem_union.mp hn with no|nb
      · unfold Hits at hit
        rw [ro n no] at hit
        exact only n (Finset.mem_insert_of_mem no) ((stays (old n no) x i).symm.trans hit)
      · exact (hi ⟨n,nb,hit⟩).elim
  · obtain ⟨x,hx,only⟩ := ma.2 e (Finset.mem_insert_self _ _)
    have all : ∀ i : Fin u, ∃ n ∈ B, Hits r n (shift (e*w) x i) :=
      fun i => splitHit _ ((stays (dvd_mul_right e w) x i).trans hx)
    obtain ⟨i,hi,uniq⟩ := (b.force (Finset.Subset.refl _) r x all m mb).2
    refine ⟨shift (e*w) x i,hi,?_⟩
    intro n hn hit
    rcases Finset.mem_union.mp hn with no|nb
    · unfold Hits at hit
      rw [ro n no] at hit
      have eq := only n (Finset.mem_insert_of_mem no) ((stays (old n no) x i).symm.trans hit)
      exact (freshE (eq ▸ no)).elim
    · exact uniq n nb hit

theorem backward (b : Block e u w B) (old : ∀ m ∈ A, m ∣ e*w)
    (freshE : e ∉ A) {V : Finset ℕ} (sub : V ⊆ B) (ne : V.Nonempty)
    (mi : MIN (A ∪ V)) : V = B ∧ MIN (insert e A) := by
  obtain ⟨r,mr⟩ := mi
  have coverLifts (y : ℤ) (hy : Hole A r y) :
      ∀ i : Fin u, ∃ n ∈ V, Hits r n (shift (e*w) y i) := by
    intro i
    obtain ⟨n,hn,hit⟩ := mr.1 (shift (e*w) y i)
    rcases Finset.mem_union.mp hn with no|nv
    · exact (hy ⟨n,no,(stays (old n no) y i).symm.trans hit⟩).elim
    · exact ⟨n,nv,hit⟩
  obtain ⟨m,hm⟩ := ne
  obtain ⟨x,_,only⟩ := mr.2 m (Finset.mem_union_right _ hm)
  have miss : Hole A r x := by
    rintro ⟨n,hn,hit⟩
    have eq := only n (Finset.mem_union_left _ hn) hit
    exact b.fresh (sub hm) (eq ▸ old n hn)
  have all := coverLifts x miss
  have full : V = B := Finset.Subset.antisymm sub (fun n hn => (b.force sub r x all n hn).1)
  have top := b.topHit sub r x all
  have restored (y : ℤ) (hy : y ≡ r (e*u) [ZMOD (e:ℤ)]) :
      ∃ n ∈ V, Hits r n y := by
    obtain ⟨i,hi⟩ := b.lifts (hy.trans top.symm)
    obtain ⟨n,hn,hit⟩ := all i
    exact ⟨n,hn,(Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (b.divides (sub hn))) hi).trans hit⟩
  let a (n : ℕ) := if n=e then r (e*u) else r n
  have ae : a e = r (e*u) := if_pos rfl
  have ao (n : ℕ) (hn : n ∈ A) : a n = r n := if_neg (fun (eq : n=e) => freshE (eq ▸ hn))
  refine ⟨full,a,?_,?_⟩
  · intro y
    by_cases h : ∃ n ∈ A, Hits r n y
    · obtain ⟨n,hn,hh⟩ := h
      refine ⟨n,Finset.mem_insert_of_mem hn,?_⟩
      unfold Hits
      rw [ao n hn]
      exact hh
    · refine ⟨e,Finset.mem_insert_self _ _,?_⟩
      unfold Hits
      rw [ae]
      exact b.topHit sub r y (coverLifts y h)
  intro k hk
  rcases Finset.mem_insert.mp hk with eq|ko
  · subst k
    refine ⟨x,?_,?_⟩
    · unfold Hits
      rw [ae]
      exact top
    · intro l hl hh
      rcases Finset.mem_insert.mp hl with le|lo
      · exact le
      · unfold Hits at hh
        rw [ao l lo] at hh
        exact (miss ⟨l,lo,hh⟩).elim
  · obtain ⟨y,hy,unique⟩ := mr.2 k (Finset.mem_union_left _ ko)
    refine ⟨y,?_,?_⟩
    · unfold Hits
      rw [ao k ko]
      exact hy
    · intro l hl hh
      unfold Hits at hh
      rcases Finset.mem_insert.mp hl with le|lo
      · subst l
        rw [ae] at hh
        obtain ⟨n,hn,hit⟩ := restored y hh
        have eq := unique n (Finset.mem_union_right _ hn) hit
        exact (b.fresh (sub hn) (eq.symm ▸ old k ko)).elim
      · rw [ao l lo] at hh
        exact unique l (Finset.mem_union_left _ lo) hh

#print axioms forward
#print axioms backward

end Block
end Deletion
