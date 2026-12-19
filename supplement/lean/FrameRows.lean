import FramePeriod
import Mathlib.Tactic.IntervalCases
namespace Deletion.Frame
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Finset

def batch (q : ℕ) : Finset ℕ :=
  if IsPrimePow q then (Ico 1 q.minFac).image (fun t => q*t) else ∅
def rows (x : ℕ) := (range (x+1)).biUnion batch
def weight (x : ℕ) : ℕ :=
  ∑ q ∈ range (x+1), if IsPrimePow q then q.minFac - 1 else 0
def frame (x N : ℕ) := insert N (rows x)

structure Built (x N : ℕ) : Prop where
  per : Period x N
  fresh : N ∉ rows x
  old : ∀ m ∈ frame x N, m ∣ N
  irr : IRR (frame x N)
  size : (frame x N).card = 1 + weight x

theorem four : Built 4 12 := by
  have eq : frame 4 12 = Five.D := by decide +kernel
  refine ⟨⟨by decide,?_,?_⟩,by decide +kernel,by rw [eq]; decide +kernel,
    by rw [eq]; exact Five.irr,by decide +kernel⟩
  · intro m mp mx
    interval_cases m <;> decide
  · intro M all
    exact (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd
      (all 3 (by decide) (by decide)) (all 4 (by decide) le_rfl)

variable {x N p j E : ℕ}
theorem rowsStep (x : ℕ) : rows (x+1) = rows x ∪ batch (x+1) := by
  unfold rows
  rw [range_add_one]
  ext m
  simp only [mem_biUnion,mem_insert,mem_union]
  grind

theorem Built.gap (b : Built x N) (np : ¬ IsPrimePow (x+1)) : Built (x+1) N := by
  have r : rows (x+1) = rows x := by rw [rowsStep,batch,if_neg np,union_empty]
  have f : frame (x+1) N = frame x N := by rw [frame,r]; rfl
  have w : weight (x+1) = weight x := by unfold weight; rw [sum_range_succ,if_neg np,add_zero]
  exact ⟨b.per.gap np,by rw [r]; exact b.fresh,by rw [f]; exact b.old,
    by rw [f]; exact b.irr,by rw [f,w]; exact b.size⟩

theorem labels (per : Period x N) (hx : 4 ≤ x) (hp : p.Prime)
    (eq : p^(j+1) = x+1) (en : N = p^j * E) :
    p ≤ E ∧ ∀ t ∈ Ico 1 p, t ∣ E := by
  have ap := pow_pos hp.pos j
  constructor
  · by_contra h
    have := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge h) ap
    rw [← en,← pow_succ,eq] at this
    have := per.large hx
    omega
  · intro t ht
    obtain ⟨tp,lt⟩ := mem_Ico.mp ht
    have ple : p ≤ x+1 := eq ▸ Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p (Nat.succ_ne_zero j))
    have tc := ((hp.coprime_iff_not_dvd.mpr
      (fun d => (not_le_of_gt lt) (Nat.le_of_dvd tp d))).pow_left j).symm
    exact tc.dvd_of_dvd_mul_left (en ▸ per.div t tp (by omega))

theorem batchEq (hp : p.Prime) (eq : p^(j+1) = x+1) :
    batch (x+1) = splitRows (p^j) p (Ico 1 p) := by
  have pp := (isPrimePow_nat_iff _).mpr ⟨p,j+1,hp,Nat.succ_pos _,eq⟩
  rw [batch,if_pos pp,← eq,hp.pow_minFac (Nat.succ_ne_zero j),pow_succ]
  unfold splitRows
  apply congrArg (fun f : ℕ → ℕ => (Ico 1 p).image f)
  exact funext (fun t => Nat.mul_right_comm _ _ _)

#print axioms four
theorem Built.jump (b : Built x N) (hx : 4 ≤ x) (hp : p.Prime)
    (eq : p^(j+1) = x+1) : Built (x+1) (N*p) := by
  obtain ⟨per,E,en,ce⟩ := b.per.jump hp eq
  obtain ⟨le,div⟩ := labels b.per hx hp eq en
  let H := insert E (Ico 1 p)
  let B := splitRows (p^j) p H
  have ep : 0 < E := lt_of_lt_of_le hp.pos le
  have ne : E ∉ Ico 1 p := fun h => (Nat.not_lt_of_le le) (mem_Ico.mp h).2
  have card : H.card = p := by
    unfold H
    rw [card_insert_of_notMem ne,Nat.card_Ico]
    have := hp.pos
    omega
  have all : ∀ t ∈ H, t ∣ E := by
    intro t ht
    rcases mem_insert.mp ht with rfl|a
    · exact dvd_refl _
    · exact div t a
  have bl : Block N p 1 B := by
    rw [en]
    exact labelledBlock (pow_pos hp.pos j) ep hp.one_lt (Nat.coprime_one_right _) ce
      card (mem_insert_self _ _) all
  have new : B = insert (N*p) (batch (x+1)) := by
    rw [batchEq hp eq,en]
    exact image_insert _ _ _
  have mem : N ∈ frame x N := mem_insert_self _ _
  have old : ∀ m ∈ frame x N, m ∣ N*1 := by rw [mul_one]; exact b.old
  have f : Block.expand N B (frame x N) = frame (x+1) (N*p) := by
    rw [Block.expand,if_pos mem,new,frame,erase_insert b.fresh,frame,rowsStep,union_insert]
  obtain ⟨irr,size⟩ := bl.preserves old mem b.irr
  rw [f] at irr size
  have exist : IsPrimePow (x+1) := (isPrimePow_nat_iff _).mpr ⟨p,j+1,hp,Nat.succ_pos _,eq⟩
  have mf : (x+1).minFac = p := by rw [← eq,hp.pow_minFac (Nat.succ_ne_zero j)]
  have w : weight (x+1) = weight x + (p-1) := by
    unfold weight
    rw [sum_range_succ,if_pos exist,mf]
  refine ⟨per,?_,?_,irr,by rw [size,b.size,w];have := hp.pos;omega⟩
  · rw [rowsStep,batchEq hp eq]
    intro h
    rcases mem_union.mp h with hr|hb
    · exact bl.fresh bl.top (old _ (mem_insert_of_mem hr))
    obtain ⟨t,ht,te⟩ := mem_image.mp hb
    rw [en] at te
    exact ne ((Nat.mul_left_cancel (pow_pos hp.pos j) (Nat.mul_right_cancel hp.pos te)) ▸ ht)
  · rw [← f]
    intro m hm
    rcases (Block.memExpand _ _ _ _).mp hm with ⟨ho,_⟩|⟨hb,_⟩
    · exact dvd_mul_of_dvd_left (b.old m ho) _
    · exact bl.divides hb

theorem build (x : ℕ) (hx : 4 ≤ x) : ∃ N, Built x N := by
  induction x, hx using Nat.le_induction with
  | base => exact ⟨12,four⟩
  | succ x hx ih =>
    obtain ⟨N,b⟩ := ih
    by_cases q : IsPrimePow (x+1)
    · obtain ⟨p,j,hp,gt,eq⟩ := (isPrimePow_nat_iff _).mp q
      cases j with
      | zero => omega
      | succ j => exact ⟨_,b.jump hx hp eq⟩
    · exact ⟨_,b.gap q⟩

#print axioms build
end Deletion.Frame
