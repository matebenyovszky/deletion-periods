import OddSpectrumPeak
/-!
# Histogram of multiplicities in the maximal-modulus spectrum

With `a = k-3` and `T = a-2 = k-5 ≥ 2`, the number of indices (equivalently, of rational
sums) of multiplicity at least `j` is `C_j = 5*2^(T-j) - 2` for `2 ≤ j ≤ T`; hence
`H_T = 3`, `H_j = 5*2^(T-j-1)` for `2 ≤ j < T`, `H_1 = a + 2^(T-2)`, and `H_j = 0` for `j > T`.

Proof: work with even indices `b = 2c`. The range `0 < c ≤ 3*2^(T-1)` is cut into
`(0, 2^(j-1)]` (no index reaches `j`), the strata `(2^s, 2^(s+1)]` for `j-1 ≤ s < T`
(each contributes `2*2^(s+1-j)`), and the top piece `(2^T, 3*2^(T-1)]` (contributes `2^(T-j)`).
Inside a stratum the count is read off by projecting the admissible pairs to their
second exponent, which is injective (`exponentUnique`).
-/
namespace Deletion.Extremal
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace Histogram

private theorem pw {m n : ℕ} (h : m ≤ n) : (2:ℕ)^m ≤ 2^n := Nat.pow_le_pow_right (by decide) h

private theorem pws (n : ℕ) : (2:ℕ)^(n+1) = 2*2^n := by rw [pow_succ]; ring

theorem slotIff {a b x y : ℕ} : (x,y) ∈ spectrumIntervals a b ↔
    1 ≤ y ∧ y < x ∧ x < a ∧ 2^x + 2 ≤ b + 2^y ∧ b ≤ 2^x + 2^y := by
  have lt : ∀ {u v : ℕ}, u < v → (2:ℕ)^u < 2^v := fun {u v} h => by
    have := pw (show u+1 ≤ v from h)
    have := Nat.two_pow_pos u
    rw [pws] at *
    omega
  simp only [spectrumIntervals,mem_filter,mem_product,mem_range]
  constructor
  · rintro ⟨⟨hx,_⟩,lo,hl,h,g⟩
    have := lt hl
    exact ⟨lo,hl,hx,by omega,g⟩
  · rintro ⟨lo,hl,hx,h,g⟩
    have := lt hl
    exact ⟨⟨hx,hl.trans hx⟩,lo,hl,by omega,g⟩

/-- Lower bound: `n` consecutive second exponents are realised. -/
theorem geCover {a b lo n : ℕ}
    (h : ∀ y, lo ≤ y → y < lo + n → ∃ x, (x,y) ∈ spectrumIntervals a b) :
    n ≤ (spectrumIntervals a b).card := by
  calc n = (Ico lo (lo+n)).card := by rw [Nat.card_Ico]; omega
    _ ≤ ((spectrumIntervals a b).image Prod.snd).card := by
        apply card_le_card
        intro y hy
        obtain ⟨l,u⟩ := mem_Ico.mp hy
        obtain ⟨x,hx⟩ := h y l u
        exact mem_image.mpr ⟨(x,y),hx,rfl⟩
    _ ≤ _ := card_image_le

/-- Upper bound: all second exponents lie in a window of length `n`. -/
theorem leSub {a b lo n : ℕ}
    (h : ∀ x y, (x,y) ∈ spectrumIntervals a b → lo < y ∧ y ≤ lo + n) :
    (spectrumIntervals a b).card ≤ n := by
  rw [← card_image_of_injOn exponentUnique]
  calc _ ≤ (Ioc lo (lo+n)).card := by
        apply card_le_card
        intro y hy
        obtain ⟨⟨x,y'⟩,hp,rfl⟩ := mem_image.mp hy
        exact mem_Ioc.mpr (h x y' hp)
    _ = n := by rw [Nat.card_Ioc]; omega

/-! ### Pointwise bounds -/

/-- Below `2^j` no index has `j` pairs. -/
theorem lowLevel {a b j : ℕ} (hb : b ≤ 2^j) : (spectrumIntervals a b).card ≤ j - 1 := by
  apply leSub (lo := 0)
  intro x y hp
  obtain ⟨hy1,hyx,_,p,_⟩ := slotIff.mp hp
  refine ⟨by omega,?_⟩
  by_contra hc
  have h1 := pw (show j+1 ≤ x by omega)
  have h2 := pw (show y+1 ≤ x from hyx)
  rw [pws] at h1 h2
  omega

/-- Upper end of stratum `i`: the pairs `(i+1,y)`, `i+1-j ≤ y ≤ i`. -/
theorem stratumL {a b i j : ℕ} (hj : j ≤ i) (hi : i + 1 < a) (hb : b ≤ 2^(i+1))
    (h : 2^(i+1) + 2 ≤ b + 2^(i+1-j)) : j ≤ (spectrumIntervals a b).card := by
  apply geCover (lo := i+1-j)
  intro y l u
  refine ⟨i+1,slotIff.mpr ⟨by omega,by omega,hi,?_,?_⟩⟩
  · have := pw l
    omega
  · have := Nat.two_pow_pos y
    omega

/-- Lower end of stratum `i`: the pairs `(i,y)`, `i+1-j ≤ y < i`, and `(i+1,i)`. -/
theorem stratumR {a b c i j : ℕ} (hb2 : b = 2*c) (h1 : 1 ≤ i) (hj : j ≤ i) (hi : i + 1 < a)
    (lo : 2^i < b) (hb : b ≤ 2^(i+1)) (h : b ≤ 2^i + 2^(i+1-j)) :
    j ≤ (spectrumIntervals a b).card := by
  apply geCover (lo := i+1-j)
  intro y l u
  have e : (2:ℕ)^i = 2*2^(i-1) := by rw [← pws,show i-1+1 = i by omega]
  have e2 : (2:ℕ)^(i+1) = 2*2^i := pws i
  have hy1 : 1 ≤ y := by omega
  have two : (2:ℕ)^1 ≤ 2^y := pw hy1
  rw [pow_one] at two
  by_cases hy : y < i
  · refine ⟨i,slotIff.mpr ⟨hy1,hy,by omega,by omega,?_⟩⟩
    have := pw l
    omega
  · have ey : y = i := by omega
    refine ⟨i+1,slotIff.mpr ⟨hy1,by omega,hi,?_,?_⟩⟩ <;> rw [ey] <;> omega

/-- Middle of stratum `i`: fewer than `j` pairs. -/
theorem stratumMid {a b i j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ i) (lo : 2^i < b) (hb : b ≤ 2^(i+1))
    (hL : b + 2^(i+1-j) < 2^(i+1) + 2) (hR : 2^i + 2^(i+1-j) < b) :
    (spectrumIntervals a b).card ≤ j - 1 := by
  apply leSub (lo := i+1-j)
  intro x y hp
  obtain ⟨_,hyx,_,p,q⟩ := slotIff.mp hp
  have e2 : (2:ℕ)^(i+1) = 2*2^i := pws i
  have py := Nat.two_pow_pos y
  rcases lt_trichotomy x i with hx | hx | hx
  · exfalso
    have h1 := pw (show y+1 ≤ x from hyx)
    have h2 := pw (show x+1 ≤ i from hx)
    rw [pws] at h1 h2
    omega
  · rw [hx] at q hyx
    constructor
    · by_contra c
      have := pw (show y ≤ i+1-j by omega)
      omega
    · omega
  · by_cases hx2 : x = i+1
    · rw [hx2] at p hyx
      constructor
      · by_contra c
        have := pw (show y ≤ i+1-j by omega)
        omega
      · omega
    · exfalso
      have h1 := pw (show i+1+1 ≤ x by omega)
      have h2 := pw (show y+1 ≤ x from hyx)
      rw [pws] at h1 h2
      omega

/-- Top piece `2^t < b`, with `t = a-1`: the pairs `(t,y)`, `t-j ≤ y < t`. -/
theorem topIn {a b t j : ℕ} (hta : t + 1 = a) (_hj1 : 1 ≤ j) (hjt : j < t) (lo : 2^t < b)
    (h : b ≤ 2^t + 2^(t-j)) : j ≤ (spectrumIntervals a b).card := by
  apply geCover (lo := t-j)
  intro y l u
  have hy1 : 1 ≤ y := by omega
  have two : (2:ℕ)^1 ≤ 2^y := pw hy1
  rw [pow_one] at two
  have := pw l
  exact ⟨t,slotIff.mpr ⟨hy1,by omega,by omega,by omega,by omega⟩⟩

theorem topOut {a b t j : ℕ} (hta : t + 1 = a) (hj1 : 1 ≤ j) (hjt : j < t)
    (h : 2^t + 2^(t-j) < b) : (spectrumIntervals a b).card ≤ j - 1 := by
  apply leSub (lo := t-j)
  intro x y hp
  obtain ⟨_,hyx,hxa,_,q⟩ := slotIff.mp hp
  have py := Nat.two_pow_pos y
  have pt := Nat.two_pow_pos (t-j)
  by_cases hx : x < t
  · exfalso
    have h1 := pw (show y+1 ≤ x from hyx)
    have h2 := pw (show x+1 ≤ t from hx)
    rw [pws] at h1 h2
    omega
  · have ex : x = t := by omega
    rw [ex] at q hyx
    constructor
    · by_contra c
      have := pw (show y ≤ t-j by omega)
      omega
    · omega

/-! ### Counting on half-indices `c = b/2` -/

/-- Number of half-indices `c ∈ (lo,hi]` whose index `2c` has at least `j` pairs. -/
def cnt (a j lo hi : ℕ) : ℕ :=
  ((Ioc lo hi).filter (fun c => j ≤ (spectrumIntervals a (2*c)).card)).card

theorem cntAdd {a j lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    cnt a j lo mid + cnt a j mid hi = cnt a j lo hi := by
  unfold cnt
  rw [← Ioc_union_Ioc_eq_Ioc h1 h2,filter_union,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro c h h'
  simp only [mem_filter,mem_Ioc] at h h'
  omega

theorem cntFull {a j lo hi : ℕ}
    (h : ∀ c, lo < c → c ≤ hi → j ≤ (spectrumIntervals a (2*c)).card) :
    cnt a j lo hi = hi - lo := by
  unfold cnt
  rw [filter_true_of_mem (fun c hc => (fun p => h c p.1 p.2) (mem_Ioc.mp hc)),Nat.card_Ioc]

theorem cntNone {a j lo hi : ℕ}
    (h : ∀ c, lo < c → c ≤ hi → (spectrumIntervals a (2*c)).card < j) :
    cnt a j lo hi = 0 := by
  unfold cnt
  rw [filter_false_of_mem (fun c hc => (fun p => Nat.not_le.mpr (h c p.1 p.2)) (mem_Ioc.mp hc)),
    card_empty]

/-- Stratum `(2^s, 2^(s+1)]` of half-indices contributes `2*2^(s+1-j)`. -/
theorem stratumCnt {a j s : ℕ} (hj : 2 ≤ j) (hjs : j ≤ s+1) (hs : s+2 < a) :
    cnt a j (2^s) (2^(s+1)) = 2 * 2^(s+1-j) := by
  have e1 : (2:ℕ)^(s+1) = 2*2^s := pws s
  have e2 : (2:ℕ)^(s+1+1) = 2*2^(s+1) := pws (s+1)
  have e3 : (2:ℕ)^(s+1+1-j) = 2*2^(s+1-j) := by rw [show s+1+1-j = s+1-j+1 by omega,pws]
  have e4 : (2:ℕ)^(s+1+1-j) ≤ 2^s := pw (by omega)
  have p0 := Nat.two_pow_pos (s+1-j)
  have A := cntFull (a := a) (j := j) (lo := 2^s) (hi := 2^s + 2^(s+1-j)) (fun c l u =>
    stratumR (i := s+1) rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have B := cntNone (a := a) (j := j) (lo := 2^s + 2^(s+1-j)) (hi := 2^(s+1) - 2^(s+1-j))
    (fun c l u => by
      have := stratumMid (a := a) (b := 2*c) (i := s+1) (j := j) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      omega)
  have C := cntFull (a := a) (j := j) (lo := 2^(s+1) - 2^(s+1-j)) (hi := 2^(s+1)) (fun c l u =>
    stratumL (i := s+1) (by omega) (by omega) (by omega) (by omega))
  have D := cntAdd (a := a) (j := j) (lo := 2^s) (mid := 2^s + 2^(s+1-j))
    (hi := 2^(s+1) - 2^(s+1-j)) (by omega) (by omega)
  have E := cntAdd (a := a) (j := j) (lo := 2^s) (mid := 2^(s+1) - 2^(s+1-j))
    (hi := 2^(s+1)) (by omega) (by omega)
  omega

/-- Half-indices up to `2^(j-1+m)`: `2^(m+1) - 2` of them reach `j`. -/
theorem prefixCnt {a j : ℕ} (hj : 2 ≤ j) :
    ∀ m, j + m < a → cnt a j 0 (2^(j-1+m)) + 2 = 2^(m+1)
  | 0, _ => by
    have e : (2:ℕ)^j = 2*2^(j-1) := by rw [← pws,show j-1+1 = j by omega]
    have z := cntNone (a := a) (j := j) (lo := 0) (hi := 2^(j-1+0)) (fun c l u => by
      have := lowLevel (a := a) (b := 2*c) (j := j) (by rw [Nat.add_zero] at u; omega)
      omega)
    rw [z]
    rfl
  | m+1, h => by
    have ih := prefixCnt (a := a) hj m (by omega)
    have st := stratumCnt (a := a) (j := j) (s := j-1+m) hj (by omega) (by omega)
    rw [show j-1+m+1-j = m by omega] at st
    have ad := cntAdd (a := a) (j := j) (lo := 0) (mid := 2^(j-1+m)) (hi := 2^(j-1+m+1))
      (Nat.zero_le _) (pw (by omega))
    rw [show j-1+(m+1) = j-1+m+1 by omega,← ad]
    have e1 : (2:ℕ)^(m+1+1) = 2*2^(m+1) := pws (m+1)
    have e2 : (2:ℕ)^(m+1) = 2*2^m := pws m
    omega

/-- The top piece `(2^T, 3*2^(T-1)]` contributes `2^(T-j)`. -/
theorem topCnt {T j : ℕ} (hj : 1 ≤ j) (hjT : j ≤ T) :
    cnt (T+2) j (2^T) (2^T + 2^(T-1)) = 2^(T-j) := by
  have e1 : (2:ℕ)^(T+1) = 2*2^T := pws T
  have e2 : (2:ℕ)^(T+1-j) = 2*2^(T-j) := by rw [show T+1-j = T-j+1 by omega,pws]
  have e3 : (2:ℕ)^(T-j) ≤ 2^(T-1) := pw (by omega)
  have A := cntFull (a := T+2) (j := j) (lo := 2^T) (hi := 2^T + 2^(T-j)) (fun c l u =>
    topIn (t := T+1) (b := 2*c) rfl hj (by omega) (by omega) (by omega))
  have B := cntNone (a := T+2) (j := j) (lo := 2^T + 2^(T-j)) (hi := 2^T + 2^(T-1))
    (fun c l u => by
      have := topOut (a := T+2) (t := T+1) (b := 2*c) rfl hj (by omega) (by omega)
      omega)
  have C := cntAdd (a := T+2) (j := j) (lo := 2^T) (mid := 2^T + 2^(T-j))
    (hi := 2^T + 2^(T-1)) (by omega) (by omega)
  have := Nat.two_pow_pos (T-1)
  omega

theorem cntTotal {T j : ℕ} (hj : 2 ≤ j) (hjT : j ≤ T) :
    cnt (T+2) j 0 (2^T + 2^(T-1)) = 5*2^(T-j) - 2 := by
  have p := prefixCnt (a := T+2) hj (T-j+1) (by omega)
  rw [show j-1+(T-j+1) = T by omega] at p
  have t := topCnt (j := j) (by omega) hjT
  have ad := cntAdd (a := T+2) (j := j) (lo := 0) (mid := 2^T) (hi := 2^T + 2^(T-1))
    (Nat.zero_le _) (Nat.le_add_right _ _)
  have e : (2:ℕ)^(T-j+1+1) = 4*2^(T-j) := by rw [pws,pws]; ring
  have p0 := Nat.two_pow_pos (T-j)
  omega

/-! ### Back to the indices of the spectrum -/

theorem filterValues {T j : ℕ} (hj : 2 ≤ j) (hT : 1 ≤ T) :
    (spectrumValues (T+2)).filter (fun b => j ≤ (spectrumPairs (T+2) b).card) =
    ((Ioc 0 (2^T + 2^(T-1))).filter
      (fun c => j ≤ (spectrumIntervals (T+2) (2*c)).card)).image (fun c => 2*c) := by
  have eT : (2:ℕ)^T = 2*2^(T-1) := by rw [← pws,show T-1+1 = T by omega]
  ext b
  simp only [mem_filter,mem_image,mem_Ioc]
  constructor
  · rintro ⟨hv,hm⟩
    have ev : Even b := by
      by_contra o
      have := cardSpectrumPairsOdd (T+2) b (Nat.not_even_iff_odd.mp o)
      split at this <;> omega
    obtain ⟨c,hc⟩ := ev
    rw [cardSpectrumPairsEven _ _ ⟨c,hc⟩] at hm
    rw [memSpectrumValues _ _ (by omega),spectrumPairsNonempty _ _ (by omega)] at hv
    simp only [Nat.add_sub_cancel] at hv
    rcases hv with ⟨x,hx,_,e⟩ | ⟨_,l,u⟩
    · exfalso
      have := pw hx
      have ex : (2:ℕ)^x = 2*2^(x-1) := by rw [← pws,show x-1+1 = x by omega]
      omega
    · exact ⟨c,⟨⟨by omega,by omega⟩,by rwa [hc,← two_mul] at hm⟩,by omega⟩
  · rintro ⟨c,⟨⟨l,u⟩,hm⟩,rfl⟩
    have ev : Even (2*c) := even_two_mul c
    rw [cardSpectrumPairsEven _ _ ev]
    refine ⟨(memSpectrumValues _ _ (by omega)).mpr ?_,hm⟩
    rw [spectrumPairsEven _ _ ev]
    exact card_pos.mp (by omega)

theorem countGe {T j : ℕ} (hj : 2 ≤ j) (hjT : j ≤ T) :
    ((spectrumValues (T+2)).filter (fun b => j ≤ (spectrumPairs (T+2) b).card)).card =
      5*2^(T-j) - 2 := by
  rw [filterValues hj (by omega),
    card_image_of_injective _ (fun x y (e : 2*x = 2*y) => Nat.eq_of_mul_eq_mul_left (by decide) e)]
  exact cntTotal hj hjT

/-- No index has more than `T` pairs. -/
theorem countAbove {T j : ℕ} (hT : 2 ≤ T) (hj : T < j) :
    ((spectrumValues (T+2)).filter (fun b => j ≤ (spectrumPairs (T+2) b).card)).card = 0 := by
  apply card_eq_zero.mpr
  apply filter_false_of_mem
  intro b _ h
  by_cases ev : Even b
  · rw [cardSpectrumPairsEven _ _ ev] at h
    have := (intervalPeak (a := T+2) (by omega) ev).1
    omega
  · have := cardSpectrumPairsOdd (T+2) b (Nat.not_even_iff_odd.mp ev)
    split at this <;> omega

theorem countAll {T : ℕ} (hT : 1 ≤ T) :
    ((spectrumValues (T+2)).filter (fun b => 1 ≤ (spectrumPairs (T+2) b).card)).card =
      3*2^(T-1) + T := by
  rw [filter_true_of_mem (p := fun b => 1 ≤ (spectrumPairs (T+2) b).card) (fun b hb => card_pos.mpr ((memSpectrumValues _ _ (by omega)).mp hb)),
    cardSpectrumValues _ (by omega),show T+2-3 = T-1 by omega]
  omega

theorem exactCount (s : Finset ℕ) (f : ℕ → ℕ) (j : ℕ) :
    (s.filter (fun b => f b = j)).card + (s.filter (fun b => j+1 ≤ f b)).card =
      (s.filter (fun b => j ≤ f b)).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext b
    simp only [mem_union,mem_filter,← and_or_left]
    exact and_congr_right (fun _ => by omega)
  · exact disjoint_filter.mpr (fun _ _ h1 h2 => by omega)

end Histogram

open Histogram

/-! ### Final statements, index level

The multiplicity of the index `b` is `(spectrumPairs (k-3) b).card`
(see `multiplicityPairs` below for the link with the rational sums). -/

/-- `C_j = 5*2^(T-j) - 2` for `2 ≤ j ≤ T`, where `T = k-5`. -/
theorem histogramAtLeast (k j : ℕ) (hk : 7 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k-5) :
    ((spectrumValues (k-3)).filter (fun b => j ≤ (spectrumPairs (k-3) b).card)).card =
      5*2^(k-5-j) - 2 := by
  rw [show k-3 = k-5+2 by omega]
  exact countGe hj hjk

/-- `C_j = 0` for `j > T`. -/
theorem histogramAtLeastZero (k j : ℕ) (hk : 7 ≤ k) (hjk : k-5 < j) :
    ((spectrumValues (k-3)).filter (fun b => j ≤ (spectrumPairs (k-3) b).card)).card = 0 := by
  rw [show k-3 = k-5+2 by omega]
  exact countAbove (by omega) hjk

/-- The histogram `H_j` of multiplicities, index level. -/
theorem histogramExact (k : ℕ) (hk : 7 ≤ k) :
    let H := fun j => ((spectrumValues (k-3)).filter
      (fun b => (spectrumPairs (k-3) b).card = j)).card
    H 1 = (k-3) + 2^(k-7) ∧
    (∀ j, 2 ≤ j → j < k-5 → H j = 5*2^(k-6-j)) ∧
    H (k-5) = 3 ∧
    (∀ j, k-5 < j → H j = 0) := by
  intro H
  have ex := fun j => exactCount (spectrumValues (k-3)) (fun b => (spectrumPairs (k-3) b).card) j
  refine ⟨?_,?_,?_,?_⟩
  · have e := ex 1
    rw [show (1:ℕ)+1 = 2 from rfl] at e
    have c2 := histogramAtLeast k 2 hk le_rfl (by omega)
    have c1 : ((spectrumValues (k-3)).filter
        (fun b => 1 ≤ (spectrumPairs (k-3) b).card)).card = 3*2^(k-6) + (k-5) := by
      rw [show k-3 = k-5+2 by omega,countAll (by omega),show k-5-1 = k-6 by omega]
    have p1 : (2:ℕ)^(k-6) = 2*2^(k-7) := by rw [← pws,show k-7+1 = k-6 by omega]
    have p2 : (2:ℕ)^(k-5-2) = 2^(k-7) := by rw [show k-5-2 = k-7 by omega]
    have p0 := Nat.two_pow_pos (k-7)
    show (Finset.filter _ _).card = _
    omega
  · intro j hj hjk
    have e := ex j
    have c := histogramAtLeast k j hk hj (by omega)
    have c' := histogramAtLeast k (j+1) hk (by omega) (by omega)
    have p1 : (2:ℕ)^(k-5-j) = 2*2^(k-6-j) := by rw [← pws,show k-6-j+1 = k-5-j by omega]
    have p2 : (2:ℕ)^(k-5-(j+1)) = 2^(k-6-j) := by rw [show k-5-(j+1) = k-6-j by omega]
    have p0 := Nat.two_pow_pos (k-6-j)
    show (Finset.filter _ _).card = _
    omega
  · have e := ex (k-5)
    have c := histogramAtLeast k (k-5) hk (by omega) le_rfl
    have c' := histogramAtLeastZero k (k-5+1) hk (by omega)
    rw [Nat.sub_self,pow_zero] at c
    show (Finset.filter _ _).card = _
    omega
  · intro j hj
    have e := ex j
    have c := histogramAtLeastZero k j hk hj
    show (Finset.filter _ _).card = _
    omega

/-! ### Final statements, rational sums -/

/-- Number of maximal sets with reciprocal sum `q`. -/
def sumMultiplicity (k : ℕ) (q : ℚ) : ℕ :=
  ((maximalSets k).filter (fun D => reciprocal D = q)).card

theorem multiplicityPairs (k b : ℕ) (hk : 5 ≤ k) :
    sumMultiplicity k (spectrumSum (k-3) b) = (spectrumPairs (k-3) b).card := by
  rw [sumMultiplicity,multiplicity k b hk]
  split
  · rename_i h
    rw [cardSpectrumPairsEven _ _ h]
  · rename_i h
    rw [cardSpectrumPairsOdd _ _ (Nat.not_even_iff_odd.mp h)]

theorem transfer (k : ℕ) (hk : 5 ≤ k) (P : ℕ → Prop) [DecidablePred P] :
    (((maximalSets k).image reciprocal).filter (fun q => P (sumMultiplicity k q))).card =
    ((spectrumValues (k-3)).filter (fun b => P (spectrumPairs (k-3) b).card)).card := by
  rw [maximalSpectrum k hk,filter_image,card_image_of_injective _ (spectrumSumInj _)]
  congr 1
  apply filter_congr
  intro b _
  rw [multiplicityPairs k b hk]

/-- `C_j` for rational sums: `5*2^(k-5-j) - 2` distinct sums occur at least `j` times. -/
theorem sumHistogramAtLeast (k j : ℕ) (hk : 7 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k-5) :
    (((maximalSets k).image reciprocal).filter
      (fun q => j ≤ ((maximalSets k).filter (fun D => reciprocal D = q)).card)).card =
      5*2^(k-5-j) - 2 :=
  (transfer k (by omega) (fun n => j ≤ n)).trans (histogramAtLeast k j hk hj hjk)

/-- The histogram of multiplicities of the rational sums. -/
theorem sumHistogramExact (k : ℕ) (hk : 7 ≤ k) :
    let H := fun j => (((maximalSets k).image reciprocal).filter
      (fun q => ((maximalSets k).filter (fun D => reciprocal D = q)).card = j)).card
    H 1 = (k-3) + 2^(k-7) ∧
    (∀ j, 2 ≤ j → j < k-5 → H j = 5*2^(k-6-j)) ∧
    H (k-5) = 3 ∧
    (∀ j, k-5 < j → H j = 0) := by
  have t := fun j => transfer k (by omega) (fun n => n = j)
  obtain ⟨h1,h2,h3,h4⟩ := histogramExact k hk
  exact ⟨(t 1).trans h1,fun j a b => (t j).trans (h2 j a b),(t (k-5)).trans h3,
    fun j a => (t j).trans (h4 j a)⟩

#print axioms histogramAtLeast
#print axioms histogramAtLeastZero
#print axioms histogramExact
#print axioms sumHistogramAtLeast
#print axioms sumHistogramExact
end
end Deletion.Extremal
