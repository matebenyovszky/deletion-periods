import OddSumIdentity
namespace Deletion.Extremal
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Ignoring parity, the intervals for fixed first two exponents have no gaps.
For the next pair of consecutive exponents the left endpoint is at most
one above the preceding right endpoint. -/
theorem spectrumIntervalUnion (a b : ℕ) (ha : 2 ≤ a) :
    4 ≤ b ∧ b ≤ 3 * 2^(a-2) ↔
    ∃ x y : ℕ, 1 ≤ y ∧ y < x ∧ x < a ∧
      2^x - 2^y + 2 ≤ b ∧ b ≤ 2^x + 2^y := by
  constructor
  · rintro ⟨lo,hi⟩
    induction a, ha using Nat.le_induction with
    | base => simp at hi; omega
    | succ a ha ih =>
      by_cases h : b ≤ 3 * 2^(a-2)
      · obtain ⟨x,y,hy,hyx,hxa,p⟩ := ih h
        exact ⟨x,y,hy,hyx,by omega,p⟩
      refine ⟨a,a-1,by omega,by omega,by omega,?_⟩
      have pos : 0 < (2:ℕ)^(a-2) := Nat.two_pow_pos _
      have e : (2:ℕ)^(a-1) = 2^(a-2) * 2 := by
        rw [← pow_succ,show a-2+1 = a-1 by omega]
      have f : (2:ℕ)^a = 2^(a-1) * 2 := by
        rw [← pow_succ,show a-1+1 = a by omega]
      rw [show a+1-2 = a-1 by omega] at hi
      omega
  · rintro ⟨x,y,hy,hyx,hxa,lo,hi⟩
    have yl : (2:ℕ)^1 ≤ 2^y := pow_le_pow_right₀ (by decide) hy
    rw [pow_one] at yl
    have gap : (2:ℕ)^(y+1) ≤ 2^x := pow_le_pow_right₀ (by decide) hyx
    rw [pow_succ] at gap
    have yu : (2:ℕ)^y ≤ 2^(a-2) := pow_le_pow_right₀ (by decide) (by omega)
    have xu : (2:ℕ)^x ≤ 2^(a-2+1) := pow_le_pow_right₀ (by decide) (by omega)
    rw [pow_succ] at xu
    omega

/-- For a fixed admissible pair, even values in its interval correspond
exactly to the unrestricted binary deductions d with y available bits. -/
theorem spectrumPairIff (x y b : ℕ) (hy : 1 ≤ y) (hyx : y < x) :
    Even b ∧ 2^x - 2^y + 2 ≤ b ∧ b ≤ 2^x + 2^y ↔
    ∃ d : ℕ, d < 2^y ∧ b + 2*d = 2^x + 2^y := by
  have two (t : ℕ) (ht : 1 ≤ t) : (2:ℕ)^t = 2^(t-1)*2 := by
    rw [← pow_succ,show t-1+1 = t by omega]
  have px := two x (by omega)
  have py := two y hy
  have gap : (2:ℕ)^y ≤ 2^x := pow_le_pow_right₀ (by decide) hyx.le
  constructor
  · rintro ⟨⟨r,hr⟩,lo,hi⟩
    exact ⟨2^(x-1)+2^(y-1)-r,by omega,by omega⟩
  · rintro ⟨d,hd,eq⟩
    exact ⟨⟨2^(x-1)+2^(y-1)-d,by omega⟩,by omega,by omega⟩

theorem spectrumEvenUnion (a b : ℕ) (ha : 2 ≤ a) :
    Even b ∧ 4 ≤ b ∧ b ≤ 3 * 2^(a-2) ↔
    ∃ x y : ℕ, 1 ≤ y ∧ y < x ∧ x < a ∧
      ∃ d : ℕ, d < 2^y ∧ b + 2*d = 2^x + 2^y := by
  rw [spectrumIntervalUnion a b ha]
  constructor
  · rintro ⟨ev,x,y,hy,hyx,hxa,range⟩
    exact ⟨x,y,hy,hyx,hxa,(spectrumPairIff x y b hy hyx).mp ⟨ev,range⟩⟩
  · rintro ⟨x,y,hy,hyx,hxa,h⟩
    obtain ⟨ev,range⟩ := (spectrumPairIff x y b hy hyx).mpr h
    exact ⟨ev,x,y,hy,hyx,hxa,range⟩

#print axioms spectrumIntervalUnion
#print axioms spectrumPairIff
#print axioms spectrumEvenUnion
end Deletion.Extremal
