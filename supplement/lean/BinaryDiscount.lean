import BinaryAll
import BinaryFree
namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

namespace Twelve
def D : Finset ℕ := {2,3,6,12,8,16,32,5,10,40,80,160}
def a (m : ℕ) : ℤ :=
  if m = 2 then 1 else if m = 3 then 1 else if m = 6 then 2 else if m = 12 then 6 else
  if m = 8 then 4 else if m = 16 then 8 else if m = 32 then 16 else if m = 5 then 1 else
  if m = 10 then 2 else if m = 40 then 8 else if m = 80 then 64 else 0
def w (m : ℕ) : ℤ :=
  if m = 2 then 3 else if m = 3 then 10 else if m = 6 then 14 else if m = 12 then 18 else
  if m = 8 then 60 else if m = 16 then 24 else if m = 32 then 240 else if m = 5 then 96 else
  if m = 10 then 192 else if m = 40 then 288 else if m = 80 then 384 else 0

theorem start : Carrier D 5 3 32 := by
  have good : Good D := by unfold Good D; decide +kernel
  have cv := finiteCover D a 480 (by decide) (by decide +kernel)
  have priv : ∀ m ∈ D, w m % m = a m % m ∧ ∀ n ∈ D, w m % n = a n % n → n=m := by
    decide +kernel
  have mi : MIN D := ⟨a,cv,fun m hm => ⟨w m,priv m hm⟩⟩
  have irr := Digit.tight good mi (by rw [show D.lcm id = 480 by decide +kernel]; decide +kernel)
  have shape : Shape D 5 := ⟨irr,by decide,by decide,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩
  exact ⟨shape,by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
end Twelve

theorem discounted (k : ℕ) (hk : 12 ≤ k) : EvenFive k (k-2) := by
  obtain ⟨U,Q,h,sz⟩ := Twelve.start.iterate k (by rw [show Twelve.D.card = 12 by decide +kernel];exact hk)
  obtain ⟨a,cov⟩ := h.irr.2.1
  obtain ⟨i,j,hi,hj,ne,eq⟩ := h.toShape.orient cov
  obtain ⟨s,p⟩ := h.toShape.sizes cov hj
  have d := h.toShape.display cov hj
  have clean : ∀ m ∈ U, m ∉ core → ¬ 3 ∣ m :=
    fun m hm off dvd => (by decide : ¬ 3 ∣ 5) (h.clean m hm off dvd)
  have sk := (d.discount p eq).mpr clean
  rw [sk,sz] at p
  exact ⟨U,sz,_,_,_,_,d,p⟩

def EvenOccurs (k s : ℕ) := ∃ D : Finset ℕ, D.card=k ∧ ∃ A E a c b,
  Display D A E a c b ∧ 2 ∣ A*E ∧ Sizes (output D A E) c 5 s

lemma EvenFive.even {k s : ℕ} (h : EvenFive k s) : EvenOccurs k s := by
  obtain ⟨D,sz,E,a,c,b,d,p⟩ := h
  exact ⟨D,sz,2,E,a,c,b,d,dvd_mul_right _ _,p⟩

/-- Theorem 18(4). The split row can be any even modulus. -/
theorem partFour (k s : ℕ) (hk : 8 ≤ k) :
    EvenOccurs k s ↔ s=5 ∨ s=k ∨ (12 ≤ k ∧ s=k-2) := by
  constructor
  · rintro ⟨D,sz,A,E,a,c,b,d,ev,p⟩
    rw [← sz]
    exact d.restriction p ev
  · rintro (rfl|rfl|⟨lo,rfl⟩)
    · exact (ends k hk).1.even
    · exact (ends _ hk).2.even
    · exact (discounted k lo).even

#print axioms Twelve.start
#print axioms discounted
#print axioms partFour
end Deletion.BinarySizes
