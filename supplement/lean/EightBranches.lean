import EightSibling
namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {a c : ℕ → ℤ} {b r s : ℕ}

/-- If 4 takes the common binary parent, it subsumes both 8 and 24. -/
theorem takeParent (d : Display Seed8_6.D 2 3 a c b) (eq : c 4%4 = a 8%4) :
    Covers Seed8_6.T1 c := by
  have split : ∀ m ∈ output Seed8_6.D 2 3, m ∈ Seed8_6.T1 ∨ m=8 ∨ m=24 := by decide +kernel
  have h8 : c 8 = a 8 := d.retained _ (by decide +kernel)
  have h24 : c 24 = a 24 := d.retained _ (by decide +kernel)
  have hh := (sibling d).1
  intro x
  obtain ⟨m,hm,hit⟩ := d.cover x
  rcases split m hm with old|rfl|rfl
  · exact ⟨m,old,hit⟩
  · have t : x%8 = c 8%8 := hit
    rw [h8] at t
    exact ⟨4,by decide +kernel,show x%4 = c 4%4 from (show x%4 = a 8%4 from Int.ModEq.of_dvd (by decide : (4:ℤ) ∣ 8) t).trans eq.symm⟩
  · have t : x%24 = c 24%24 := hit
    rw [h24] at t
    exact ⟨4,by decide +kernel,show x%4 = c 4%4 from (show x%4 = a 24%4 from Int.ModEq.of_dvd (by decide : (4:ℤ) ∣ 24) t).trans (hh.symm.trans eq.symm)⟩

private theorem glue (x y : ℤ) (h3 : x%3=y%3) (h8 : x%8=y%8) : x%24=y%24 := by omega

private theorem thirdOfThree (x y z w : ℤ)
    (xy : x%3 ≠ y%3) (xz : x%3 ≠ z%3) (zy : z%3 ≠ y%3)
    (wy : w%3 ≠ y%3) (wz : w%3 ≠ z%3) : x%3 = w%3 := by omega
private theorem choose8 (x y z : ℤ) (xy : x%4 = y%4) (yz : y%4 = z%4)
    (ne : y%8 ≠ z%8) (miss : x%8 ≠ y%8) : x%8 = z%8 := by omega
private theorem choose4 (x y z : ℤ) (xy : x%2 = y%2) (yz : y%2 = z%2)
    (ne : y%4 ≠ z%4) (miss : x%4 ≠ y%4) : x%4 = z%4 := by omega
private theorem other (x y z : ℤ) (xz : x%2 ≠ z%2) (yz : y%2 ≠ z%2) :
    x%2 = y%2 := by omega
private theorem project4 (x y : ℤ) (h : x%12 = y%12) : x%4=y%4 :=
  Int.ModEq.of_dvd (by decide : (4:ℤ) ∣ 12) h
private theorem project3 (x y : ℤ) (h : x%12 = y%12) : x%3=y%3 :=
  Int.ModEq.of_dvd (by decide : (3:ℤ) ∣ 12) h
private theorem child (x y z : ℤ) (b : ℕ) (bit : b ≤ 1) (sh : x%4 = (z+6*(b:ℤ))%4)
    (ll : y%12 = (z+6*((1-b:ℕ):ℤ))%12) :
    x%2 = z%2 ∧ y%2 = z%2 ∧ y%4 ≠ x%4 ∧ y%3 = z%3 := by
  have y4 := project4 _ _ ll
  have y3 := project3 _ _ ll
  clear ll
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · change y%4 = (z+6*1)%4 at y4
    change y%3 = (z+6*1)%3 at y3
    change x%4 = (z+6*0)%4 at sh
    omega
  · change y%4 = (z+6*0)%4 at y4
    change y%3 = (z+6*0)%3 at y3
    change x%4 = (z+6*1)%4 at sh
    omega

/-- On the opposite orientation the retained 3-row and the long
12-row leave just the ternary label of the retained 24-row. -/
theorem leaveParent (d : Display Seed8_6.D 2 3 a c b) (ne : c 4%4 ≠ a 8%4) :
    Covers Seed8_6.T0 c := by
  have h2 : c 2 = a 2 := d.retained _ (by decide +kernel)
  have h3 : c 3 = a 3 := d.retained _ (by decide +kernel)
  have h8 : c 8 = a 8 := d.retained _ (by decide +kernel)
  have h24 : c 24 = a 24 := d.retained _ (by decide +kernel)
  obtain ⟨same,diff⟩ := sibling d
  obtain ⟨p,q,u,v,w⟩ := siblingParity d
  have bit := d.bit
  have short : c 4%4 = (a 6+6*(b:ℤ))%4 := d.short
  have long : c 12%12 = (a 6+6*((1-b:ℕ):ℤ))%12 := d.long
  obtain ⟨hp,hq,hn,hr⟩ := child _ _ _ _ bit short long
  have t := other _ _ _ p u
  have cc := choose4 (c 12) (c 4) (a 8) (hq.trans hp.symm) (hp.trans t) ne hn
  intro x
  by_cases two : x%2 = c 2%2
  · exact ⟨2,by decide +kernel,two⟩
  by_cases three : x%3 = c 3%3
  · exact ⟨3,by decide +kernel,three⟩
  by_cases four : x%4 = c 4%4
  · exact ⟨4,by decide +kernel,four⟩
  rw [h2] at two
  rw [h3] at three
  have parent : x%4 = a 8%4 := choose4 _ _ _ ((other _ _ _ two p).trans hp.symm) (hp.trans t) ne four
  by_cases six : x%3 = a 6%3
  · exact ⟨12,by decide +kernel,eqTwelve (parent.trans cc.symm) (six.trans hr.symm)⟩
  by_cases eight : x%8 = c 8%8
  · exact ⟨8,by decide +kernel,eight⟩
  have x3 : x%3 = c 24%3 := by rw [h24];exact thirdOfThree _ _ _ _ three six q v w
  have x8 : x%8 = c 24%8 := by rw [h24];rw [h8] at eight;exact choose8 _ _ _ parent same diff eight
  exact ⟨24,by decide +kernel,show x%24 = c 24%24 from (by exact glue x (c 24) x3 x8)⟩

theorem sixBoth (d : Display Seed8_6.D 2 3 a c b)
    (p : Sizes (output Seed8_6.D 2 3) c r s) : r = 6 ∧ (s = 6 ∨ s = 7) := by
  have low := freeLower d.good (by decide : 6 ≤ 8) (by decide +kernel)
  obtain ⟨T,ts,st,f,cov⟩ := p.free
  obtain ⟨V,vs,sv,fix⟩ := p.fixed
  have minR := low T ts f cov
  have minS := low V vs c fix
  have maxR := p.lower _ (by decide +kernel : Seed8_6.T0 ⊆ output Seed8_6.D 2 3) _ Seed8_6.cv0
  rw [show Seed8_6.T0.card = 6 by decide +kernel] at maxR
  by_cases eq : c 4%4 = a 8%4
  · have h := p.displayed _ (by decide +kernel : Seed8_6.T1 ⊆ output Seed8_6.D 2 3) (takeParent d eq)
    rw [show Seed8_6.T1.card = 7 by decide +kernel] at h
    omega
  · have h := p.displayed _ (by decide +kernel : Seed8_6.T0 ⊆ output Seed8_6.D 2 3) (leaveParent d eq)
    rw [show Seed8_6.T0.card = 6 by decide +kernel] at h
    omega

#print axioms takeParent
#print axioms leaveParent
#print axioms sixBoth
end Deletion.BinarySizes

