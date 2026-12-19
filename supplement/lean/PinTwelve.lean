import LastFour
namespace Deletion.Pin
open Finset
set_option autoImplicit false

def Separate (D : Finset ℕ) (b : ℕ → ℤ) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ¬ b i ≡ b j [ZMOD (i:ℤ)]

theorem existsSeparate {D : Finset ℕ} (mi : MIN D) : ∃ b, Separate D b := by
  obtain ⟨a,_,priv⟩ := mi
  let b (m : ℕ) := if h : m ∈ D then (priv m h).choose else 0
  have pr : ∀ i ∈ D, Hits a i (b i) ∧ ∀ j ∈ D, Hits a j (b i) → j = i := by
    intro i hi
    unfold b
    rw [dif_pos hi]
    exact (priv i hi).choose_spec
  exact ⟨b,fun i hi j hj ne eq => ne ((pr j hj).2 _ hi (eq.symm.trans (pr i hi).1))⟩

/-- Two excluded lifts of one class modulo n force the third lift. -/
theorem liftThree {n z t x y : ℤ}
    (a : z ≡ t [ZMOD n]) (h : z ≡ x [ZMOD n]) (k : z ≡ y [ZMOD n])
    (at' : ¬ z ≡ t [ZMOD n*3]) (ax : ¬ z ≡ x [ZMOD n*3])
    (ay : ¬ z ≡ y [ZMOD n*3]) (tx : ¬ t ≡ x [ZMOD n*3])
    (ty : ¬ t ≡ y [ZMOD n*3]) : x ≡ y [ZMOD n*3] := by
  obtain ⟨i,hi⟩ := a.dvd
  obtain ⟨j,hj⟩ := h.dvd
  obtain ⟨l,hl⟩ := k.dvd
  have aux {r s u v : ℤ} (e : r-z = n*u) (f : s-z = n*v)
      (c : u ≡ v [ZMOD 3]) : r ≡ s [ZMOD n*3] := by
    rw [Int.modEq_iff_dvd,show s-r = (s-z)-(r-z) by omega,f,e,← Int.mul_sub]
    exact mul_dvd_mul_left n c.dvd
  have zero : z-z = n*0 := by simp
  exact aux hj hl (threeAvoid (fun c => ax (aux zero hj c.symm))
    (fun c => ay (aux zero hl c.symm)) (fun c => at' (aux zero hi c.symm))
    (fun c => tx (aux hi hj c.symm)) (fun c => ty (aux hi hl c.symm)))

def Base (D : Finset ℕ) : Prop :=
  2 ∈ D ∧ ((4 ∈ D ∧ ((3 ∈ D ∧ 6 ∈ D) ∨ (3 ∈ D ∧ 12 ∈ D) ∨ (6 ∈ D ∧ 12 ∈ D))) ∨
    (3 ∈ D ∧ 6 ∈ D ∧ 12 ∈ D))

variable {D : Finset ℕ} {b : ℕ → ℤ}

theorem twelve (s : Separate D b) (base : Base D)
    {i j : ℕ} (hi : i ∈ D) (ni : i ∉ Five.D) (hj : j ∈ D) (nj : j ∉ Five.D) :
    b i ≡ b j [ZMOD 12] := by
  simp only [Five.D,mem_insert,mem_singleton] at ni nj
  obtain ⟨h2,rest⟩ := base
  have pair {p q : ℕ} (hp : p ∈ D) (np : p ≠ 2) (hq : q ∈ D) (nq : q ≠ 2) :
      b p ≡ b q [ZMOD 2] := twoAvoid
        (fun c => s 2 h2 p hp (Ne.symm np) c.symm)
        (fun c => s 2 h2 q hq (Ne.symm nq) c.symm)
  rcases rest with ⟨h4,cases⟩|⟨h3,h6,h12⟩
  · have pin {p q : ℕ} (hp : p ∈ D) (np : p ≠ 2) (mp : p ≠ 4)
        (hq : q ∈ D) (nq : q ≠ 2) (mq : q ≠ 4) : b p ≡ b q [ZMOD 4] := by
      have alt {w : ℕ} (hw : w ∈ D) (nw : w ≠ 2) (mw : w ≠ 4) :
          b 4 ≡ b w+2 [ZMOD 4] := by
        have u := pair h4 (by decide) hw nw
        have v : ¬ b 4 ≡ b w [ZMOD 4] := s 4 h4 w hw (Ne.symm mw)
        rw [Int.modEq_iff_dvd] at u v ⊢
        omega
      have eq := (alt hp np mp).symm.trans (alt hq nq mq)
      rw [Int.modEq_iff_dvd] at eq ⊢
      omega
    have pick : ∃ p ∈ D, ∃ q ∈ D, p ≠ q ∧ (p=3 ∨ p=6 ∨ p=12) ∧ (q=3 ∨ q=6 ∨ q=12) := by
      rcases cases with ⟨a,c⟩|⟨a,c⟩|⟨a,c⟩
      · exact ⟨3,a,6,c,by decide⟩
      · exact ⟨3,a,12,c,by decide⟩
      · exact ⟨6,a,12,c,by decide⟩
    obtain ⟨p,hp,q,hq,ne,pp,qq⟩ := pick
    have dp : (p:ℤ) ∣ 4*3 := by rcases pp with rfl|rfl|rfl <;> decide
    have dq : (q:ℤ) ∣ 4*3 := by rcases qq with rfl|rfl|rfl <;> decide
    exact liftThree (pin hp (by omega) (by omega) hq (by omega) (by omega))
      (pin hp (by omega) (by omega) hi (by omega) (by omega))
      (pin hp (by omega) (by omega) hj (by omega) (by omega))
      (fun c => s p hp q hq ne (c.of_dvd dp))
      (fun c => s p hp i hi (by omega) (c.of_dvd dp))
      (fun c => s p hp j hj (by omega) (c.of_dvd dp))
      (fun c => s q hq i hi (by omega) (c.of_dvd dq))
      (fun c => s q hq j hj (by omega) (c.of_dvd dq))
  · have alt {w : ℕ} (hw : w ∈ D) (nw : w ≠ 2) (mw : w ≠ 3)
        (vw : w ≠ 6) (tw : w ≠ 12) : b w ≡ b 12 + 6 [ZMOD 12] := by
      apply alternate12 _ _ _ (fun c => s 12 h12 w hw (Ne.symm tw) c.symm)
      have dv : (↑(3:ℕ):ℤ) ∣ 2*3 := by decide
      exact liftThree (pair h3 (by decide) h6 (by decide)) (pair h3 (by decide) hw nw)
        (pair h3 (by decide) h12 (by decide))
        (fun c => s 3 h3 6 h6 (by decide) (c.of_dvd dv))
        (fun c => s 3 h3 w hw (Ne.symm mw) (c.of_dvd dv))
        (fun c => s 3 h3 12 h12 (by decide) (c.of_dvd dv))
        (s 6 h6 w hw (Ne.symm vw)) (s 6 h6 12 h12 (by decide))
    exact (alt hi (by omega) (by omega) (by omega) (by omega)).trans
      (alt hj (by omega) (by omega) (by omega) (by omega)).symm

#print axioms existsSeparate
#print axioms liftThree
#print axioms twelve
end Deletion.Pin
