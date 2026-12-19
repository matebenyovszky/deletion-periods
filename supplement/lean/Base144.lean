import LastOne
namespace Deletion.Pin
open Finset
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def pool : Finset ℕ := {8,9,16,18,24,36,48,72,144}

private def forced (T : Finset ℕ) : Prop :=
  (∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ i ∣ 36 ∧ j ∣ 36) ∨
    ((8 ∈ T ∨ 24 ∈ T) ∧ 16 ∈ T ∧ 48 ∈ T)

private instance (T : Finset ℕ) : Decidable (forced T) := by
  unfold forced
  infer_instance

private theorem possibilities {T : Finset ℕ} (size : 6 ≤ T.card) (inc : T ⊆ pool)
    (no : ¬ (8 ∈ T ∧ 24 ∈ T)) : forced T := by
  have test : ∀ A ∈ pool.powerset, 6 ≤ A.card → ¬ (8 ∈ A ∧ 24 ∈ A) → forced A := by
    decide +kernel
  exact test T (mem_powerset.mpr inc) size no

variable {D T : Finset ℕ} {b : ℕ → ℤ}

/-- Four private representatives in a single class mod 36 would occupy
all four lifts. At least one of the four moduli must already divide 72. -/
private theorem fourLifts (s : Separate D b) (inc : T ⊆ pool) (sub : T ⊆ D)
    (size : 4 ≤ T.card) (pin : ∀ i ∈ T, ∀ j ∈ T, b i ≡ b j [ZMOD 36]) : False := by
  have has : ∃ d ∈ T, d ∣ 72 := by
    by_contra! h
    have test : ∀ m ∈ pool, ¬ m ∣ 72 → m ∈ ({16,48,144} : Finset ℕ) := by decide +kernel
    have bound := card_le_card (show T ⊆ ({16,48,144} : Finset ℕ) from
      fun m hm => test m (inc hm) (h m hm))
    rw [show ({16,48,144} : Finset ℕ).card = 3 by decide] at bound
    omega
  obtain ⟨d,hd,dv⟩ := has
  have alt (i : ℕ) (hi : i ∈ T.erase d) : b i ≡ b d + 36 [ZMOD 72] := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    have same := pin d hd i mem
    have diff : ¬ b d ≡ b i [ZMOD 72] := fun c =>
      s d (sub hd) i (sub mem) (Ne.symm ne) (c.of_dvd (Int.natCast_dvd_natCast.mpr dv))
    rw [Int.modEq_iff_dvd] at same diff ⊢
    omega
  have bound : (T.erase d).card ≤ (range 2).card := by
    apply card_le_card_of_injOn (fun i => ((b i % 144)/72).toNat)
    · intro i hi
      apply mem_range.mpr
      change ((b i % 144)/72).toNat < 2
      omega
    · intro i hi j hj eq
      change ((b i % 144)/72).toNat = ((b j % 144)/72).toNat at eq
      have same := (alt i hi).trans (alt j hj).symm
      have full : b i ≡ b j [ZMOD 144] := by
        unfold Int.ModEq at same ⊢
        omega
      have ii := (mem_erase.mp hi).2
      have jj := (mem_erase.mp hj).2
      have divides : ∀ m ∈ pool, m ∣ 144 := by decide +kernel
      by_contra ne
      exact s i (sub ii) j (sub jj) ne (full.of_dvd
        (Int.natCast_dvd_natCast.mpr (divides _ (inc ii))))
  rw [card_range,card_erase_of_mem hd] at bound
  omega

private theorem noSix (s : Separate D b) (inc : T ⊆ pool) (sub : T ⊆ D)
    (size : 6 ≤ T.card) (no : ¬ (8 ∈ T ∧ 24 ∈ T))
    (pin : ∀ i ∈ T, ∀ j ∈ T, b i ≡ b j [ZMOD 12]) : False := by
  rcases possibilities size inc no with ⟨p,hp,q,hq,ne,dp,dq⟩|⟨either,h16,h48⟩
  · let A := T \ {p,q}
    have rem : A ⊆ T := sdiff_subset
    have cnt : 4 ≤ A.card := by
      have pq : ({p,q} : Finset ℕ) ⊆ T := by
        intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl
        · exact hp
        · exact hq
      unfold A
      rw [card_sdiff_of_subset pq,card_pair ne]
      omega
    apply fourLifts s (rem.trans inc) (rem.trans sub) cnt
    intro i hi j hj
    have ni := (mem_sdiff.mp hi).2
    have nj := (mem_sdiff.mp hj).2
    simp only [mem_insert,mem_singleton] at ni nj
    have vp : (p:ℤ) ∣ 12*3 := Int.natCast_dvd_natCast.mpr dp
    have vq : (q:ℤ) ∣ 12*3 := Int.natCast_dvd_natCast.mpr dq
    exact liftThree (pin p hp q hq) (pin p hp i (rem hi)) (pin p hp j (rem hj))
      (fun c => s p (sub hp) q (sub hq) ne (c.of_dvd vp))
      (fun c => s p (sub hp) i (sub (rem hi)) (by omega) (c.of_dvd vp))
      (fun c => s p (sub hp) j (sub (rem hj)) (by omega) (c.of_dvd vp))
      (fun c => s q (sub hq) i (sub (rem hi)) (by omega) (c.of_dvd vq))
      (fun c => s q (sub hq) j (sub (rem hj)) (by omega) (c.of_dvd vq))
  · have pick : ∃ d ∈ T, d=8 ∨ d=24 := by
      rcases either with h|h
      · exact ⟨8,h,by decide⟩
      · exact ⟨24,h,by decide⟩
    obtain ⟨d,hd,which⟩ := pick
    have extra : ∃ w ∈ T, w ∉ ({8,16,24,48} : Finset ℕ) := by
      by_contra! h
      have le := card_le_card (show T ⊆ ({8,16,24,48} : Finset ℕ) from fun _ hm => h _ hm)
      rw [show ({8,16,24,48} : Finset ℕ).card = 4 by decide] at le
      omega
    obtain ⟨w,hw,nw⟩ := extra
    simp only [mem_insert,mem_singleton] at nw
    have dv : (d:ℤ) ∣ 24 := by rcases which with rfl|rfl <;> decide
    have mid (i : ℕ) (hi : i ∈ T) (n : d ≠ i) : b i ≡ b d + 12 [ZMOD 24] :=
      alternate24 _ _ (pin i hi d hd)
        (fun c => s d (sub hd) i (sub hi) n (c.symm.of_dvd dv))
    have fin (i : ℕ) (hi : i ∈ T) (n : d ≠ i) (u : 16 ≠ i) :
        b i ≡ b 16 + 24 [ZMOD 48] := by
      have same := (mid i hi n).trans (mid 16 h16 (by omega)).symm
      have diff : ¬ b 16 ≡ b i [ZMOD 48] := fun c =>
        s 16 (sub h16) i (sub hi) u (c.of_dvd (by decide : (↑(16:ℕ):ℤ) ∣ 48))
      rw [Int.modEq_iff_dvd] at same diff ⊢
      omega
    exact s 48 (sub h48) w (sub hw) (by omega)
      ((fin 48 h48 (by omega) (by decide)).trans (fin w hw (by omega) (by omega)).symm)

theorem noBase144 {D : Finset ℕ} (sub : D ⊆ Digit.divisors 144) (sz : D.card = 10)
    (mi : MIN D) : ¬ Base D := by
  intro base
  have ns : ¬ Five.D ⊆ D := by
    intro h
    rw [fiveObstruction mi h] at sz
    revert sz
    decide
  obtain ⟨b,s⟩ := existsSeparate mi
  let T := D \ Five.D
  have rem : T ⊆ D := sdiff_subset
  have cnt : 6 ≤ T.card := by
    have strict : D ∩ Five.D ⊂ Five.D :=
      ⟨inter_subset_right,fun h => ns (h.trans inter_subset_left)⟩
    have lt := card_lt_card strict
    rw [show Five.D.card = 5 by decide] at lt
    have eq := card_sdiff_add_card_inter D Five.D
    unfold T
    omega
  have inc : T ⊆ pool := by
    have h : Digit.divisors 144 \ Five.D = pool := by decide +kernel
    rw [← h]
    exact fun _ hm => mem_sdiff.mpr ⟨sub (rem hm),(mem_sdiff.mp hm).2⟩
  exact noSix s inc rem cnt
    (fun h => clearOfMin mi (by omega) base (.inl ⟨rem h.1,rem h.2⟩))
    (fun _ hi _ hj => twelve s base (rem hi) (mem_sdiff.mp hi).2 (rem hj) (mem_sdiff.mp hj).2)

#print axioms noBase144
end Deletion.Pin
