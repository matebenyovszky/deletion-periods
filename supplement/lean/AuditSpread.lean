import AuditSmall
import AuditCapacity
namespace Deletion.AuditData
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

def spread (N d : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | k+1,h => if h = 0 then false else
      spread N d k (cut h (mask N d (h.log2 % d)))

theorem spreadSound {N d : ℕ} (ok : Valid N d) (k h : ℕ) (bd : Bounded N h)
    (test : spread N d k h = true) :
    k ≤ ((bits N h).image (fun x => x % d)).card := by
  induction k generalizing h with
  | zero => omega
  | succ k ih =>
    rw [spread] at test
    split at test
    · contradiction
    rename_i nz
    let r := h.log2 % d
    let u := cut h (mask N d r)
    have orig (i : ℕ) (hit : u.testBit i = true) := ((bitCut ..).mp hit).1
    have le := ih u (fun i t => bd i (orig i t)) test
    apply Nat.succ_le_of_lt (lt_of_le_of_lt le _)
    apply card_lt_card
    constructor
    · apply image_mono
      intro i hi
      obtain ⟨lt,t⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨lt,orig i t⟩
    · intro rev
      have hit := Nat.testBit_log2 nz
      have mem : r ∈ (bits N h).image (fun x => x % d) :=
        mem_image.mpr ⟨h.log2,mem_filter.mpr ⟨mem_range.mpr (bd _ hit),hit⟩,rfl⟩
      obtain ⟨i,hi,eq⟩ := mem_image.mp (rev mem)
      obtain ⟨lt,b⟩ := mem_filter.mp hi
      have small : r < d := Nat.mod_lt _ ok.1
      apply ((bitCut ..).mp b).2
      apply (bitMask ok (mem_range.mp lt) small).mpr
      exact Int.natCast_modEq_iff.mpr (Eq.trans eq (Nat.mod_eq_of_lt small).symm)

theorem transport {N p e q h : ℕ} {a : ℕ → ℤ} {U : Finset ℕ}
    (pos : 0 < N) (div : p^e ∣ N) (per : ∀ m ∈ U, m ∣ N) (t : ℤ)
    (holes : ∀ i < N, h.testBit i = true → Hole U (fun m => a m + t) (i:ℤ))
    (size : q ≤ ((bits N h).image (fun i => i % (p^e))).card) :
    Source U a p e q := by
  let d := p^e
  let f (i : ℕ) := (((i:ℤ)-t) % (N:ℤ)).toNat
  let g (j : ℕ) := (((j:ℤ)+t) % (d:ℤ)).toNat
  let H := (bits N h).image f
  refine Or.inr ⟨H,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨lt,b⟩ := mem_filter.mp hi
    rintro ⟨m,hm,hit⟩
    have eq := (norm pos ((i:ℤ)-t)).2.of_dvd (Int.natCast_dvd_natCast.mpr (per m hm))
    have z := Int.ModEq.add_right t (eq.trans hit)
    rw [sub_add_cancel] at z
    exact holes i (mem_range.mp lt) b ⟨m,hm,z⟩
  · let proj (i : ℕ) := i % d
    have sub : (bits N h).image proj ⊆ (H.image proj).image g := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      refine mem_image.mpr ⟨proj (f i),mem_image_of_mem _ (mem_image_of_mem _ hi),?_⟩
      have eq := (norm pos ((i:ℤ)-t)).2.of_dvd (Int.natCast_dvd_natCast.mpr div)
      have mod : (f i:ℤ) ≡ (proj (f i):ℤ) [ZMOD (d:ℤ)] :=
        Int.natCast_modEq_iff.mpr (Nat.mod_mod _ _).symm
      have z := Int.ModEq.add_right t (eq.trans mod)
      rw [sub_add_cancel] at z
      unfold g
      rw [← show (i:ℤ) % (d:ℤ) = _ from z,← Int.natCast_emod]
      exact Int.toNat_natCast _
    exact size.trans ((card_le_card sub).trans card_image_le)
#print axioms spreadSound
#print axioms transport
end Deletion.AuditData
