import Monotone
namespace Deletion
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Five

def D : Finset ℕ := {2,3,4,6,12}
def res : ℕ → ℤ
  | 4 => 1
  | 6 => 5
  | 12 => 7
  | _ => 0

lemma cover : Covers D res := by
  intro z
  have check : ∀ i : Fin 12, ∃ m ∈ D, m ∣ 12 ∧ (i.val:ℤ) % m = res m % m := by
    decide +kernel
  have lo : 0 ≤ z%12 := Int.emod_nonneg _ (by decide)
  have hi : z%12 < 12 := Int.emod_lt_of_pos _ (by decide)
  obtain ⟨m,hm,dv,hit⟩ := check ⟨(z%12).toNat,by omega⟩
  have eq : z ≡ ((z%12).toNat:ℤ) [ZMOD 12] := by
    rw [Int.toNat_of_nonneg lo]
    unfold Int.ModEq
    rw [Int.emod_emod]
  have hd : (m:ℤ) ∣ 12 := Int.natCast_dvd_natCast.mpr dv
  exact ⟨m,hm,(Int.ModEq.of_dvd hd eq).trans hit⟩

def row (a : Fin 2) (b : Fin 3) (c : Fin 4) (d : Fin 6) : ℕ → ℤ
  | 2 => a.val
  | 3 => b.val
  | 4 => c.val
  | 6 => d.val
  | _ => 0

lemma finite : ∀ (a : Fin 2) (b : Fin 3) (c : Fin 4) (d : Fin 6),
    ∀ m ∈ D, ∃ x : Fin 12, ∀ n ∈ D, (x.val:ℤ) % n = row a b c d n → n=m := by
  decide +kernel

def modFin (z : ℤ) (m : ℕ) (pos : 0 < m) : Fin m :=
  ⟨(z%(m:ℤ)).toNat,by
    have := Int.emod_lt_of_pos z (show 0 < (m:ℤ) by omega)
    omega⟩

lemma modVal (z : ℤ) (m : ℕ) (pos : 0 < m) :
    ((modFin z m pos).val:ℤ) = z%(m:ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem irr : IRR D := by
  refine ⟨by unfold Good; decide +kernel,⟨res,cover⟩,?_⟩
  rintro ⟨T,ts,r,cov⟩
  let f (n : ℕ) := r n - r 12
  let a := modFin (f 2) 2 (by decide)
  let b := modFin (f 3) 3 (by decide)
  let c := modFin (f 4) 4 (by decide)
  let d := modFin (f 6) 6 (by decide)
  have eq : ∀ n ∈ D, row a b c d n = f n%(n:ℤ) := by
    intro n hn
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · exact modVal (f 2) 2 (by decide)
    · exact modVal (f 3) 3 (by decide)
    · exact modVal (f 4) 4 (by decide)
    · exact modVal (f 6) 6 (by decide)
    · simp [row,f]
  apply ts.2
  intro m hm
  obtain ⟨x,only⟩ := finite a b c d m hm
  obtain ⟨n,hn,hit⟩ := cov ((x.val:ℤ) + r 12)
  have z : (x.val:ℤ) ≡ f n [ZMOD (n:ℤ)] := by
    apply Int.ModEq.add_right_cancel' (r 12)
    rw [show f n + r 12 = r n from sub_add_cancel _ _]
    exact hit
  have hh : (x.val:ℤ) % n = row a b c d n := by
    rw [eq n (ts.1 hn)]
    exact z
  exact only n (ts.1 hn) hh ▸ hn

end Five

theorem allSizes (k : ℕ) (hk : 5 ≤ k) :
    ∃ D : Finset ℕ, IRR D ∧ D.card = k := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨Five.D,Five.irr,by decide +kernel⟩
  | succ k _ ih =>
    obtain ⟨D,h,len⟩ := ih
    obtain ⟨V,hv,sz,_⟩ := increase h
    exact ⟨V,hv,by omega⟩

#print axioms Five.irr
#print axioms allSizes
end Deletion
