import DeletionPeriod
import BinaryCertificate
import Parity

namespace Deletion.Period
open Finset Block
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

def Attain (r k : ℕ) : Prop :=
  ∃ T D : Finset ℕ, Good D ∧ T ⊂ D ∧ MIN T ∧ MIN D ∧
    T.card = r ∧ D.card = k ∧ T.lcm id = 9*2^(r-5)

lemma doubled {T : Finset ℕ} :
    (double T).lcm id = 2*T.lcm id := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro m hm
    rcases memDouble.mp hm with rfl|⟨t,ht,rfl⟩
    · exact dvd_mul_right _ _
    · exact mul_dvd_mul_left _ (show t ∣ T.lcm id from dvd_lcm ht)
  · have d : 2 ∣ (double T).lcm id := dvd_lcm (memDouble.mpr (Or.inl rfl))
    obtain ⟨k,e⟩ := d
    rw [e]
    apply mul_dvd_mul_left
    apply Finset.lcm_dvd
    intro t ht
    have dt : 2*t ∣ (double T).lcm id := dvd_lcm (memDouble.mpr (Or.inr ⟨t,ht,rfl⟩))
    rw [e] at dt
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dt

lemma step {r k : ℕ} (hr : 5 ≤ r) (a : Attain r k) :
    Attain (r+1) (k+1) := by
  obtain ⟨T,D,g,sub,mt,md,rt,kd,eq⟩ := a
  have gt : Good T := fun m hm => g m (sub.1 hm)
  have ss : double T ⊂ double D := by
    constructor
    · intro n hn
      rcases memDouble.mp hn with rfl|⟨m,hm,rfl⟩
      · exact memDouble.mpr (Or.inl rfl)
      · exact memDouble.mpr (Or.inr ⟨m,sub.1 hm,rfl⟩)
    · intro bad
      have h := Finset.card_le_card bad
      rw [cardDouble gt,cardDouble g] at h
      have := card_lt_card sub
      omega
  refine ⟨double T,double D,goodDouble g,ss,Parity.forward gt mt,Parity.forward g md,
    by rw [cardDouble gt,rt],by rw [cardDouble g,kd],?_⟩
  rw [doubled,eq,show r+1-5 = r-5+1 by omega,
    pow_succ',Nat.mul_left_comm]

def SeedAt (T D : Finset ℕ) (a : ℕ) : Prop :=
  Good D ∧ T ⊂ D ∧ MIN D ∧ 0 < a ∧ a*9 ∈ D ∧ a*9 ∉ T ∧
  ∀ m ∈ D, m ∣ a*9*5

lemma expandOne {T D : Finset ℕ} {a : ℕ} (seed : SeedAt T D a) :
    ∃ V, SeedAt T V (a*2) ∧ V.card = D.card+1 := by
  obtain ⟨g,sub,md,ha,he,miss,old⟩ := seed
  have b := binaryBlock a ha
  have ss : T ⊂ expand (a*9) (Binary a) D := by
    have e : expand (a*9) (Binary a) T = T := if_neg miss
    rw [← e]
    exact ⟨(b.order old sub.1 (Finset.Subset.refl _)).mpr sub.1,
     fun h => sub.2 ((b.order old (Finset.Subset.refl _) sub.1).mp h)⟩
  refine ⟨expand (a*9) (Binary a) D,⟨?_,ss,b.imageMin old (Finset.Subset.refl _) md,
    by omega,?_,?_,?_⟩,?_⟩
  · intro m hm
    rcases (memExpand _ _ _ _).mp hm with ⟨md',_⟩|⟨mb,_⟩
    · exact g m md'
    · simp only [Binary, Finset.mem_insert, Finset.mem_singleton] at mb
      omega
  · rw [show a*2*9 = a*9*2 by omega]
    exact (memExpand _ _ _ _).mpr (Or.inr ⟨b.top,he⟩)
  · intro hs
    rw [show a*2*9 = a*9*2 by omega] at hs
    exact b.fresh b.top (old _ (sub.1 hs))
  · intro m hm
    rcases (memExpand _ _ _ _).mp hm with ⟨md',_⟩|⟨mb,_⟩
    · rw [show a*2*9*5 = (a*9*5)*2 by omega]
      exact dvd_mul_of_dvd_left (old m md') _
    · rw [show a*2*9*5 = (a*9*2)*5 by omega]
      exact dvd_mul_of_dvd_left (b.divides mb) _
  · have dis : Disjoint (D.erase (a*9)) (Binary a) := Finset.disjoint_left.mpr
      (fun m hh mb => b.fresh mb (old m (Finset.mem_erase.mp hh).2))
    rw [expand,if_pos he,Finset.card_union_of_disjoint dis,Finset.card_erase_of_mem he,b.size]
    have := Finset.card_pos.mpr (show D.Nonempty from ⟨_,he⟩)
    omega

lemma extend {T D : Finset ℕ} {a : ℕ} (seed : SeedAt T D a)
    (n : ℕ) : ∃ V b, SeedAt T V b ∧ V.card = D.card+n := by
  induction n with
  | zero => exact ⟨D,a,seed,rfl⟩
  | succ n ih =>
    obtain ⟨V,b,hv,h⟩ := ih
    obtain ⟨W,hw,e⟩ := expandOne hv
    exact ⟨W,_,hw,by omega⟩

lemma verify (U : Finset ℕ) (a w : ℕ → ℤ) (L : ℕ)
    (pos : 0 < L)
    (test : ∀ i : Fin L, ∃ m ∈ U, m ∣ L ∧ (i.val:ℤ) % m = a m % m)
    (priv : ∀ m ∈ U, w m % m = a m % m ∧ ∀ n ∈ U, w m % n = a n % n → n = m) : MIN U :=
  ⟨a,BinarySizes.finiteCover U a L pos test,fun m hm => ⟨w m,priv m hm⟩⟩

def T9 : Finset ℕ := {2,4,3,9,18,36,16,24,48}
lemma minT9 : MIN T9 :=
  verify _ (fun m => if m = 2 then 0 else if m = 4 then 1 else if m = 3 then 0 else if m = 9 then 1 else if m = 18 then 7 else if m = 36 then 31 else if m = 16 then 3 else if m = 24 then 23 else if m = 48 then 11 else 0)
    (fun m => if m = 2 then 2 else if m = 4 then 5 else if m = 3 then 15 else if m = 9 then 55 else if m = 18 then 7 else if m = 36 then 31 else if m = 16 then 35 else if m = 24 then 23 else if m = 48 then 11 else 0) 144
    (by decide) (by unfold T9; decide +kernel) (by unfold T9; decide +kernel)

def D9 : Finset ℕ := {2,4,3,9,18,36,16,24,48,144,72,32,288}
lemma minD9 : MIN D9 :=
  verify _ (fun m => if m = 2 then 0 else if m = 4 then 1 else if m = 3 then 3 else if m = 9 then 5 else if m = 18 then 13 else if m = 36 then 35 else if m = 16 then 3 else if m = 24 then 7 else if m = 48 then 11 else if m = 144 then 43 else if m = 72 then 47 else if m = 32 then 11 else if m = 288 then 91 else 0)
    (fun m => if m = 2 then 2 else if m = 4 then 1 else if m = 3 then 15 else if m = 9 then 23 else if m = 18 then 283 else if m = 36 then 71 else if m = 16 then 19 else if m = 24 then 7 else if m = 48 then 155 else if m = 144 then 187 else if m = 72 then 47 else if m = 32 then 235 else if m = 288 then 91 else 0) 288
    (by decide) (by unfold D9; decide +kernel) (by unfold D9; decide +kernel)

theorem start9 (k : ℕ) (hk : 13 ≤ k) : Attain 9 k := by
  have seed : SeedAt T9 D9 32 := by
    refine ⟨?_,?_,minD9,by decide,?_,?_,?_⟩
    all_goals (simp only [Good,D9,T9]; decide +kernel)
  obtain ⟨V,b,⟨g,sub,md,_⟩,len⟩ := extend seed (k-13)
  have sz : D9.card = 13 := by unfold D9; decide +kernel
  exact ⟨T9,V,g,sub,minT9,md,by unfold T9; decide +kernel,
    by omega,by unfold T9; decide +kernel⟩

def T10 : Finset ℕ := {2,3,4,8,9,18,32,36,48,96}
lemma minT10 : MIN T10 :=
  verify _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 4 then 1 else if m = 8 then 3 else if m = 9 then 1 else if m = 18 then 7 else if m = 32 then 7 else if m = 36 then 31 else if m = 48 then 47 else if m = 96 then 23 else 0)
    (fun m => if m = 2 then 2 else if m = 3 then 15 else if m = 4 then 5 else if m = 8 then 11 else if m = 9 then 55 else if m = 18 then 79 else if m = 32 then 71 else if m = 36 then 31 else if m = 48 then 47 else if m = 96 then 23 else 0) 288
    (by decide) (by unfold T10; decide +kernel) (by unfold T10; decide +kernel)

def D10 : Finset ℕ := {2,3,4,8,9,18,32,36,48,96,72,144,288}
lemma minD10 : MIN D10 :=
  verify _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 4 then 1 else if m = 8 then 3 else if m = 9 then 1 else if m = 18 then 5 else if m = 32 then 7 else if m = 36 then 7 else if m = 48 then 31 else if m = 96 then 23 else if m = 72 then 47 else if m = 144 then 143 else if m = 288 then 247 else 0)
    (fun m => if m = 2 then 2 else if m = 3 then 15 else if m = 4 then 13 else if m = 8 then 11 else if m = 9 then 55 else if m = 18 then 95 else if m = 32 then 71 else if m = 36 then 151 else if m = 48 then 31 else if m = 96 then 215 else if m = 72 then 47 else if m = 144 then 143 else if m = 288 then 247 else 0) 288
    (by decide) (by unfold D10; decide +kernel) (by unfold D10; decide +kernel)

theorem start10 (k : ℕ) (hk : 13 ≤ k) : Attain 10 k := by
  have seed : SeedAt T10 D10 32 := by
    refine ⟨?_,?_,minD10,by decide,?_,?_,?_⟩
    all_goals (simp only [Good,D10,T10]; decide +kernel)
  obtain ⟨V,b,⟨g,sub,md,_⟩,len⟩ := extend seed (k-13)
  have sz : D10.card = 13 := by unfold D10; decide +kernel
  exact ⟨T10,V,g,sub,minT10,md,by unfold T10; decide +kernel,
    by omega,by unfold T10; decide +kernel⟩

theorem sharp (r k : ℕ) (h : (r = 9 ∧ 13 ≤ k) ∨ (10 ≤ r ∧ r+3 ≤ k)) :
    Attain r k := by
  rcases h with ⟨rfl,hk⟩|⟨hr,hk⟩
  · exact start9 k hk
  · induction r, hr using Nat.le_induction generalizing k with
    | base => exact start10 k hk
    | succ r hr ih =>
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      exact step (by omega) (ih k (by omega))

#print axioms sharp
end Deletion.Period
