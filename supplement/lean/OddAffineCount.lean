import OddUnits
import OddClasses
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {n a : ℕ} {S : Finset ℕ} {R : Finset (ℕ → ℤ)}

theorem orbitCard (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card)
    (rep : Representatives (family n a S) (Translates (family n a S)) R)
    (r : ℕ → ℤ) (hr : r ∈ R) [DecidablePred (Affine (family n a S) (n*2^a) r)] :
    (R.filter (Affine (family n a S) (n*2^a) r)).card = n.totient := by
  classical
  have cr := (rep.1 _ hr).1
  let U := (range n).filter (fun i => n.Coprime i)
  have per : ∀ m ∈ family n a S, m ∣ n*2^a := by
    rw [← familyPeriod hn odd sub];exact fun _ hm => dvd_lcm hm
  have lift (i : ℕ) (hi : i ∈ U) := unitLift odd a i (mem_filter.mp hi).2
  choose! g unit eq using lift
  have pick (i : ℕ) (hi : i ∈ U) := rep.2.2 _ (scaleCovers per (unit i hi) cr)
  choose! f mem tr using pick
  have inj : Set.InjOn f ↑U := by
    intro i hi j hj same
    have q := tr i hi
    rw [same] at q
    have e := multiplierUnique hn odd sub many cr (q.join (tr j hj))
    have mod := (eq i hi).symm.trans (e.trans (eq j hj))
    exact (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1)).symm.trans
      (Eq.trans mod (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)))
  have exactImg : U.image f = R.filter (Affine (family n a S) (n*2^a) r) := by
    ext s
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem i hi,g i,unit i hi,tr i hi⟩
    · intro h
      obtain ⟨hs,u,hu,mt⟩ := mem_filter.mp h
      have hi : u%n ∈ U := mem_filter.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),unitReduce hu⟩
      have rel := scaleSame hn odd sub many cr (unit _ hi) hu
        ((eq _ hi).trans (show u%n ≡ u [MOD n] from Nat.mod_mod _ _))
      exact mem_image.mpr ⟨_,hi,rep.2.1 _ (mem _ hi) s hs
        ((tr _ hi).reverse.chain (rel.chain mt))⟩
  rw [← exactImg,card_image_of_injOn inj]
  exact (Nat.totient_eq_card_coprime _).symm

theorem affineCount (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) :
    ∃ Q : Finset (ℕ → ℤ), Q.card = (n-1).factorial / n.totient ∧
      Q.card * n.totient = (n-1).factorial ∧
      Representatives (family n a S) (Affine (family n a S) (n*2^a)) Q := by
  classical
  obtain ⟨R,size,rep⟩ := translations hn odd sub many
  obtain ⟨Q,eq,reps⟩ := finiteClasses (Affine (family n a S) (n*2^a))
    (Affine.refl _ _) (fun _ _ _ h k => h.trans k) (fun _ _ h => h.affine)
    rep (fun r hr => orbitCard hn odd sub many rep r hr)
  have pos := Nat.totient_pos.mpr (by omega : 0 < n)
  refine ⟨Q,?_,eq.symm.trans size,reps⟩
  rw [← size,eq,Nat.mul_div_cancel _ pos]

theorem primeAffine (hp : n.Prime) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) :
    ∃ Q : Finset (ℕ → ℤ), Q.card = (n-2).factorial ∧
      Representatives (family n a S) (Affine (family n a S) (n*2^a)) Q := by
  obtain ⟨Q,_,eq,rep⟩ := affineCount hp.one_lt odd sub many
  have hn := hp.one_lt
  rw [Nat.totient_prime hp] at eq
  refine ⟨Q,?_,rep⟩
  apply Nat.mul_right_cancel (by omega : 0 < n-1)
  rw [eq,Nat.mul_comm,← show n-2+1 = n-1 by omega,Nat.factorial_succ]
#print axioms primeAffine
#print axioms orbitCard
#print axioms affineCount
end Deletion.Extremal.TwoShapes

