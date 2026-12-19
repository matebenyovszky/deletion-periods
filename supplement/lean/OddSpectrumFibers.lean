import OddSpectrumCode
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {a x y z b i j : ℕ} {S T U V : Finset ℕ}

open scoped Classical
noncomputable section

def spectrumFiber (a b : ℕ) :=
  (candidates 3 a).filter fun D => gridPoint a D = (b : ℚ)

lemma pickBits (p : ℕ × ℕ) (h : p ∈ spectrumPairs a b) :
    ∃ U ⊆ range p.2, b + 2 * bitSum U = 2^p.1 + 2^p.2 := by
  obtain ⟨x,y⟩ := p
  obtain ⟨_,_,d,hd,eq⟩ := memSpectrumPairs.mp h
  obtain ⟨U,⟨sub,code⟩,_⟩ := evenDeduction y d hd
  exact ⟨U,sub,by rw [code];exact eq⟩

theorem fiberCount (a b : ℕ) :
    (spectrumFiber a b).card = (spectrumPairs a b).card := by
  choose bits prop using (pickBits (a:=a) (b:=b))
  symm
  refine card_bij (fun p h => family 3 a (levels a p.1 p.2 (bits p h))) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    obtain ⟨lt,hi,_⟩ := memSpectrumPairs.mp h
    obtain ⟨sub,code⟩ := prop (x,y) h
    exact mem_filter.mpr ⟨mem_image.mpr ⟨_,(levelsFacts lt hi sub).1,rfl⟩,
      (levelsValue lt hi sub).mpr code⟩
  · rintro ⟨x,y⟩ h ⟨i,j⟩ k eq
    obtain ⟨lt,hi,_⟩ := memSpectrumPairs.mp h
    obtain ⟨lt',hi',_⟩ := memSpectrumPairs.mp k
    obtain ⟨e,f⟩ := pairUnique lt hi (prop _ h).1 lt' hi' (prop _ k).1 eq
    exact Prod.ext e f
  · intro D hD
    obtain ⟨cand,val⟩ := mem_filter.mp hD
    obtain ⟨S,hs,rfl⟩ := mem_image.mp cand
    obtain ⟨x,y,U,lt,hi,sub,rfl⟩ := splitLevels hs
    have code := (levelsValue lt hi sub).mp val
    have h : (x,y) ∈ spectrumPairs a b :=
      memSpectrumPairs.mpr ⟨lt,hi,bitSum U,bitBound sub,code⟩
    refine ⟨(x,y),h,?_⟩
    obtain ⟨bound,eq⟩ := prop (x,y) h
    change b + 2 * bitSum (bits (x,y) h) = 2^x + 2^y at eq
    have same : bits (x,y) h = U :=
      bitInj y (mem_powerset.mpr bound) (mem_powerset.mpr sub) (by omega)
    rw [same]

theorem fiberOdd (a b : ℕ) (hb : Odd b) :
    (spectrumFiber a b).card =
      if ∃ x : ℕ, 1 ≤ x ∧ x < a ∧ b = 2^x + 1 then 1 else 0 := by
  rw [fiberCount,cardSpectrumPairsOdd a b hb]

theorem fiberEven (a b : ℕ) (hb : Even b) :
    (spectrumFiber a b).card = (spectrumIntervals a b).card := by
  rw [fiberCount,cardSpectrumPairsEven a b hb]

theorem fiberNonempty (a b : ℕ) (ha : 2 ≤ a) :
    (spectrumFiber a b).Nonempty ↔ b ∈ spectrumValues a := by
  rw [memSpectrumValues a b ha,← card_pos,← card_pos,fiberCount]

#print axioms pickBits
#print axioms fiberCount
#print axioms fiberOdd
#print axioms fiberEven
#print axioms fiberNonempty
end
end Deletion.Extremal
