import AuditGraph
import AuditNeg0
import AuditTargets0
import AuditTargets1
import AuditTargets2
import AuditTargets3
namespace Deletion.AuditData
open Finset
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

lemma badSubset {U W : Finset ℕ} (sub : U ⊆ W) (bad : ¬ ∃ a, Private U a) :
    ¬ ∃ a, Private W a := by
  rintro ⟨a,p⟩
  apply bad
  refine ⟨a,?_⟩
  intro m hm
  obtain ⟨x,hit,only⟩ := p _ (sub hm)
  exact ⟨x,hit,fun n hn => only n (sub hn)⟩

theorem smallStep (W : Finset ℕ) (hw : W ∈ small.toFinset)
    (V : Finset ℕ) (hv : V ∈ small.toFinset) :
    W ∪ V ∈ small.toFinset ∨ Reject 9 10 (W ∪ V) := by
  have check : ∀ U ∈ small, ∀ T ∈ small, U ∪ T ∈ small ∨
      ∃ B ∈ negList.take 4, B ⊆ U ∪ T := by decide +kernel
  rcases check W (List.mem_toFinset.mp hw) V (List.mem_toFinset.mp hv) with keep|⟨B,hb,inc⟩
  · exact Or.inl (List.mem_toFinset.mpr keep)
  refine Or.inr (Or.inl (badSubset inc ?_))
  change B ∈ [({2,3,4,6,9,16,18,36} : Finset ℕ),{2,3,4,9,12,16,18,36},
      {2,3,6,8,9,12,24},{2,4,6,9,12,16,18,36}] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl
  · exact neg00
  · exact neg01
  · exact neg02
  · exact neg03

def Complete (b : ℕ) (C : List (Finset ℕ)) : Prop :=
  ∀ V, Good V → V.card ≤ b → MIN V → (∃ a, Private V a ∧ ¬ Covers V a) → V ∈ C

def Projects (U : Finset ℕ) (p e q : ℕ) : Prop :=
  ∀ a, Private U a → ¬ Covers U a → Source U a p e q

theorem smallAudit (catalogue : Complete 9 small)
    (p0 : Projects {2,3,4,9,16,18,24,36,48} 3 2 3)
    (p1 : Projects {2,4,6,9,16,18,24,36,48} 3 2 3)
    (p2 : Projects {2,4,9,12,16,18,24,36,48} 3 2 3) :
    Audit 9 10 small.toFinset small.toFinset := by
  refine ⟨fun V g le mi inc => List.mem_toFinset.mpr (catalogue V g le mi inc),
    fun _ h => h,smallStep,?_⟩
  intro W hw
  have mem := List.mem_toFinset.mp hw
  have size := smallSize W mem
  refine ⟨fun h => by omega,?_⟩
  intro a priv no
  simp only [small,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact target08 a no (p0 a priv no)
  · exact target36 a no (Or.inl rfl)
  · exact target45 a no (p1 a priv no)
  · exact target64 a no (p2 a priv no)
  · exact target78 a no (Or.inl rfl)

#print axioms smallStep
#print axioms smallAudit
end Deletion.AuditData
