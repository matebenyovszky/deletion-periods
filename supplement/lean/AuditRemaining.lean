import AuditSteps
import AuditChecked
import Spectrum
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

structure Projections : Prop where
  p00 : Projects {2,3,4,8,9,18,32,36,48,72,96} 3 2 2
  p01 : Projects {2,3,4,8,9,18,32,36,48,96} 3 2 3
  p02 : Projects {2,3,4,8,9,18,32,48,72,96} 3 2 3
  p03 : Projects {2,3,4,8,9,32,36,48,72,96} 3 2 3
  p04 : Projects {2,3,4,8,18,32,36,48,72,96} 3 2 3
  p06 : Projects {2,3,4,9,16,18,24,32,36,48,96} 3 2 3
  p07 : Projects {2,3,4,9,16,18,24,32,36,96} 3 2 3
  p08 : Projects {2,3,4,9,16,18,24,36,48} 3 2 3
  p12 : Projects {2,3,4,9,18,24,32,36,48,96} 3 2 3
  p14 : Projects {2,3,5,6,8,10,15,20,24,60} 2 3 2
  p15 : Projects {2,3,5,6,8,10,20,24,30,60} 2 3 2
  p16 : Projects {2,3,5,6,8,15,20,24,30,60} 2 3 2
  p20 : Projects {2,3,6,8,9,24,27,36,54,108} 2 3 2
  p22 : Projects {2,3,6,8,10,15,20,24,30,60} 2 3 2
  p26 : Projects {2,3,6,8,18,24,27,36,54,108} 2 3 2
  p37 : Projects {2,4,6,8,9,18,32,36,48,72,96} 3 2 2
  p38 : Projects {2,4,6,8,9,18,32,36,48,96} 3 2 3
  p39 : Projects {2,4,6,8,9,18,32,48,72,96} 3 2 3
  p40 : Projects {2,4,6,8,9,32,36,48,72,96} 3 2 3
  p41 : Projects {2,4,6,8,18,32,36,48,72,96} 3 2 3
  p43 : Projects {2,4,6,9,16,18,24,32,36,48,96} 3 2 3
  p44 : Projects {2,4,6,9,16,18,24,32,36,96} 3 2 3
  p45 : Projects {2,4,6,9,16,18,24,36,48} 3 2 3
  p49 : Projects {2,4,6,9,18,24,32,36,48,96} 3 2 3
  p51 : Projects {2,4,8,9,12,18,32,36,48,72,96} 3 2 2
  p52 : Projects {2,4,8,9,12,18,32,36,48,96} 3 2 3
  p53 : Projects {2,4,8,9,12,18,32,48,72,96} 3 2 3
  p54 : Projects {2,4,8,9,12,32,36,48,72,96} 3 2 3
  p55 : Projects {2,4,8,9,18,24,32,36,48,72,96} 3 2 2
  p56 : Projects {2,4,8,9,18,24,32,36,48,96} 3 2 3
  p57 : Projects {2,4,8,9,18,24,32,48,72,96} 3 2 3
  p58 : Projects {2,4,8,9,24,32,36,48,72,96} 3 2 3
  p59 : Projects {2,4,8,12,18,32,36,48,72,96} 3 2 3
  p60 : Projects {2,4,8,18,24,32,36,48,72,96} 3 2 3
  p62 : Projects {2,4,9,12,16,18,24,32,36,48,96} 3 2 3
  p63 : Projects {2,4,9,12,16,18,24,32,36,96} 3 2 3
  p64 : Projects {2,4,9,12,16,18,24,36,48} 3 2 3
  p68 : Projects {2,4,9,12,18,24,32,36,48,96} 3 2 3
structure Exclusions : Prop where
  n05 : ¬ MIN {2,3,4,9,16,18,24,32,36,48,72,96,144}
  n29 : ¬ MIN {2,3,8,9,12,16,18,24,36,48,72,144}
  n42 : ¬ MIN {2,4,6,9,16,18,24,32,36,48,72,96,144}
  n61 : ¬ MIN {2,4,9,12,16,18,24,32,36,48,72,96,144}
  n71 : ¬ MIN {2,6,8,9,12,16,18,24,36,48,72,144}

theorem allSteps (U : Finset ℕ) (hu : U ∈ keep.toFinset)
    (V : Finset ℕ) (hv : V ∈ starts.toFinset) :
    U ∪ V ∈ keep.toFinset ∨ Reject 10 12 (U ∪ V) :=
  tableSafe keep table checked U (List.mem_toFinset.mp hu) V (List.mem_toFinset.mp hv)

theorem subCatalogue (cat : Complete 10 starts) : Complete 9 small := by
  have check : ∀ T ∈ starts, T.card ≤ 9 → T ∈ small := by decide +kernel
  intro V good le mi wit
  exact check V (cat V good (by omega) mi wit) le

theorem largeAudit (cat : Complete 10 starts) (pr : Projections) (ex : Exclusions) :
    Audit 10 12 starts.toFinset keep.toFinset := by
  refine ⟨fun V g le mi inc => List.mem_toFinset.mpr (cat V g le mi inc),
    fun V h => List.mem_toFinset.mpr (starting V (List.mem_toFinset.mp h)),allSteps,?_⟩
  intro W hw
  have mem := List.mem_toFinset.mp hw
  simp only [keep,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,4,8,9,18,32,36,48,72,96} : Finset ℕ).card)) h), fun a priv no => target00 a no (pr.p00 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,4,8,9,18,32,36,48,96} : Finset ℕ).card)) h), fun a priv no => target01 a no (pr.p01 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,4,8,9,18,32,48,72,96} : Finset ℕ).card)) h), fun a priv no => target02 a no (pr.p02 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,4,8,9,32,36,48,72,96} : Finset ℕ).card)) h), fun a priv no => target03 a no (pr.p03 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,4,8,18,32,36,48,72,96} : Finset ℕ).card)) h), fun a priv no => target04 a no (pr.p04 a priv no)⟩
  · exact ⟨fun _ => ex.n05, fun a priv no => target05 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,4,9,16,18,24,32,36,48,96} : Finset ℕ).card)) h), fun a priv no => target06 a no (pr.p06 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,4,9,16,18,24,32,36,96} : Finset ℕ).card)) h), fun a priv no => target07 a no (pr.p07 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,4,9,16,18,24,36,48} : Finset ℕ).card)) h), fun a priv no => target08 a no (pr.p08 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,4,9,16,18,24,36,48,72,144} : Finset ℕ).card)) h), fun a priv no => target09 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,4,9,16,18,24,48,72,144} : Finset ℕ).card)) h), fun a priv no => target10 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,4,9,16,24,36,48,72,144} : Finset ℕ).card)) h), fun a priv no => target11 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,4,9,18,24,32,36,48,96} : Finset ℕ).card)) h), fun a priv no => target12 a no (pr.p12 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,4,16,18,24,36,48,72,144} : Finset ℕ).card)) h), fun a priv no => target13 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,5,6,8,10,15,20,24,60} : Finset ℕ).card)) h), fun a priv no => target14 a no (pr.p14 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,5,6,8,10,20,24,30,60} : Finset ℕ).card)) h), fun a priv no => target15 a no (pr.p15 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,5,6,8,15,20,24,30,60} : Finset ℕ).card)) h), fun a priv no => target16 a no (pr.p16 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,6,8,9,16,24,36,48,72} : Finset ℕ).card)) h), fun a priv no => target17 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,6,8,9,16,24,36,48,72,144} : Finset ℕ).card)) h), fun a priv no => target18 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,6,8,9,16,24,36,72,144} : Finset ℕ).card)) h), fun a priv no => target19 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,6,8,9,24,27,36,54,108} : Finset ℕ).card)) h), fun a priv no => target20 a no (pr.p20 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,6,8,9,24,36,48,72,144} : Finset ℕ).card)) h), fun a priv no => target21 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,6,8,10,15,20,24,30,60} : Finset ℕ).card)) h), fun a priv no => target22 a no (pr.p22 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,6,8,16,18,24,36,48,72} : Finset ℕ).card)) h), fun a priv no => target23 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,6,8,16,18,24,36,48,72,144} : Finset ℕ).card)) h), fun a priv no => target24 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,6,8,16,18,24,36,72,144} : Finset ℕ).card)) h), fun a priv no => target25 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,6,8,18,24,27,36,54,108} : Finset ℕ).card)) h), fun a priv no => target26 a no (pr.p26 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,6,8,18,24,36,48,72,144} : Finset ℕ).card)) h), fun a priv no => target27 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,8,9,12,16,18,24,36,48} : Finset ℕ).card)) h), fun a priv no => target28 a no (Or.inl rfl)⟩
  · exact ⟨fun _ => ex.n29, fun a priv no => target29 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,8,9,12,16,18,24,36,48,144} : Finset ℕ).card)) h), fun a priv no => target30 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,8,9,12,16,18,24,36,144} : Finset ℕ).card)) h), fun a priv no => target31 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,8,9,12,16,18,36,48,72} : Finset ℕ).card)) h), fun a priv no => target32 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,8,9,12,16,18,36,48,72,144} : Finset ℕ).card)) h), fun a priv no => target33 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,8,9,12,16,18,36,48,144} : Finset ℕ).card)) h), fun a priv no => target34 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,8,9,12,18,24,36,48,144} : Finset ℕ).card)) h), fun a priv no => target35 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,3,8,9,12,18,24,36,72} : Finset ℕ).card)) h), fun a priv no => target36 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,6,8,9,18,32,36,48,72,96} : Finset ℕ).card)) h), fun a priv no => target37 a no (pr.p37 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,6,8,9,18,32,36,48,96} : Finset ℕ).card)) h), fun a priv no => target38 a no (pr.p38 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,6,8,9,18,32,48,72,96} : Finset ℕ).card)) h), fun a priv no => target39 a no (pr.p39 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,6,8,9,32,36,48,72,96} : Finset ℕ).card)) h), fun a priv no => target40 a no (pr.p40 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,6,8,18,32,36,48,72,96} : Finset ℕ).card)) h), fun a priv no => target41 a no (pr.p41 a priv no)⟩
  · exact ⟨fun _ => ex.n42, fun a priv no => target42 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,6,9,16,18,24,32,36,48,96} : Finset ℕ).card)) h), fun a priv no => target43 a no (pr.p43 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,6,9,16,18,24,32,36,96} : Finset ℕ).card)) h), fun a priv no => target44 a no (pr.p44 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,6,9,16,18,24,36,48} : Finset ℕ).card)) h), fun a priv no => target45 a no (pr.p45 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,6,9,16,18,24,36,48,72,144} : Finset ℕ).card)) h), fun a priv no => target46 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,6,9,16,18,24,48,72,144} : Finset ℕ).card)) h), fun a priv no => target47 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,6,9,16,24,36,48,72,144} : Finset ℕ).card)) h), fun a priv no => target48 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,6,9,18,24,32,36,48,96} : Finset ℕ).card)) h), fun a priv no => target49 a no (pr.p49 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,6,16,18,24,36,48,72,144} : Finset ℕ).card)) h), fun a priv no => target50 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,8,9,12,18,32,36,48,72,96} : Finset ℕ).card)) h), fun a priv no => target51 a no (pr.p51 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,8,9,12,18,32,36,48,96} : Finset ℕ).card)) h), fun a priv no => target52 a no (pr.p52 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,8,9,12,18,32,48,72,96} : Finset ℕ).card)) h), fun a priv no => target53 a no (pr.p53 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,8,9,12,32,36,48,72,96} : Finset ℕ).card)) h), fun a priv no => target54 a no (pr.p54 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,8,9,18,24,32,36,48,72,96} : Finset ℕ).card)) h), fun a priv no => target55 a no (pr.p55 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,8,9,18,24,32,36,48,96} : Finset ℕ).card)) h), fun a priv no => target56 a no (pr.p56 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,8,9,18,24,32,48,72,96} : Finset ℕ).card)) h), fun a priv no => target57 a no (pr.p57 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,8,9,24,32,36,48,72,96} : Finset ℕ).card)) h), fun a priv no => target58 a no (pr.p58 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,8,12,18,32,36,48,72,96} : Finset ℕ).card)) h), fun a priv no => target59 a no (pr.p59 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,8,18,24,32,36,48,72,96} : Finset ℕ).card)) h), fun a priv no => target60 a no (pr.p60 a priv no)⟩
  · exact ⟨fun _ => ex.n61, fun a priv no => target61 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,9,12,16,18,24,32,36,48,96} : Finset ℕ).card)) h), fun a priv no => target62 a no (pr.p62 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,9,12,16,18,24,32,36,96} : Finset ℕ).card)) h), fun a priv no => target63 a no (pr.p63 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,9,12,16,18,24,36,48} : Finset ℕ).card)) h), fun a priv no => target64 a no (pr.p64 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,9,12,16,18,24,36,48,72,144} : Finset ℕ).card)) h), fun a priv no => target65 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,9,12,16,18,24,48,72,144} : Finset ℕ).card)) h), fun a priv no => target66 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,9,12,16,24,36,48,72,144} : Finset ℕ).card)) h), fun a priv no => target67 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,9,12,18,24,32,36,48,96} : Finset ℕ).card)) h), fun a priv no => target68 a no (pr.p68 a priv no)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,4,12,16,18,24,36,48,72,144} : Finset ℕ).card)) h), fun a priv no => target69 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,6,8,9,12,16,18,24,36,48} : Finset ℕ).card)) h), fun a priv no => target70 a no (Or.inl rfl)⟩
  · exact ⟨fun _ => ex.n71, fun a priv no => target71 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,6,8,9,12,16,18,24,36,48,144} : Finset ℕ).card)) h), fun a priv no => target72 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,6,8,9,12,16,18,24,36,144} : Finset ℕ).card)) h), fun a priv no => target73 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,6,8,9,12,16,18,36,48,72} : Finset ℕ).card)) h), fun a priv no => target74 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,6,8,9,12,16,18,36,48,72,144} : Finset ℕ).card)) h), fun a priv no => target75 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,6,8,9,12,16,18,36,48,144} : Finset ℕ).card)) h), fun a priv no => target76 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,6,8,9,12,18,24,36,48,144} : Finset ℕ).card)) h), fun a priv no => target77 a no (Or.inl rfl)⟩
  · exact ⟨fun h => False.elim ((by decide +kernel : ¬ 12 ≤ (({2,6,8,9,12,18,24,36,72} : Finset ℕ).card)) h), fun a priv no => target78 a no (Or.inl rfl)⟩

theorem remaining (cat : Complete 10 starts) (pr : Projections) (ex : Exclusions)
    (k d : ℕ) :
    Realised k d ↔ (k = 11 ∧ d = 1) ∨ (12 ≤ k ∧ 1 ≤ d ∧ d ≤ k-11) :=
  spectrum (smallAudit (subCatalogue cat) pr.p08 pr.p45 pr.p64)
    (fun T h => (smallSize T (List.mem_toFinset.mp h)).ge) (largeAudit cat pr ex) k d

#print axioms allSteps
#print axioms subCatalogue
#print axioms largeAudit
#print axioms remaining

end Deletion.AuditData
