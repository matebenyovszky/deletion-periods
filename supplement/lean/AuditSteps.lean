import AuditSmall
import AuditNeg1
import AuditNeg2
import AuditNeg3
import AuditNeg4
import AuditNeg5
import AuditPositives0
import AuditPositives1
import AuditSix
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem allnegList (T : Finset ℕ) (ht : T ∈ negList) : ¬ ∃ a, Private T a := by
  simp only [negList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact neg00
  · exact neg01
  · exact neg02
  · exact neg03
  · exact neg04
  · exact neg05
  · exact neg06
  · exact neg07
  · exact neg08
  · exact neg09
  · exact neg10
  · exact neg11
  · exact neg12
  · exact neg13
  · exact neg14
  · exact neg15
  · exact neg16
  · exact neg17
  · exact neg18
  · exact neg19
  · exact neg20
  · exact neg21
  · exact neg22
  · exact neg23
  · exact neg24
  · exact neg25
  · exact neg26
  · exact neg27
  · exact neg28
  · exact neg29
  · exact neg30
  · exact neg31
  · exact neg32
  · exact neg33
  · exact neg34
  · exact neg35
  · exact neg36
  · exact neg37
  · exact neg38
  · exact neg39
  · exact neg40
  · exact neg41
#print axioms allnegList

theorem allposList (T : Finset ℕ) (ht : T ∈ posList) : MIN T := by
  simp only [posList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact positive00
  · exact positive01
  · exact positive02
  · exact positive03
  · exact positive04
  · exact positive05
  · exact positive06
  · exact positive07
  · exact positive08
  · exact positive09
  · exact positive10
  · exact positive11
  · exact positive12
  · exact positive13
  · exact positive14
  · exact positive15
  · exact positive16
  · exact positive17
  · exact positive18
  · exact positive19
  · exact positive20
  · exact positive21
  · exact positive22
  · exact positive23
  · exact positive24
  · exact positive25
  · exact positive26
  · exact positive27
  · exact positive28
  · exact positive29
  · exact positive30
  · exact positive31
#print axioms allposList

def Safe (W : Finset ℕ) : Prop := W ∈ keep.toFinset ∨ Reject 10 12 W

lemma accepted {W : Finset ℕ} {i : ℕ} (h : accepts W i = true) : Safe W := by
  unfold accepts at h
  split at h
  · cases eq : keep[i]? with
    | none => simp [eq] at h
    | some T =>
      simp only [eq,decide_eq_true_eq] at h
      exact Or.inl (List.mem_toFinset.mpr (h ▸ List.mem_of_getElem? eq))
  split at h
  · cases eq : posList[i-80]? with
    | none => simp [eq] at h
    | some T =>
      simp only [eq,decide_eq_true_eq] at h
      exact Or.inr (Or.inr ⟨T,h.1,allposList T (List.mem_of_getElem? eq),h.2⟩)
  · cases eq : negList[i-120]? with
    | none => simp [eq] at h
    | some T =>
      simp only [eq,decide_eq_true_eq] at h
      exact Or.inr (Or.inl (badSubset h (allnegList T (List.mem_of_getElem? eq))))

lemma rowSafe (U : Finset ℕ) (vs : List (Finset ℕ)) (is : List ℕ)
    (h : checkRow U vs is = true) : ∀ V ∈ vs, Safe (U ∪ V) := by
  induction vs generalizing is with
  | nil => simp
  | cons V vs ih =>
    cases is with
    | nil => simp [checkRow] at h
    | cons i is =>
      simp only [checkRow, Bool.and_eq_true] at h
      intro T ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact accepted h.1
      · exact ih is h.2 T ht

lemma tableSafe (us : List (Finset ℕ)) (rs : List (List ℕ))
    (h : checkTable us rs = true) : ∀ U ∈ us, ∀ V ∈ starts, Safe (U ∪ V) := by
  induction us generalizing rs with
  | nil => simp
  | cons U us ih =>
    cases rs with
    | nil => simp [checkTable] at h
    | cons r rs =>
      simp only [checkTable, Bool.and_eq_true] at h
      intro T ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact rowSafe _ _ _ h.1
      · exact ih rs h.2 T ht

#print axioms tableSafe
end Deletion.AuditData
