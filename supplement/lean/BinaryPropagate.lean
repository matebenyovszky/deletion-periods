import BinaryDisplay

namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {D : Finset ℕ} {a c : ℕ → ℤ} {r s k A E b : ℕ}

lemma memTwo {m : ℕ} (hm : 1 < m) : 2*m ∈ double D ↔ m ∈ D := by
  rw [memDouble]
  constructor
  · rintro (eq|⟨n,hn,eq⟩)
    · omega
    · rwa [show m=n by omega]
  · exact fun h => Or.inr ⟨m,h,rfl⟩

lemma commute (h : Display D A E a c b) :
    output (double D) (2*A) E = double (output D A E) := by
  have ep := h.irr.1 _ h.member
  ext n
  simp only [output,Nat.mul_assoc 2 A E,mem_union,mem_erase,memDouble,mem_insert,mem_singleton]
  constructor
  · rintro (⟨ne,h'|⟨m,hm,rfl⟩⟩|u|v)
    · exact Or.inl h'
    · exact Or.inr ⟨m,Or.inl ⟨by omega,hm⟩,rfl⟩
    · exact Or.inr ⟨2*A,Or.inr (Or.inl rfl),u.symm⟩
    · exact Or.inr ⟨2*(A*E),Or.inr (Or.inr rfl),v.symm⟩
  · rintro (rfl|⟨m,(⟨ne,hm⟩|rfl|rfl),rfl⟩)
    · exact Or.inl ⟨by omega,Or.inl rfl⟩
    · exact Or.inl ⟨by omega,Or.inr ⟨m,hm,rfl⟩⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

lemma liftResidue {n e i : ℕ} (hn : 1 < n) (he : 1 < e)
    (eq : c n ≡ a e + (e:ℤ)*i [ZMOD (n:ℤ)]) :
    lift c (2*n) ≡ lift a (2*e) + ((2*e:ℕ):ℤ)*i [ZMOD ((2*n:ℕ):ℤ)] := by
  rw [row _ hn,row _ he,Int.natCast_mul,Int.natCast_mul]
  have z := (eq.mul_left' (c:=(2:ℤ))).add_left 1
  rw [mul_add,← mul_assoc,← add_assoc] at z
  exact z

lemma Display.doubleStep (h : Display D A E a c b) :
    Display (double D) (2*A) E (lift a) (lift c) b := by
  have ep := h.irr.1 _ h.member
  have ap := h.pos
  have fresh (m : ℕ) (hm : 1 < m) (old : m ∉ D.erase (A*E)) :
      2*m ∉ (double D).erase (2*A*E) := by
    intro bad
    obtain ⟨ne,mem⟩ := mem_erase.mp bad
    rw [Nat.mul_assoc] at ne
    exact old (mem_erase.mpr ⟨by omega,(memTwo hm).mp mem⟩)
  refine ⟨doubleIrr h.irr,?_,h.odd,h.large,?_,fresh _ (by omega) h.shortFresh,
    ?_,h.bit,ascend h.irr.1 h.original,?_,?_,?_⟩
  · obtain ⟨t,eq⟩ := h.power
    exact ⟨t+1,by rw [eq,pow_succ,Nat.mul_comm]⟩
  · rw [Nat.mul_assoc]
    exact (memTwo ep).mpr h.member
  · rw [Nat.mul_assoc 2 A E]
    simpa only [Nat.mul_assoc 2 A E] using fresh _ (by omega) h.longFresh
  · intro n hn
    obtain ⟨ne,mem⟩ := mem_erase.mp hn
    rw [Nat.mul_assoc] at ne
    rcases memDouble.mp mem with rfl|⟨m,hm,rfl⟩
    · rfl
    · rw [row _ (h.irr.1 _ hm),row _ (h.irr.1 _ hm),h.retained m (mem_erase.mpr ⟨by omega,hm⟩)]
  · rw [Nat.mul_assoc 2 A E]
    exact liftResidue (by omega) ep h.short
  · rw [Nat.mul_assoc 2 A E]
    exact liftResidue (by omega) ep h.long

theorem Occurs.step (h : Occurs k r s) : Occurs (k+1) (r+1) (s+1) := by
  obtain ⟨D,rfl,A,E,a,c,b,d,p⟩ := h
  refine ⟨double D,cardDouble d.irr.1,_,_,_,_,_,d.doubleStep,?_⟩
  rw [commute d]
  exact p.doubleStep d.good

theorem Occurs.iterate (h : Occurs k r s) (j : ℕ) : Occurs (k+j) (r+j) (s+j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.step

#print axioms commute
#print axioms Display.doubleStep
#print axioms Occurs.iterate
end Deletion.BinarySizes
