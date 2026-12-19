import BinaryShape
namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {D : Finset ℕ} {a : ℕ → ℤ} {E b s k P W : ℕ}

/-- An even-row instance records that the distinguished modulus is even. -/
def EvenFive (k s : ℕ) := ∃ D : Finset ℕ, D.card = k ∧ ∃ E a c b,
    Display D 2 E a c b ∧ Sizes (output D 2 E) c 5 s

lemma EvenFive.occurs (h : EvenFive k s) : Occurs k 5 s := by
  obtain ⟨V,sz,L,f,g,i,d,p⟩ := h
  exact ⟨V,sz,_,_,_,_,_,d,p⟩

lemma Shape.orient (h : Shape D E) (cov : Covers D a) :
    ∃ i j : ℕ, i ≤ 1 ∧ j ≤ 1 ∧ setBit a E i 4 % 4 ≠ a 12%4 ∧ setBit a E j 4 % 4 = a 12%4 := by
  have par (u : ℕ) (hu : u ≤ 1) : setBit a E u 4%2 = a 12%2 := by
    obtain ⟨s',ps⟩ := h.sizes cov hu
    exact ((h.display cov hu).parity ps).1
  have p := par 0 (by decide)
  have q := par 1 (by decide)
  have odd := Nat.prime_two.coprime_iff_not_dvd.mp h.odd
  have diff : setBit a E 0 4%4 ≠ setBit a E 1 4%4 := by
    simp [setBit]
    omega
  by_cases eq : setBit a E 0 4%4 = a 12%4
  · exact ⟨1,0,by decide,by decide,by omega,eq⟩
  · exact ⟨0,1,by decide,by decide,eq,by omega⟩

theorem Shape.both (h : Shape D E) (dvd : 3 ∣ E) :
    EvenFive D.card 5 ∧ EvenFive D.card D.card := by
  obtain ⟨a,cov⟩ := h.irr.2.1
  obtain ⟨i,j,hi,hj,ne,eq⟩ := h.orient cov
  obtain ⟨u,pu⟩ := h.sizes cov hi
  obtain ⟨v,pv⟩ := h.sizes cov hj
  have di := h.display cov hi
  have dj := h.display cov hj
  have u5 := di.openChild pu ne
  have vk : v = D.card := by
    apply le_antisymm (dj.closedChild pv eq)
    by_contra no
    have low := Nat.lt_of_not_ge no
    have off : 2*E ∉ core := fun j => notMem_erase _ _ (h.sub j)
    exact dj.extraFree pv eq low _ h.member off (dvd_mul_of_dvd_right dvd _)
  subst u
  subst v
  exact ⟨⟨D,rfl,_,_,_,_,di,pu⟩,⟨D,rfl,_,_,_,_,dj,pv⟩⟩

/-- Only the carrier PE grows. Both potential split rows 4 and 4E
remain absent because they divide the old period. -/
structure Carrier (D : Finset ℕ) (E W P : ℕ) : Prop extends Shape D E where
  big : 12 < P*E
  level : 4 ∣ P
  oddW : Nat.Coprime 2 W
  top : P*E ∈ D
  all : ∀ m ∈ D, m ∣ P*E*W
  clean : ∀ m ∈ D, m ∉ core → 3 ∣ m → 3 ∣ E

theorem Carrier.step (h : Carrier D E W P) :
    ∃ U, Carrier U E W (2*P) ∧ U.card = D.card+1 := by
  have ep := h.large
  have big := h.big
  have pp : 0 < P := Nat.pos_of_ne_zero (fun z => by rw [z,zero_mul] at big;omega)
  have pl : 4 ≤ P := Nat.le_of_dvd pp h.level
  have sep := Nat.mul_lt_mul_of_pos_right (show 2 < P by omega) (by omega : 0 < E)
  have bl : Block (P*E) 2 W {2*P,2*(P*E)} := by
    have ne : 1 ≠ E := ep.ne
    have hh := labelledBlock (H:={1,E}) pp (by omega : 0 < E) (by decide : 1 < 2)
      h.oddW h.odd (by simp [ne]) (by simp) (by simp)
    simpa [splitRows,Nat.mul_comm 2] using hh
  obtain ⟨irr,sz⟩ := bl.preserves h.all h.top h.irr
  rw [Block.expand,if_pos h.top] at irr sz
  let U := output D P E
  have inc : ∀ m ∈ D, m ≠ P*E → m ∈ U :=
    fun m hm ne => mem_union.mpr (Or.inl (mem_erase.mpr ⟨ne,hm⟩))
  have miss (n : ℕ) (absent : n ∉ D) (div : n ∣ P*E*W) : n ∉ U := by
    intro nw
    rcases mem_union.mp nw with old|new
    · exact absent (mem_erase.mp old).2
    · exact bl.fresh new div
  have div4 : 4*E ∣ P*E*W :=
    dvd_mul_of_dvd_left (mul_dvd_mul h.level (dvd_refl E)) W
  have one := card_pos.mpr (show D.Nonempty from ⟨_,h.top⟩)
  have sh : Shape U E := by
    refine ⟨irr,h.odd,h.large,inc _ h.member sep.ne,miss 4 h.shortFresh
      (dvd_trans (dvd_mul_right 4 E) div4),miss _ h.longFresh ?_,?_⟩
    · rwa [← Nat.mul_assoc]
    · intro m hm
      obtain ⟨ne,hd⟩ := mem_erase.mp (h.sub hm)
      have lo : m ≤ 12 := (show ∀ n ∈ core, n ≤ 12 by decide) _ hm
      exact mem_erase.mpr ⟨ne,inc _ hd (by omega)⟩
  refine ⟨U,⟨sh,?_,dvd_mul_of_dvd_right h.level _,h.oddW,?_,?_,?_⟩,?_⟩
  · rw [Nat.mul_assoc]; omega
  · rw [Nat.mul_assoc]
    exact mem_union.mpr (Or.inr (by simp))
  · intro m hm
    rw [Nat.mul_assoc 2 P E, Nat.mul_assoc 2 (P*E) W]
    rcases mem_union.mp hm with old|new
    · exact dvd_mul_of_dvd_right (h.all _ (mem_erase.mp old).2) _
    · have y := bl.divides new
      rw [Nat.mul_comm] at y
      rw [← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left y _
  · intro m hm off dvd
    rcases mem_union.mp hm with old|new
    · exact h.clean m (mem_erase.mp old).2 off dvd
    · have z := dvd_trans dvd (bl.divides new)
      have old := (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_right z
      exact h.clean _ h.top (fun v => big.not_ge ((show ∀ n ∈ core, n ≤ 12 by decide) _ v)) old
  · change (D.erase (P*E) ∪ ({2*P,2*(P*E)} : Finset ℕ)).card = _
    omega

#print axioms Shape.orient
#print axioms Shape.both
#print axioms Carrier.step
end Deletion.BinarySizes
