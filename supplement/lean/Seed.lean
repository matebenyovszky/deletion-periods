import Transfer

namespace Deletion.Seed
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def D : Finset ℕ := {2,3,5,6,9,10,15,20,36,45,60,90}
def S : Finset ℕ := D.erase 36

lemma avoidFour (u v w t : ℤ) :
    ∃ c : ℤ, c%5 ≠ u%5 ∧ c%5 ≠ v%5 ∧ c%5 ≠ w%5 ∧ c%5 ≠ t%5 := by
  by_contra hn
  have g : ∀ x : ℤ, x%5 = u%5 ∨ x%5 = v%5 ∨ x%5 = w%5 ∨ x%5 = t%5 := by
    intro x
    by_contra bad
    exact hn ⟨x,by omega,by omega,by omega,by omega⟩
  have h0 := g 0
  have h1 := g 1
  have h2 := g 2
  have h3 := g 3
  have h4 := g 4
  omega

lemma chooseFive (u v w a b d : ℤ) :
    ∃ c : ℤ, c%5 ≠ u%5 ∧ c%5 ≠ v%5 ∧ c%5 ≠ w%5 ∧
     ((c%5 ≠ a%5 ∧ c%5 ≠ b%5) ∨ (c%5 ≠ a%5 ∧ c%5 ≠ d%5) ∨
       (c%5 ≠ b%5 ∧ c%5 ≠ d%5)) := by
  obtain ⟨c,h1,h2,h3,h4⟩ := avoidFour u v w (if a%5=b%5 ∨ a%5=d%5 then a else b)
  refine ⟨c,h1,h2,h3,?_⟩
  split at h4 <;> omega

lemma chooseCoordinates (u v w a b d c : ℤ) :
    ∃ z : ℤ, z%2 ≠ u%2 ∧ z%3 ≠ v%3 ∧ z%3 ≠ w%3 ∧
      z%4 ≠ a%4 ∧ z%9 ≠ b%9 ∧ z%9 ≠ d%9 ∧ z%5=c%5 := by
  have f : ∃ i : ℤ, i%2 ≠ u%2 ∧ i%4 ≠ a%4 := by
    by_contra h
    have hh : ∀ i : ℤ, i%2 = u%2 ∨ i%4 = a%4 := by
      intro i
      by_contra e
      exact h ⟨i,by omega,by omega⟩
    have := hh 0
    have := hh 1
    have := hh 2
    have := hh 3
    omega
  obtain ⟨i,hi,ha⟩ := f
  have f' : ∃ j : ℤ, j%3 ≠ v%3 ∧ j%3 ≠ w%3 := by
    by_contra h
    have hh : ∀ j : ℤ, j%3 = v%3 ∨ j%3 = w%3 := by
      intro j
      by_contra e
      exact h ⟨j,by omega,by omega⟩
    have := hh 0
    have := hh 1
    have := hh 2
    omega
  obtain ⟨j,hj,hk⟩ := f'
  have f'' : ∃ y : ℤ, y%3=j%3 ∧ y%9≠b%9 ∧ y%9≠d%9 := by
    by_contra h
    have hh : ∀ y : ℤ, y%3=j%3 → y%9=b%9 ∨ y%9=d%9 := by
      intro y hy
      by_contra e
      exact h ⟨y,hy,by omega,by omega⟩
    have := hh j rfl
    have := hh (j+3) (by omega)
    have := hh (j+6) (by omega)
    omega
  obtain ⟨y,hy,hb,hd⟩ := f''
  refine ⟨45*i + 100*y + 36*c, ?_⟩
  omega

lemma avoidTail (r : ℕ → ℤ) (c : ℤ) {m : ℕ}
    (hm : m = 20 ∨ m = 45 ∨ m = 60 ∨ m = 90) :
    ∃ z : ℤ, z%2 ≠ (r 2)%2 ∧ z%3 ≠ (r 3)%3 ∧ z%3 ≠ (r 6)%3 ∧
      z%5=c%5 ∧ z%9 ≠ (r 9)%9 ∧ z%36 ≠ (r 36)%36 ∧ ¬ Hits r m z := by
  by_cases e : m=20 ∨ m=60
  · obtain ⟨z,h2,h3,h6,h4,h9,h36,h5⟩ :=
      chooseCoordinates (r 2) (r 3) (r 6) (r m) (r 9) (r 36) c
    refine ⟨z,h2,h3,h6,h5,h9,?_,?_⟩
    · exact fun hz => h36 (Int.ModEq.of_dvd (by decide : (9:ℤ) ∣ 36) hz)
    · have hdiv : (4 : ℤ) ∣ (m : ℤ) := by rcases e with rfl|rfl <;> decide
      exact fun hz => h4 (Int.ModEq.of_dvd hdiv hz)
  · obtain ⟨z,h2,h3,h6,h4,h9,hm9,h5⟩ :=
      chooseCoordinates (r 2) (r 3) (r 6) (r 36) (r 9) (r m) c
    refine ⟨z,h2,h3,h6,h5,h9,?_,?_⟩
    · exact fun hz => h4 (Int.ModEq.of_dvd (by decide : (4:ℤ) ∣ 36) hz)
    · have hdiv : (9 : ℤ) ∣ (m : ℤ) := by
        have h : m=45 ∨ m=90 := by omega
        rcases h with rfl|rfl <;> decide
      exact fun hz => hm9 (Int.ModEq.of_dvd hdiv hz)

theorem noCover (r : ℕ → ℤ) (d : ℕ) (hd : d=60 ∨ d=90) :
    ¬ Covers (D.erase d) r := by
  let e : ℕ := if d=60 then 90 else 60
  have he : e=60 ∨ e=90 := by unfold e; split <;> omega
  have he5 : (5:ℤ) ∣ (e:ℤ) := by rcases he with h|h <;> rw [h] <;> decide
  obtain ⟨c,h5,h10,h15,hpair⟩ := chooseFive (r 5) (r 10) (r 15) (r 20) (r 45) (r e)
  have ex : ∃ z : ℤ, z%2 ≠ (r 2)%2 ∧ z%3 ≠ (r 3)%3 ∧ z%3 ≠ (r 6)%3 ∧
      z%5=c%5 ∧ z%9 ≠ (r 9)%9 ∧ z%36 ≠ (r 36)%36 ∧
      ¬ Hits r 20 z ∧ ¬ Hits r 45 z ∧ ¬ Hits r e z := by
    have skip (z : ℤ) (m : ℕ) (dvd : (5:ℤ) ∣ (m:ℤ)) (eq : z%5=c%5)
        (bad : c%5 ≠ (r m)%5) : ¬ Hits r m z :=
      fun hit => bad (eq.symm.trans (Int.ModEq.of_dvd dvd hit))
    rcases hpair with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · obtain ⟨z,i,j,k,l,v,w,x⟩ := avoidTail r c (m:=e) (Or.inr (Or.inr he))
      exact ⟨z,i,j,k,l,v,w,skip z 20 (by decide) l a,skip z 45 (by decide) l b,x⟩
    · obtain ⟨z,i,j,k,l,v,w,x⟩ := avoidTail r c (m:=45) (by decide)
      exact ⟨z,i,j,k,l,v,w,skip z 20 (by decide) l a,x,skip z e he5 l b⟩
    · obtain ⟨z,i,j,k,l,v,w,x⟩ := avoidTail r c (m:=20) (by decide)
      exact ⟨z,i,j,k,l,v,w,x,skip z 45 (by decide) l a,skip z e he5 l b⟩
  obtain ⟨z,h2,h3,h6,hc,h9,h36,h20,h45,het⟩ := ex
  intro cov
  obtain ⟨m,mem,hit⟩ := cov z
  have casesM : m=2 ∨ m=3 ∨ m=5 ∨ m=6 ∨ m=9 ∨ m=10 ∨ m=15 ∨
      m=20 ∨ m=36 ∨ m=45 ∨ m=e := by
    simp only [Finset.mem_erase, D, Finset.mem_insert, Finset.mem_singleton] at mem
    clear hpair h5 h10 h15 h2 h3 h6 hc h9 h36 h20 h45 het hit
    unfold e
    split <;> omega
  rcases casesM with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact h2 hit
  · exact h3 hit
  · exact h5 (hc.symm.trans hit)
  · exact h6 (Int.ModEq.of_dvd (by decide : (3:ℤ) ∣ 6) hit)
  · exact h9 hit
  · exact h10 (hc.symm.trans (Int.ModEq.of_dvd (by decide : (5:ℤ) ∣ 10) hit))
  · exact h15 (hc.symm.trans (Int.ModEq.of_dvd (by decide : (5:ℤ) ∣ 15) hit))
  · exact h20 hit
  · exact h36 hit
  · exact h45 hit
  · exact het (h ▸ hit)

theorem necessary (V : Finset ℕ) (r : ℕ → ℤ) (sub : V ⊆ D) (cov : Covers V r) : S ⊆ V := by
  intro s hs
  by_contra miss
  have divides : ∀ x ∈ S, x∣60 ∨ x∣90 := by unfold S D; decide +kernel
  obtain ⟨d,hd,dvd⟩ : ∃ d : ℕ, (d=60 ∨ d=90) ∧ s∣d := by
    rcases divides s hs with h|h
    · exact ⟨60,Or.inl rfl,h⟩
    · exact ⟨90,Or.inr rfl,h⟩
  let r' := fun m => if m=s then r d else r m
  apply noCover r' d hd
  intro x
  obtain ⟨m,hm,hit⟩ := cov x
  by_cases eq : m=d
  · subst m
    have hsd : s ≠ d := fun h => miss (h.symm ▸ hm)
    refine ⟨s,Finset.mem_erase.mpr ⟨hsd,(Finset.mem_erase.mp hs).2⟩,?_⟩
    unfold Hits r'
    rw [if_pos rfl]
    exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr dvd) hit
  · have ne : m ≠ s := fun h => miss (h ▸ hm)
    refine ⟨m,Finset.mem_erase.mpr ⟨eq,sub hm⟩,?_⟩
    unfold Hits r'
    rw [if_neg ne]
    exact hit

def Checked (A : Finset ℕ) (r w : ℕ → ℕ) : Prop :=
  (∀ m ∈ A, m∣180) ∧ (∀ x ∈ List.range 180, ∃ m ∈ A, x % m = r m % m) ∧
  (∀ m ∈ A, w m % m = r m % m ∧ ∀ n ∈ A, w m % n = r n % n → n=m)

theorem sound (A : Finset ℕ) (r w : ℕ → ℕ) (h : Checked A r w) :
    Minimal A (fun m => (r m : ℤ)) := by
  obtain ⟨divs,cov,priv⟩ := h
  constructor
  · intro x
    have hn : 0 ≤ x % 180 := Int.emod_nonneg _ (by decide)
    have hl : x % 180 < 180 := Int.emod_lt_of_pos _ (by decide)
    obtain ⟨m,hm,hit⟩ := cov (x%180).toNat (List.mem_range.mpr (by omega))
    have hz : x ≡ ((x%180).toNat:ℤ) [ZMOD 180] := by
      rw [Int.toNat_of_nonneg hn]
      unfold Int.ModEq
      rw [Int.emod_emod]
    have hd : (m:ℤ) ∣ 180 := Int.natCast_dvd_natCast.mpr (divs m hm)
    refine ⟨m,hm,(Int.ModEq.of_dvd hd hz).trans ?_⟩
    exact Int.natCast_modEq_iff.mpr hit
  · intro m hm
    obtain ⟨hit,uniq⟩ := priv m hm
    refine ⟨(w m : ℤ),Int.natCast_modEq_iff.mpr hit,?_⟩
    intro n hn h'
    exact uniq n hn (Int.natCast_modEq_iff.mp h')

def resD : ℕ → ℕ
  | 2 => 0
  | 3 => 0
  | 5 => 0
  | 6 => 1
  | 9 => 2
  | 10 => 1
  | 15 => 2
  | 20 => 3
  | 36 => 5
  | 45 => 8
  | 60 => 59
  | 90 => 89
  | _ => 0

def witD : ℕ → ℕ
  | 2 => 4
  | 3 => 9
  | 5 => 35
  | 6 => 7
  | 9 => 29
  | 10 => 71
  | 15 => 17
  | 20 => 23
  | 36 => 113
  | 45 => 53
  | 60 => 59
  | 90 => 89
  | _ => 0

def resS : ℕ → ℕ
  | 2 => 0
  | 3 => 0
  | 5 => 0
  | 6 => 1
  | 9 => 2
  | 10 => 1
  | 15 => 2
  | 20 => 3
  | 36 => 0
  | 45 => 14
  | 60 => 53
  | 90 => 89
  | _ => 0

def witS : ℕ → ℕ
  | 2 => 4
  | 3 => 9
  | 5 => 5
  | 6 => 7
  | 9 => 29
  | 10 => 41
  | 15 => 17
  | 20 => 23
  | 36 => 0
  | 45 => 59
  | 60 => 53
  | 90 => 89
  | _ => 0

theorem fullMin : Minimal D (fun m => (resD m : ℤ)) := by
  apply sound D resD witD
  unfold Checked D
  decide +kernel

theorem smallMin : Minimal S (fun m => (resS m : ℤ)) := by
  apply sound S resS witS
  unfold Checked S D
  decide +kernel

theorem classification (V : Finset ℕ) (sub : V ⊆ D) :
    (∃ r, Minimal V r) ↔ V = S ∨ V = D := by
  constructor
  · rintro ⟨r,h⟩
    have low := necessary V r sub h.1
    by_cases h36 : 36 ∈ V
    · right
      apply Finset.Subset.antisymm sub
      intro m hm
      by_cases he : m=36
      · exact he.symm ▸ h36
      · exact low (Finset.mem_erase.mpr ⟨he,hm⟩)
    · left
      apply Finset.Subset.antisymm _ low
      intro m hm
      exact Finset.mem_erase.mpr ⟨fun h => h36 (h ▸ hm),sub hm⟩
  · rintro (rfl|rfl)
    · exact ⟨_,smallMin⟩
    · exact ⟨_,fullMin⟩

#print axioms necessary
#print axioms classification
end Deletion.Seed

