import Grow

namespace Deletion
set_option autoImplicit false

def double (D : Finset ℕ) : Finset ℕ := insert 2 (D.image (fun m => 2*m))

lemma memDouble {D : Finset ℕ} {m : ℕ} :
    m ∈ double D ↔ m = 2 ∨ ∃ n ∈ D, 2*n=m := by
  simp only [double,Finset.mem_insert,Finset.mem_image]

lemma goodDouble {D : Finset ℕ} (g : Good D) : Good (double D) := by
  intro m hm
  rcases memDouble.mp hm with rfl|⟨n,hn,rfl⟩
  · decide
  · have := g n hn
    omega

lemma cardDouble {D : Finset ℕ} (g : Good D) : (double D).card = D.card + 1 := by
  have ne : 2 ∉ D.image (fun m => 2*m) := by
    intro h
    obtain ⟨n,hn,eq⟩ := Finset.mem_image.mp h
    have := g n hn
    omega
  rw [double,Finset.card_insert_of_notMem ne,Finset.card_image_of_injective]
  exact fun a b eq => by omega

namespace Parity
variable {D V : Finset ℕ} {r : ℕ → ℤ} {p x : ℤ} {m : ℕ}

def side (D V : Finset ℕ) (r : ℕ → ℤ) (p : ℤ) : Finset ℕ :=
  D.filter fun m => 2*m ∈ V ∧ r (2*m)%2=p%2

def pull (r : ℕ → ℤ) (p : ℤ) (m : ℕ) := (r (2*m)-p)/2

lemma project (h : Hits r (2*m) x) : x%2 = r (2*m)%2 :=
  Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right 2 m)) h

lemma hit (h : r (2*m)%2 = p%2) (y : ℤ) :
    Hits (pull r p) m y ↔ Hits r (2*m) (p+2*y) := by
  have hr : r (2*m) = p + 2 * pull r p m := by unfold pull; omega
  unfold Hits
  rw [hr, Int.natCast_mul]
  constructor
  · exact fun hz => (hz.mul_left' (c:=(2:ℤ))).add_left p
  · exact fun hz => Int.ModEq.mul_left_cancel' (by decide : (2:ℤ) ≠ 0)
      (Int.ModEq.add_left_cancel' p hz)

lemma projectCover (sub : V ⊆ double D) (cov : Covers V r)
    (miss : 2 ∈ V → p%2 ≠ r 2%2) :
    Covers (side D V r p) (pull r p) := by
  intro y
  obtain ⟨n,hn,hh⟩ := cov (p+2*y)
  rcases memDouble.mp (sub hn) with rfl|⟨m,hm,rfl⟩
  · have eq : (p+2*y)%2=r 2%2 := hh
    exact (miss hn (by omega)).elim
  · have eq := project hh
    have hr : r (2*m)%2=p%2 := by omega
    exact ⟨m,Finset.mem_filter.mpr ⟨hm,hn,hr⟩,(hit hr y).mpr hh⟩

lemma core {S : Finset ℕ} (q : Pair S D) (sub : V ⊆ D) (cov : Covers V r) :
    S ⊆ V := by
  obtain ⟨T,ts,mt⟩ := extractMinimal cov
  rcases q.only T (Finset.Subset.trans ts sub) ⟨r,mt⟩ with rfl|rfl
  · exact ts
  · exact Finset.Subset.trans q.sub.1 ts

lemma twoForced {S : Finset ℕ} (q : Pair S D) (ne : S.Nonempty)
    (sub : V ⊆ double D) (cov : Covers V r) : 2 ∈ V := by
  by_contra miss
  obtain ⟨s,hs⟩ := ne
  have both (p : ℤ) : r (2*s)%2 = p%2 := by
    have c := projectCover (p:=p) sub cov (fun h => (miss h).elim)
    have h := core q (Finset.filter_subset _ _) c hs
    exact (Finset.mem_filter.mp h).2.2
  have a := both 0
  have b := both 1
  omega

lemma classify {S : Finset ℕ} (q : Pair S D) (ne : S.Nonempty)
    (sub : V ⊆ double D) (mi : MIN V) :
    V = double S ∨ V = double D := by
  obtain ⟨r,mr⟩ := mi
  have two := twoForced q ne sub mr.1
  let p := r 2 + 1
  have pc := projectCover (p:=p) sub mr.1 (fun _ => by unfold p; omega)
  obtain ⟨T,ts,mt⟩ := extractMinimal pc
  have ts' : T ⊆ D := fun _ h => (Finset.mem_filter.mp (ts h)).1
  have incl : double T ⊆ V := by
    intro n hn
    rcases memDouble.mp hn with rfl|⟨m,hm,rfl⟩
    · exact two
    · exact (Finset.mem_filter.mp (ts hm)).2.1
  have cov : Covers (double T) r := by
    intro x
    by_cases h : x%2 = r 2%2
    · exact ⟨2,memDouble.mpr (Or.inl rfl),h⟩
    · obtain ⟨m,hm,hh⟩ := mt.1 ((x-p)/2)
      have hr := (Finset.mem_filter.mp (ts hm)).2.2
      have z := (hit hr _).mp hh
      rw [show p + 2*((x-p)/2)=x by unfold p; omega] at z
      exact ⟨2*m,memDouble.mpr (Or.inr ⟨m,hm,rfl⟩),z⟩
  have eq : double T = V := by
    by_contra hn
    exact incomplete mr (Finset.ssubset_iff_subset_ne.mpr ⟨incl,hn⟩) cov
  rw [← eq]
  rcases q.only T ts' ⟨_,mt⟩ with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma forward (g : Good D) (mi : MIN D) : MIN (double D) := by
  obtain ⟨a,ma⟩ := mi
  let r (n : ℕ) := if n=2 then (0:ℤ) else 1 + 2*a (n/2)
  have two : r 2 = 0 := if_pos rfl
  have row (m : ℕ) (hm : m ∈ D) : r (2*m) = 1+2*a m := by
    have := g m hm
    unfold r
    rw [if_neg (by omega : 2*m ≠ 2), show 2*m/2=m by omega]
  have lift (m : ℕ) (hm : m ∈ D) (x : ℤ) :
      Hits r (2*m) (1+2*x) ↔ Hits a m x := by
    unfold Hits
    rw [row m hm,Int.natCast_mul]
    constructor
    · exact fun hz => Int.ModEq.mul_left_cancel' (by decide : (2:ℤ) ≠ 0)
        (Int.ModEq.add_left_cancel' 1 hz)
    · exact fun hz => (hz.mul_left' (c:=(2:ℤ))).add_left 1
  have even (x : ℤ) : Hits r 2 x ↔ x%2=0 := by
    unfold Hits
    rw [two]
    exact Iff.rfl
  refine ⟨r,?_,?_⟩
  · intro x
    by_cases h : x%2=0
    · exact ⟨2,memDouble.mpr (Or.inl rfl),(even x).mpr h⟩
    · obtain ⟨m,hm,hh⟩ := ma.1 ((x-1)/2)
      have z := (lift m hm _).mpr hh
      rw [show 1+2*((x-1)/2)=x by omega] at z
      exact ⟨2*m,memDouble.mpr (Or.inr ⟨m,hm,rfl⟩),z⟩
  intro n hn
  rcases memDouble.mp hn with rfl|⟨m,hm,rfl⟩
  · refine ⟨0,(even 0).mpr rfl,?_⟩
    intro l hl hh
    rcases memDouble.mp hl with eq|⟨k,hk,rfl⟩
    · exact eq
    · have h := project hh
      rw [row k hk] at h
      omega
  · obtain ⟨x,hx,only⟩ := ma.2 m hm
    refine ⟨1+2*x,(lift m hm _).mpr hx,?_⟩
    intro l hl hh
    rcases memDouble.mp hl with rfl|⟨k,hk,rfl⟩
    · have := (even _).mp hh
      omega
    · exact congrArg (fun z => 2*z) (only k hk ((lift k hk _).mp hh))

#print axioms classify
#print axioms forward
end Parity

theorem Pair.doubleStep {S D : Finset ℕ} (q : Pair S D) (ne : S.Nonempty) :
    Pair (double S) (double D) := by
  have gs : Good S := fun m hm => q.good m (q.sub.1 hm)
  refine ⟨goodDouble q.good,?_, Parity.forward gs q.sm,Parity.forward q.good q.dm,?_⟩
  · constructor
    · intro n hn
      rcases memDouble.mp hn with rfl|⟨m,hm,rfl⟩
      · exact memDouble.mpr (Or.inl rfl)
      · exact memDouble.mpr (Or.inr ⟨m,q.sub.1 hm,rfl⟩)
    · intro sub
      have h := Finset.card_le_card sub
      rw [cardDouble gs,cardDouble q.good] at h
      have := Finset.card_lt_card q.sub
      omega
  · exact fun _ sub mi => Parity.classify q ne sub mi

theorem pairSizes (n j : ℕ) :
    ∃ S D, Pair S D ∧ S.card = 11+j ∧ D.card = 12+n+j := by
  induction j with
  | zero =>
    obtain ⟨D,a,h,len,_⟩ := grow n
    exact ⟨Seed.S,D,h,by unfold Seed.S Seed.D; decide +kernel,len⟩
  | succ j ih =>
    obtain ⟨S,D,q,ls,ld⟩ := ih
    have ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have gs : Good S := fun m hm => q.good m (q.sub.1 hm)
    refine ⟨double S,double D,q.doubleStep ne,?_,?_⟩
    · rw [cardDouble gs,ls,Nat.add_assoc]
    · rw [cardDouble q.good,ld,Nat.add_assoc]

/-- Every size of the unique proper MIN subfamily from 11 up to k-1.
    All residues can be chosen afresh on each tested subfamily. -/
theorem exactPairs (k r : ℕ) (hr : 11 ≤ r) (hk : r < k) :
    ∃ D S : Finset ℕ, Good D ∧ D.card = k ∧ S.card = r ∧ S ⊂ D ∧
      (∀ V ⊆ D, MIN V ↔ V = S ∨ V = D) ∧
      (∀ V ⊆ D, (∃ a, Covers V a) ↔ S ⊆ V) := by
  obtain ⟨S,D,q,ls,ld⟩ := pairSizes (k-r-1) (r-11)
  refine ⟨D,S,q.good,by omega,by omega,q.sub,?_,?_⟩
  · intro V sub
    refine ⟨q.only V sub,?_⟩
    rintro (rfl|rfl)
    · exact q.sm
    · exact q.dm
  · intro V sub
    constructor
    · rintro ⟨a,ca⟩
      exact Parity.core q sub ca
    · intro h
      obtain ⟨a,ma⟩ := q.sm
      refine ⟨a,?_⟩
      intro x
      obtain ⟨m,hm,hit⟩ := ma.1 x
      exact ⟨m,h hm,hit⟩

#print axioms exactPairs
end Deletion
