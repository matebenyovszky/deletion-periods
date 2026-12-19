import BinaryCertificate

namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

namespace Seed8_5

def D : Finset ℕ := {2,3,6,8,9,12,18,72}
def a : ℕ → ℤ := fun m => if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 2 else if m = 12 then 11 else if m = 18 then 5 else if m = 72 then 53 else 0
def w : ℕ → ℤ := fun m => if m = 2 then 4 else if m = 3 then 3 else if m = 6 then 7 else if m = 8 then 17 else if m = 9 then 29 else if m = 12 then 35 else if m = 18 then 5 else if m = 72 then 53 else 0

theorem original : IRR D ∧ Covers D a :=
  certificate D a w 72 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def c0 : ℕ → ℤ := fun m => if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 2 else if m = 12 then 11 else if m = 18 then 5 else if m = 72 then 53 else if m = 4 then 1 else if m = 36 then 23 else 0
def T0 : Finset ℕ := {2,3,4,6,12}

theorem cv0 : Covers T0 c0 :=
  finiteCover T0 c0 72 (by decide) (by decide +kernel)

theorem pair8_5_5 : Occurs 8 5 5 := by
  have d : Display D 2 9 a c0 0 := by
    refine ⟨original.1,⟨1,rfl⟩,by decide,by decide,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide,original.2,?_,?_,?_⟩
    · decide +kernel
    · unfold Int.ModEq
      decide +kernel
    · unfold Int.ModEq
      decide +kernel
  have low := freeLower d.good (by decide : 5 ≤ 8) (by decide +kernel)
  refine ⟨D,by decide +kernel,_,_,_,_,_,d,⟨⟨T0,by decide +kernel,by decide +kernel,c0,cv0⟩,
    ⟨T0,by decide +kernel,by decide +kernel,cv0⟩,low,?_⟩⟩
  exact fun T sub => low T sub _

#print axioms pair8_5_5

def c1 : ℕ → ℤ := fun m => if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 2 else if m = 12 then 11 else if m = 18 then 5 else if m = 72 then 53 else if m = 4 then 3 else if m = 36 then 5 else 0
def T1 : Finset ℕ := {2,3,4,6,8,9,36,72}

theorem cv1 : Covers T1 c1 :=
  finiteCover T1 c1 72 (by decide) (by decide +kernel)

theorem pair8_5_8 : Occurs 8 5 8 := by
  have d : Display D 2 9 a c1 1 := by
    refine ⟨original.1,⟨1,rfl⟩,by decide,by decide,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide,original.2,?_,?_,?_⟩
    · decide +kernel
    · unfold Int.ModEq
      decide +kernel
    · unfold Int.ModEq
      decide +kernel
  have low := freeLower d.good (by decide : 5 ≤ 8) (by decide +kernel)
  refine ⟨D,by decide +kernel,_,_,_,_,_,d,⟨⟨T0,by decide +kernel,by decide +kernel,c0,cv0⟩,
    ⟨T1,by decide +kernel,by decide +kernel,cv1⟩,low,?_⟩⟩
  exact fixedLower 72 (by decide +kernel) (by decide +kernel)

#print axioms pair8_5_8

end Seed8_5

namespace Seed8_6

def D : Finset ℕ := {2,3,6,8,9,18,24,36}
def a : ℕ → ℤ := fun m => if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 2 else if m = 18 then 5 else if m = 24 then 5 else if m = 36 then 35 else 0
def w : ℕ → ℤ := fun m => if m = 2 then 4 else if m = 3 then 3 else if m = 6 then 7 else if m = 8 then 17 else if m = 9 then 11 else if m = 18 then 23 else if m = 24 then 53 else if m = 36 then 35 else 0

theorem original : IRR D ∧ Covers D a :=
  certificate D a w 72 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def c0 : ℕ → ℤ := fun m => if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 2 else if m = 18 then 5 else if m = 24 then 5 else if m = 36 then 35 else if m = 4 then 3 else if m = 12 then 1 else 0
def T0 : Finset ℕ := {2,3,4,8,12,24}

theorem cv0 : Covers T0 c0 :=
  finiteCover T0 c0 72 (by decide) (by decide +kernel)

theorem pair8_6_6 : Occurs 8 6 6 := by
  have d : Display D 2 3 a c0 1 := by
    refine ⟨original.1,⟨1,rfl⟩,by decide,by decide,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide,original.2,?_,?_,?_⟩
    · decide +kernel
    · unfold Int.ModEq
      decide +kernel
    · unfold Int.ModEq
      decide +kernel
  have low := freeLower d.good (by decide : 6 ≤ 8) (by decide +kernel)
  refine ⟨D,by decide +kernel,_,_,_,_,_,d,⟨⟨T0,by decide +kernel,by decide +kernel,c0,cv0⟩,
    ⟨T0,by decide +kernel,by decide +kernel,cv0⟩,low,?_⟩⟩
  exact fun T sub => low T sub _

#print axioms pair8_6_6

def c1 : ℕ → ℤ := fun m => if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 2 else if m = 18 then 5 else if m = 24 then 5 else if m = 36 then 35 else if m = 4 then 1 else if m = 12 then 7 else 0
def T1 : Finset ℕ := {2,3,4,9,12,18,36}

theorem cv1 : Covers T1 c1 :=
  finiteCover T1 c1 72 (by decide) (by decide +kernel)

theorem pair8_6_7 : Occurs 8 6 7 := by
  have d : Display D 2 3 a c1 0 := by
    refine ⟨original.1,⟨1,rfl⟩,by decide,by decide,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide,original.2,?_,?_,?_⟩
    · decide +kernel
    · unfold Int.ModEq
      decide +kernel
    · unfold Int.ModEq
      decide +kernel
  have low := freeLower d.good (by decide : 6 ≤ 8) (by decide +kernel)
  refine ⟨D,by decide +kernel,_,_,_,_,_,d,⟨⟨T0,by decide +kernel,by decide +kernel,c0,cv0⟩,
    ⟨T1,by decide +kernel,by decide +kernel,cv1⟩,low,?_⟩⟩
  exact fixedLower 72 (by decide +kernel) (by decide +kernel)

#print axioms pair8_6_7

end Seed8_6

namespace Seed8_7

def D : Finset ℕ := {2,3,6,8,9,18,36,72}
def a : ℕ → ℤ := fun m => if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 2 else if m = 18 then 5 else if m = 36 then 35 else if m = 72 then 53 else 0
def w : ℕ → ℤ := fun m => if m = 2 then 4 else if m = 3 then 3 else if m = 6 then 7 else if m = 8 then 17 else if m = 9 then 11 else if m = 18 then 5 else if m = 36 then 35 else if m = 72 then 53 else 0

theorem original : IRR D ∧ Covers D a :=
  certificate D a w 72 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def c0 : ℕ → ℤ := fun m => if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 2 else if m = 18 then 5 else if m = 36 then 35 else if m = 72 then 53 else if m = 4 then 1 else if m = 12 then 7 else 0
def T0 : Finset ℕ := {2,3,4,9,12,18,36}

theorem cv0 : Covers T0 c0 :=
  finiteCover T0 c0 72 (by decide) (by decide +kernel)

theorem pair8_7_7 : Occurs 8 7 7 := by
  have d : Display D 2 3 a c0 0 := by
    refine ⟨original.1,⟨1,rfl⟩,by decide,by decide,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide,original.2,?_,?_,?_⟩
    · decide +kernel
    · unfold Int.ModEq
      decide +kernel
    · unfold Int.ModEq
      decide +kernel
  have low := freeLower d.good (by decide : 7 ≤ 8) (by decide +kernel)
  refine ⟨D,by decide +kernel,_,_,_,_,_,d,⟨⟨T0,by decide +kernel,by decide +kernel,c0,cv0⟩,
    ⟨T0,by decide +kernel,by decide +kernel,cv0⟩,low,?_⟩⟩
  exact fun T sub => low T sub _

#print axioms pair8_7_7

def c1 : ℕ → ℤ := fun m => if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 2 else if m = 18 then 5 else if m = 36 then 35 else if m = 72 then 53 else if m = 4 then 3 else if m = 12 then 1 else 0
def T1 : Finset ℕ := {2,3,4,8,9,12,18,72}

theorem cv1 : Covers T1 c1 :=
  finiteCover T1 c1 72 (by decide) (by decide +kernel)

theorem pair8_7_8 : Occurs 8 7 8 := by
  have d : Display D 2 3 a c1 1 := by
    refine ⟨original.1,⟨1,rfl⟩,by decide,by decide,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide,original.2,?_,?_,?_⟩
    · decide +kernel
    · unfold Int.ModEq
      decide +kernel
    · unfold Int.ModEq
      decide +kernel
  have low := freeLower d.good (by decide : 7 ≤ 8) (by decide +kernel)
  refine ⟨D,by decide +kernel,_,_,_,_,_,d,⟨⟨T0,by decide +kernel,by decide +kernel,c0,cv0⟩,
    ⟨T1,by decide +kernel,by decide +kernel,cv1⟩,low,?_⟩⟩
  exact fixedLower 72 (by decide +kernel) (by decide +kernel)

#print axioms pair8_7_8

end Seed8_7

end Deletion.BinarySizes
