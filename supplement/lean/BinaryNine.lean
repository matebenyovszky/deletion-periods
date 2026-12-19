import BinaryCertificate

namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

namespace Seed9_5

def D : Finset ℕ := {2,3,5,6,10,12,15,20,30}
def a : ℕ → ℤ := fun m => if m = 6 then 1 else if m = 10 then 1 else if m = 12 then 5 else if m = 15 then 2 else if m = 20 then 3 else if m = 30 then 29 else 0
def w : ℕ → ℤ := fun m => if m = 2 then 4 else if m = 3 then 9 else if m = 5 then 35 else if m = 6 then 7 else if m = 10 then 11 else if m = 12 then 53 else if m = 15 then 47 else if m = 20 then 23 else if m = 30 then 59 else 0

theorem original : IRR D ∧ Covers D a :=
  certificate D a w 60 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def c0 : ℕ → ℤ := fun m => if m = 6 then 1 else if m = 10 then 1 else if m = 12 then 5 else if m = 15 then 2 else if m = 20 then 3 else if m = 30 then 29 else if m = 4 then 3 else if m = 60 then 29 else 0
def T0 : Finset ℕ := {2,3,4,6,12}

theorem cv0 : Covers T0 c0 :=
  finiteCover T0 c0 60 (by decide) (by decide +kernel)

theorem pair9_5_5 : Occurs 9 5 5 := by
  have d : Display D 2 15 a c0 1 := by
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

#print axioms pair9_5_5

end Seed9_5

namespace Seed9_6

def D : Finset ℕ := {2,3,4,6,9,16,24,36,144}
def a : ℕ → ℤ := fun m => if m = 4 then 1 else if m = 6 then 1 else if m = 9 then 2 else if m = 16 then 3 else if m = 24 then 23 else if m = 36 then 23 else if m = 144 then 107 else 0
def w : ℕ → ℤ := fun m => if m = 2 then 4 else if m = 3 then 15 else if m = 4 then 5 else if m = 6 then 7 else if m = 9 then 11 else if m = 16 then 35 else if m = 24 then 71 else if m = 36 then 59 else if m = 144 then 107 else 0

theorem original : IRR D ∧ Covers D a :=
  certificate D a w 144 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def c0 : ℕ → ℤ := fun m => if m = 4 then 1 else if m = 6 then 1 else if m = 9 then 2 else if m = 16 then 3 else if m = 24 then 23 else if m = 36 then 23 else if m = 144 then 107 else if m = 8 then 3 else if m = 72 then 23 else 0
def T0 : Finset ℕ := {2,3,4,6,8,24}

theorem cv0 : Covers T0 c0 :=
  finiteCover T0 c0 144 (by decide) (by decide +kernel)

theorem pair9_6_6 : Occurs 9 6 6 := by
  have d : Display D 4 9 a c0 1 := by
    refine ⟨original.1,⟨2,rfl⟩,by decide,by decide,by decide +kernel,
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

#print axioms pair9_6_6

end Seed9_6

namespace Seed9_7

def D : Finset ℕ := {2,3,4,9,12,16,18,48,72}
def a : ℕ → ℤ := fun m => if m = 4 then 1 else if m = 9 then 1 else if m = 12 then 11 else if m = 16 then 3 else if m = 18 then 7 else if m = 48 then 43 else if m = 72 then 31 else 0
def w : ℕ → ℤ := fun m => if m = 2 then 2 else if m = 3 then 15 else if m = 4 then 5 else if m = 9 then 55 else if m = 12 then 11 else if m = 16 then 67 else if m = 18 then 7 else if m = 48 then 139 else if m = 72 then 31 else 0

theorem original : IRR D ∧ Covers D a :=
  certificate D a w 144 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def c0 : ℕ → ℤ := fun m => if m = 4 then 1 else if m = 9 then 1 else if m = 12 then 11 else if m = 16 then 3 else if m = 18 then 7 else if m = 48 then 43 else if m = 72 then 31 else if m = 8 then 7 else if m = 24 then 11 else 0
def T0 : Finset ℕ := {2,3,4,8,16,24,48}

theorem cv0 : Covers T0 c0 :=
  finiteCover T0 c0 144 (by decide) (by decide +kernel)

theorem pair9_7_7 : Occurs 9 7 7 := by
  have d : Display D 4 3 a c0 1 := by
    refine ⟨original.1,⟨2,rfl⟩,by decide,by decide,by decide +kernel,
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

#print axioms pair9_7_7

end Seed9_7

namespace Seed9_8

def D : Finset ℕ := {2,3,4,9,12,16,18,72,144}
def a : ℕ → ℤ := fun m => if m = 4 then 1 else if m = 9 then 1 else if m = 12 then 11 else if m = 16 then 3 else if m = 18 then 7 else if m = 72 then 31 else if m = 144 then 139 else 0
def w : ℕ → ℤ := fun m => if m = 2 then 2 else if m = 3 then 15 else if m = 4 then 5 else if m = 9 then 55 else if m = 12 then 11 else if m = 16 then 67 else if m = 18 then 7 else if m = 72 then 31 else if m = 144 then 139 else 0

theorem original : IRR D ∧ Covers D a :=
  certificate D a w 144 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def c0 : ℕ → ℤ := fun m => if m = 4 then 1 else if m = 9 then 1 else if m = 12 then 11 else if m = 16 then 3 else if m = 18 then 7 else if m = 72 then 31 else if m = 144 then 139 else if m = 8 then 3 else if m = 24 then 23 else 0
def T0 : Finset ℕ := {2,3,4,8,9,18,24,72}

theorem cv0 : Covers T0 c0 :=
  finiteCover T0 c0 144 (by decide) (by decide +kernel)

theorem pair9_8_8 : Occurs 9 8 8 := by
  have d : Display D 4 3 a c0 0 := by
    refine ⟨original.1,⟨2,rfl⟩,by decide,by decide,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide,original.2,?_,?_,?_⟩
    · decide +kernel
    · unfold Int.ModEq
      decide +kernel
    · unfold Int.ModEq
      decide +kernel
  have low := freeLower d.good (by decide : 8 ≤ 8) (by decide +kernel)
  refine ⟨D,by decide +kernel,_,_,_,_,_,d,⟨⟨T0,by decide +kernel,by decide +kernel,c0,cv0⟩,
    ⟨T0,by decide +kernel,by decide +kernel,cv0⟩,low,?_⟩⟩
  exact fun T sub => low T sub _

#print axioms pair9_8_8

end Seed9_8

namespace Seed10_6

def D : Finset ℕ := {2,3,4,5,6,10,15,20,24,120}
def a : ℕ → ℤ := fun m => if m = 4 then 1 else if m = 6 then 1 else if m = 10 then 1 else if m = 15 then 2 else if m = 20 then 3 else if m = 24 then 11 else if m = 120 then 119 else 0
def w : ℕ → ℤ := fun m => if m = 2 then 4 else if m = 3 then 27 else if m = 4 then 29 else if m = 5 then 95 else if m = 6 then 7 else if m = 10 then 71 else if m = 15 then 47 else if m = 20 then 23 else if m = 24 then 59 else if m = 120 then 119 else 0

theorem original : IRR D ∧ Covers D a :=
  certificate D a w 120 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def c0 : ℕ → ℤ := fun m => if m = 4 then 1 else if m = 6 then 1 else if m = 10 then 1 else if m = 15 then 2 else if m = 20 then 3 else if m = 24 then 11 else if m = 120 then 119 else if m = 8 then 7 else if m = 40 then 3 else 0
def T0 : Finset ℕ := {2,3,4,6,8,24}

theorem cv0 : Covers T0 c0 :=
  finiteCover T0 c0 120 (by decide) (by decide +kernel)

theorem pair10_6_6 : Occurs 10 6 6 := by
  have d : Display D 4 5 a c0 1 := by
    refine ⟨original.1,⟨2,rfl⟩,by decide,by decide,by decide +kernel,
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

#print axioms pair10_6_6

end Seed10_6

end Deletion.BinarySizes
