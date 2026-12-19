import RhoGrow
namespace Deletion.Rho
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem finiteMIN (D : Finset ℕ) (a w : ℕ → ℤ) (N : ℕ) (pos : 0 < N)
    (test : ∀ i : Fin N, ∃ m ∈ D, m ∣ N ∧ (i.val:ℤ) % m = a m % m)
    (priv : ∀ m ∈ D, w m % m = a m % m ∧ ∀ n ∈ D, w m % n = a n % n → n = m) :
    MIN D :=
  ⟨a,BinarySizes.finiteCover D a N pos test,fun m hm => ⟨w m,priv m hm⟩⟩

def row0 : Finset ℕ := {2,3,8,9,12,18,24,36,72}
theorem witness0 : MIN row0 :=
  finiteMIN _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 8 then 1 else if m = 9 then 1 else if m = 12 then 11 else if m = 18 then 7 else if m = 24 then 5 else if m = 36 then 31 else if m = 72 then 13 else 0)
    (fun m => if m = 2 then 2 else if m = 3 then 3 else if m = 8 then 17 else if m = 9 then 19 else if m = 12 then 11 else if m = 18 then 7 else if m = 24 then 5 else if m = 36 then 31 else if m = 72 then 13 else 0) 72
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms witness0

def row1 : Finset ℕ := {2,6,8,9,12,18,24,36,72}
theorem witness1 : MIN row1 :=
  finiteMIN _ (fun m => if m = 2 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 0 else if m = 12 then 11 else if m = 18 then 3 else if m = 24 then 5 else if m = 36 then 15 else if m = 72 then 69 else 0)
    (fun m => if m = 2 then 2 else if m = 6 then 7 else if m = 8 then 17 else if m = 9 then 27 else if m = 12 then 11 else if m = 18 then 3 else if m = 24 then 5 else if m = 36 then 15 else if m = 72 then 69 else 0) 72
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms witness1

def row2 : Finset ℕ := {2,3,4,9,16,18,24,36,48}
theorem witness2 : MIN row2 :=
  finiteMIN _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 4 then 1 else if m = 9 then 1 else if m = 16 then 3 else if m = 18 then 7 else if m = 24 then 23 else if m = 36 then 31 else if m = 48 then 11 else 0)
    (fun m => if m = 2 then 2 else if m = 3 then 15 else if m = 4 then 5 else if m = 9 then 55 else if m = 16 then 35 else if m = 18 then 7 else if m = 24 then 23 else if m = 36 then 31 else if m = 48 then 11 else 0) 144
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms witness2

def row3 : Finset ℕ := {2,4,6,9,16,18,24,36,48}
theorem witness3 : MIN row3 :=
  finiteMIN _ (fun m => if m = 2 then 0 else if m = 4 then 1 else if m = 6 then 1 else if m = 9 then 0 else if m = 16 then 3 else if m = 18 then 3 else if m = 24 then 23 else if m = 36 then 15 else if m = 48 then 11 else 0)
    (fun m => if m = 2 then 2 else if m = 4 then 5 else if m = 6 then 7 else if m = 9 then 27 else if m = 16 then 35 else if m = 18 then 39 else if m = 24 then 23 else if m = 36 then 15 else if m = 48 then 11 else 0) 144
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms witness3

def row4 : Finset ℕ := {2,4,9,12,16,18,24,36,48}
theorem witness4 : MIN row4 :=
  finiteMIN _ (fun m => if m = 2 then 0 else if m = 4 then 1 else if m = 9 then 0 else if m = 12 then 7 else if m = 16 then 3 else if m = 18 then 3 else if m = 24 then 23 else if m = 36 then 15 else if m = 48 then 11 else 0)
    (fun m => if m = 2 then 2 else if m = 4 then 1 else if m = 9 then 27 else if m = 12 then 7 else if m = 16 then 35 else if m = 18 then 39 else if m = 24 then 23 else if m = 36 then 15 else if m = 48 then 11 else 0) 144
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms witness4

def row5 : Finset ℕ := {2,3,8,9,12,16,18,24,36,48,72}
theorem witness5 : MIN row5 :=
  finiteMIN _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 8 then 1 else if m = 9 then 1 else if m = 12 then 11 else if m = 16 then 5 else if m = 18 then 7 else if m = 24 then 7 else if m = 36 then 13 else if m = 48 then 29 else if m = 72 then 67 else 0)
    (fun m => if m = 2 then 2 else if m = 3 then 3 else if m = 8 then 17 else if m = 9 then 19 else if m = 12 then 11 else if m = 16 then 5 else if m = 18 then 43 else if m = 24 then 31 else if m = 36 then 13 else if m = 48 then 29 else if m = 72 then 67 else 0) 144
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms witness5

def row6 : Finset ℕ := {2,3,8,9,12,16,18,24,36,72,144}
theorem witness6 : MIN row6 :=
  finiteMIN _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 8 then 1 else if m = 9 then 1 else if m = 12 then 11 else if m = 16 then 3 else if m = 18 then 7 else if m = 24 then 5 else if m = 36 then 13 else if m = 72 then 31 else if m = 144 then 139 else 0)
    (fun m => if m = 2 then 2 else if m = 3 then 15 else if m = 8 then 17 else if m = 9 then 37 else if m = 12 then 11 else if m = 16 then 67 else if m = 18 then 7 else if m = 24 then 5 else if m = 36 then 13 else if m = 72 then 31 else if m = 144 then 139 else 0) 144
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms witness6

def row7 : Finset ℕ := {2,3,8,9,12,18,24,36,48,72,144}
theorem witness7 : MIN row7 :=
  finiteMIN _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 8 then 1 else if m = 9 then 1 else if m = 12 then 11 else if m = 18 then 7 else if m = 24 then 5 else if m = 36 then 13 else if m = 48 then 7 else if m = 72 then 67 else if m = 144 then 31 else 0)
    (fun m => if m = 2 then 2 else if m = 3 then 3 else if m = 8 then 17 else if m = 9 then 19 else if m = 12 then 11 else if m = 18 then 43 else if m = 24 then 5 else if m = 36 then 13 else if m = 48 then 103 else if m = 72 then 67 else if m = 144 then 31 else 0) 144
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms witness7

def row8 : Finset ℕ := {2,6,8,9,12,16,18,24,36,48,72}
theorem witness8 : MIN row8 :=
  finiteMIN _ (fun m => if m = 2 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 0 else if m = 12 then 11 else if m = 16 then 5 else if m = 18 then 3 else if m = 24 then 3 else if m = 36 then 33 else if m = 48 then 29 else if m = 72 then 15 else 0)
    (fun m => if m = 2 then 2 else if m = 6 then 7 else if m = 8 then 17 else if m = 9 then 45 else if m = 12 then 11 else if m = 16 then 5 else if m = 18 then 39 else if m = 24 then 51 else if m = 36 then 141 else if m = 48 then 29 else if m = 72 then 15 else 0) 144
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms witness8

def row9 : Finset ℕ := {2,6,8,9,12,16,18,24,36,72,144}
theorem witness9 : MIN row9 :=
  finiteMIN _ (fun m => if m = 2 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 0 else if m = 12 then 11 else if m = 16 then 3 else if m = 18 then 3 else if m = 24 then 5 else if m = 36 then 33 else if m = 72 then 15 else if m = 144 then 123 else 0)
    (fun m => if m = 2 then 2 else if m = 6 then 7 else if m = 8 then 17 else if m = 9 then 27 else if m = 12 then 11 else if m = 16 then 51 else if m = 18 then 21 else if m = 24 then 5 else if m = 36 then 69 else if m = 72 then 15 else if m = 144 then 123 else 0) 144
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms witness9

def row10 : Finset ℕ := {2,6,8,9,12,18,24,36,48,72,144}
theorem witness10 : MIN row10 :=
  finiteMIN _ (fun m => if m = 2 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 0 else if m = 12 then 11 else if m = 18 then 3 else if m = 24 then 5 else if m = 36 then 33 else if m = 48 then 3 else if m = 72 then 15 else if m = 144 then 123 else 0)
    (fun m => if m = 2 then 2 else if m = 6 then 7 else if m = 8 then 17 else if m = 9 then 27 else if m = 12 then 11 else if m = 18 then 21 else if m = 24 then 5 else if m = 36 then 69 else if m = 48 then 51 else if m = 72 then 15 else if m = 144 then 123 else 0) 144
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms witness10

def row11 : Finset ℕ := {2,3,4,9,16,18,24,32,36,48,72,144,288}
theorem witness11 : MIN row11 :=
  finiteMIN _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 4 then 1 else if m = 9 then 1 else if m = 16 then 3 else if m = 18 then 5 else if m = 24 then 7 else if m = 32 then 11 else if m = 36 then 11 else if m = 48 then 11 else if m = 72 then 71 else if m = 144 then 43 else if m = 288 then 283 else 0)
    (fun m => if m = 2 then 2 else if m = 3 then 15 else if m = 4 then 13 else if m = 9 then 91 else if m = 16 then 35 else if m = 18 then 23 else if m = 24 then 7 else if m = 32 then 139 else if m = 36 then 47 else if m = 48 then 251 else if m = 72 then 71 else if m = 144 then 187 else if m = 288 then 283 else 0) 288
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms witness11

def row12 : Finset ℕ := {2,4,6,9,16,18,24,32,36,48,72,144,288}
theorem witness12 : MIN row12 :=
  finiteMIN _ (fun m => if m = 2 then 0 else if m = 4 then 1 else if m = 6 then 1 else if m = 9 then 0 else if m = 16 then 3 else if m = 18 then 3 else if m = 24 then 23 else if m = 32 then 11 else if m = 36 then 11 else if m = 48 then 27 else if m = 72 then 15 else if m = 144 then 59 else if m = 288 then 251 else 0)
    (fun m => if m = 2 then 2 else if m = 4 then 5 else if m = 6 then 7 else if m = 9 then 63 else if m = 16 then 35 else if m = 18 then 39 else if m = 24 then 23 else if m = 32 then 107 else if m = 36 then 155 else if m = 48 then 123 else if m = 72 then 15 else if m = 144 then 59 else if m = 288 then 251 else 0) 288
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms witness12

def row13 : Finset ℕ := {2,4,9,12,16,18,24,32,36,48,72,144,288}
theorem witness13 : MIN row13 :=
  finiteMIN _ (fun m => if m = 2 then 0 else if m = 4 then 1 else if m = 9 then 0 else if m = 12 then 7 else if m = 16 then 3 else if m = 18 then 3 else if m = 24 then 23 else if m = 32 then 11 else if m = 36 then 11 else if m = 48 then 27 else if m = 72 then 15 else if m = 144 then 59 else if m = 288 then 251 else 0)
    (fun m => if m = 2 then 2 else if m = 4 then 1 else if m = 9 then 63 else if m = 12 then 7 else if m = 16 then 35 else if m = 18 then 39 else if m = 24 then 23 else if m = 32 then 107 else if m = 36 then 155 else if m = 48 then 123 else if m = 72 then 15 else if m = 144 then 59 else if m = 288 then 251 else 0) 288
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms witness13

end Deletion.Rho
