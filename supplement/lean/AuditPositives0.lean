import AuditData
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem positive00 : MIN {2,3,6,8,9,16,27,36,48,54,108} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 2 else if m = 16 then 5 else if m = 27 then 5 else if m = 36 then 35 else if m = 48 then 29 else if m = 54 then 23 else if m = 108 then 95 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 3 else if m = 6 then 7 else if m = 8 then 17 else if m = 9 then 11 else if m = 16 then 53 else if m = 27 then 59 else if m = 36 then 35 else if m = 48 then 125 else if m = 54 then 23 else if m = 108 then 95 else 0) 432
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive00

theorem positive01 : MIN {2,3,6,8,9,16,24,27,54,72,108,144} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 2 else if m = 16 then 3 else if m = 24 then 5 else if m = 27 then 5 else if m = 54 then 23 else if m = 72 then 71 else if m = 108 then 95 else if m = 144 then 107 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 15 else if m = 6 then 7 else if m = 8 then 17 else if m = 9 then 11 else if m = 16 then 35 else if m = 24 then 53 else if m = 27 then 59 else if m = 54 then 23 else if m = 72 then 71 else if m = 108 then 95 else if m = 144 then 107 else 0) 432
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive01

theorem positive02 : MIN {2,3,6,8,9,24,27,48,54,72,108,144} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 2 else if m = 24 then 5 else if m = 27 then 5 else if m = 48 then 11 else if m = 54 then 23 else if m = 72 then 71 else if m = 108 then 95 else if m = 144 then 35 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 3 else if m = 6 then 7 else if m = 8 then 17 else if m = 9 then 47 else if m = 24 then 53 else if m = 27 then 167 else if m = 48 then 107 else if m = 54 then 23 else if m = 72 then 71 else if m = 108 then 95 else if m = 144 then 35 else 0) 432
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive02

theorem positive03 : MIN {2,3,6,8,16,18,27,36,48,54,108} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 16 then 5 else if m = 18 then 5 else if m = 27 then 2 else if m = 36 then 35 else if m = 48 then 29 else if m = 54 then 11 else if m = 108 then 47 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 3 else if m = 6 then 7 else if m = 8 then 17 else if m = 16 then 53 else if m = 18 then 23 else if m = 27 then 83 else if m = 36 then 35 else if m = 48 then 125 else if m = 54 then 11 else if m = 108 then 47 else 0) 432
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive03

theorem positive04 : MIN {2,3,6,8,16,18,24,27,54,72,108,144} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 16 then 3 else if m = 18 then 5 else if m = 24 then 5 else if m = 27 then 2 else if m = 54 then 11 else if m = 72 then 71 else if m = 108 then 47 else if m = 144 then 107 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 15 else if m = 6 then 7 else if m = 8 then 17 else if m = 16 then 35 else if m = 18 then 23 else if m = 24 then 53 else if m = 27 then 191 else if m = 54 then 11 else if m = 72 then 71 else if m = 108 then 47 else if m = 144 then 107 else 0) 432
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive04

theorem positive05 : MIN {2,3,6,8,18,24,27,48,54,72,108,144} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 18 then 5 else if m = 24 then 5 else if m = 27 then 2 else if m = 48 then 11 else if m = 54 then 11 else if m = 72 then 71 else if m = 108 then 47 else if m = 144 then 35 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 3 else if m = 6 then 7 else if m = 8 then 17 else if m = 18 then 23 else if m = 24 then 53 else if m = 27 then 83 else if m = 48 then 107 else if m = 54 then 119 else if m = 72 then 71 else if m = 108 then 47 else if m = 144 then 35 else 0) 432
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive05

theorem positive06 : MIN {2,3,5,6,8,10,15,16,20,48,60} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 5 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 10 then 1 else if m = 15 then 2 else if m = 16 then 5 else if m = 20 then 3 else if m = 48 then 29 else if m = 60 then 59 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 27 else if m = 5 then 35 else if m = 6 then 7 else if m = 8 then 89 else if m = 10 then 11 else if m = 15 then 47 else if m = 16 then 53 else if m = 20 then 23 else if m = 48 then 29 else if m = 60 then 59 else 0) 240
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive06

theorem positive07 : MIN {2,3,5,6,8,9,10,15,20,36,60,72} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 5 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 2 else if m = 10 then 1 else if m = 15 then 2 else if m = 20 then 3 else if m = 36 then 5 else if m = 60 then 59 else if m = 72 then 53 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 27 else if m = 5 then 35 else if m = 6 then 7 else if m = 8 then 89 else if m = 9 then 29 else if m = 10 then 71 else if m = 15 then 107 else if m = 20 then 23 else if m = 36 then 149 else if m = 60 then 59 else if m = 72 then 53 else 0) 360
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive07

theorem positive08 : MIN {2,3,5,6,9,10,15,20,27,36,54,60,108} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 5 then 0 else if m = 6 then 1 else if m = 9 then 2 else if m = 10 then 1 else if m = 15 then 2 else if m = 20 then 3 else if m = 27 then 5 else if m = 36 then 17 else if m = 54 then 23 else if m = 60 then 59 else if m = 108 then 41 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 9 else if m = 5 then 35 else if m = 6 then 7 else if m = 9 then 29 else if m = 10 then 71 else if m = 15 then 107 else if m = 20 then 143 else if m = 27 then 113 else if m = 36 then 53 else if m = 54 then 293 else if m = 60 then 179 else if m = 108 then 149 else 0) 540
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive08

theorem positive09 : MIN {2,3,5,6,8,10,16,20,30,48,60} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 5 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 10 then 1 else if m = 16 then 5 else if m = 20 then 3 else if m = 30 then 17 else if m = 48 then 29 else if m = 60 then 59 else 0)
    (fun m => if m = 2 then 2 else if m = 3 then 27 else if m = 5 then 35 else if m = 6 then 7 else if m = 8 then 89 else if m = 10 then 11 else if m = 16 then 53 else if m = 20 then 23 else if m = 30 then 47 else if m = 48 then 29 else if m = 60 then 59 else 0) 240
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive09

theorem positive10 : MIN {2,3,5,6,8,9,10,20,30,36,60,72} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 5 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 2 else if m = 10 then 1 else if m = 20 then 3 else if m = 30 then 17 else if m = 36 then 5 else if m = 60 then 59 else if m = 72 then 53 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 27 else if m = 5 then 35 else if m = 6 then 7 else if m = 8 then 89 else if m = 9 then 29 else if m = 10 then 71 else if m = 20 then 23 else if m = 30 then 107 else if m = 36 then 149 else if m = 60 then 59 else if m = 72 then 53 else 0) 360
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive10

theorem positive11 : MIN {2,3,5,6,9,10,20,27,30,36,54,60,108} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 5 then 0 else if m = 6 then 1 else if m = 9 then 2 else if m = 10 then 1 else if m = 20 then 3 else if m = 27 then 5 else if m = 30 then 17 else if m = 36 then 17 else if m = 54 then 23 else if m = 60 then 59 else if m = 108 then 41 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 9 else if m = 5 then 35 else if m = 6 then 7 else if m = 9 then 29 else if m = 10 then 71 else if m = 20 then 143 else if m = 27 then 113 else if m = 30 then 107 else if m = 36 then 53 else if m = 54 then 293 else if m = 60 then 179 else if m = 108 then 149 else 0) 540
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive11

theorem positive12 : MIN {2,3,5,6,8,15,16,20,30,48,60} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 5 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 15 then 2 else if m = 16 then 5 else if m = 20 then 3 else if m = 30 then 11 else if m = 48 then 29 else if m = 60 then 59 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 27 else if m = 5 then 35 else if m = 6 then 7 else if m = 8 then 89 else if m = 15 then 47 else if m = 16 then 53 else if m = 20 then 23 else if m = 30 then 11 else if m = 48 then 29 else if m = 60 then 59 else 0) 240
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive12

end Deletion.AuditData
