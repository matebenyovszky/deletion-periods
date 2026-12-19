import AuditData
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem positive13 : MIN {2,3,5,6,8,9,15,20,30,36,60,72} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 5 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 2 else if m = 15 then 2 else if m = 20 then 3 else if m = 30 then 11 else if m = 36 then 5 else if m = 60 then 59 else if m = 72 then 53 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 21 else if m = 5 then 35 else if m = 6 then 7 else if m = 8 then 89 else if m = 9 then 29 else if m = 15 then 107 else if m = 20 then 23 else if m = 30 then 71 else if m = 36 then 149 else if m = 60 then 59 else if m = 72 then 53 else 0) 360
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive13

theorem positive14 : MIN {2,3,5,6,9,15,20,27,30,36,54,60,108} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 5 then 0 else if m = 6 then 1 else if m = 9 then 2 else if m = 15 then 2 else if m = 20 then 1 else if m = 27 then 5 else if m = 30 then 23 else if m = 36 then 35 else if m = 54 then 23 else if m = 60 then 29 else if m = 108 then 95 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 3 else if m = 5 then 125 else if m = 6 then 7 else if m = 9 then 11 else if m = 15 then 17 else if m = 20 then 41 else if m = 27 then 59 else if m = 30 then 53 else if m = 36 then 71 else if m = 54 then 131 else if m = 60 then 89 else if m = 108 then 311 else 0) 540
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive14

theorem positive15 : MIN {2,3,5,6,8,10,15,18,20,36,60,72} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 5 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 10 then 1 else if m = 15 then 2 else if m = 18 then 5 else if m = 20 then 3 else if m = 36 then 17 else if m = 60 then 59 else if m = 72 then 29 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 27 else if m = 5 then 35 else if m = 6 then 7 else if m = 8 then 209 else if m = 10 then 11 else if m = 15 then 47 else if m = 18 then 149 else if m = 20 then 83 else if m = 36 then 53 else if m = 60 then 119 else if m = 72 then 29 else 0) 360
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive15

theorem positive16 : MIN {2,3,5,6,10,15,18,20,27,36,54,60,108} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 5 then 0 else if m = 6 then 1 else if m = 10 then 1 else if m = 15 then 2 else if m = 18 then 5 else if m = 20 then 3 else if m = 27 then 2 else if m = 36 then 17 else if m = 54 then 11 else if m = 60 then 59 else if m = 108 then 101 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 9 else if m = 5 then 35 else if m = 6 then 7 else if m = 10 then 71 else if m = 15 then 47 else if m = 18 then 113 else if m = 20 then 143 else if m = 27 then 29 else if m = 36 then 53 else if m = 54 then 173 else if m = 60 then 179 else if m = 108 then 209 else 0) 540
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive16

theorem positive17 : MIN {2,3,5,6,8,10,18,20,30,36,60,72} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 5 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 10 then 1 else if m = 18 then 5 else if m = 20 then 3 else if m = 30 then 17 else if m = 36 then 17 else if m = 60 then 59 else if m = 72 then 29 else 0)
    (fun m => if m = 2 then 2 else if m = 3 then 27 else if m = 5 then 35 else if m = 6 then 7 else if m = 8 then 209 else if m = 10 then 11 else if m = 18 then 149 else if m = 20 then 83 else if m = 30 then 47 else if m = 36 then 53 else if m = 60 then 119 else if m = 72 then 29 else 0) 360
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive17

theorem positive18 : MIN {2,3,5,6,10,18,20,27,30,36,54,60,108} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 5 then 0 else if m = 6 then 1 else if m = 10 then 1 else if m = 18 then 5 else if m = 20 then 3 else if m = 27 then 2 else if m = 30 then 17 else if m = 36 then 17 else if m = 54 then 11 else if m = 60 then 59 else if m = 108 then 101 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 9 else if m = 5 then 35 else if m = 6 then 7 else if m = 10 then 71 else if m = 18 then 113 else if m = 20 then 143 else if m = 27 then 29 else if m = 30 then 47 else if m = 36 then 53 else if m = 54 then 173 else if m = 60 then 179 else if m = 108 then 209 else 0) 540
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive18

theorem positive19 : MIN {2,3,5,6,8,15,18,20,30,36,60,72} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 5 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 15 then 2 else if m = 18 then 5 else if m = 20 then 3 else if m = 30 then 11 else if m = 36 then 17 else if m = 60 then 59 else if m = 72 then 29 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 21 else if m = 5 then 35 else if m = 6 then 7 else if m = 8 then 209 else if m = 15 then 47 else if m = 18 then 149 else if m = 20 then 83 else if m = 30 then 11 else if m = 36 then 53 else if m = 60 then 119 else if m = 72 then 29 else 0) 360
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive19

theorem positive20 : MIN {2,3,5,6,15,18,20,27,30,36,54,60,108} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 5 then 0 else if m = 6 then 1 else if m = 15 then 2 else if m = 18 then 5 else if m = 20 then 1 else if m = 27 then 2 else if m = 30 then 23 else if m = 36 then 35 else if m = 54 then 11 else if m = 60 then 29 else if m = 108 then 47 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 3 else if m = 5 then 125 else if m = 6 then 7 else if m = 15 then 17 else if m = 18 then 59 else if m = 20 then 101 else if m = 27 then 191 else if m = 30 then 53 else if m = 36 then 71 else if m = 54 then 11 else if m = 60 then 89 else if m = 108 then 371 else 0) 540
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive20

theorem positive21 : MIN {2,3,6,8,10,15,16,20,30,48,60} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 10 then 1 else if m = 15 then 2 else if m = 16 then 5 else if m = 20 then 3 else if m = 30 then 5 else if m = 48 then 29 else if m = 60 then 59 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 15 else if m = 6 then 7 else if m = 8 then 89 else if m = 10 then 11 else if m = 15 then 47 else if m = 16 then 53 else if m = 20 then 23 else if m = 30 then 35 else if m = 48 then 29 else if m = 60 then 59 else 0) 240
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive21

theorem positive22 : MIN {2,3,6,8,9,10,15,20,30,36,60,72} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 2 else if m = 10 then 1 else if m = 15 then 2 else if m = 20 then 3 else if m = 30 then 5 else if m = 36 then 5 else if m = 60 then 59 else if m = 72 then 53 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 15 else if m = 6 then 7 else if m = 8 then 89 else if m = 9 then 29 else if m = 10 then 71 else if m = 15 then 107 else if m = 20 then 23 else if m = 30 then 35 else if m = 36 then 149 else if m = 60 then 59 else if m = 72 then 53 else 0) 360
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive22

theorem positive23 : MIN {2,3,6,9,10,15,20,27,30,36,54,60,108} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 6 then 1 else if m = 9 then 2 else if m = 10 then 1 else if m = 15 then 2 else if m = 20 then 3 else if m = 27 then 5 else if m = 30 then 5 else if m = 36 then 17 else if m = 54 then 23 else if m = 60 then 59 else if m = 108 then 41 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 9 else if m = 6 then 7 else if m = 9 then 29 else if m = 10 then 71 else if m = 15 then 107 else if m = 20 then 143 else if m = 27 then 113 else if m = 30 then 35 else if m = 36 then 53 else if m = 54 then 293 else if m = 60 then 179 else if m = 108 then 149 else 0) 540
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive23

theorem positive24 : MIN {2,3,6,8,10,15,18,20,30,36,60,72} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 10 then 1 else if m = 15 then 2 else if m = 18 then 5 else if m = 20 then 3 else if m = 30 then 5 else if m = 36 then 17 else if m = 60 then 59 else if m = 72 then 29 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 15 else if m = 6 then 7 else if m = 8 then 209 else if m = 10 then 11 else if m = 15 then 47 else if m = 18 then 149 else if m = 20 then 83 else if m = 30 then 35 else if m = 36 then 53 else if m = 60 then 119 else if m = 72 then 29 else 0) 360
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive24

theorem positive25 : MIN {2,3,6,10,15,18,20,27,30,36,54,60,108} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 6 then 1 else if m = 10 then 1 else if m = 15 then 2 else if m = 18 then 5 else if m = 20 then 3 else if m = 27 then 2 else if m = 30 then 5 else if m = 36 then 17 else if m = 54 then 11 else if m = 60 then 59 else if m = 108 then 101 else 0)
    (fun m => if m = 2 then 4 else if m = 3 then 9 else if m = 6 then 7 else if m = 10 then 71 else if m = 15 then 47 else if m = 18 then 113 else if m = 20 then 143 else if m = 27 then 29 else if m = 30 then 35 else if m = 36 then 53 else if m = 54 then 173 else if m = 60 then 179 else if m = 108 then 209 else 0) 540
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive25

end Deletion.AuditData
