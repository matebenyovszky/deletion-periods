import AuditData
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem target20 : Ready {2,3,6,8,9,24,27,36,54,108} 2 3 2 :=
  ready _ {2,3,6,8,9,24,27,36,54} {0,108} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 6 then 2 else if m = 8 then 2 else if m = 9 then 3 else if m = 24 then 6 else if m = 27 then 9 else if m = 36 then 24 else if m = 54 then 18 else 0) 216 2 3 2
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target20

theorem target21 : Ready {2,3,6,8,9,24,36,48,72,144} 1 0 1 :=
  ready _ {2,3,6,8,9,24,36,48,72} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 6 then 2 else if m = 8 then 2 else if m = 9 then 3 else if m = 24 then 6 else if m = 36 then 24 else if m = 48 then 24 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target21

theorem target22 : Ready {2,3,6,8,10,15,20,24,30,60} 2 3 2 :=
  ready _ {2,3,6,8,10,15,20,24,30} {0,60} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 6 then 2 else if m = 8 then 2 else if m = 10 then 2 else if m = 15 then 3 else if m = 20 then 4 else if m = 24 then 6 else if m = 30 then 6 else 0) 120 2 3 2
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target22

theorem target23 : Ready {2,3,6,8,16,18,24,36,48,72} 1 0 1 :=
  ready _ {2,3,6,8,16,18,24,36,72} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 6 then 2 else if m = 8 then 2 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 6 else if m = 36 then 12 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target23

theorem target24 : Ready {2,3,6,8,16,18,24,36,48,72,144} 1 0 1 :=
  ready _ {2,3,6,8,16,18,24,36,48,72} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 6 then 2 else if m = 8 then 2 else if m = 16 then 1 else if m = 18 then 6 else if m = 24 then 6 else if m = 36 then 12 else if m = 48 then 24 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target24

theorem target25 : Ready {2,3,6,8,16,18,24,36,72,144} 1 0 1 :=
  ready _ {2,3,6,8,16,18,24,36,72} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 6 then 2 else if m = 8 then 2 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 6 else if m = 36 then 12 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target25

theorem target26 : Ready {2,3,6,8,18,24,27,36,54,108} 2 3 2 :=
  ready _ {2,3,6,8,18,24,27,36,54} {0,108} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 6 then 2 else if m = 8 then 2 else if m = 18 then 6 else if m = 24 then 6 else if m = 27 then 9 else if m = 36 then 12 else if m = 54 then 18 else 0) 216 2 3 2
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target26

theorem target27 : Ready {2,3,6,8,18,24,36,48,72,144} 1 0 1 :=
  ready _ {2,3,6,8,18,24,36,48,72} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 6 then 2 else if m = 8 then 2 else if m = 18 then 6 else if m = 24 then 6 else if m = 36 then 12 else if m = 48 then 24 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target27

theorem target28 : Ready {2,3,8,9,12,16,18,24,36,48} 1 0 1 :=
  ready _ {2,3,8,9,12,16,18,24,36} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 8 then 4 else if m = 9 then 3 else if m = 12 then 2 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 8 else if m = 36 then 18 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target28

theorem target29 : Ready {2,3,8,9,12,16,18,24,36,48,72,144} 1 0 1 :=
  ready _ {2,3,8,9,12,16,18,24,36,48,72} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 8 then 1 else if m = 9 then 3 else if m = 12 then 2 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 20 else if m = 36 then 18 else if m = 48 then 32 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target29

theorem target30 : Ready {2,3,8,9,12,16,18,24,36,48,144} 1 0 1 :=
  ready _ {2,3,8,9,12,16,18,24,36,48} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 8 then 4 else if m = 9 then 3 else if m = 12 then 2 else if m = 16 then 1 else if m = 18 then 6 else if m = 24 then 8 else if m = 36 then 18 else if m = 48 then 24 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target30

theorem target31 : Ready {2,3,8,9,12,16,18,24,36,144} 1 0 1 :=
  ready _ {2,3,8,9,12,16,18,24,36} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 8 then 4 else if m = 9 then 3 else if m = 12 then 2 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 8 else if m = 36 then 18 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target31

theorem target32 : Ready {2,3,8,9,12,16,18,36,48,72} 1 0 1 :=
  ready _ {2,3,8,9,12,16,18,36,48} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 8 then 4 else if m = 9 then 3 else if m = 12 then 2 else if m = 16 then 8 else if m = 18 then 6 else if m = 36 then 18 else if m = 48 then 32 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target32

theorem target33 : Ready {2,3,8,9,12,16,18,36,48,72,144} 1 0 1 :=
  ready _ {2,3,8,9,12,16,18,36,48,72} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 8 then 4 else if m = 9 then 3 else if m = 12 then 2 else if m = 16 then 8 else if m = 18 then 6 else if m = 36 then 18 else if m = 48 then 32 else if m = 72 then 1 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target33

theorem target34 : Ready {2,3,8,9,12,16,18,36,48,144} 1 0 1 :=
  ready _ {2,3,8,9,12,16,18,36,48} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 8 then 4 else if m = 9 then 3 else if m = 12 then 2 else if m = 16 then 8 else if m = 18 then 6 else if m = 36 then 18 else if m = 48 then 32 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target34

theorem target35 : Ready {2,3,8,9,12,18,24,36,48,144} 1 0 1 :=
  ready _ {2,3,8,9,12,18,24,36,48} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 8 then 4 else if m = 9 then 3 else if m = 12 then 2 else if m = 18 then 6 else if m = 24 then 8 else if m = 36 then 18 else if m = 48 then 24 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target35

theorem target36 : Ready {2,3,8,9,12,18,24,36,72} 1 0 1 :=
  ready _ {2,3,8,9,12,18,24,36} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 8 then 4 else if m = 9 then 3 else if m = 12 then 2 else if m = 18 then 6 else if m = 24 then 8 else if m = 36 then 18 else 0) 72 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target36

theorem target37 : Ready {2,4,6,8,9,18,32,36,48,72,96} 3 2 2 :=
  ready _ {2,4,6,8,9,18,32,36,48,72} {0,96} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 6 then 2 else if m = 8 then 4 else if m = 9 then 1 else if m = 18 then 4 else if m = 32 then 16 else if m = 36 then 12 else if m = 48 then 24 else if m = 72 then 16 else 0) 288 3 2 2
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target37

theorem target38 : Ready {2,4,6,8,9,18,32,36,48,96} 3 2 3 :=
  ready _ {2,4,6,8,9,18,32,36,48} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 6 then 2 else if m = 8 then 4 else if m = 9 then 1 else if m = 18 then 4 else if m = 32 then 16 else if m = 36 then 16 else if m = 48 then 24 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target38

theorem target39 : Ready {2,4,6,8,9,18,32,48,72,96} 3 2 3 :=
  ready _ {2,4,6,8,9,18,32,48,72} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 6 then 2 else if m = 8 then 4 else if m = 9 then 1 else if m = 18 then 4 else if m = 32 then 16 else if m = 48 then 24 else if m = 72 then 16 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target39

end Deletion.AuditData
