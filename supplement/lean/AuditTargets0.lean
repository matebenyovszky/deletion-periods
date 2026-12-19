import AuditData
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem target00 : Ready {2,3,4,8,9,18,32,36,48,72,96} 3 2 2 :=
  ready _ {2,3,4,8,9,18,32,36,48,72} {0,96} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 4 then 2 else if m = 8 then 4 else if m = 9 then 2 else if m = 18 then 8 else if m = 32 then 16 else if m = 36 then 12 else if m = 48 then 24 else if m = 72 then 32 else 0) 288 3 2 2
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target00

theorem target01 : Ready {2,3,4,8,9,18,32,36,48,96} 3 2 3 :=
  ready _ {2,3,4,8,9,18,32,36,48} {0,96,192} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 4 then 2 else if m = 8 then 4 else if m = 9 then 2 else if m = 18 then 8 else if m = 32 then 16 else if m = 36 then 32 else if m = 48 then 24 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target01

theorem target02 : Ready {2,3,4,8,9,18,32,48,72,96} 3 2 3 :=
  ready _ {2,3,4,8,9,18,32,48,72} {0,96,192} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 4 then 2 else if m = 8 then 4 else if m = 9 then 2 else if m = 18 then 8 else if m = 32 then 16 else if m = 48 then 24 else if m = 72 then 32 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target02

theorem target03 : Ready {2,3,4,8,9,32,36,48,72,96} 3 2 3 :=
  ready _ {2,3,4,8,9,32,36,48,72} {0,96,192} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 4 then 2 else if m = 8 then 4 else if m = 9 then 2 else if m = 32 then 16 else if m = 36 then 8 else if m = 48 then 24 else if m = 72 then 32 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target03

theorem target04 : Ready {2,3,4,8,18,32,36,48,72,96} 3 2 3 :=
  ready _ {2,3,4,8,18,32,36,48,72} {0,96,192} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 4 then 2 else if m = 8 then 4 else if m = 18 then 2 else if m = 32 then 16 else if m = 36 then 8 else if m = 48 then 24 else if m = 72 then 32 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target04

theorem target05 : Ready {2,3,4,9,16,18,24,32,36,48,72,96,144} 1 0 1 :=
  ready _ {2,3,4,9,16,18,24,32,36,48,72,96} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 4 then 2 else if m = 9 then 1 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 20 else if m = 32 then 1 else if m = 36 then 12 else if m = 48 then 32 else if m = 72 then 36 else if m = 96 then 48 else 0) 288 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target05

theorem target06 : Ready {2,3,4,9,16,18,24,32,36,48,96} 3 2 3 :=
  ready _ {2,3,4,9,16,18,24,32,36,48} {0,96,192} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 4 then 2 else if m = 9 then 2 else if m = 16 then 1 else if m = 18 then 8 else if m = 24 then 12 else if m = 32 then 16 else if m = 36 then 32 else if m = 48 then 24 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target06

theorem target07 : Ready {2,3,4,9,16,18,24,32,36,96} 3 2 3 :=
  ready _ {2,3,4,9,16,18,24,32,36} {0,96,192} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 4 then 2 else if m = 9 then 2 else if m = 16 then 8 else if m = 18 then 8 else if m = 24 then 12 else if m = 32 then 16 else if m = 36 then 32 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target07

theorem target08 : Ready {2,3,4,9,16,18,24,36,48} 3 2 3 :=
  ready _ {2,3,4,9,16,18,24,36} {0,48,96} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 4 then 2 else if m = 9 then 2 else if m = 16 then 8 else if m = 18 then 8 else if m = 24 then 12 else if m = 36 then 32 else 0) 144 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target08

theorem target09 : Ready {2,3,4,9,16,18,24,36,48,72,144} 1 0 1 :=
  ready _ {2,3,4,9,16,18,24,36,48,72} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 4 then 2 else if m = 9 then 1 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 20 else if m = 36 then 12 else if m = 48 then 32 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target09

theorem target10 : Ready {2,3,4,9,16,18,24,48,72,144} 1 0 1 :=
  ready _ {2,3,4,9,16,18,24,48,72} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 4 then 2 else if m = 9 then 3 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 20 else if m = 48 then 32 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target10

theorem target11 : Ready {2,3,4,9,16,24,36,48,72,144} 1 0 1 :=
  ready _ {2,3,4,9,16,24,36,48,72} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 4 then 2 else if m = 9 then 3 else if m = 16 then 8 else if m = 24 then 20 else if m = 36 then 24 else if m = 48 then 32 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target11

theorem target12 : Ready {2,3,4,9,18,24,32,36,48,96} 3 2 3 :=
  ready _ {2,3,4,9,18,24,32,36,48} {0,96,192} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 4 then 2 else if m = 9 then 2 else if m = 18 then 8 else if m = 24 then 12 else if m = 32 then 16 else if m = 36 then 32 else if m = 48 then 24 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target12

theorem target13 : Ready {2,3,4,16,18,24,36,48,72,144} 1 0 1 :=
  ready _ {2,3,4,16,18,24,36,48,72} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 4 then 2 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 20 else if m = 36 then 12 else if m = 48 then 32 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target13

theorem target14 : Ready {2,3,5,6,8,10,15,20,24,60} 2 3 2 :=
  ready _ {2,3,5,6,8,10,15,20,24} {0,60} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 5 then 1 else if m = 6 then 2 else if m = 8 then 2 else if m = 10 then 2 else if m = 15 then 3 else if m = 20 then 4 else if m = 24 then 6 else 0) 120 2 3 2
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target14

theorem target15 : Ready {2,3,5,6,8,10,20,24,30,60} 2 3 2 :=
  ready _ {2,3,5,6,8,10,20,24,30} {0,60} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 5 then 1 else if m = 6 then 2 else if m = 8 then 2 else if m = 10 then 2 else if m = 20 then 4 else if m = 24 then 6 else if m = 30 then 18 else 0) 120 2 3 2
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target15

theorem target16 : Ready {2,3,5,6,8,15,20,24,30,60} 2 3 2 :=
  ready _ {2,3,5,6,8,15,20,24,30} {0,60} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 5 then 1 else if m = 6 then 2 else if m = 8 then 2 else if m = 15 then 3 else if m = 20 then 4 else if m = 24 then 6 else if m = 30 then 12 else 0) 120 2 3 2
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target16

theorem target17 : Ready {2,3,6,8,9,16,24,36,48,72} 1 0 1 :=
  ready _ {2,3,6,8,9,16,24,36,72} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 6 then 2 else if m = 8 then 2 else if m = 9 then 3 else if m = 16 then 8 else if m = 24 then 6 else if m = 36 then 24 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target17

theorem target18 : Ready {2,3,6,8,9,16,24,36,48,72,144} 1 0 1 :=
  ready _ {2,3,6,8,9,16,24,36,48,72} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 6 then 2 else if m = 8 then 2 else if m = 9 then 3 else if m = 16 then 1 else if m = 24 then 6 else if m = 36 then 24 else if m = 48 then 24 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target18

theorem target19 : Ready {2,3,6,8,9,16,24,36,72,144} 1 0 1 :=
  ready _ {2,3,6,8,9,16,24,36,72} {0} (fun m => if m = 2 then 1 else if m = 3 then 1 else if m = 6 then 2 else if m = 8 then 2 else if m = 9 then 3 else if m = 16 then 8 else if m = 24 then 6 else if m = 36 then 24 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target19

end Deletion.AuditData
