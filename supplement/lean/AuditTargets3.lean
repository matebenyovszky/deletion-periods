import AuditData
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem target60 : Ready {2,4,8,18,24,32,36,48,72,96} 3 2 3 :=
  ready _ {2,4,8,18,24,32,36,48,72} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 8 then 4 else if m = 18 then 2 else if m = 24 then 16 else if m = 32 then 16 else if m = 36 then 8 else if m = 48 then 24 else if m = 72 then 32 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target60

theorem target61 : Ready {2,4,9,12,16,18,24,32,36,48,72,96,144} 1 0 1 :=
  ready _ {2,4,9,12,16,18,24,32,36,48,72,96} {0} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 9 then 1 else if m = 12 then 4 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 20 else if m = 32 then 1 else if m = 36 then 12 else if m = 48 then 32 else if m = 72 then 36 else if m = 96 then 48 else 0) 288 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target61

theorem target62 : Ready {2,4,9,12,16,18,24,32,36,48,96} 3 2 3 :=
  ready _ {2,4,9,12,16,18,24,32,36,48} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 9 then 1 else if m = 12 then 8 else if m = 16 then 1 else if m = 18 then 4 else if m = 24 then 12 else if m = 32 then 16 else if m = 36 then 16 else if m = 48 then 24 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target62

theorem target63 : Ready {2,4,9,12,16,18,24,32,36,96} 3 2 3 :=
  ready _ {2,4,9,12,16,18,24,32,36} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 9 then 1 else if m = 12 then 8 else if m = 16 then 8 else if m = 18 then 4 else if m = 24 then 12 else if m = 32 then 16 else if m = 36 then 16 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target63

theorem target64 : Ready {2,4,9,12,16,18,24,36,48} 3 2 3 :=
  ready _ {2,4,9,12,16,18,24,36} {0,48,96} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 9 then 1 else if m = 12 then 8 else if m = 16 then 8 else if m = 18 then 4 else if m = 24 then 12 else if m = 36 then 16 else 0) 144 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target64

theorem target65 : Ready {2,4,9,12,16,18,24,36,48,72,144} 1 0 1 :=
  ready _ {2,4,9,12,16,18,24,36,48,72} {0} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 9 then 1 else if m = 12 then 4 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 20 else if m = 36 then 12 else if m = 48 then 32 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target65

theorem target66 : Ready {2,4,9,12,16,18,24,48,72,144} 1 0 1 :=
  ready _ {2,4,9,12,16,18,24,48,72} {0} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 9 then 3 else if m = 12 then 4 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 20 else if m = 48 then 32 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target66

theorem target67 : Ready {2,4,9,12,16,24,36,48,72,144} 1 0 1 :=
  ready _ {2,4,9,12,16,24,36,48,72} {0} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 9 then 3 else if m = 12 then 4 else if m = 16 then 8 else if m = 24 then 20 else if m = 36 then 24 else if m = 48 then 32 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target67

theorem target68 : Ready {2,4,9,12,18,24,32,36,48,96} 3 2 3 :=
  ready _ {2,4,9,12,18,24,32,36,48} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 9 then 1 else if m = 12 then 8 else if m = 18 then 4 else if m = 24 then 12 else if m = 32 then 16 else if m = 36 then 16 else if m = 48 then 24 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target68

theorem target69 : Ready {2,4,12,16,18,24,36,48,72,144} 1 0 1 :=
  ready _ {2,4,12,16,18,24,36,48,72} {0} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 12 then 4 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 20 else if m = 36 then 12 else if m = 48 then 32 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target69

theorem target70 : Ready {2,6,8,9,12,16,18,24,36,48} 1 0 1 :=
  ready _ {2,6,8,9,12,16,18,24,36} {0} (fun m => if m = 2 then 1 else if m = 6 then 2 else if m = 8 then 4 else if m = 9 then 3 else if m = 12 then 10 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 16 else if m = 36 then 18 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target70

theorem target71 : Ready {2,6,8,9,12,16,18,24,36,48,72,144} 1 0 1 :=
  ready _ {2,6,8,9,12,16,18,24,36,48,72} {0} (fun m => if m = 2 then 1 else if m = 6 then 2 else if m = 8 then 1 else if m = 9 then 3 else if m = 12 then 10 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 4 else if m = 36 then 18 else if m = 48 then 16 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target71

theorem target72 : Ready {2,6,8,9,12,16,18,24,36,48,144} 1 0 1 :=
  ready _ {2,6,8,9,12,16,18,24,36,48} {0} (fun m => if m = 2 then 1 else if m = 6 then 2 else if m = 8 then 4 else if m = 9 then 3 else if m = 12 then 10 else if m = 16 then 1 else if m = 18 then 6 else if m = 24 then 16 else if m = 36 then 18 else if m = 48 then 24 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target72

theorem target73 : Ready {2,6,8,9,12,16,18,24,36,144} 1 0 1 :=
  ready _ {2,6,8,9,12,16,18,24,36} {0} (fun m => if m = 2 then 1 else if m = 6 then 2 else if m = 8 then 4 else if m = 9 then 3 else if m = 12 then 10 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 16 else if m = 36 then 18 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target73

theorem target74 : Ready {2,6,8,9,12,16,18,36,48,72} 1 0 1 :=
  ready _ {2,6,8,9,12,16,18,36,48} {0} (fun m => if m = 2 then 1 else if m = 6 then 2 else if m = 8 then 4 else if m = 9 then 3 else if m = 12 then 10 else if m = 16 then 8 else if m = 18 then 6 else if m = 36 then 18 else if m = 48 then 16 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target74

theorem target75 : Ready {2,6,8,9,12,16,18,36,48,72,144} 1 0 1 :=
  ready _ {2,6,8,9,12,16,18,36,48,72} {0} (fun m => if m = 2 then 1 else if m = 6 then 2 else if m = 8 then 4 else if m = 9 then 3 else if m = 12 then 10 else if m = 16 then 8 else if m = 18 then 6 else if m = 36 then 18 else if m = 48 then 16 else if m = 72 then 1 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target75

theorem target76 : Ready {2,6,8,9,12,16,18,36,48,144} 1 0 1 :=
  ready _ {2,6,8,9,12,16,18,36,48} {0} (fun m => if m = 2 then 1 else if m = 6 then 2 else if m = 8 then 4 else if m = 9 then 3 else if m = 12 then 10 else if m = 16 then 8 else if m = 18 then 6 else if m = 36 then 18 else if m = 48 then 16 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target76

theorem target77 : Ready {2,6,8,9,12,18,24,36,48,144} 1 0 1 :=
  ready _ {2,6,8,9,12,18,24,36,48} {0} (fun m => if m = 2 then 1 else if m = 6 then 2 else if m = 8 then 4 else if m = 9 then 3 else if m = 12 then 10 else if m = 18 then 6 else if m = 24 then 16 else if m = 36 then 18 else if m = 48 then 24 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target77

theorem target78 : Ready {2,6,8,9,12,18,24,36,72} 1 0 1 :=
  ready _ {2,6,8,9,12,18,24,36} {0} (fun m => if m = 2 then 1 else if m = 6 then 2 else if m = 8 then 4 else if m = 9 then 3 else if m = 12 then 10 else if m = 18 then 6 else if m = 24 then 16 else if m = 36 then 18 else 0) 72 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target78

end Deletion.AuditData
