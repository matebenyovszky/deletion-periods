import AuditData
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem target40 : Ready {2,4,6,8,9,32,36,48,72,96} 3 2 3 :=
  ready _ {2,4,6,8,9,32,36,48,72} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 6 then 2 else if m = 8 then 4 else if m = 9 then 1 else if m = 32 then 16 else if m = 36 then 4 else if m = 48 then 24 else if m = 72 then 16 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target40

theorem target41 : Ready {2,4,6,8,18,32,36,48,72,96} 3 2 3 :=
  ready _ {2,4,6,8,18,32,36,48,72} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 6 then 2 else if m = 8 then 4 else if m = 18 then 4 else if m = 32 then 16 else if m = 36 then 16 else if m = 48 then 24 else if m = 72 then 64 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target41

theorem target42 : Ready {2,4,6,9,16,18,24,32,36,48,72,96,144} 1 0 1 :=
  ready _ {2,4,6,9,16,18,24,32,36,48,72,96} {0} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 6 then 2 else if m = 9 then 1 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 4 else if m = 32 then 1 else if m = 36 then 12 else if m = 48 then 16 else if m = 72 then 36 else if m = 96 then 48 else 0) 288 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target42

theorem target43 : Ready {2,4,6,9,16,18,24,32,36,48,96} 3 2 3 :=
  ready _ {2,4,6,9,16,18,24,32,36,48} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 6 then 2 else if m = 9 then 1 else if m = 16 then 1 else if m = 18 then 4 else if m = 24 then 12 else if m = 32 then 16 else if m = 36 then 16 else if m = 48 then 24 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target43

theorem target44 : Ready {2,4,6,9,16,18,24,32,36,96} 3 2 3 :=
  ready _ {2,4,6,9,16,18,24,32,36} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 6 then 2 else if m = 9 then 1 else if m = 16 then 8 else if m = 18 then 4 else if m = 24 then 12 else if m = 32 then 16 else if m = 36 then 16 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target44

theorem target45 : Ready {2,4,6,9,16,18,24,36,48} 3 2 3 :=
  ready _ {2,4,6,9,16,18,24,36} {0,48,96} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 6 then 2 else if m = 9 then 1 else if m = 16 then 8 else if m = 18 then 4 else if m = 24 then 12 else if m = 36 then 16 else 0) 144 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target45

theorem target46 : Ready {2,4,6,9,16,18,24,36,48,72,144} 1 0 1 :=
  ready _ {2,4,6,9,16,18,24,36,48,72} {0} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 6 then 2 else if m = 9 then 1 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 4 else if m = 36 then 12 else if m = 48 then 16 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target46

theorem target47 : Ready {2,4,6,9,16,18,24,48,72,144} 1 0 1 :=
  ready _ {2,4,6,9,16,18,24,48,72} {0} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 6 then 2 else if m = 9 then 3 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 4 else if m = 48 then 16 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target47

theorem target48 : Ready {2,4,6,9,16,24,36,48,72,144} 1 0 1 :=
  ready _ {2,4,6,9,16,24,36,48,72} {0} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 6 then 2 else if m = 9 then 3 else if m = 16 then 8 else if m = 24 then 4 else if m = 36 then 24 else if m = 48 then 16 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target48

theorem target49 : Ready {2,4,6,9,18,24,32,36,48,96} 3 2 3 :=
  ready _ {2,4,6,9,18,24,32,36,48} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 6 then 2 else if m = 9 then 1 else if m = 18 then 4 else if m = 24 then 12 else if m = 32 then 16 else if m = 36 then 16 else if m = 48 then 24 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target49

theorem target50 : Ready {2,4,6,16,18,24,36,48,72,144} 1 0 1 :=
  ready _ {2,4,6,16,18,24,36,48,72} {0} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 6 then 2 else if m = 16 then 8 else if m = 18 then 6 else if m = 24 then 4 else if m = 36 then 12 else if m = 48 then 16 else if m = 72 then 36 else 0) 144 1 0 1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target50

theorem target51 : Ready {2,4,8,9,12,18,32,36,48,72,96} 3 2 2 :=
  ready _ {2,4,8,9,12,18,32,36,48,72} {0,96} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 8 then 4 else if m = 9 then 1 else if m = 12 then 8 else if m = 18 then 4 else if m = 32 then 16 else if m = 36 then 12 else if m = 48 then 24 else if m = 72 then 16 else 0) 288 3 2 2
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target51

theorem target52 : Ready {2,4,8,9,12,18,32,36,48,96} 3 2 3 :=
  ready _ {2,4,8,9,12,18,32,36,48} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 8 then 4 else if m = 9 then 1 else if m = 12 then 8 else if m = 18 then 4 else if m = 32 then 16 else if m = 36 then 16 else if m = 48 then 24 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target52

theorem target53 : Ready {2,4,8,9,12,18,32,48,72,96} 3 2 3 :=
  ready _ {2,4,8,9,12,18,32,48,72} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 8 then 4 else if m = 9 then 1 else if m = 12 then 8 else if m = 18 then 4 else if m = 32 then 16 else if m = 48 then 24 else if m = 72 then 16 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target53

theorem target54 : Ready {2,4,8,9,12,32,36,48,72,96} 3 2 3 :=
  ready _ {2,4,8,9,12,32,36,48,72} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 8 then 4 else if m = 9 then 1 else if m = 12 then 8 else if m = 32 then 16 else if m = 36 then 4 else if m = 48 then 24 else if m = 72 then 16 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target54

theorem target55 : Ready {2,4,8,9,18,24,32,36,48,72,96} 3 2 2 :=
  ready _ {2,4,8,9,18,24,32,36,48,72} {0,96} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 8 then 4 else if m = 9 then 1 else if m = 18 then 4 else if m = 24 then 8 else if m = 32 then 16 else if m = 36 then 12 else if m = 48 then 24 else if m = 72 then 16 else 0) 288 3 2 2
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target55

theorem target56 : Ready {2,4,8,9,18,24,32,36,48,96} 3 2 3 :=
  ready _ {2,4,8,9,18,24,32,36,48} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 8 then 4 else if m = 9 then 1 else if m = 18 then 4 else if m = 24 then 8 else if m = 32 then 16 else if m = 36 then 16 else if m = 48 then 24 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target56

theorem target57 : Ready {2,4,8,9,18,24,32,48,72,96} 3 2 3 :=
  ready _ {2,4,8,9,18,24,32,48,72} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 8 then 4 else if m = 9 then 1 else if m = 18 then 4 else if m = 24 then 8 else if m = 32 then 16 else if m = 48 then 24 else if m = 72 then 16 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target57

theorem target58 : Ready {2,4,8,9,24,32,36,48,72,96} 3 2 3 :=
  ready _ {2,4,8,9,24,32,36,48,72} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 8 then 4 else if m = 9 then 1 else if m = 24 then 8 else if m = 32 then 16 else if m = 36 then 4 else if m = 48 then 24 else if m = 72 then 16 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target58

theorem target59 : Ready {2,4,8,12,18,32,36,48,72,96} 3 2 3 :=
  ready _ {2,4,8,12,18,32,36,48,72} {0,96,192} (fun m => if m = 2 then 1 else if m = 4 then 2 else if m = 8 then 4 else if m = 12 then 4 else if m = 18 then 2 else if m = 32 then 16 else if m = 36 then 8 else if m = 48 then 24 else if m = 72 then 32 else 0) 288 3 2 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms target59

end Deletion.AuditData
