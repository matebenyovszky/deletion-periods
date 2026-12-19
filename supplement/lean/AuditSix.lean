import AuditData
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem positive26 : MIN {2,3,8,9,12,16,18,24,36,48,72} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 8 then 1 else if m = 9 then 1 else if m = 12 then 5 else if m = 16 then 3 else if m = 18 then 7 else if m = 24 then 23 else if m = 36 then 31 else if m = 48 then 11 else if m = 72 then 13 else 0)
    (fun m => if m = 2 then 2 else if m = 3 then 15 else if m = 8 then 49 else if m = 9 then 37 else if m = 12 then 5 else if m = 16 then 35 else if m = 18 then 7 else if m = 24 then 23 else if m = 36 then 31 else if m = 48 then 11 else if m = 72 then 13 else 0) 144
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive26

theorem positive27 : MIN {2,3,8,9,12,16,18,24,36,72,144} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 8 then 1 else if m = 9 then 1 else if m = 12 then 11 else if m = 16 then 3 else if m = 18 then 7 else if m = 24 then 5 else if m = 36 then 13 else if m = 72 then 31 else if m = 144 then 139 else 0)
    (fun m => if m = 2 then 2 else if m = 3 then 15 else if m = 8 then 17 else if m = 9 then 37 else if m = 12 then 11 else if m = 16 then 67 else if m = 18 then 7 else if m = 24 then 5 else if m = 36 then 13 else if m = 72 then 31 else if m = 144 then 139 else 0) 144
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive27

theorem positive28 : MIN {2,3,8,9,12,18,24,36,48,72,144} :=
  positive _ (fun m => if m = 2 then 0 else if m = 3 then 0 else if m = 8 then 1 else if m = 9 then 1 else if m = 12 then 11 else if m = 18 then 7 else if m = 24 then 5 else if m = 36 then 13 else if m = 48 then 7 else if m = 72 then 67 else if m = 144 then 31 else 0)
    (fun m => if m = 2 then 2 else if m = 3 then 3 else if m = 8 then 17 else if m = 9 then 19 else if m = 12 then 11 else if m = 18 then 43 else if m = 24 then 5 else if m = 36 then 13 else if m = 48 then 103 else if m = 72 then 67 else if m = 144 then 31 else 0) 144
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive28

theorem positive29 : MIN {2,6,8,9,12,16,18,24,36,48,72} :=
  positive _ (fun m => if m = 2 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 0 else if m = 12 then 5 else if m = 16 then 3 else if m = 18 then 3 else if m = 24 then 23 else if m = 36 then 15 else if m = 48 then 11 else if m = 72 then 69 else 0)
    (fun m => if m = 2 then 2 else if m = 6 then 7 else if m = 8 then 33 else if m = 9 then 27 else if m = 12 then 5 else if m = 16 then 35 else if m = 18 then 21 else if m = 24 then 23 else if m = 36 then 15 else if m = 48 then 11 else if m = 72 then 69 else 0) 144
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive29

theorem positive30 : MIN {2,6,8,9,12,16,18,24,36,72,144} :=
  positive _ (fun m => if m = 2 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 0 else if m = 12 then 11 else if m = 16 then 3 else if m = 18 then 3 else if m = 24 then 5 else if m = 36 then 33 else if m = 72 then 15 else if m = 144 then 123 else 0)
    (fun m => if m = 2 then 2 else if m = 6 then 7 else if m = 8 then 17 else if m = 9 then 27 else if m = 12 then 11 else if m = 16 then 51 else if m = 18 then 21 else if m = 24 then 5 else if m = 36 then 69 else if m = 72 then 15 else if m = 144 then 123 else 0) 144
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive30

theorem positive31 : MIN {2,6,8,9,12,18,24,36,48,72,144} :=
  positive _ (fun m => if m = 2 then 0 else if m = 6 then 1 else if m = 8 then 1 else if m = 9 then 0 else if m = 12 then 11 else if m = 18 then 3 else if m = 24 then 5 else if m = 36 then 33 else if m = 48 then 3 else if m = 72 then 15 else if m = 144 then 123 else 0)
    (fun m => if m = 2 then 2 else if m = 6 then 7 else if m = 8 then 17 else if m = 9 then 27 else if m = 12 then 11 else if m = 18 then 21 else if m = 24 then 5 else if m = 36 then 69 else if m = 48 then 51 else if m = 72 then 15 else if m = 144 then 123 else 0) 144
    (by decide) (by decide +kernel) (by decide +kernel)
#print axioms positive31

end Deletion.AuditData
