import AuditExcluded
import AuditNine
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

structure Remaining35 : Prop where
  p00 : Projects {2,3,4,8,9,18,32,36,48,72,96} 3 2 2
  p01 : Projects {2,3,4,8,9,18,32,36,48,96} 3 2 3
  p02 : Projects {2,3,4,8,9,18,32,48,72,96} 3 2 3
  p03 : Projects {2,3,4,8,9,32,36,48,72,96} 3 2 3
  p04 : Projects {2,3,4,8,18,32,36,48,72,96} 3 2 3
  p06 : Projects {2,3,4,9,16,18,24,32,36,48,96} 3 2 3
  p07 : Projects {2,3,4,9,16,18,24,32,36,96} 3 2 3
  p12 : Projects {2,3,4,9,18,24,32,36,48,96} 3 2 3
  p14 : Projects {2,3,5,6,8,10,15,20,24,60} 2 3 2
  p15 : Projects {2,3,5,6,8,10,20,24,30,60} 2 3 2
  p16 : Projects {2,3,5,6,8,15,20,24,30,60} 2 3 2
  p20 : Projects {2,3,6,8,9,24,27,36,54,108} 2 3 2
  p22 : Projects {2,3,6,8,10,15,20,24,30,60} 2 3 2
  p26 : Projects {2,3,6,8,18,24,27,36,54,108} 2 3 2
  p37 : Projects {2,4,6,8,9,18,32,36,48,72,96} 3 2 2
  p38 : Projects {2,4,6,8,9,18,32,36,48,96} 3 2 3
  p39 : Projects {2,4,6,8,9,18,32,48,72,96} 3 2 3
  p40 : Projects {2,4,6,8,9,32,36,48,72,96} 3 2 3
  p41 : Projects {2,4,6,8,18,32,36,48,72,96} 3 2 3
  p43 : Projects {2,4,6,9,16,18,24,32,36,48,96} 3 2 3
  p44 : Projects {2,4,6,9,16,18,24,32,36,96} 3 2 3
  p49 : Projects {2,4,6,9,18,24,32,36,48,96} 3 2 3
  p51 : Projects {2,4,8,9,12,18,32,36,48,72,96} 3 2 2
  p52 : Projects {2,4,8,9,12,18,32,36,48,96} 3 2 3
  p53 : Projects {2,4,8,9,12,18,32,48,72,96} 3 2 3
  p54 : Projects {2,4,8,9,12,32,36,48,72,96} 3 2 3
  p55 : Projects {2,4,8,9,18,24,32,36,48,72,96} 3 2 2
  p56 : Projects {2,4,8,9,18,24,32,36,48,96} 3 2 3
  p57 : Projects {2,4,8,9,18,24,32,48,72,96} 3 2 3
  p58 : Projects {2,4,8,9,24,32,36,48,72,96} 3 2 3
  p59 : Projects {2,4,8,12,18,32,36,48,72,96} 3 2 3
  p60 : Projects {2,4,8,18,24,32,36,48,72,96} 3 2 3
  p62 : Projects {2,4,9,12,16,18,24,32,36,48,96} 3 2 3
  p63 : Projects {2,4,9,12,16,18,24,32,36,96} 3 2 3
  p68 : Projects {2,4,9,12,18,24,32,36,48,96} 3 2 3

theorem remaining35 (cat : Complete 10 starts) (pr : Remaining35) (k d : ℕ) :
    Realised k d ↔ (k = 11 ∧ d = 1) ∨ (12 ≤ k ∧ 1 ≤ d ∧ d ≤ k-11) :=
  reduced cat ⟨pr.p00,
    pr.p01,
    pr.p02,
    pr.p03,
    pr.p04,
    pr.p06,
    pr.p07,
    src08,
    pr.p12,
    pr.p14,
    pr.p15,
    pr.p16,
    pr.p20,
    pr.p22,
    pr.p26,
    pr.p37,
    pr.p38,
    pr.p39,
    pr.p40,
    pr.p41,
    pr.p43,
    pr.p44,
    src45,
    pr.p49,
    pr.p51,
    pr.p52,
    pr.p53,
    pr.p54,
    pr.p55,
    pr.p56,
    pr.p57,
    pr.p58,
    pr.p59,
    pr.p60,
    pr.p62,
    pr.p63,
    src64,
    pr.p68⟩ k d
#print axioms remaining35
end Deletion.AuditData
