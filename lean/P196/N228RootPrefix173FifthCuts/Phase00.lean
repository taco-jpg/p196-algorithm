import P196.N228RootPrefix173FifthCuts.Data
import P196.N228RootPrefix173OddFourths.Phase00

namespace N228RootPrefix173FifthCuts
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source0_0 : List (List Nat) := [[17,3,1,13,18,16],[17,3,1,13,18,17],[17,3,1,13,18,18],[17,3,1,15,5,0],[17,3,1,15,5,1],[17,3,1,15,5,2],[17,3,1,15,5,3],[17,3,1,15,5,9]]

def indices0_0 : List (Nat × Nat) := [(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,21)]

theorem indexed0_0 : N228IndexedPrefixCertificate.check
    (tableFrame 0) prefixes1 source0_0 indices0_0 = true := by
  decide +kernel

theorem checked0_0 : stepCheck (tableFrame 0) source0_0 prefixes1 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 0) prefixes1 source0_0
    indices0_0 indexed0_0

theorem check0 : stepCheck (tableFrame 0) residual0 prefixes1 = true := by
  have hs : residual0 = source0_0 := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    checked0_0

theorem step0 (Q Z : List Nat) (he : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix prefixes0 Q) : HasPrefix prefixes1 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes0 ++ residual0) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step0 Q Z he hold
    exact prefix_append_left _ residual1 Z hz
  · exact transfer (tableFrame 0) residual0 prefixes1 Q Z
      (by decide) (by decide) (by decide) check0 hnew he

def source1_0 : List (List Nat) := [[12,11,4,5,13,16],[12,11,4,5,13,17],[12,11,4,5,13,18],[12,11,4,7,11,5],[12,11,4,7,11,6],[12,11,4,7,11,7],[12,11,4,7,11,8],[12,11,4,7,11,14],[12,11,4,7,11,15]]

def indices1_0 : List (Nat × Nat) := [(26,27),(28,29),(30,31),(32,33),(34,35),(36,37),(38,39),(40,41),(42,43)]

theorem indexed1_0 : N228IndexedPrefixCertificate.check
    (tableFrame 1) prefixes2 source1_0 indices1_0 = true := by
  decide +kernel

theorem checked1_0 : stepCheck (tableFrame 1) source1_0 prefixes2 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 1) prefixes2 source1_0
    indices1_0 indexed1_0

theorem check1 : stepCheck (tableFrame 1) residual1 prefixes2 = true := by
  have hs : residual1 = source1_0 := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    checked1_0

theorem step1 (Q Z : List Nat) (he : Accept (tableFrame 1) Q Z)
    (hp : HasPrefix prefixes1 Q) : HasPrefix prefixes2 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes1 ++ residual1) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step1 Q Z he hold
    exact prefix_append_left _ residual2 Z hz
  · exact transfer (tableFrame 1) residual1 prefixes2 Q Z
      (by decide) (by decide) (by decide) check1 hnew he

def source2_0 : List (List Nat) := [[6,3,9,11,7,13],[6,3,9,11,7,14],[6,3,9,11,7,15],[6,3,9,11,7,16],[6,3,9,11,7,17],[6,3,9,11,7,18],[6,3,9,15,2,11],[6,3,9,15,2,12],[6,3,9,15,2,13],[6,3,9,15,2,14],[6,3,9,15,2,15],[6,3,9,15,2,16],[6,3,9,15,2,17],[6,3,9,15,2,18],[6,3,9,15,3,9],[6,3,9,15,3,10],[6,3,9,15,3,11],[6,3,9,15,3,12]]

def indices2_0 : List (Nat × Nat) := [(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),(22,22),(22,22),(22,22),(22,22),(22,22),(22,22),(22,22),(22,22),(32,33),(29,29),(30,30),(31,31)]

theorem indexed2_0 : N228IndexedPrefixCertificate.check
    (tableFrame 2) prefixes3 source2_0 indices2_0 = true := by
  decide +kernel

theorem checked2_0 : stepCheck (tableFrame 2) source2_0 prefixes3 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 2) prefixes3 source2_0
    indices2_0 indexed2_0

theorem check2 : stepCheck (tableFrame 2) residual2 prefixes3 = true := by
  have hs : residual2 = source2_0 := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    checked2_0

theorem step2 (Q Z : List Nat) (he : Accept (tableFrame 2) Q Z)
    (hp : HasPrefix prefixes2 Q) : HasPrefix prefixes3 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes2 ++ residual2) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step2 Q Z he hold
    exact prefix_append_left _ residual3 Z hz
  · exact transfer (tableFrame 2) residual2 prefixes3 Q Z
      (by decide) (by decide) (by decide) check2 hnew he

def source3_0 : List (List Nat) := [[10,9,13,1,9,11],[10,9,13,1,9,12],[10,9,13,1,9,13],[10,9,13,1,9,14],[10,9,13,1,9,15],[10,9,13,1,9,16],[10,9,13,5,9,4],[10,9,13,5,9,5],[10,9,13,5,9,6],[10,9,13,5,9,12],[10,9,13,5,9,13]]

def indices3_0 : List (Nat × Nat) := [(45,46),(47,48),(49,50),(51,52),(53,54),(55,56),(57,58),(59,60),(61,62),(63,64),(65,66)]

theorem indexed3_0 : N228IndexedPrefixCertificate.check
    (tableFrame 3) prefixes4 source3_0 indices3_0 = true := by
  decide +kernel

theorem checked3_0 : stepCheck (tableFrame 3) source3_0 prefixes4 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 3) prefixes4 source3_0
    indices3_0 indexed3_0

theorem check3 : stepCheck (tableFrame 3) residual3 prefixes4 = true := by
  have hs : residual3 = source3_0 := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    checked3_0

theorem step3 (Q Z : List Nat) (he : Accept (tableFrame 3) Q Z)
    (hp : HasPrefix prefixes3 Q) : HasPrefix prefixes4 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes3 ++ residual3) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step3 Q Z he hold
    exact prefix_append_left _ residual4 Z hz
  · exact transfer (tableFrame 3) residual3 prefixes4 Q Z
      (by decide) (by decide) (by decide) check3 hnew he

#print axioms step3
end N228RootPrefix173FifthCuts
