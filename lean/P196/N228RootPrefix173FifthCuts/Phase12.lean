import P196.N228RootPrefix173FifthCuts.Data
import P196.N228RootPrefix173OddFourths.Phase12

namespace N228RootPrefix173FifthCuts
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source12_0 : List (List Nat) := [[0,7,1,13,4],[0,7,1,13,5],[0,7,1,13,6],[0,7,1,13,7],[0,7,1,13,8],[0,7,1,13,9],[0,7,1,14,10],[0,7,1,14,11],[0,7,1,14,12],[0,7,1,14,13],[0,7,1,14,14],[0,7,1,14,15],[0,7,1,14,16],[0,7,1,14,17],[0,7,1,14,18],[0,7,1,15,0],[0,7,1,15,1],[0,7,1,15,2],[0,7,1,15,3],[0,7,1,15,9],[0,7,1,16,12],[0,7,1,16,13],[0,7,1,16,14],[0,7,1,16,15]]

def indices12_0 : List (Nat × Nat) := [(136,136),(136,136),(136,136),(136,136),(136,136),(136,136),(137,137),(137,137),(137,137),(137,137),(137,137),(137,137),(137,137),(137,137),(137,137),(138,138),(138,138),(138,138),(138,138),(138,138),(139,139),(139,139),(139,139),(139,139)]

theorem indexed12_0 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_0 indices12_0 = true := by
  decide +kernel

theorem checked12_0 : stepCheck (tableFrame 12) source12_0 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13 source12_0
    indices12_0 indexed12_0

def source12_1 : List (List Nat) := [[0,7,1,16,16],[0,7,1,16,17],[0,7,1,16,18],[0,7,1,17,0],[0,7,1,17,1],[0,7,1,17,2],[0,7,1,17,3],[0,7,1,17,4],[0,7,1,17,5],[0,7,1,17,6],[0,7,1,17,7],[0,7,1,17,8],[0,7,1,17,9],[0,7,1,17,10],[0,7,1,17,11],[0,7,1,17,12],[0,7,1,17,13]]

def indices12_1 : List (Nat × Nat) := [(139,139),(139,139),(139,139),(147,147),(148,148),(149,149),(150,150),(151,151),(152,152),(153,153),(154,154),(155,155),(146,147),(148,148),(149,149),(150,150),(151,151)]

theorem indexed12_1 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 source12_1 indices12_1 = true := by
  decide +kernel

theorem checked12_1 : stepCheck (tableFrame 12) source12_1 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13 source12_1
    indices12_1 indexed12_1

theorem check12 : stepCheck (tableFrame 12) residual12 prefixes13 = true := by
  have hs : residual12 = source12_0 ++ (source12_1) := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    And.intro checked12_0 (checked12_1)

theorem step12 (Q Z : List Nat) (he : Accept (tableFrame 12) Q Z)
    (hp : HasPrefix prefixes12 Q) : HasPrefix prefixes13 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes12 ++ residual12) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step12 Q Z he hold
    exact prefix_append_left _ residual13 Z hz
  · exact transfer (tableFrame 12) residual12 prefixes13 Q Z
      (by decide) (by decide) (by decide) check12 hnew he

def source13_0 : List (List Nat) := [[2,7,8,9,7],[2,7,8,9,8],[2,7,8,9,9],[2,7,8,9,10],[2,7,8,9,11],[2,7,8,9,12],[2,7,8,9,13],[2,7,8,9,14],[2,7,8,9,15],[2,7,8,9,16]]

def indices13_0 : List (Nat × Nat) := [(290,291),(292,293),(294,304),(295,296),(297,298),(299,300),(301,302),(303,304),(305,306),(307,308)]

theorem indexed13_0 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 source13_0 indices13_0 = true := by
  decide +kernel

theorem checked13_0 : stepCheck (tableFrame 13) source13_0 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14 source13_0
    indices13_0 indexed13_0

theorem check13 : stepCheck (tableFrame 13) residual13 prefixes14 = true := by
  have hs : residual13 = source13_0 := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    checked13_0

theorem step13 (Q Z : List Nat) (he : Accept (tableFrame 13) Q Z)
    (hp : HasPrefix prefixes13 Q) : HasPrefix prefixes14 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes13 ++ residual13) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step13 Q Z he hold
    exact prefix_append_left _ residual14 Z hz
  · exact transfer (tableFrame 13) residual13 prefixes14 Q Z
      (by decide) (by decide) (by decide) check13 hnew he

def source14_0 : List (List Nat) := [[4,14,16,18,14],[4,14,16,18,15],[4,14,16,18,16],[4,14,16,18,17],[4,14,16,18,18],[4,14,17,9,0],[4,14,17,9,1],[4,14,17,9,2],[4,14,17,9,3],[4,14,17,9,4],[4,14,17,9,5],[4,14,17,9,6],[4,14,17,9,7],[4,14,17,9,8],[4,14,17,9,9],[4,14,17,9,10],[4,14,17,9,11],[4,14,17,9,12],[4,14,17,9,13]]

def indices14_0 : List (Nat × Nat) := [(195,195),(196,196),(197,197),(198,198),(199,199),(201,201),(202,202),(203,203),(204,204),(205,205),(206,206),(207,207),(208,208),(209,209),(200,136),(136,136),(136,136),(136,136),(136,136)]

theorem indexed14_0 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 source14_0 indices14_0 = true := by
  decide +kernel

theorem checked14_0 : stepCheck (tableFrame 14) source14_0 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 source14_0
    indices14_0 indexed14_0

theorem check14 : stepCheck (tableFrame 14) residual14 prefixes15 = true := by
  have hs : residual14 = source14_0 := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    checked14_0

theorem step14 (Q Z : List Nat) (he : Accept (tableFrame 14) Q Z)
    (hp : HasPrefix prefixes14 Q) : HasPrefix prefixes15 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes14 ++ residual14) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step14 Q Z he hold
    exact prefix_append_left _ residual15 Z hz
  · exact transfer (tableFrame 14) residual14 prefixes15 Q Z
      (by decide) (by decide) (by decide) check14 hnew he

def source15_0 : List (List Nat) := [[11,9,12,16,14],[11,9,12,16,15],[11,9,12,16,16],[11,9,12,16,17],[11,9,12,16,18],[11,9,13,7,9],[11,9,13,7,10],[11,9,13,7,11],[11,9,13,7,12],[11,9,13,7,13],[11,9,13,7,14],[11,9,13,7,15],[11,9,13,7,16],[11,9,13,7,17],[11,9,13,7,18]]

def indices15_0 : List (Nat × Nat) := [(136,137),(138,139),(140,141),(142,143),(144,145),(146,156),(147,148),(149,150),(151,152),(153,154),(155,156),(157,158),(159,160),(161,162),(163,164)]

theorem indexed15_0 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_0 indices15_0 = true := by
  decide +kernel

theorem checked15_0 : stepCheck (tableFrame 15) source15_0 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_0
    indices15_0 indexed15_0

theorem check15 : stepCheck (tableFrame 15) residual15 prefixes16 = true := by
  have hs : residual15 = source15_0 := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    checked15_0

theorem step15 (Q Z : List Nat) (he : Accept (tableFrame 15) Q Z)
    (hp : HasPrefix prefixes15 Q) : HasPrefix prefixes16 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes15 ++ residual15) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step15 Q Z he hold
    exact prefix_append_left _ residual16 Z hz
  · exact transfer (tableFrame 15) residual15 prefixes16 Q Z
      (by decide) (by decide) (by decide) check15 hnew he

#print axioms step15
end N228RootPrefix173FifthCuts
