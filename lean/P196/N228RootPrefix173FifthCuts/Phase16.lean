import P196.N228RootPrefix173FifthCuts.Data
import P196.N228RootPrefix173OddFourths.Phase16

namespace N228RootPrefix173FifthCuts
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source16_0 : List (List Nat) := [[0,6,14,9],[0,6,14,10],[0,6,14,11],[0,6,14,12],[0,6,14,13],[0,6,14,14],[0,6,14,15],[0,6,14,16],[0,6,14,17],[0,6,14,18],[0,7,15,18],[0,7,16,0],[0,7,16,1],[0,7,16,2],[0,7,16,3],[0,7,16,4],[0,7,16,5],[0,7,16,6],[0,7,16,7],[0,7,16,8],[0,7,16,9],[0,7,16,10],[0,7,16,11],[0,7,16,12]]

def indices16_0 : List (Nat × Nat) := [(34,34),(34,34),(34,34),(34,34),(34,34),(34,34),(34,34),(34,34),(34,34),(34,34),(126,126),(128,128),(129,129),(130,130),(131,131),(132,132),(133,133),(134,134),(135,135),(136,136),(127,128),(129,129),(130,130),(131,131)]

theorem indexed16_0 : N228IndexedPrefixCertificate.check
    (tableFrame 16) prefixes17 source16_0 indices16_0 = true := by
  decide +kernel

theorem checked16_0 : stepCheck (tableFrame 16) source16_0 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16) prefixes17 source16_0
    indices16_0 indexed16_0

def source16_1 : List (List Nat) := [[0,7,16,13],[0,7,16,14],[0,7,16,15],[0,7,16,16],[0,7,16,17]]

def indices16_1 : List (Nat × Nat) := [(132,132),(133,133),(134,134),(135,135),(136,136)]

theorem indexed16_1 : N228IndexedPrefixCertificate.check
    (tableFrame 16) prefixes17 source16_1 indices16_1 = true := by
  decide +kernel

theorem checked16_1 : stepCheck (tableFrame 16) source16_1 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16) prefixes17 source16_1
    indices16_1 indexed16_1

theorem check16 : stepCheck (tableFrame 16) residual16 prefixes17 = true := by
  have hs : residual16 = source16_0 ++ (source16_1) := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    And.intro checked16_0 (checked16_1)

theorem step16 (Q Z : List Nat) (he : Accept (tableFrame 16) Q Z)
    (hp : HasPrefix prefixes16 Q) : HasPrefix prefixes17 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes16 ++ residual16) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step16 Q Z he hold
    exact prefix_append_left _ residual17 Z hz
  · exact transfer (tableFrame 16) residual16 prefixes17 Q Z
      (by decide) (by decide) (by decide) check16 hnew he

def source17_0 : List (List Nat) := [[3,7,13,15],[3,7,14,6],[3,7,14,7],[3,7,14,8],[3,7,14,9],[3,7,14,10],[3,7,14,11],[3,7,14,12],[3,7,14,13],[3,7,14,14],[3,7,14,15]]

def indices17_0 : List (Nat × Nat) := [(217,218),(220,221),(222,223),(224,225),(219,226),(227,228),(229,230),(231,232),(233,234),(235,236),(237,238)]

theorem indexed17_0 : N228IndexedPrefixCertificate.check
    (tableFrame 17) prefixes18 source17_0 indices17_0 = true := by
  decide +kernel

theorem checked17_0 : stepCheck (tableFrame 17) source17_0 prefixes18 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 17) prefixes18 source17_0
    indices17_0 indexed17_0

theorem check17 : stepCheck (tableFrame 17) residual17 prefixes18 = true := by
  have hs : residual17 = source17_0 := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    checked17_0

theorem step17 (Q Z : List Nat) (he : Accept (tableFrame 17) Q Z)
    (hp : HasPrefix prefixes17 Q) : HasPrefix prefixes18 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes17 ++ residual17) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step17 Q Z he hold
    exact prefix_append_left _ residual18 Z hz
  · exact transfer (tableFrame 17) residual17 prefixes18 Q Z
      (by decide) (by decide) (by decide) check17 hnew he

def source18_0 : List (List Nat) := [[7,15,7,11],[7,15,7,12],[7,15,8,9],[7,15,8,13],[7,15,8,14],[7,15,8,15],[7,15,8,16],[7,15,8,17],[7,15,8,18],[7,15,9,0],[7,15,9,1],[7,15,9,2],[7,15,9,3],[7,15,9,4],[7,15,9,5],[7,15,9,6],[7,15,9,7],[7,15,9,8],[7,15,9,9],[7,15,9,10],[7,15,9,11],[7,15,9,12]]

def indices18_0 : List (Nat × Nat) := [(140,140),(140,140),(190,191),(185,185),(186,186),(187,187),(188,188),(189,189),(190,190),(172,172),(173,173),(174,174),(175,175),(176,176),(177,177),(178,178),(179,179),(180,180),(171,181),(182,182),(183,183),(184,184)]

theorem indexed18_0 : N228IndexedPrefixCertificate.check
    (tableFrame 18) prefixes19 source18_0 indices18_0 = true := by
  decide +kernel

theorem checked18_0 : stepCheck (tableFrame 18) source18_0 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18) prefixes19 source18_0
    indices18_0 indexed18_0

theorem check18 : stepCheck (tableFrame 18) residual18 prefixes19 = true := by
  have hs : residual18 = source18_0 := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    checked18_0

theorem step18 (Q Z : List Nat) (he : Accept (tableFrame 18) Q Z)
    (hp : HasPrefix prefixes18 Q) : HasPrefix prefixes19 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes18 ++ residual18) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step18 Q Z he hold
    exact prefix_append_left _ residual19 Z hz
  · exact transfer (tableFrame 18) residual18 prefixes19 Q Z
      (by decide) (by decide) (by decide) check18 hnew he

def source19_0 : List (List Nat) := [[10,13,5,9],[10,13,5,10],[10,13,5,11],[10,13,5,12],[10,13,5,13],[10,13,5,14],[10,13,5,15],[10,13,5,16],[10,13,5,17],[10,13,5,18],[10,13,6,0],[10,13,6,1],[10,13,6,2],[10,13,6,3],[10,13,14,12],[10,13,14,13],[10,13,14,14],[10,13,14,15],[10,13,14,16],[10,13,14,17],[10,13,14,18]]

def indices19_0 : List (Nat × Nat) := [(243,253),(244,245),(246,247),(248,249),(250,251),(252,253),(254,255),(256,257),(258,259),(260,261),(262,263),(264,265),(266,267),(268,269),(270,271),(272,273),(274,275),(276,277),(278,279),(280,281),(282,283)]

theorem indexed19_0 : N228IndexedPrefixCertificate.check
    (tableFrame 19) prefixes20 source19_0 indices19_0 = true := by
  decide +kernel

theorem checked19_0 : stepCheck (tableFrame 19) source19_0 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20 source19_0
    indices19_0 indexed19_0

theorem check19 : stepCheck (tableFrame 19) residual19 prefixes20 = true := by
  have hs : residual19 = source19_0 := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    checked19_0

theorem step19 (Q Z : List Nat) (he : Accept (tableFrame 19) Q Z)
    (hp : HasPrefix prefixes19 Q) : HasPrefix prefixes20 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes19 ++ residual19) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step19 Q Z he hold
    exact prefix_append_left _ residual20 Z hz
  · exact transfer (tableFrame 19) residual19 prefixes20 Q Z
      (by decide) (by decide) (by decide) check19 hnew he

#print axioms step19
end N228RootPrefix173FifthCuts
