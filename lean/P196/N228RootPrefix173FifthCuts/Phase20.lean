import P196.N228RootPrefix173FifthCuts.Data
import P196.N228RootPrefix173OddFourths.Phase20

namespace N228RootPrefix173FifthCuts
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source20_0 : List (List Nat) := [[2,7,11,18],[2,7,12,0],[2,7,12,1],[2,7,12,2],[2,7,12,3],[2,7,12,4],[2,7,12,5],[2,7,12,6],[2,7,12,7],[2,7,12,8],[2,7,12,9],[2,7,12,10],[2,7,12,11],[2,7,12,12],[2,7,12,13],[2,7,12,14],[2,7,12,15],[2,7,12,16],[2,7,12,17],[2,7,13,0],[2,7,13,1],[2,7,13,2],[2,7,13,3],[2,7,13,4]]

def indices20_0 : List (Nat × Nat) := [(208,208),(210,210),(211,211),(212,212),(213,213),(214,214),(215,215),(216,216),(217,217),(218,218),(209,210),(211,211),(212,212),(213,213),(214,214),(215,215),(216,216),(217,217),(218,218),(219,219),(220,220),(221,221),(222,222),(223,223)]

theorem indexed20_0 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 source20_0 indices20_0 = true := by
  decide +kernel

theorem checked20_0 : stepCheck (tableFrame 20) source20_0 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21 source20_0
    indices20_0 indexed20_0

def source20_1 : List (List Nat) := [[2,7,13,5],[2,7,13,6],[2,7,13,7],[2,8,10,5],[2,8,10,6],[2,8,10,7],[2,8,10,8],[2,8,10,9],[2,8,10,10],[2,8,10,11],[2,8,10,12],[2,8,10,13],[2,8,10,14],[2,8,10,15],[2,8,10,16],[2,8,10,17],[2,8,10,18]]

def indices20_1 : List (Nat × Nat) := [(224,224),(225,225),(226,226),(163,163),(163,163),(163,163),(163,163),(163,163),(163,163),(163,163),(163,163),(163,163),(163,163),(163,163),(163,163),(163,163),(163,163)]

theorem indexed20_1 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 source20_1 indices20_1 = true := by
  decide +kernel

theorem checked20_1 : stepCheck (tableFrame 20) source20_1 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21 source20_1
    indices20_1 indexed20_1

theorem check20 : stepCheck (tableFrame 20) residual20 prefixes21 = true := by
  have hs : residual20 = source20_0 ++ (source20_1) := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    And.intro checked20_0 (checked20_1)

theorem step20 (Q Z : List Nat) (he : Accept (tableFrame 20) Q Z)
    (hp : HasPrefix prefixes20 Q) : HasPrefix prefixes21 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes20 ++ residual20) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step20 Q Z he hold
    exact prefix_append_left _ residual21 Z hz
  · exact transfer (tableFrame 20) residual20 prefixes21 Q Z
      (by decide) (by decide) (by decide) check20 hnew he

def source21_0 : List (List Nat) := [[2,9,9,11],[2,9,10,2],[2,9,10,3],[2,9,10,4],[2,9,10,5],[2,9,10,6],[2,9,10,7],[2,9,10,8],[2,9,10,9],[2,9,10,10],[2,9,10,11],[2,9,11,4],[2,9,11,5],[2,9,11,6],[2,9,11,7],[2,9,11,8],[2,9,11,9],[2,9,11,10],[2,9,11,11]]

def indices21_0 : List (Nat × Nat) := [(331,331),(412,413),(414,415),(416,417),(418,419),(420,421),(422,423),(424,425),(416,426),(427,428),(429,430),(431,432),(433,434),(435,436),(437,438),(439,440),(431,441),(442,443),(444,445)]

theorem indexed21_0 : N228IndexedPrefixCertificate.check
    (tableFrame 21) prefixes22 source21_0 indices21_0 = true := by
  decide +kernel

theorem checked21_0 : stepCheck (tableFrame 21) source21_0 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22 source21_0
    indices21_0 indexed21_0

theorem check21 : stepCheck (tableFrame 21) residual21 prefixes22 = true := by
  have hs : residual21 = source21_0 := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    checked21_0

theorem step21 (Q Z : List Nat) (he : Accept (tableFrame 21) Q Z)
    (hp : HasPrefix prefixes21 Q) : HasPrefix prefixes22 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes21 ++ residual21) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step21 Q Z he hold
    exact prefix_append_left _ residual22 Z hz
  · exact transfer (tableFrame 21) residual21 prefixes22 Q Z
      (by decide) (by decide) (by decide) check21 hnew he

def source22_0 : List (List Nat) := [[5,9,0,5],[5,9,0,6],[5,9,0,7],[5,9,0,8],[5,9,0,9],[5,9,0,10],[5,9,0,11],[5,9,0,12],[5,9,0,13],[5,9,0,14],[5,9,0,15],[5,9,0,16],[5,9,0,17],[5,9,0,18],[5,9,1,0],[5,9,1,1],[5,9,1,2],[5,9,1,3],[5,9,1,4],[5,9,2,9],[5,9,2,10],[5,9,2,11],[5,9,2,12],[5,9,2,13]]

def indices22_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_0 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_0 indices22_0 = true := by
  decide +kernel

theorem checked22_0 : stepCheck (tableFrame 22) source22_0 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_0
    indices22_0 indexed22_0

def source22_1 : List (List Nat) := [[5,9,2,14],[5,9,2,15],[5,9,2,16],[5,9,2,17],[5,9,2,18],[5,9,3,0],[5,9,3,1],[5,9,3,2],[5,9,3,3],[5,9,3,4]]

def indices22_1 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22_1 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_1 indices22_1 = true := by
  decide +kernel

theorem checked22_1 : stepCheck (tableFrame 22) source22_1 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 source22_1
    indices22_1 indexed22_1

theorem check22 : stepCheck (tableFrame 22) residual22 prefixes23 = true := by
  have hs : residual22 = source22_0 ++ (source22_1) := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    And.intro checked22_0 (checked22_1)

theorem step22 (Q Z : List Nat) (he : Accept (tableFrame 22) Q Z)
    (hp : HasPrefix prefixes22 Q) : HasPrefix prefixes23 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes22 ++ residual22) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step22 Q Z he hold
    exact prefix_append_left _ residual23 Z hz
  · exact transfer (tableFrame 22) residual22 prefixes23 Q Z
      (by decide) (by decide) (by decide) check22 hnew he

theorem step23 (Q Z : List Nat) (he : Accept (tableFrame 23) Q Z)
    (hp : HasPrefix prefixes23 Q) : HasPrefix prefixes24 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes23 ++ residual23) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step23 Q Z he hold
    exact prefix_append_left _ residual24 Z hz
  · obtain ⟨P,hP,_,_⟩ := hnew
    exact False.elim (List.not_mem_nil hP)

#print axioms step23
end N228RootPrefix173FifthCuts
