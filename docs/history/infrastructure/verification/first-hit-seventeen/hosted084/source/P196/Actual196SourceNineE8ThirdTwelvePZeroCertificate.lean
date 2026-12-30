import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk21
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk43
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk46

/-!
The three complete retained p=0 roots, assembled from the exact saved DAG.
The original b/w correlation is kept; all p=1 alternatives are outside scope.
-/
namespace Actual196SourceNineE8ThirdTwelvePZeroCertificate

open Actual196SourceNineE8ThirdTwelvePZeroFramework

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem pzero_three_root_certificate
    (b w : Nat) (hb : b<2) (hw : w<2) (hwb : w≤b) :
    PZeroAncestorDead [18,2,12,8,8+9*b,0,9+9*w] := by
  have hbCases : b=0 ∨ b=1 := by omega
  rcases hbCases with hb0 | hb1
  · have hw0 : w=0 := by omega
    simpa only [hb0,hw0,Nat.mul_zero,Nat.add_zero] using pzero_chunk21_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · have hwCases : w=0 ∨ w=1 := by omega
    rcases hwCases with hw0 | hw1
    · simpa only [hb1,hw0,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.reduceAdd] using pzero_chunk43_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · simpa only [hb1,hw1,Nat.mul_one,Nat.reduceAdd] using pzero_chunk46_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

#print axioms pzero_three_root_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
