import P196.Actual196SourceNineE8TwoThreeFifthCertificate

/-!
Finite seven-column proof objects with exact existing public obstruction leaves.
This only generalizes the earlier finite predecessor proof-object pattern.
The terminal guards are justified separately on the SAME actual canonical row.
No old provider or finite certificate is rebuilt here.
-/
namespace Actual196SourceNineE8ThirdTwelvePZeroFramework

open SevenColumn
open Actual196SourceNineE8TwoThreeFifthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def KnownThreePrefix (p : List Nat) : Prop :=
  (p.getD 0 0=1 ∧ p.getD 1 0=2 ∧ 12≤p.getD 2 0) ∨
  (p.getD 0 0=3 ∧ p.getD 1 0=8 ∧ 16≤p.getD 2 0) ∨
  (p.getD 0 0=3 ∧ p.getD 1 0=2) ∨
  (p.getD 0 0=1 ∧ p.getD 1 0=10 ∧ p.getD 2 0<8) ∨
  (p.getD 0 0=1 ∧ 11≤p.getD 1 0) ∨
  (p.getD 0 0=3 ∧ 13≤p.getD 1 0)

inductive PZeroAncestorDead : List Nat → Prop
  | known {p : List Nat} (hknown : KnownThreePrefix p) : PZeroAncestorDead p
  | step {p : List Nat}
      (reflection : BreaksSevenReflection p)
      (previous : ∀ s : List Nat, s ∈ prefixPredecessors p → PZeroAncestorDead s) :
      PZeroAncestorDead p

theorem pzero_known_certificate {p : List Nat} (h : KnownThreePrefix p) :
    PZeroAncestorDead p := by
  exact PZeroAncestorDead.known h

#print axioms pzero_known_certificate

end Actual196SourceNineE8ThirdTwelvePZeroFramework
