import P196.ThreeLapSeamCycles.ClosingRootPrefixes.ClosingPair.Core
import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter

namespace N228RootPrefix1817
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 2000000

private theorem first_eighteen_checked : ∀ a : Fin 19, ∀ c : Fin 2,
    (a.val+c.val)/10=0 → a.val%10+(a.val+c.val)%10=18 →
    a.val=9 ∧ c.val=0 := by decide +kernel

private theorem second_seventeen_checked : ∀ a : Fin 19, ∀ c : Fin 2,
    (a.val+c.val)/10=0 → a.val%10+(a.val+c.val)%10=17 →
    a.val=8 ∧ c.val=1 := by decide +kernel

/-- The actual incoming edge forces source6,9,8 followed by a nonempty
tail with actual reverse carry one, so the target has at least four cells. -/
theorem literal_closing_prefix1817_min_width (Z T : List Nat)
    (h75 : Accept closingOdd Z (18::17::T)) :
    4 ≤ (18::17::T).length := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (18::17::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun x hx => b x (by simp [hx])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    obtain ⟨ha,hgA⟩ := first_eighteen_checked ⟨a,by omega⟩
      ⟨exitCarry A.reverse 0,by omega⟩ g w.1.symm
    change a=9 at ha
    change exitCarry A.reverse 0=0 at hgA
    subst a
    have wt : 17::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using w.2
    cases A with
    | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wt
    | cons a A =>
      have ba := bA a (by simp)
      have bA' : bounded A := fun x hx => bA x (by simp [hx])
      have hA' := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA')
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgA
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      obtain ⟨ha,hgA'⟩ := second_seventeen_checked ⟨a,by omega⟩
        ⟨exitCarry A.reverse 0,by omega⟩ hgA wt.1.symm
      change a=8 at ha
      change exitCarry A.reverse 0=1 at hgA'
      subst a
      cases A with
      | nil => simp [exitCarry] at hgA'
      | cons c C =>
        have hlen := accepted_length closingOdd (6::9::8::c::C)
          (18::17::T) (by decide) h75
        simp only [List.length_cons] at hlen ⊢
        omega

open MovingWall N76CycleLift

/-- Incoming phase75 is227,75,or151 for the independent lap roots. -/
theorem first228_prefix1817_min_width (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[18,17]++T) :
    4 ≤ (Q (76*k.val)).length := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+227)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hm : s%76=75 := by dsimp [s]; omega
  have hz : (s+1)%228=76*k.val := by dsimp [s]; omega
  have he := hl s hs
  have h75 : Accept closingOdd (Q s) (18::17::T) := by
    simpa only [hm,table75,Nat.mod_eq_of_lt hs,hz,hroot] using he
  have hw := literal_closing_prefix1817_min_width (Q s) T h75
  simpa only [hroot,List.cons_append,List.nil_append] using hw

#print axioms literal_closing_prefix1817_min_width
#print axioms first228_prefix1817_min_width
end N228RootPrefix1817
