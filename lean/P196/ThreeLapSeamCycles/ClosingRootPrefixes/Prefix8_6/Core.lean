import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_7.Core
import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter

namespace N228ClosingPrefix86
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix
open N228ClosingPrefix844.Finite
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 1000000

/-- The actual phase75 edge ending in 8,6 fixes the preceding 6,4,3 prefix
and the reverse carry of the same remaining word. The remainder may be empty. -/
theorem phase75_prefix86_structure (Z T : List Nat)
    (h75 : Accept closingOdd Z (8::6::T)) :
    ∃ C, Z=6::4::3::C ∧ bounded C ∧ exitCarry C.reverse 0=0 ∧
      T=NeutralRunInverse.aligned C 0 0++[4+exitCarry C 0] := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (8::6::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun z hz => b z (by simp [hz])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=4 := by omega
    have hg : exitCarry A.reverse 0=0 := by omega
    subst a
    have wt : 6::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using w.2
    cases A with
    | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wt
    | cons c C =>
      have bc := bA c (by simp)
      have bC : bounded C := fun z hz => bA z (by simp [hz])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      have hc : c=3 := by omega
      have hgC : exitCarry C.reverse 0=0 := by omega
      subst c
      refine ⟨C,rfl,bC,hgC,?_⟩
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wt.2

/-- Both actual incoming edges at each independently indexed root. This gives
necessary words and carries; it does not exclude the root family. -/
theorem first228_prefix86_closing_cut (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val) = [8,6]++T) :
    ∃ C, Q ((76*k.val+227)%228)=6::4::3::C ∧ bounded C ∧
      exitCarry C.reverse 0=0 ∧
      T=NeutralRunInverse.aligned C 0 0++[4+exitCarry C 0] ∧
      ∃ a b d A, Q ((76*k.val+226)%228)=a::b::d::A ∧
        (d=0 ∨ (d=9 ∧ exitCarry A.reverse 1=1)) := by
  change Q (76*k.val)=8::6::T at hroot
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have hindex : s+1=(76*k.val+227)%228 := by dsimp [s]; omega
  have ha : s+1+1=s+2 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have h74 : Accept closingEven (Q s) (Q (s+1)) := by
    simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept closingOdd (Q (s+1)) (8::6::T) := by
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz,hroot] using he1
  obtain ⟨C,hZ,hC,hg,hT⟩ := phase75_prefix86_structure (Q (s+1)) T h75
  have hprevious := N228ClosingPrefix87.phase74_prefix643_structure (Q s) C
    (by simpa only [hZ] using h74)
  refine ⟨C,?_,hC,hg,hT,?_⟩
  · simpa only [hindex] using hZ
  · exact hprevious

/-- The same actual 8,6 root has a physical third coefficient, with no width
premise and no periodic-word identification between the three roots. -/
theorem first228_prefix86_has_third (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val) = [8,6]++T) :
    ∃ z U, T=z::U := by
  obtain ⟨C,_,_,_,hT,_⟩ := first228_prefix86_closing_cut Q h k T hroot
  cases T with
  | nil =>
    have hlen := congrArg List.length hT
    simp only [List.length_nil,List.length_append,List.length_cons] at hlen
    omega
  | cons z U => exact ⟨z,U,rfl⟩

#print axioms phase75_prefix86_structure
#print axioms first228_prefix86_closing_cut
#print axioms first228_prefix86_has_third
end N228ClosingPrefix86
