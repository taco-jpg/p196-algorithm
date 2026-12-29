import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightZeroScanReverseObstruction
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Exact terminal14 extension of a reflected-inlet1, terminal4 scan.
The existing phase38 zero-scan obstruction is applied to the extended
whole word. No new reverse-obstruction induction is introduced.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseThirtyEightZeroScanReverseObstruction
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwoReflectedOneZeroScanObstruction

theorem phase38_terminal_fourteen_embedding
    (A : List Nat) (i p : Nat) :
    bounded A → i≤1 →
      phase38Scan (A++[14]) i p=paddedScan A i 1 p 4++[13] := by
  induction A generalizing i p with
  | nil =>
    intro hA hi
    have hmod : (14+i)%10=4+i := by omega
    have hdiv : (14+i)/10=1 := by omega
    change phase38Scan [14] i p=[(4+i)+p,13]
    calc
      phase38Scan [14] i p =
          ((14+i)%10+p)::phase38Scan [] ((14+i)/10) 4 :=
        phase38_scan_cons 14 [] i p
      _ = [(4+i)+p,13] := by
        simp only [hmod,hdiv,phase38Scan,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd]
  | cons a A ih =>
    intro hAll hi
    have ha : a≤18 := hAll a List.mem_cons_self
    have hA : bounded A := fun x hx => hAll x (List.mem_cons_of_mem a hx)
    have hiNext : (a+i)/10≤1 := by omega
    have hReverse : exitCarry (A++[14]).reverse 0=exitCarry A.reverse 1 := by
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
    have hTail := ih ((a+i)/10) ((a+exitCarry A.reverse 1)%10) hA hiNext
    simpa only [List.cons_append,phase38_scan_cons,padded_scan_cons,hReverse] using
      congrArg (fun X : List Nat => ((a+i)%10+p)::X) hTail

theorem padded_four_zero_scan_reverse_one_impossible
    (A E : List Nat) (hA : bounded A) (hE : bounded E)
    (hAr : exitCarry A.reverse 1=1)
    (hEr : exitCarry E.reverse 1=1)
    (hmap : E=paddedScan A 0 1 0 4) : False := by
  have hSource : bounded (A++[14]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hA x hx
    · have hx14 : x=14 := by simpa only [List.mem_singleton] using hx
      simpa only [hx14] using (by decide : (14:Nat)≤18)
  have hImage : bounded (E++[13]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hE x hx
    · have hx13 : x=13 := by simpa only [List.mem_singleton] using hx
      simpa only [hx13] using (by decide : (13:Nat)≤18)
  have hScan : phase38Scan (A++[14]) 0 0=E++[13] :=
    (phase38_terminal_fourteen_embedding A 0 0 hA (by decide)).trans
      (congrArg (fun X : List Nat => X++[13]) hmap.symm)
  have hSourceReverse : exitCarry (A++[14]).reverse 0=1 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hAr
  have hImageBounded : bounded (phase38Scan (A++[14]) 0 0) := by
    simpa only [hScan] using hImage
  have hImageReverse : exitCarry (phase38Scan (A++[14]) 0 0).reverse 1=1 := by
    simpa only [hScan,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hEr
  exact phase38_zero_scan_reverse_one_impossible (A++[14])
    hSource hImageBounded hSourceReverse hImageReverse

#print axioms phase38_terminal_fourteen_embedding
#print axioms padded_four_zero_scan_reverse_one_impossible
end PhaseTwentyTwoReflectedOneZeroScanObstruction
end UniformCapLeftTailDynamics
