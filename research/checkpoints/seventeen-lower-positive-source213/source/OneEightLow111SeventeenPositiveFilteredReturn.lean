import OneEightLow111ZeroPositiveFutureFilter
import OneEightLow111SeventeenLowerPositiveReturn

namespace P196.Research.OneEightLow111SeventeenPositiveFilteredReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenNinePhase
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.EightSeventeenExitPorts
open P196.Research.EightSeventeenFourteenMatchedReturn
open P196.Research.OneEightLow111Corridor
open P196.Research.OneEightLow111LowerReturn
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111ZeroNineFutureEntry
open P196.Research.OneEightLow111ZeroPositiveMatchedReturn
open P196.Research.OneEightLow111ZeroPositiveFutureFilter
open P196.Research.OneEightLow111SeventeenLowerPositiveReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

def SameLowerSeventeenPositiveReturn
    (A P U : Nat → Nat) (V W L i : Nat) : Prop :=
  ∃ finish base, ((i+2<finish ∧ finish+1<W ∧ finish<V ∧
    (base=4 ∨ base=7 ∨ base=8) ∧
    Matched P W finish base ∧ P finish=base ∧
    carry P (finish+1)=0 ∧ carry P (W-finish)=0 ∧
    U finish=base+10 ∧
    (U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
    ZeroNineNextRows U L finish ∧ AncestorPhase A V finish ∧
    MatchedExitFuture (nextColumns (nextColumns (nextColumns U L) L) L)
      L (i+2) finish
      (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
    (i+1<finish ∧ finish<W ∧ base≤8 ∧
      Matched P W finish base ∧ U finish=base+10 ∧
      (∀ s, i+1≤s → s<finish →
        LowerMismatch P W s ∧ (i+1<s → U s=9))) ∧
    (∀ s, i+2≤s → s<finish →
      LowerNinePorts P U W L s ∧ AncestorPhase A V s ∧
      (i+2<s →
        CanonicalNineFuture
          (nextColumns (nextColumns (nextColumns U L) L) L) L s
          (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))))) ∧
    PositiveMatchedFutureFilter U L finish) ∧
    (U finish=17 → SeventeenLowerPositiveSuccessor P U W L finish)

theorem same_seventeen_positive_filtered_return
    (A P U : Nat → Nat) (V W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hReturn : SameLowerPositiveFutureFilteredReturn A P U V W L i) :
    SameLowerSeventeenPositiveReturn A P U V W L i := by
  obtain ⟨finish,base,data,filtered⟩ := hReturn
  refine ⟨finish,base,⟨data,filtered⟩,?_⟩
  intro seventeen
  have notAll := (filtered.2.1 seventeen).2
  obtain ⟨_after,room,_inside,_bases,matched,_pvalue,_plow,_pback,
    uvalue,_values,rows,_phase,_future,_lower,_run⟩ := data
  have baseSeven : base=7 := by omega
  rw [baseSeven] at matched
  obtain ⟨_rowValues,ul,tl,rl,_uh,_th,rh,_emitT,_emitR,_emitQ,_nineProfiles⟩ := rows
  exact P196.Research.OneEightLow111SeventeenLowerPositiveReturn.same_seventeen_lower_positive_successor
    P U W L finish hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR (by omega)
    ⟨matched,seventeen,ul,tl,rl,rh,notAll⟩

#check same_seventeen_positive_filtered_return
#print axioms same_seventeen_positive_filtered_return
end P196.Research.OneEightLow111SeventeenPositiveFilteredReturn
