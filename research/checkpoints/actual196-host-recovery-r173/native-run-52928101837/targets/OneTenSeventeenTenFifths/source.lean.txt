import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroIncomingBounds

/-! SAME-witness refinement of terminal [1,10,17,10,10+u]. Source-only. -/
namespace P196.Actual196NongrowthAdjacency.OneTenSeventeenTenFifths
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FiveFamilyFinalF Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenPZeroAZeroGrowing Actual196TwoFourteenPZeroEndpointNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

macro "bzeroIncomingPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroIncomingBounds
  let declaration := supplier ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

def Allowed : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(0,0,1,4,0,0),
    (0,0,1,4,0,1),
    (0,0,1,8,1,0),
    (0,0,1,8,1,1),
    (0,0,5,14,0,0),
    (0,0,5,14,0,1),
    (0,0,5,18,1,0),
    (0,0,5,18,1,1),
    (0,1,11,3,1,0),
    (0,1,11,3,1,1),
    (0,1,11,8,0,0),
    (0,1,11,8,0,1),
    (0,1,15,13,1,0),
    (0,1,15,13,1,1),
    (0,1,15,18,0,0),
    (0,1,15,18,0,1),
    (1,0,1,4,1,0),
    (1,0,1,9,0,0),
    (1,0,1,9,0,1),
    (1,1,11,4,0,0),
    (1,1,11,8,1,0),
    (1,1,11,8,1,1),
    (1,1,11,9,0,0),
    (1,1,15,18,1,0),
    (1,1,15,18,1,1)]

def TwoStepTest (u v w X a b : Nat) : Prop :=
  let e := forwardPrefix [5,9,4+4*v,w,X] a
  e.take 3=[10,18,8+9*v] ∧ forwardPrefix e b=[1,10,17,10,10+u]

private theorem checked_cases :
    ∀ (u v : Fin 2) (w X : Fin 19) (a b : Fin 2),
      TwoStepTest u.val v.val w.val X.val a.val b.val →
      (u.val,v.val,w.val,X.val,a.val,b.val)∈Allowed := by
  unfold TwoStepTest
  decide

def IncomingHistory (t L u : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 4≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    ∃ v x, v<2 ∧ 0≤v ∧
      wordPrefix (columnSum e K) 4=[10,18,8+0+9*v,x] ∧
      OverflowTail [10,17+0,10] (segment (columnSum e K) 1 3) 10 1 1 ∧
      ∃ f H w a4,
        SameNongrowingFourStep (t-1) K e f H
          [10,18,8+0+9*v,x] [5,9,4+4*v+0,w] ∧
        w<19 ∧ a4<2 ∧ SevenColumn.carry w a4=v-0 ∧
        x=lowDigit w 0+lowDigit w a4 ∧ 5≤K ∧ H=K ∧ 2≤t ∧
        (u,v,w,columnSum f H 4,
          DecimalDigits.carry (columnSum f H) (H-5),
          DecimalDigits.carry (columnSum e K) (K-5))∈Allowed

theorem incoming_history_preserves_high_history
    (t L u : Nat) (d : Nat → Nat) (history : IncomingHistory t L u d) :
    OneTenHighGrowingPrevious t L 0 10 d := by
  obtain ⟨e,K,can,join,wide,width,map,mode,v,x,bit,zero,word,tail,_extra⟩ := history
  exact ⟨e,K,can,join,wide,width,map,mode,v,x,bit,zero,word,tail⟩

theorem refine_supplied_terminal_incoming
    (t L u : Nat) (d : Nat → Nat) (hL : 6≤L) (hu : u<2)
    (word : wordPrefix (columnSum d L) 5=[1,10,17,10,10+u])
    (history : OneTenHighGrowingPrevious t L 0 10 d) :
    OneTenHighGrowingPrevious t L 0 10 d ∧ IncomingHistory t L u d := by
  refine ⟨history,?_⟩
  obtain ⟨e,K,eCan,eJoin,eWide,eWidth,eMap,eMode,v,x,vBit,zero,eWord,tail⟩ := history
  have kFive : 5≤K := by omega
  have prior := actual_ten_eighteen_azero_predecessor (t-1) K 0 v x e
    kFive (by decide) vBit zero eCan eWord
  obtain ⟨f,H,w,a4,step,wBound,a4Bit,port,emission⟩ := prior
  have keepStep := step
  obtain ⟨fCan,fJoin,_fWidth,fMap,_fMode,_outWord,fWord,_fNo⟩ := step
  have fWord' : wordPrefix (columnSum f H) 4=[5,9,4+4*v,w] := by
    simpa only [Nat.add_zero] using fWord
  have eWord' : wordPrefix (columnSum e K) 4=[10,18,8+9*v,x] := by
    simpa only [Nat.add_zero] using eWord
  have eAd := canonical_admissible _ _ _ eCan
  have fAd := canonical_admissible _ _ _ fCan
  have eForward := (actual_forwardPrefix (columnSum e K) K 5 eAd (by omega)).trans
    (image_five (columnSum e K) K L d (by omega) eMap)
  have fForward := (actual_forwardPrefix (columnSum f H) H 5 fAd (by omega)).trans
    (image_five (columnSum f H) H K e (by omega) fMap)
  have eBit : DecimalDigits.carry (columnSum e K) (K-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum e K) K eAd.2.2.1
      (K-5) (by omega)
    omega
  have fBit : DecimalDigits.carry (columnSum f H) (H-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum f H) H fAd.2.2.1
      (H-5) (by omega)
    omega
  have fifthBound : columnSum f H 4<19 := by
    have bound := fAd.2.2.1 4 (by omega)
    omega
  have test : TwoStepTest u v w (columnSum f H 4)
      (DecimalDigits.carry (columnSum f H) (H-5))
      (DecimalDigits.carry (columnSum e K) (K-5)) := by
    unfold TwoStepTest
    dsimp only
    rw [← bzeroIncomingPrivate[extend_four] (columnSum f H) 5 9 (4+4*v) w fWord',
      fForward,eForward]
    have three := congrArg (List.take 3) eWord'
    change wordPrefix (columnSum e K) 3=[10,18,8+9*v] at three
    change wordPrefix (columnSum e K) 3=[10,18,8+9*v] ∧
      wordPrefix (columnSum d L) 5=[1,10,17,10,10+u]
    exact ⟨three,word⟩
  have selected := checked_cases ⟨u,hu⟩ ⟨v,vBit⟩ ⟨w,wBound⟩
    ⟨columnSum f H 4,fifthBound⟩
    ⟨DecimalDigits.carry (columnSum f H) (H-5),fBit⟩
    ⟨DecimalDigits.carry (columnSum e K) (K-5),eBit⟩ test
  change (u,v,w,columnSum f H 4,
    DecimalDigits.carry (columnSum f H) (H-5),
    DecimalDigits.carry (columnSum e K) (K-5))∈Allowed at selected
  have timePositive := actual_width_four_positive (t-1) K e (by omega) eCan
  exact ⟨e,K,eCan,eJoin,eWide,eWidth,eMap,eMode,v,x,vBit,zero,eWord,tail,
    f,H,w,a4,keepStep,wBound,a4Bit,port,emission,kFive,fJoin,by omega,selected⟩

theorem actual_one_ten_seventeen_ten_incoming
    (t L u : Nat) (d : Nat → Nat) (hL : 6≤L) (hu : u<2)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[1,10,17,10,10+u]) :
    OneTenHighGrowingPrevious t L 0 10 d ∧ IncomingHistory t L u d := by
  have four := congrArg (List.take 4) word
  change wordPrefix (columnSum d L) 4=[1,10,17+0,10] at four
  have history := actual_one_ten_high_growing_previous t L 0 10 d
    (by omega) (by decide) can four
  exact refine_supplied_terminal_incoming t L u d hL hu word history

#print axioms incoming_history_preserves_high_history
#print axioms refine_supplied_terminal_incoming
#print axioms actual_one_ten_seventeen_ten_incoming
end P196.Actual196NongrowthAdjacency.OneTenSeventeenTenFifths
