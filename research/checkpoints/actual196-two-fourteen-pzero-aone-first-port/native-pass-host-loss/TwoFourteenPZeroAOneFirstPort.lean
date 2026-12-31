import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.TwoFourteenPZeroFifthHistory
import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyFirstGrowingBit

/-! SOURCE_ONLY_UNCOMPILED. The supplied p=0, a=1 frame retains its own
accepted AOne witnesses. The inner first bit is forced to one. The old
b=1 implies c=0 correlation, all clocks, maps, widths, and physical cuts
remain. The width-seven corner is handled before the accepted width-eight
[15,2,13] obstruction is applied. No inverse or forward table is regenerated. -/
namespace P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterAncestry Actual196TwoFourteenOuterDescent
open Actual196TwoFourteenPZeroPrehistory
open Actual196TwoFourteenPZeroAOne
open P196.Actual196NongrowthAdjacency.TwoFourteenPZeroFifthHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

macro "pzeroFifthPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.TwoFourteenPZeroFifthHistory
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem same_nongrowing_row
    (t L K : Nat) (d e : Nat → Nat) (p s : List Nat)
    (step : SameNongrowingFourStep t L d e K p s) :
    PreviousColumnRow t L d e K 0 := by
  rcases step with ⟨can,_same,width,join,zero,_target,_source,_relation⟩
  exact ⟨can,width,join,zero⟩

private theorem nongrowing_fourth
    (t L K : Nat) (d e : Nat → Nat) (room : 4≤L) (oldRoom : 4≤K)
    (step : PreviousColumnRow t L d e K 0) :
    columnSum d L 3 =
      (columnSum e K 3+DecimalDigits.carry (columnSum e K) 3)%10+
      (columnSum e K 3+DecimalDigits.carry (columnSum e K) (K-4))%10 := by
  have ad : Admissible K (columnSum e K) := canonical_admissible _ _ _ step.1
  have emission := folded_emission_no_overflow (columnSum e K) K 3
    (by omega) ad.2.2.2.1 step.2.2.2
  rw [step.2.2.1 3 (by omega),show K-1-3=K-4 by omega] at emission
  exact emission

private theorem inner_zero_bzero_impossible
    (t0 t1 t2 t3 J K Q H W : Nat) (d e f g h : Nat → Nat)
    (rooms : 5≤J ∧ 5≤K ∧ 5≤Q ∧ 5≤H ∧ 5≤W)
    (one : SameNongrowingFourStep t0 J d e K [12,16,6,5] [6,8,3,2])
    (two : PreviousColumnRow t1 K e f Q 1)
    (three : SameNongrowingFourStep t2 Q f g H [15,2,10,1] [7,11,4,10])
    (four : PreviousColumnRow t3 H g h W 1)
    (fLow : DecimalDigits.carry (columnSum f Q) 4=0)
    (hWord : wordPrefix (columnSum h W) 4=[16,13,0,9])
    (hLow : DecimalDigits.carry (columnSum h W) 3=0)
    (hHigh : DecimalDigits.carry (columnSum h W) (W-4)=1) : False := by
  rcases rooms with ⟨roomJ,roomK,roomQ,roomH,roomW⟩
  have rowE := same_nongrowing_row t0 J K d e [12,16,6,5] [6,8,3,2] one
  have rowG := same_nongrowing_row t2 Q H f g [15,2,10,1] [7,11,4,10] three
  have dEntries := pzeroFifthPrivate[prefix_four_entries] (columnSum d J)
    12 16 6 5 one.2.2.2.2.2.1
  have eEntries := pzeroFifthPrivate[prefix_four_entries] (columnSum e K)
    6 8 3 2 one.2.2.2.2.2.2.1
  have fEntries := pzeroFifthPrivate[prefix_four_entries] (columnSum f Q)
    15 2 10 1 three.2.2.2.2.2.1
  have gEntries := pzeroFifthPrivate[prefix_four_entries] (columnSum g H)
    7 11 4 10 three.2.2.2.2.2.2.1
  have hEntries := pzeroFifthPrivate[prefix_four_entries] (columnSum h W)
    16 13 0 9 hWord
  have hLow4 : DecimalDigits.carry (columnSum h W) 4=0 := by
    change (columnSum h W 3+DecimalDigits.carry (columnSum h W) 3)/10=0
    rw [hEntries.2.2.2,hLow]
  obtain ⟨_hBound,_hCut,hReverse,gFifth⟩ :=
    pzeroFifthPrivate[growing_fifth] t3 H W g h (by omega) (by omega) four
  rw [hLow4,hEntries.2.2.2,← hReverse,hHigh] at gFifth
  have gBound : columnSum g H 4≤9 := by omega
  have gLow3 : DecimalDigits.carry (columnSum g H) 3=0 := by
    change (columnSum g H 2+
      (columnSum g H 1+(columnSum g H 0+0)/10)/10)/10=0
    rw [gEntries.1,gEntries.2.1,gEntries.2.2.1]
  have gLow4 : DecimalDigits.carry (columnSum g H) 4=1 := by
    change (columnSum g H 3+DecimalDigits.carry (columnSum g H) 3)/10=1
    rw [gEntries.2.2.2,gLow3]
  have gAd : Admissible H (columnSum g H) := canonical_admissible _ _ _ three.1
  have gBit := DecimalDigits.carry_bounded (columnSum g H) H gAd.2.2.1
    (H-4) (by omega)
  have fFourth := nongrowing_fourth t2 Q H f g (by omega) (by omega) rowG
  rw [fEntries.2.2.2,gEntries.2.2.2,gLow3] at fFourth
  have gHigh4 : DecimalDigits.carry (columnSum g H) (H-4)=1 := by omega
  obtain ⟨_gBound,gCut,gReverse,fFifth⟩ :=
    pzeroFifthPrivate[nongrowing_fifth] t2 Q H f g (by omega) (by omega) rowG
  have gFive : columnSum g H 4=9 := by omega
  have gCutOne : DecimalDigits.carry (columnSum g H) (H-5)=1 := by omega
  rw [gFive,gLow4,gCutOne] at fFifth
  have fZero : columnSum f Q 4=0 := by omega
  obtain ⟨_fBound,fCut,_fReverse,eFifth⟩ :=
    pzeroFifthPrivate[growing_fifth] t1 K Q e f (by omega) (by omega) two
  have fDivision : (columnSum f Q 4+
      DecimalDigits.carry (columnSum f Q) (Q-5))/10=0 := by omega
  rw [fDivision,fZero,fLow,fEntries.2.2.2] at eFifth
  have eOne : columnSum e K 4=1 := by omega
  have eLow3 : DecimalDigits.carry (columnSum e K) 3=0 := by
    change (columnSum e K 2+
      (columnSum e K 1+(columnSum e K 0+0)/10)/10)/10=0
    rw [eEntries.1,eEntries.2.1,eEntries.2.2.1]
  have eAd : Admissible K (columnSum e K) := canonical_admissible _ _ _ one.1
  have eBit := DecimalDigits.carry_bounded (columnSum e K) K eAd.2.2.1
    (K-4) (by omega)
  have dFourth := nongrowing_fourth t0 J K d e (by omega) (by omega) rowE
  rw [dEntries.2.2.2,eEntries.2.2.2,eLow3] at dFourth
  have eHigh4 : DecimalDigits.carry (columnSum e K) (K-4)=1 := by omega
  obtain ⟨_eBound,eCut,eReverse,_dFifth⟩ :=
    pzeroFifthPrivate[nongrowing_fifth] t0 J K d e (by omega) (by omega) rowE
  omega

private theorem inner_zero_bone_width_seven_impossible
    (t Q H W k l m n x w : Nat) (f g h : Nat → Nat)
    (qSeven : Q=7) (sameH : H=Q) (widthH : W+1=H)
    (canH : Canonical (orbit 196 (t-2)) h W)
    (step : SameNongrowingFourStep t Q f g H
      [15,2,13,7+9*k] [7,11,6,x])
    (ports : SixteenAOneNextPorts (columnSum h W) W 0 0 1 1 1 l m n x w) :
    False := by
  have six : W=6 := by omega
  rcases ports with ⟨_ha,hl,_hm,_hn,_hw,_one,_low1,_low2,low3,
    _high1,_high2,high3,_high4,word,_carry2,_carryw,formula,_tail⟩
  have wordH : wordPrefix (columnSum h W) 4=[16,13,2+9*l,w] := by
    simpa [AOneNGThird] using word
  have hEntries := pzeroFifthPrivate[prefix_four_entries] (columnSum h W)
    16 13 (2+9*l) w wordH
  have ad : Admissible W (columnSum h W) := canonical_admissible _ _ _ canH
  have mirror := ad.2.2.2.1 2 (by omega)
  rw [show W-1-2=3 by omega,hEntries.2.2.1,hEntries.2.2.2] at mirror
  have wEq : w=2+9*l := by omega
  rw [show W-3=3 by omega,low3] at high3
  have mEq : m=l := by omega
  change x=(w+l)%10+(2+9*l+m)%10 at formula
  rw [wEq,mEq] at formula
  have xFour : x=4 := by omega
  have target := pzeroFifthPrivate[prefix_four_entries] (columnSum f Q)
    15 2 13 (7+9*k) step.2.2.2.2.2.1
  have source := pzeroFifthPrivate[prefix_four_entries] (columnSum g H)
    7 11 6 x step.2.2.2.2.2.2.1
  have low3G : DecimalDigits.carry (columnSum g H) 3=0 := by
    change (columnSum g H 2+
      (columnSum g H 1+(columnSum g H 0+0)/10)/10)/10=0
    rw [source.1,source.2.1,source.2.2.1]
  have high4G : DecimalDigits.carry (columnSum g H) (H-4)=0 := by
    rw [show H-4=3 by omega,low3G]
  have row := same_nongrowing_row t Q H f g [15,2,13,7+9*k] [7,11,6,x] step
  have fourth := nongrowing_fourth t Q H f g (by omega) (by omega) row
  rw [target.2.2.2,source.2.2.2,xFour,low3G,high4G] at fourth
  omega

def PZeroAOneFirstPortHistory
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat) : Prop :=
  PZeroActualSource t L J7 z r 1 b c n7 e7 ∧
    ∃ e K f Q p j k n0,
      SameNongrowingFourStep (t-7) J7 e7 e K
        [12,16,4+2*z+9*b,2+3*z+2*r+9*c]
        [6,8,2+z+4*b,10*b+(2+3*z+2*r+9*c)/2] ∧
      Canonical (orbit 196 (t-9)) f Q ∧ Q+1 = K ∧ 5 ≤ Q ∧ Q+4 = L ∧
      nextWidth (columnSum f Q) Q = K ∧
      (∀ i, i < K → nextColumns (columnSum f Q) Q i = columnSum e K i) ∧
      AOneGrowingPorts (columnSum f Q) Q z r b c p j k n0 ∧
      ∃ g H x, SameNongrowingFourStep (t-9) Q f g H
        [15,2+9*p,z+4*b+9*j,(10*b+(2+3*z+2*r+9*c)/2-(z+4*b))+9*k]
        [7,11+4*p,AOneNGThird p z b j,x] ∧
      ∃ h W a l m n w, Canonical (orbit 196 (t-11)) h W ∧
        W+1 = H ∧ W+5 = L ∧ 5 ≤ W ∧ t-11 < t ∧ W < L ∧
        nextWidth (columnSum h W) W = H ∧
        (∀ i, i < H → nextColumns (columnSum h W) W i = columnSum g H i) ∧
        SixteenAOneNextPorts (columnSum h W) W p z b j a l m n x w ∧
        (p = 0 → j = 1) ∧ (p = 0 → 0 < z+4*b) ∧
        (p = 0 → a = 1 ∧ z+b = 1 ∧
          (b = 0 → r = 0 ∧ c = 0 ∧ k = 0 ∧ l = 0 ∧ m = 1 ∧ n = 1 ∧
            w = 9 ∧ x = 10 ∧
            wordPrefix (columnSum h W) 4 = [16,13,0,9] ∧ 7 ≤ W)) ∧
        (p = 0 → b = 0 → 9 ≤ W ∧ CorrelatedBZeroAncestry (t-11) W h) ∧ p=1

private theorem supplied_aone_first_port
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (history : PZeroAOneBZeroHistory t L J7 z r b c n7 e7)
    (wide : 8≤J7)
    (corner : J7=8 → z=0 ∧ r=0 ∧ columnSum e7 J7 4=2+9*c) :
    PZeroAOneFirstPortHistory t L J7 z r b c n7 e7 := by
  rcases history with ⟨source,e,K,f,Q,p,j,k,n0,one,
    canF,widthQ,roomQ,outerQ,nextF,joinF,portsF,
    g,H,x,three,h,W,a,l,m,n,w,canH,widthW,outerW,roomW,timeW,lessW,
    nextH,joinH,portsH,pj,pPositive,correlation,bzeroHistory⟩
  have sourceKeep := source
  rcases sourceKeep with ⟨_can7,_outer7,_room7,_hz,_hr,ports7,_low7,_word7⟩
  have hb : b<2 := ports7.2.1
  have keepF := portsF
  rcases keepF with ⟨hp,_hj,_hk,_hn0,topF,_low1F,_low2F,_low3F,low4F,
    _high1F,_high2F,_high3F,_high4F,wordF,boneCzero,_zClause⟩
  have keepH := portsH
  rcases keepH with ⟨_ha,_hl,_hm,_hn,_hw,topH,_low1H,_low2H,low3H,
    _high1H,_high2H,_high3H,high4H,_wordH,_carry2H,_carrywH,_formulaH,_tailH⟩
  have sameK : K=J7 := one.2.1
  have sameH : H=Q := three.2.1
  have firstOne : p=1 := by
    by_cases pZero : p=0
    · have jOne : j=1 := pj pZero
      have aOne : a=1 := (correlation pZero).1
      have zb : z+b=1 := (correlation pZero).2.1
      by_cases bZero : b=0
      · have zOne : z=1 := by omega
        rcases (correlation pZero).2.2 bZero with
          ⟨rZero,cZero,kZero,lZero,_mOne,nOne,_wNine,xTen,hWord,_hWide⟩
        have one' : SameNongrowingFourStep (t-7) J7 e7 e K
            [12,16,6,5] [6,8,3,2] := by
          simpa [zOne,rZero,bZero,cZero] using one
        have two' : PreviousColumnRow (t-8) K e f Q 1 :=
          ⟨by simpa only [Nat.sub_sub] using canF,nextF,joinF,topF⟩
        have three' : SameNongrowingFourStep (t-9) Q f g H
            [15,2,10,1] [7,11,4,10] := by
          simpa [pZero,zOne,rZero,bZero,cZero,jOne,kZero,xTen,AOneNGThird] using three
        have four' : PreviousColumnRow (t-10) H g h W 1 :=
          ⟨by simpa only [Nat.sub_sub] using canH,nextH,joinH,topH⟩
        have lowF : DecimalDigits.carry (columnSum f Q) 4=0 := by
          simpa only [kZero] using low4F
        have lowH : DecimalDigits.carry (columnSum h W) 3=0 := by
          simpa only [lZero] using low3H
        have highH : DecimalDigits.carry (columnSum h W) (W-4)=1 := by
          simpa only [nOne] using high4H
        exact False.elim (inner_zero_bzero_impossible (t-7) (t-8) (t-9) (t-10)
          J7 K Q H W e7 e f g h ⟨by omega,by omega,roomQ,by omega,roomW⟩
          one' two' three' four' lowF hWord lowH highH)
      · have bOne : b=1 := by omega
        have zZero : z=0 := by omega
        have cZero : c=0 := boneCzero bOne
        have ownWide : 8≤Q := by
          by_cases enough : 8≤Q
          · exact enough
          · have seven : Q=7 := by omega
            have eight : J7=8 := by omega
            have rZero : r=0 := (corner eight).2.1
            have step' : SameNongrowingFourStep (t-9) Q f g H
                [15,2,13,7+9*k] [7,11,6,x] := by
              simpa [pZero,zZero,rZero,bOne,cZero,jOne,AOneNGThird] using three
            have ports' : SixteenAOneNextPorts (columnSum h W) W
                0 0 1 1 1 l m n x w := by
              simpa only [pZero,zZero,bOne,jOne,aOne] using portsH
            exact False.elim (inner_zero_bone_width_seven_impossible
              (t-9) Q H W k l m n x w f g h seven sameH widthW
              (by simpa only [Nat.sub_sub] using canH) step' ports')
        have fEntries := pzeroFifthPrivate[prefix_four_entries] (columnSum f Q)
          15 (2+9*p) (z+4*b+9*j)
          ((10*b+(2+3*z+2*r+9*c)/2-(z+4*b))+9*k) wordF
        have short : wordPrefix (columnSum f Q) 3=[15,2,13] := by
          change [columnSum f Q 0,columnSum f Q 1,columnSum f Q 2]=[15,2,13]
          rw [fEntries.1,fEntries.2.1,fEntries.2.2.1,pZero,zZero,bOne,jOne]
        exact False.elim
          (Actual196TwoFourteenOuterOneZero.actual_five_family_fifteen_two_thirteen_impossible
            (t-9) Q f ownWide canF short)
    · omega
  exact ⟨source,e,K,f,Q,p,j,k,n0,one,canF,widthQ,roomQ,outerQ,nextF,joinF,portsF,
    g,H,x,three,h,W,a,l,m,n,w,canH,widthW,outerW,roomW,timeW,lessW,
    nextH,joinH,portsH,pj,pPositive,correlation,bzeroHistory,firstOne⟩

def PZeroAOneFirstPortFrame
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat) : Prop :=
  PZeroFifthRefinedFrame t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧
  (a=1 → PZeroAOneFirstPortHistory t L J7 z r b c n7 e7)

theorem seven_step_pzero_aone_first_port_refined
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : PZeroFifthRefinedFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7) :
    PZeroAOneFirstPortFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 := by
  have keep := history
  rcases history with ⟨_frame,_pzero,_terminal,_source,_previous,_fifth,
    wide,_wideL,corner,aone⟩
  refine ⟨keep,?_⟩
  intro selected
  exact supplied_aone_first_port t L J7 z r b c n7 e7 (aone selected) wide corner

theorem seven_step_pzero_aone_first_port_forget
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : PZeroAOneFirstPortFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7) :
    PZeroFifthRefinedFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 :=
  history.1

theorem pzero_aone_first_port_history_forget
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (history : PZeroAOneFirstPortHistory t L J7 z r b c n7 e7) :
    PZeroAOneBZeroHistory t L J7 z r b c n7 e7 := by
  rcases history with ⟨source,e,K,f,Q,p,j,k,n0,one,
    canF,widthQ,roomQ,outerQ,nextF,joinF,portsF,
    g,H,x,three,h,W,a,l,m,n,w,canH,widthW,outerW,roomW,timeW,lessW,
    nextH,joinH,portsH,pj,pPositive,correlation,bzeroHistory,_firstOne⟩
  exact ⟨source,e,K,f,Q,p,j,k,n0,one,canF,widthQ,roomQ,outerQ,nextF,joinF,portsF,
    g,H,x,three,h,W,a,l,m,n,w,canH,widthW,outerW,roomW,timeW,lessW,
    nextH,joinH,portsH,pj,pPositive,correlation,bzeroHistory⟩

private theorem original_frame_width_eight_r_zero
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (pZero : p=0) (aOne : a=1) (zZero : z=0) (bOne : b=1) (cZero : c=0)
    (eight : J7=8) : r=0 := by
  subst p
  subst a
  subst z
  subst b
  subst c
  have source := seven_step_pzero_actual_source t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 0 0 r n0 n4 1 1 0 n7 history rfl
  rcases source with ⟨can7,_outer7,room7,_hz,hr,_ports7,low7,word7⟩
  by_cases rZero : r=0
  · exact rZero
  · have rOne : r=1 := by omega
    rcases history with ⟨_word0,_room0,_s1,_s2,_s3,_s4,_s5,s6,s7⟩
    rcases s6 with ⟨step6,_same6,room6,_word6,ports6⟩
    rcases s7 with ⟨step7,_same7,_room7,_ports7',_cases7⟩
    have high6 : DecimalDigits.carry (columnSum e6 J6) (J6-4)=r := by
      rcases ports6 with ⟨_,_,_,high,_,_,_,_,_⟩
      simpa using high
    have word' : wordPrefix (columnSum e7 J7) 4=[12,16,13,4] := by
      simpa [rOne] using word7
    have entries := pzeroFifthPrivate[prefix_four_entries] (columnSum e7 J7)
      12 16 13 4 word'
    have ad7 : Admissible J7 (columnSum e7 J7) := canonical_admissible _ _ _ can7
    have mirror := ad7.2.2.2.1 3 (by omega)
    rw [show J7-1-3=4 by omega,entries.2.2.2] at mirror
    have fifth7 : columnSum e7 J7 4=4 := by omega
    have low3 : DecimalDigits.carry (columnSum e7 J7) 3=1 := by
      change (columnSum e7 J7 2+
        (columnSum e7 J7 1+(columnSum e7 J7 0+0)/10)/10)/10=1
      rw [entries.1,entries.2.1,entries.2.2.1]
    have cut5 : DecimalDigits.carry (columnSum e7 J7) (J7-5)=1 := by
      rw [show J7-5=3 by omega,low3]
    obtain ⟨_v7,_cut7,_reverse7,emission7⟩ :=
      pzeroFifthPrivate[growing_fifth] (t-6) J6 J7 e6 e7
        (by omega) room7 step7
    rw [fifth7,low7,entries.2.2.2,cut5] at emission7
    have fifth6 : columnSum e6 J6 4=8 := by omega
    have ad6 : Admissible J6 (columnSum e6 J6) := canonical_admissible _ _ _ step6.1
    have bit := DecimalDigits.carry_bounded (columnSum e6 J6) J6 ad6.2.2.1
      (J6-5) (by omega)
    have reverse := (folded_carry_transition (columnSum e6 J6) J6 4
      (by omega) ad6.2.2.2.1).2
    rw [show J6-1-4=J6-5 by omega,high6,rOne,fifth6] at reverse
    omega

private theorem supplied_aone_first_port_unguarded
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (history : PZeroAOneBZeroHistory t L J7 z r b c n7 e7)
    (cornerR : J7=8 → z=0 → b=1 → c=0 → r=0) :
    PZeroAOneFirstPortHistory t L J7 z r b c n7 e7 := by
  rcases history with ⟨source,e,K,f,Q,p,j,k,n0,one,
    canF,widthQ,roomQ,outerQ,nextF,joinF,portsF,
    g,H,x,three,h,W,a,l,m,n,w,canH,widthW,outerW,roomW,timeW,lessW,
    nextH,joinH,portsH,pj,pPositive,correlation,bzeroHistory⟩
  have sourceKeep := source
  rcases sourceKeep with ⟨_can7,_outer7,_room7,_hz,_hr,ports7,_low7,_word7⟩
  have hb : b<2 := ports7.2.1
  have keepF := portsF
  rcases keepF with ⟨hp,_hj,_hk,_hn0,topF,_low1F,_low2F,_low3F,low4F,
    _high1F,_high2F,_high3F,_high4F,wordF,boneCzero,_zClause⟩
  have keepH := portsH
  rcases keepH with ⟨_ha,_hl,_hm,_hn,_hw,topH,_low1H,_low2H,low3H,
    _high1H,_high2H,_high3H,high4H,_wordH,_carry2H,_carrywH,_formulaH,_tailH⟩
  have sameK : K=J7 := one.2.1
  have sameH : H=Q := three.2.1
  have firstOne : p=1 := by
    by_cases pZero : p=0
    · have jOne : j=1 := pj pZero
      have aOne : a=1 := (correlation pZero).1
      have zb : z+b=1 := (correlation pZero).2.1
      by_cases bZero : b=0
      · have zOne : z=1 := by omega
        rcases (correlation pZero).2.2 bZero with
          ⟨rZero,cZero,kZero,lZero,_mOne,nOne,_wNine,xTen,hWord,_hWide⟩
        have one' : SameNongrowingFourStep (t-7) J7 e7 e K
            [12,16,6,5] [6,8,3,2] := by
          simpa [zOne,rZero,bZero,cZero] using one
        have two' : PreviousColumnRow (t-8) K e f Q 1 :=
          ⟨by simpa only [Nat.sub_sub] using canF,nextF,joinF,topF⟩
        have three' : SameNongrowingFourStep (t-9) Q f g H
            [15,2,10,1] [7,11,4,10] := by
          simpa [pZero,zOne,rZero,bZero,cZero,jOne,kZero,xTen,AOneNGThird] using three
        have four' : PreviousColumnRow (t-10) H g h W 1 :=
          ⟨by simpa only [Nat.sub_sub] using canH,nextH,joinH,topH⟩
        have lowF : DecimalDigits.carry (columnSum f Q) 4=0 := by
          simpa only [kZero] using low4F
        have lowH : DecimalDigits.carry (columnSum h W) 3=0 := by
          simpa only [lZero] using low3H
        have highH : DecimalDigits.carry (columnSum h W) (W-4)=1 := by
          simpa only [nOne] using high4H
        exact False.elim (inner_zero_bzero_impossible (t-7) (t-8) (t-9) (t-10)
          J7 K Q H W e7 e f g h ⟨by omega,by omega,roomQ,by omega,roomW⟩
          one' two' three' four' lowF hWord lowH highH)
      · have bOne : b=1 := by omega
        have zZero : z=0 := by omega
        have cZero : c=0 := boneCzero bOne
        have initialEntries := pzeroFifthPrivate[prefix_four_entries] (columnSum f Q)
          15 (2+9*p) (z+4*b+9*j)
          ((10*b+(2+3*z+2*r+9*c)/2-(z+4*b))+9*k) wordF
        have thirdF : columnSum f Q 2=13 := by
          simpa only [zZero,bOne,jOne] using initialEntries.2.2.1
        have fourthF : columnSum f Q 3=7+r+9*k := by
          have equation := initialEntries.2.2.2
          rw [zZero,bOne,cZero] at equation
          omega
        have ownWide : 8≤Q := by
          by_cases enough : 8≤Q
          · exact enough
          · have small : Q=6 ∨ Q=7 := by omega
            rcases small with six | seven
            · have adF : Admissible Q (columnSum f Q) := canonical_admissible _ _ _ canF
              have mirror := adF.2.2.2.1 2 (by omega)
              rw [show Q-1-2=3 by omega,thirdF,fourthF] at mirror
              omega
            · have eight : J7=8 := by omega
              have rZero : r=0 := cornerR eight zZero bOne cZero
              have step' : SameNongrowingFourStep (t-9) Q f g H
                  [15,2,13,7+9*k] [7,11,6,x] := by
                simpa [pZero,zZero,rZero,bOne,cZero,jOne,AOneNGThird] using three
              have ports' : SixteenAOneNextPorts (columnSum h W) W
                  0 0 1 1 1 l m n x w := by
                simpa only [pZero,zZero,bOne,jOne,aOne] using portsH
              exact False.elim (inner_zero_bone_width_seven_impossible
                (t-9) Q H W k l m n x w f g h seven sameH widthW
                (by simpa only [Nat.sub_sub] using canH) step' ports')
        have fEntries := pzeroFifthPrivate[prefix_four_entries] (columnSum f Q)
          15 (2+9*p) (z+4*b+9*j)
          ((10*b+(2+3*z+2*r+9*c)/2-(z+4*b))+9*k) wordF
        have short : wordPrefix (columnSum f Q) 3=[15,2,13] := by
          change [columnSum f Q 0,columnSum f Q 1,columnSum f Q 2]=[15,2,13]
          rw [fEntries.1,fEntries.2.1,fEntries.2.2.1,pZero,zZero,bOne,jOne]
        exact False.elim
          (Actual196TwoFourteenOuterOneZero.actual_five_family_fifteen_two_thirteen_impossible
            (t-9) Q f ownWide canF short)
    · omega
  exact ⟨source,e,K,f,Q,p,j,k,n0,one,canF,widthQ,roomQ,outerQ,nextF,joinF,portsF,
    g,H,x,three,h,W,a,l,m,n,w,canH,widthW,outerW,roomW,timeW,lessW,
    nextH,joinH,portsH,pj,pPositive,correlation,bzeroHistory,firstOne⟩

def PZeroAOneUnguardedFirstPortFrame
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat) : Prop :=
  SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧ p=0 ∧
  (a=1 → PZeroAOneFirstPortHistory t L J7 z r b c n7 e7)

theorem seven_step_pzero_aone_first_port_unguarded
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (hpzero : p=0) :
    PZeroAOneUnguardedFirstPortFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 := by
  subst p
  have source := seven_step_pzero_actual_source t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 0 z r n0 n4 a b c n7 history rfl
  refine ⟨history,rfl,?_⟩
  intro aOne
  have selectedSource : PZeroActualSource t L J7 z r 1 b c n7 e7 := by
    simpa only [aOne] using source
  have complete := pzero_aone_bzero_history t L J7 z r b c n7 e7
    (pzero_aone_correlated_history t L J7 z r b c n7 e7
      (pzero_aone_further_history t L J7 z r b c n7 e7 selectedSource))
  have cornerR : J7=8 → z=0 → b=1 → c=0 → r=0 := by
    intro eight zZero bOne cZero
    exact original_frame_width_eight_r_zero t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 0 z r n0 n4 a b c n7 history rfl
      aOne zZero bOne cZero eight
  exact supplied_aone_first_port_unguarded t L J7 z r b c n7 e7 complete cornerR

theorem seven_step_pzero_aone_first_port_unguarded_forget
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : PZeroAOneUnguardedFirstPortFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 :=
  history.1

#print axioms seven_step_pzero_aone_first_port_refined
#print axioms seven_step_pzero_aone_first_port_forget
#print axioms pzero_aone_first_port_history_forget
#print axioms seven_step_pzero_aone_first_port_unguarded
#print axioms seven_step_pzero_aone_first_port_unguarded_forget

end P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort
