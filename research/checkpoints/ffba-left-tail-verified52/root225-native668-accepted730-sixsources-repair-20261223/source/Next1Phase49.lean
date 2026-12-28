import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyTwoFortyFiveSevenOneFollowing
import Lean.PrivateName

/-! The SAME next1 ten arm through the complete phase46 and phase48
residuals. No new source classifier is used. The actual Q45 suffix
determines every carry below, and the complete prior physical return
remains first. All terminal14/10/4 equations remain in the inherited
SevenContinuationTrace; the new phase48 residual retains terminal4.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenLaterSources
open PhaseFortyTwoFortyFiveSevenOneFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Reuse the complete parent cut, including its arbitrary residual
length. No new cut proof or short-tail assumption is introduced. -/
macro "ffba_next1_fortynine_terminal_cut" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyTwoFortyFiveSevenOneFollowing
    `UniformCapLeftTailDynamics.PhaseFortyTwoFortyFiveSevenOneFollowing.terminal_prefix_cut))

namespace PhaseFortyFiveFortyNineSevenOneFollowing

def sevenOnePhase46Inner (J : List Nat) (k s : Nat) : List Nat :=
  paddedScan J 0 1 ((k+s)%10) 4

def sevenOnePhase48Inner (D : List Nat) (t e : Nat) : List Nat :=
  paddedScan D 1 0 ((t+e)%10) 2

/-- This uses the actual reflected port of S, including the case S=[].
The physical caller supplies its stronger existing nonempty fact. -/
theorem seven_one_five_thirteen_four_aligned
    (S : List Nat) (w : Nat) (hS : bounded S) (hw : w≤4) :
    N152CarrySeparation.NeutralRunInverse.aligned (5::13::4::w::S) 0 1 =
      11::6::9::(2*w+exitCarry S.reverse 1)::
        N152CarrySeparation.NeutralRunInverse.aligned S 0 1 := by
  have hp : exitCarry S.reverse 1≤1 :=
    exit_bound S.reverse 1 (by decide)
      (fun x hx => hS x (List.mem_reverse.mp hx))
  have hwd : w/10=0 := Nat.div_eq_of_lt (by omega)
  have hwm : w%10=w := Nat.mod_eq_of_lt (by omega)
  have hwpm : (w+exitCarry S.reverse 1)%10=w+exitCarry S.reverse 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hwrd : (w+exitCarry S.reverse 1)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hWr : exitCarry (w::S).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hwrd
  have hcell :
      N152CarrySeparation.NeutralRunInverse.aligned (w::S) 0 1 =
        (2*w+exitCarry S.reverse 1)::
          N152CarrySeparation.NeutralRunInverse.aligned S 0 1 := by
    rw [N152CarrySeparation.NeutralRunInverse.aligned_cons]
    have hsum : w+(w+exitCarry S.reverse 1)=2*w+exitCarry S.reverse 1 := by omega
    simp only [Nat.add_zero,hwm,hwpm,hwd,hsum]
  change N152CarrySeparation.NeutralRunInverse.aligned
      ([5,13,4]++(w::S)) 0 1=_
  rw [N152CarrySeparation.NeutralRunInverse.aligned_append,hWr]
  change 11::6::9::
      N152CarrySeparation.NeutralRunInverse.aligned (w::S) 0 1=_
  rw [hcell]

/-- This is the existing complete sevenPhase46Residual with four
literal prefix cells peeled. The final padded word J is retained. -/
theorem phase46_seven_one_full_factor
    (J : List Nat) (k f : Nat) (hJ : bounded J) (hk : k≤9)
    (hfdef : f=(k+exitCarry J.reverse 1)/10) :
    sevenPhase46Residual (11::6::9::k::J) 1 0 =
      11::8::(15+f)::(k+(9+f)%10)::
        sevenOnePhase46Inner J k (exitCarry J.reverse 1) := by
  have hs : exitCarry J.reverse 1≤1 :=
    exit_bound J.reverse 1 (by decide)
      (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hf : f≤1 := by omega
  have hdiv : (k+exitCarry J.reverse 1)/10=f := hfdef.symm
  have hkd : k/10=0 := Nat.div_eq_of_lt (by omega)
  have hkm : k%10=k := Nat.mod_eq_of_lt (by omega)
  have h9d : (9+f)/10=f := by omega
  have h6d : (6+f)/10=0 := Nat.div_eq_of_lt (by omega)
  have h6m : (6+f)%10=6+f := Nat.mod_eq_of_lt (by omega)
  have hthird : 9+(6+f)=15+f := by omega
  change paddedScan (11::6::9::k::J) 1 1
      (8+exitCarry (11::6::9::k::J).reverse 1) 4 =
    11::8::(15+f)::(k+(9+f)%10)::
      paddedScan J 0 1 ((k+exitCarry J.reverse 1)%10) 4
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
    hdiv,h9d,h6d,h6m,hkd,hkm,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,hthird]

/-- Only the two established carry bits enter this prefix identity.
B is the SAME remaining phase47 word. -/
theorem phase47_seven_one_twelve_aligned
    (B : List Nat) (f : Nat) (hB : bounded B) (hf : f≤1) :
    N152CarrySeparation.NeutralRunInverse.aligned
        (16::11::8::(15+f)::B) 1 1 =
      14::3::18::(10+2*f+exitCarry B.reverse 1)::
        N152CarrySeparation.NeutralRunInverse.aligned B 1 1 := by
  have hd : exitCarry B.reverse 1≤1 :=
    exit_bound B.reverse 1 (by decide)
      (fun x hx => hB x (List.mem_reverse.mp hx))
  change N152CarrySeparation.NeutralRunInverse.aligned
      ([16,11,8,15+f]++B) 1 1=_
  rw [N152CarrySeparation.NeutralRunInverse.aligned_append]
  have hfCases : f=0 ∨ f=1 := by omega
  have hdCases : exitCarry B.reverse 1=0 ∨ exitCarry B.reverse 1=1 := by omega
  rcases hfCases with rfl | rfl
  all_goals
    rcases hdCases with hD | hD
    all_goals
      rw [hD]
      rfl

/-- The full terminal4 residual exposes actual cells8,12,t. In
particular the terminal4 cannot supply any of those genuine cells. -/
theorem phase48_seven_one_twelve_factor
    (D : List Nat) (t : Nat) (hD : bounded D)
    (htlo : 10≤t) (hthi : t≤13) :
    sevenPhase48Residual (3::18::t::D) 14 =
      8::12::t::sevenOnePhase48Inner D t (exitCarry D.reverse 0) := by
  have he : exitCarry D.reverse 0≤1 :=
    exit_bound D.reverse 0 (by decide)
      (fun x hx => hD x (List.mem_reverse.mp hx))
  have htd : (t+1)/10=1 := by omega
  have htr : (t+exitCarry D.reverse 0)/10=1 := by omega
  have htm : (t+1)%10+9=t := by omega
  change paddedScan (3::18::t::D) 1 0
      ((14+exitCarry (3::18::t::D).reverse 0)%10) 2 =
    8::12::t::paddedScan D 1 0 ((t+exitCarry D.reverse 0)%10) 2
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
    htr,htd,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,htm]

private theorem small_phase46_carry
    (w p s : Nat) (hw : w≤4) (hp : p≤1) (hs : s≤1) :
    (2*w+p+s)/10≤1 ∧
      ((2*w+p+s)/10=1 → w=4 ∧ p=1 ∧ s=1) := by
  constructor
  · omega
  · intro hf
    constructor
    · omega
    · constructor <;> omega

private theorem small_phase48_cell
    (f d : Nat) (hf : f≤1) (hd : d≤1) :
    10≤10+2*f+d ∧ 10+2*f+d≤13 ∧ (10+2*f+d+1)/10=1 := by
  constructor
  · omega
  · constructor <;> omega

abbrev SevenOneFortyNineWords (Q : Nat → List Nat) : Prop :=
  ∃ (S J P B D F : List Nat) (w p k s f d t e : Nat),
    bounded S ∧ S ≠ [] ∧ exitCarry S 0=1 ∧ w≤4 ∧
    p=exitCarry S.reverse 1 ∧ p≤1 ∧
    J=N152CarrySeparation.NeutralRunInverse.aligned S 0 1 ∧
    bounded J ∧ J ≠ [] ∧ J.length=S.length ∧
    k=2*w+p ∧ k≤9 ∧ s=exitCarry J.reverse 1 ∧ s≤1 ∧
    f=(k+s)/10 ∧ f≤1 ∧ (f=1 → w=4 ∧ p=1 ∧ s=1) ∧
    P=sevenOnePhase46Inner J k s ∧ bounded P ∧ P ≠ [] ∧
    P.length=J.length+1 ∧
    B=(k+(9+f)%10)::P ∧ bounded B ∧ B ≠ [] ∧
    d=exitCarry B.reverse 1 ∧ d≤1 ∧
    D=N152CarrySeparation.NeutralRunInverse.aligned B 1 1 ∧
    bounded D ∧ D ≠ [] ∧ D.length=B.length ∧
    t=10+2*f+d ∧ 10≤t ∧ t≤13 ∧
    e=exitCarry D.reverse 0 ∧ e≤1 ∧
    bounded F ∧ F ≠ [] ∧ F.length=D.length ∧ exitCarry F 1=0 ∧
    Q 45=8::9::5::13::4::w::S ∧
    Q 46=(18::11::6::9::k::J)++[14] ∧
    Q 47=16::11::8::(15+f)::(k+(9+f)%10)::P ∧
    Q 48=14::3::18::t::D ∧ Q 49=7::8::12::t::F ∧
    sevenOnePhase48Inner D t e=F++[4]

/-- The same actual Q45 suffix is joined to the accepted phase46/48
witnesses. Both complete input traces are retained. The head7 premise
below is already part of the full physical parent used by the wrapper. -/
theorem seven_one_fortyfive_fortynine_words
    (Q : Nat → List Nat) (W : List Nat)
    (hCurrent : SevenOneFortyFiveFollowingBounds Q W)
    (hSeven : SevenContinuationTrace Q)
    (h7 : (Q 49).headD 0=7)
    (hTen : (Q 37).tail.tail.tail.tail.tail.headD 0=10) :
    SevenOneFortyFiveFollowingBounds Q W ∧
      SevenContinuationTrace Q ∧ SevenOneFortyNineWords Q := by
  have hCurrentSaved := hCurrent
  have hSevenSaved := hSeven
  obtain ⟨C,H,R,T,S,r,q,z,w,hC,hCne,hCf,hrdef,hr,hHdef,hH,hHne,hHlen,
    h42word,h43word,hR,hRne,hRf,h42Residual,hRlen,hqdef,hq,hTdef,hT,hTne,
    hTlen,h44word,hzdef,hz,h45word,hS,hSne,h44Residual,hTail,hSlen,hw,
    hwUpper,hCellRows,h45six⟩ := hCurrent.2 hTen
  have hActual : SevenActualTrace Q := hSeven.2.2.2.2.2.2.2
  obtain ⟨L,U,W0,V,c,h43old,hL,hLne,hcdef,hc,h44old,h45old,hU,hUne,
    hUf,hUr,hUshape,hW0,hW0ne,hW0f,hW0r,hW0port,hVdef,hV,
    h46word,h46map,h47map,h48aligned,h48map,hFollowing,hPhase46,hPhase48,
    hRows⟩ := hActual.2.2.2.2
  have hUword : U=9::5::13::4::w::S :=
    (List.cons.inj (h45old.symm.trans h45word)).2
  have hcSum : 8+c=9 := by
    simpa only [List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) (hUshape.symm.trans hUword)
  have hcOne : c=1 := Nat.add_left_cancel hcSum
  have hWword : W0=5::13::4::w::S := by
    have he := hUshape.symm.trans hUword
    rw [hcOne] at he
    exact (List.cons.inj he).2
  have hWreverse : exitCarry W0.reverse 1=0 := hW0port hcOne
  have hwd : w/10=0 := Nat.div_eq_of_lt
    (Nat.lt_of_le_of_lt hwUpper (by decide : (4:Nat)<10))
  have hSf : exitCarry S 0=1 := by
    simpa only [hUword,exitCarry,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,hwd]
      using hUf
  let p := exitCarry S.reverse 1
  have hp : p≤1 :=
    exit_bound S.reverse 1 (by decide)
      (fun x hx => hS x (List.mem_reverse.mp hx))
  let J := N152CarrySeparation.NeutralRunInverse.aligned S 0 1
  let k := 2*w+p
  have hk : k≤9 := Nat.add_le_add (Nat.mul_le_mul_left 2 hwUpper) hp
  have h46selected : SevenPhase46Sources W0 V (Q 47) 1 0 := by
    simpa only [hcOne,hWreverse] using hPhase46
  obtain ⟨N,Z,hNdef,hN,hNne,hNlen,hVshape,h47shape,hZdef,hZ,hZtwo,hZlen,
    hZf⟩ := h46selected
  have hNword : N=11::6::9::k::J := by
    rw [hNdef,hWword]
    simpa only [k,p,J] using seven_one_five_thirteen_four_aligned S w hS hwUpper
  have hJ : bounded J := by
    intro x hx
    apply hN x
    rw [hNword]
    exact List.mem_cons_of_mem 11 (List.mem_cons_of_mem 6
      (List.mem_cons_of_mem 9 (List.mem_cons_of_mem k hx)))
  have hJlen : J.length=S.length := aligned_length S 0 1
  have hJne : J ≠ [] := by
    intro hn
    apply hSne
    apply List.length_eq_zero.mp
    exact hJlen.symm.trans (congrArg List.length hn)
  let s := exitCarry J.reverse 1
  have hs : s≤1 :=
    exit_bound J.reverse 1 (by decide)
      (fun x hx => hJ x (List.mem_reverse.mp hx))
  let f := (k+s)/10
  have hsmall := small_phase46_carry w p s hwUpper hp hs
  have hf : f≤1 := hsmall.1
  have hfOne : f=1 → w=4 ∧ p=1 ∧ s=1 := hsmall.2
  let P := sevenOnePhase46Inner J k s
  have hZword : Z=11::8::(15+f)::(k+(9+f)%10)::P := by
    rw [hZdef,hNword]
    simpa only [s,P] using phase46_seven_one_full_factor J k f hJ hk rfl
  have hP : bounded P := by
    intro x hx
    apply hZ x
    rw [hZword]
    exact List.mem_cons_of_mem 11 (List.mem_cons_of_mem 8
      (List.mem_cons_of_mem (15+f) (List.mem_cons_of_mem (k+(9+f)%10) hx)))
  have hPlen : P.length=J.length+1 := padded_scan_length J 0 1 ((k+s)%10) 4
  have hPne : P ≠ [] := by
    intro hn
    exact Nat.succ_ne_zero J.length
      (hPlen.symm.trans (congrArg List.length hn))
  let B := (k+(9+f)%10)::P
  have hB : bounded B := by
    intro x hx
    apply hZ x
    rw [hZword]
    exact List.mem_cons_of_mem 11 (List.mem_cons_of_mem 8
      (List.mem_cons_of_mem (15+f) hx))
  have hBne : B ≠ [] := by
    intro hn
    cases hn
  let d := exitCarry B.reverse 1
  have hd : d≤1 :=
    exit_bound B.reverse 1 (by decide)
      (fun x hx => hB x (List.mem_reverse.mp hx))
  let D := N152CarrySeparation.NeutralRunInverse.aligned B 1 1
  let t := 10+2*f+d
  have ht := small_phase48_cell f d hf hd
  have h46new : Q 46=(18::11::6::9::k::J)++[14] := by
    simpa only [hVshape,hNword,Nat.reduceMul,Nat.reduceAdd] using h46word
  have h47new : Q 47=16::11::8::(15+f)::(k+(9+f)%10)::P := by
    simpa only [hZword,Nat.reduceMul,Nat.reduceAdd] using h47shape
  have h47B : Q 47=16::11::8::(15+f)::B := h47new
  have h48new : Q 48=14::3::18::t::D := by
    rw [h48aligned,h47B]
    simpa only [t,d,D] using phase47_seven_one_twelve_aligned B f hB hf
  have h48selected : SevenPhase48Sources (Q 47).tail (Q 48) (Q 49) 1 0 := by
    simpa only [hcOne,hWreverse] using hPhase48
  obtain ⟨hDword,hFull48,beta,b,z0,Y,H49,hbetadef,hbeta,hbdef,hblo,hbhi,
    hYdef,hY,hYlen,h48old,h49old,hH49,hHtwo,hH49len,hHf,hHr,hResidual,
    hLaterRows⟩ := h48selected
  have hb14 : b=14 := (List.cons.inj (h48old.symm.trans h48new)).1
  have hYword : Y=3::18::t::D := (List.cons.inj (h48old.symm.trans h48new)).2
  have hD : bounded D := by
    intro x hx
    apply hY x
    rw [hYword]
    exact List.mem_cons_of_mem 3
      (List.mem_cons_of_mem 18 (List.mem_cons_of_mem t hx))
  have hDlen : D.length=B.length := aligned_length B 1 1
  have hDne : D ≠ [] := by
    intro hn
    apply hBne
    apply List.length_eq_zero.mp
    exact hDlen.symm.trans (congrArg List.length hn)
  let e := exitCarry D.reverse 0
  have he : e≤1 :=
    exit_bound D.reverse 0 (by decide)
      (fun x hx => hD x (List.mem_reverse.mp hx))
  have h48tail : sevenPhase48Residual (3::18::t::D) 14=H49++[4] := by
    simpa only [hYword,hb14] using hResidual
  have hFactor := phase48_seven_one_twelve_factor D t hD ht.1 ht.2.1
  have hInnerPos : 1≤(sevenOnePhase48Inner D t e).length := by
    simpa only [sevenOnePhase48Inner,padded_scan_length] using
      Nat.succ_le_succ (Nat.zero_le D.length)
  obtain ⟨F,hHword,hInner⟩ :=
    ffba_next1_fortynine_terminal_cut [8,12,t]
      (sevenOnePhase48Inner D t e) H49 4 hInnerPos
      (hFactor.symm.trans h48tail)
  have hzSeven : z0=7 := by
    simpa only [h49old,List.headD_cons] using h7
  have h49new : Q 49=7::8::12::t::F := by
    simpa only [hzSeven,hHword,List.cons_append,List.nil_append] using h49old
  have hF : bounded F := by
    intro x hx
    apply hH49 x
    rw [hHword]
    exact List.mem_cons_of_mem 8
      (List.mem_cons_of_mem 12 (List.mem_cons_of_mem t hx))
  have hFlen : F.length=D.length := by
    have hl : D.length+1=F.length+1 := by
      simpa only [sevenOnePhase48Inner,padded_scan_length,List.length_append,
        List.length_cons,List.length_nil,Nat.reduceAdd] using
        congrArg List.length hInner
    exact Nat.succ.inj hl.symm
  have hFne : F ≠ [] := by
    intro hn
    apply hDne
    apply List.length_eq_zero.mp
    exact hFlen.symm.trans (congrArg List.length hn)
  have htdiv : (t+1)/10=1 := ht.2.2
  have hFforward : exitCarry F 1=0 := by
    simpa only [hHword,List.cons_append,List.nil_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv,htdiv] using hHf
  refine ⟨hCurrentSaved,hSevenSaved,?_⟩
  exact ⟨S,J,P,B,D,F,w,p,k,s,f,d,t,e,hS,hSne,hSf,hwUpper,rfl,hp,
    rfl,hJ,hJne,hJlen,rfl,hk,rfl,hs,rfl,hf,hfOne,rfl,hP,hPne,hPlen,
    rfl,hB,hBne,rfl,hd,rfl,hD,hDne,hDlen,rfl,ht.1,ht.2.1,rfl,he,
    hF,hFne,hFlen,hFforward,h45word,h46new,h47new,h48new,h49new,hInner⟩

/-- The complete prior physical return is first. The ten-arm condition
is internal and unchanged; there is no new caller premise. -/
theorem returning_phase39_seven_one_following_fortynine_words
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
    (SevenOneFortyFiveFollowingBounds Q W ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenContinuationTrace Q ∧
        (Q 47).headD 0=16 ∧ (Q 48).headD 0=14 ∧
        (Q 49).headD 0=7 ∧ exitCarry (Q 49).tail.reverse 0=0)) ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenOneFortyNineWords Q) := by
  have hParent :=
    returning_phase39_seven_one_following_late_seven Q h W hPrefix
  refine ⟨hParent,?_⟩
  intro hTen
  have hLate := hParent.2 hTen
  exact (seven_one_fortyfive_fortynine_words Q W hParent.1
    hLate.1 hLate.2.2.2.1 hTen).2.2

#print axioms seven_one_five_thirteen_four_aligned
#print axioms phase46_seven_one_full_factor
#print axioms phase47_seven_one_twelve_aligned
#print axioms phase48_seven_one_twelve_factor
#print axioms seven_one_fortyfive_fortynine_words
#print axioms returning_phase39_seven_one_following_fortynine_words

end PhaseFortyFiveFortyNineSevenOneFollowing
end UniformCapLeftTailDynamics
