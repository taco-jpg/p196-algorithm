import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateRepeated
import Lean.PrivateName

/-! The same complete phase54/56/58 maps constrain the actual head11.
The generic result has no second6 or source-F alignment premise. All
following words are recovered from the supplied equalities. Native pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenSixRefined PhaseFortyThreeSevenSixReverseZero
open PhaseFortyThreeSevenSevenSameJ PhaseFortyThreeSevenSevenSixtySources
open PhaseFortyThreeSevenSevenSixtyRefined PhaseFortyThreeSevenSixZeroLeading
open PhaseFortyThreeSevenSixZeroLateHeads PhaseFortyThreeSevenSixZeroLateRepeated
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_six_eleven_phase56_factor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateRepeated
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateRepeated.phase56_three_factor))

macro "ffba_six_eleven_cut_length" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateRepeated
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateRepeated.cutWord_length))

macro "ffba_six_eleven_phase58_cut" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateRepeated
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateRepeated.phase58_seventeen_cut))

macro "ffba_six_eleven_phase59_port" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateRepeated
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateRepeated.phase59_following_port))

namespace PhaseFortyThreeSevenSixZeroLateEleven

private theorem eleven_alignment_scalar (z : Nat) (hz : z≤1) :
    11%10+(11+z)%10=2+z := by omega

private theorem eleven_chain_scalar (z p e k q : Nat)
    (hz : z≤1) (hp : p≤1) (he : e≤1)
    (hk : k=9+2*z+p) (hq : q=k%10+3+(k+e)/10)
    (hlo : 9≤q) : z=0 ∧ p=0 ∧ k=9 ∧ q=12+e := by
  have hz0 : z=0 := by omega
  have hp0 : p=0 := by omega
  have hk9 : k=9 := by omega
  exact ⟨hz0,hp0,hk9,by omega⟩

private theorem eleven_following_scalar (a w s c d p : Nat)
    (hw : w≤1) (hs : s≤1) (hp : p≤1)
    (haq : (a+w)/10=0)
    (hc : c=(a+1)%10+(a+w)%10)
    (hd : d=c%10+2+(c+s)/10)
    (hdq : (d+p)/10=0) : a≤7 := by
  have ha9 : a≤9 := by omega
  by_cases hsmall : a≤7
  · exact hsmall
  · have hcases : a=8 ∨ a=9 := by omega
    rcases hcases with rfl | rfl <;> omega

private theorem eleven_middle_scalar (z p : Nat) (hz : z≤1) (hp : p≤1) :
    (4+z+1)/10=0 ∧ (4+z+1)%10=5+z ∧
      (4+z+p)%10=4+z+p ∧ (5+z)+(4+z+p)=9+2*z+p := by
  exact ⟨by omega,by omega,by omega,by omega⟩

/-- The following word may be empty. Both the terminal coefficient and
the actual reverse-zero source outlet remain in the residual. -/
private theorem phase54_small_following_factor
    (v : Nat) (C : List Nat) (hv : v≤5) (hC : bounded C) :
    phase54Prefix (11::v::C)=
      11::(v+2)::phase54ElevenFollowingResidual v C := by
  have hr : exitCarry C.reverse 0≤1 := exit_bound C.reverse 0 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hvr : exitCarry (v::C).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (v+exitCarry C.reverse 0)/10=0
    omega
  have hwhole : exitCarry (11::v::C).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (11+exitCarry (v::C).reverse 0)/10=1
    rw [hvr] <;> decide
  have hmod : (v+1)%10=v+1 := by omega
  unfold phase54Prefix phase54ElevenFollowingResidual
  rw [hwhole,ffba_seven_six_zero_reverse_digits_cons 11 (v::C) 0,
    ffba_seven_six_zero_reverse_digits_cons v C 0]
  simp only [digits,exitCarry,hvr,hmod,List.cons_append,
    List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_assoc,Nat.add_zero]

def ElevenFollowingSources (T V B Z : List Nat) : Prop :=
  V=aligned T 0 1 ∧ phase54Prefix (11::V)=11::B ∧
  phase56Prefix (3::aligned B 1 0)=Z++[16] ∧
  ∃ (A C D X H : List Nat) (e : Nat),
    T=11::A ∧ V=2::C ∧ B=4::D ∧
    C=aligned A 1 1 ∧ D=phase54ElevenFollowingResidual 2 C ∧
    X=aligned D 0 0 ∧
    bounded A ∧ bounded C ∧ bounded D ∧ bounded X ∧ bounded H ∧
    A≠[] ∧ exitCarry A.reverse 1=0 ∧ A.headD 0≤7 ∧
    exitCarry D.reverse 0=0 ∧ aligned B 1 0=9::X ∧
    e=exitCarry X.reverse 0 ∧ e≤1 ∧ Z=8::(12+e)::H ∧
    List.zipWith (·+·) (digits X 0++[8+exitCarry X 0])
      (((9+e)%10)::(digits X.reverse 0).reverse)=H++[16]

/-- The complete phase56 equation supplies the two target cells before
terminal16. No nonempty following word or free carry is assumed. -/
theorem phase54_fiftysix_head_eleven_sources
    (T V B Z : List Nat)
    (hT : bounded T) (hV : bounded V) (hB : bounded B)
    (hI : bounded (aligned B 1 0)) (hZ : bounded Z)
    (hHead : T.headD 0=11) (hVdef : V=aligned T 0 1)
    (h54 : phase54Prefix (11::V)=11::B)
    (h56 : phase56Prefix (3::aligned B 1 0)=Z++[16])
    (hZr : exitCarry Z.tail.reverse 1=1) :
    ElevenFollowingSources T V B Z := by
  have hTne : T≠[] := by
    intro hn
    have hbad : (0 : Nat)=11 := by simpa only [hn,List.headD_nil] using hHead
    exact (by decide : (0 : Nat)≠11) hbad
  obtain ⟨n,A,hTword0⟩ := List.exists_cons_of_ne_nil hTne
  have hn : n=11 := by simpa only [hTword0,List.headD_cons] using hHead
  have hTword : T=11::A := by simpa only [hn] using hTword0
  have hA : bounded A := by
    intro x hx
    apply hT x
    rw [hTword]
    exact List.mem_cons_of_mem 11 hx
  let z := exitCarry A.reverse 1
  let v := 2+z
  let C := aligned A 1 1
  have hz : z≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hvm := eleven_alignment_scalar z hz
  have hVword : V=v::C := by
    have hstep := aligned_cons 11 A 0 1
    change aligned (11::A) 0 1=(11%10+(11+z)%10)::C at hstep
    have hsame := hVdef.trans (show aligned T 0 1=aligned (11::A) 0 1 by rw [hTword])
    exact hsame.trans (by simpa only [hvm,v] using hstep)
  have hC : bounded C := by
    intro x hx
    apply hV x
    rw [hVword]
    exact List.mem_cons_of_mem v hx
  let D := phase54ElevenFollowingResidual v C
  let b := 4+z
  have hv5 : v≤5 := by dsimp [v]; omega
  have hbexpr : v+2=b := by dsimp [v,b]; omega
  have hBword : B=b::D := by
    have hm : phase54Prefix (11::v::C)=11::B := by simpa only [hVword] using h54
    have hh := (phase54_small_following_factor v C hv5 hC).symm.trans hm
    simpa only [hbexpr,D] using (List.cons.inj hh).2.symm
  have hD : bounded D := by
    intro x hx
    apply hB x
    rw [hBword]
    exact List.mem_cons_of_mem b hx
  let p := exitCarry D.reverse 0
  let k := 9+2*z+p
  let X := aligned D 0 0
  have hp : p≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hmid := eleven_middle_scalar z p hz hp
  have hIword : aligned B 1 0=k::X := by
    rw [hBword]
    have hstep := aligned_cons b D 1 0
    change aligned (b::D) 1 0=
      ((4+z+1)%10+(4+z+p)%10)::aligned D ((4+z+1)/10) 0 at hstep
    simpa only [hmid.1,hmid.2.1,hmid.2.2.1,hmid.2.2.2,k,X] using hstep
  have hK : bounded (k::X) := by simpa only [hIword] using hI
  have hX : bounded X := fun x hx => hK x (List.mem_cons_of_mem k hx)
  let e := exitCarry X.reverse 0
  let q := k%10+3+(k+e)/10
  have he : e≤1 := exit_bound X.reverse 0 (by decide)
    (fun x hx => hX x (List.mem_reverse.mp hx))
  have hkr : exitCarry (k::X).reverse 0=(k+e)/10 := by
    rw [List.reverse_cons,exit_append]
    rfl
  let P := List.zipWith (·+·) (digits X (k/10)++[8+exitCarry X (k/10)])
    (((k+e)%10)::(digits X.reverse 0).reverse)
  have hfactor : phase56Prefix (3::k::X)=8::q::P := by
    have hh := ffba_six_eleven_phase56_factor k X hK
    change phase56Prefix (3::k::X)=
      8::(k%10+3+exitCarry (k::X).reverse 0)::
        List.zipWith (·+·) (digits X (k/10)++[8+exitCarry X (k/10)])
          (((k+exitCarry X.reverse 0)%10)::(digits X.reverse 0).reverse) at hh
    simpa only [hkr,q,P,e] using hh
  have hPpos : 1≤P.length := by
    have hh := ffba_six_eleven_cut_length X (k/10) 0
      (8+exitCarry X (k/10)) ((k+e)%10)
    change P.length=X.length+1 at hh
    rw [hh]
    exact Nat.succ_le_succ (Nat.zero_le _)
  have hm56 : phase56Prefix (3::k::X)=Z++[16] := by simpa only [hIword] using h56
  obtain ⟨H,hZword,hcut⟩ := ffba_six_late_repeated_peel_two 8 q 16 P Z hPpos
    (hfactor.symm.trans hm56)
  have hH : bounded H := by
    intro x hx
    apply hZ x
    rw [hZword]
    exact List.mem_cons_of_mem 8 (List.mem_cons_of_mem q hx)
  have hh : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hqport : (q+exitCarry H.reverse 1)/10=1 := by
    simpa only [hZword,List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hZr
  have hqlo : 9≤q := by omega
  have hchain := eleven_chain_scalar z p e k q hz hp he rfl rfl hqlo
  have hz0 : z=0 := hchain.1
  have hp0 : p=0 := hchain.2.1
  have hk9 : k=9 := hchain.2.2.1
  have hq12 : q=12+e := hchain.2.2.2
  have hAr : exitCarry A.reverse 1=0 := hz0
  have hDr : exitCarry D.reverse 0=0 := hp0
  have hAne : A≠[] := by
    intro hnA
    have hbad : (1 : Nat)=0 := by
      simpa only [hnA,List.reverse_nil,exitCarry] using hAr
    exact (by decide : (1 : Nat)≠0) hbad
  have hDactual : D=phase54ElevenFollowingResidual 2 C := by
    simp only [D,v,hz0,Nat.add_zero]
  obtain ⟨a,A0,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have hA0 : bounded A0 := by
    intro x hx
    apply hA x
    rw [hAword]
    exact List.mem_cons_of_mem a hx
  let w := exitCarry A0.reverse 1
  let c := (a+1)%10+(a+w)%10
  let N := aligned A0 ((a+1)/10) 1
  have hw : w≤1 := exit_bound A0.reverse 1 (by decide)
    (fun x hx => hA0 x (List.mem_reverse.mp hx))
  have haq : (a+w)/10=0 := by
    simpa only [hAword,List.reverse_cons,exit_append,exitCarry,w] using hAr
  have hCword : C=c::N := by
    change aligned A 1 1=c::N
    rw [hAword]
    exact aligned_cons a A0 1 1
  have hN : bounded N := by
    intro x hx
    apply hC x
    rw [hCword]
    exact List.mem_cons_of_mem c hx
  let s := exitCarry N.reverse 0
  let d := c%10+2+(c+s)/10
  let D0 := List.zipWith (·+·) (digits N (c/10)++[2+exitCarry N (c/10)])
    (((c+s)%10)::(digits N.reverse 0).reverse)
  have hs : s≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hCr : exitCarry C.reverse 0≤1 := exit_bound C.reverse 0 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hCq : exitCarry C.reverse 0=(c+s)/10 := by
    rw [hCword,List.reverse_cons,exit_append]
    rfl
  have hmod : (2+exitCarry C.reverse 0)%10=2+exitCarry C.reverse 0 := by omega
  have hDword : D=d::D0 := by
    rw [hDactual]
    unfold phase54ElevenFollowingResidual
    simp only [Nat.reduceAdd,Nat.reduceDiv,hmod]
    rw [hCq,hCword,ffba_seven_six_zero_reverse_digits_cons c N 0]
    simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
      Nat.add_zero,Nat.add_assoc,d,D0,s]
  have hD0 : bounded D0 := by
    intro x hx
    apply hD x
    rw [hDword]
    exact List.mem_cons_of_mem d hx
  have hpp : exitCarry D0.reverse 0≤1 := exit_bound D0.reverse 0 (by decide)
    (fun x hx => hD0 x (List.mem_reverse.mp hx))
  have hdq : (d+exitCarry D0.reverse 0)/10=0 := by
    simpa only [hDword,List.reverse_cons,exit_append,exitCarry] using hDr
  have ha7 := eleven_following_scalar a w s c d (exitCarry D0.reverse 0)
    hw hs hpp haq rfl rfl hdq
  have hA7 : A.headD 0≤7 := by simpa only [hAword,List.headD_cons] using ha7
  have hVtwo : V=2::C := by simpa only [v,hz0,Nat.add_zero] using hVword
  have hBfour : B=4::D := by simpa only [b,hz0,Nat.add_zero] using hBword
  have hInine : aligned B 1 0=9::X := by simpa only [hk9] using hIword
  have hZtwelve : Z=8::(12+e)::H := by simpa only [hq12] using hZword
  have hcut16 : List.zipWith (·+·) (digits X 0++[8+exitCarry X 0])
      (((9+e)%10)::(digits X.reverse 0).reverse)=H++[16] := by
    simpa only [P,hk9,Nat.reduceDiv] using hcut
  exact ⟨hVdef,h54,h56,A,C,D,X,H,e,hTword,hVtwo,hBfour,rfl,hDactual,rfl,
    hA,hC,hD,hX,hH,hAne,hAr,hA7,hDr,hInine,rfl,he,hZtwelve,hcut16⟩

/-- A generic consequence for the literal following suffix. The complete
phase54 and terminal16 equations, not only head ports, are premises. -/
theorem phase54_fiftysix_head_eleven_following
    (T V B Z : List Nat)
    (hT : bounded T) (hV : bounded V) (hB : bounded B)
    (hI : bounded (aligned B 1 0)) (hZ : bounded Z)
    (hHead : T.headD 0=11) (hVdef : V=aligned T 0 1)
    (h54 : phase54Prefix (11::V)=11::B)
    (h56 : phase56Prefix (3::aligned B 1 0)=Z++[16])
    (hZr : exitCarry Z.tail.reverse 1=1) :
    T.tail≠[] ∧ exitCarry T.tail.reverse 1=0 ∧ T.tail.headD 0≤7 := by
  obtain ⟨hVkeep,h54keep,h56keep,A,C,D,X,H,e,hTword,hVword,hBword,
    hCdef,hDdef,hXdef,hA,hC,hD,hX,hH,hAne,hAr,hA7,hDr,hIword,hedef,he,hZword,hcut⟩ :=
    phase54_fiftysix_head_eleven_sources T V B Z hT hV hB hI hZ
      hHead hVdef h54 h56 hZr
  simpa only [hTword,List.tail_cons] using (show A≠[] ∧
    exitCarry A.reverse 1=0 ∧ A.headD 0≤7 from ⟨hAne,hAr,hA7⟩)

private theorem eleven_phase58_scalar (e h u : Nat)
    (he : e≤1) (hh : h≤1) (hu : u≤1) :
    (12+e)/10=1 ∧ (12+e+h)/10=1 ∧
    (12+e)%10=2+e ∧ (12+e+h)%10=2+e+h ∧
    (2+e)+(2+e+h)=4+2*e+h ∧
    (4+2*e+h+u)/10=0 ∧ (4+2*e+h+1)/10=0 ∧
    (4+2*e+h+1)%10+7=12+2*e+h ∧
    (4+2*e+h+u)%10=4+2*e+h+u := by
  exact ⟨by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega⟩

def ElevenFiftyEightSources (T V B Z W R : List Nat) : Prop :=
  ElevenFollowingSources T V B Z ∧ W=aligned Z 0 1 ∧
  phase58Prefix W=R++[10] ∧
  ∃ (H E K : List Nat) (e h : Nat),
    bounded H ∧ bounded E ∧ bounded K ∧ e≤1 ∧ h≤1 ∧
    Z=8::(12+e)::H ∧ h=exitCarry H.reverse 1 ∧ E=aligned H 1 1 ∧
    W=17::(4+2*e+h)::E ∧ R=14::(12+2*e+h)::K ∧
    List.zipWith (·+·) (digits E 0++[4+exitCarry E 0])
      ((4+2*e+h+exitCarry E.reverse 1)::(digits E.reverse 1).reverse)=K++[10]

/-- The complete phase58 continuation is attached to the identical H.
The terminal10 equation keeps its actual low0/high1 inlets and variable pad. -/
theorem phase54_fiftyeight_head_eleven_sources
    (T V B Z W R : List Nat)
    (hT : bounded T) (hV : bounded V) (hB : bounded B)
    (hI : bounded (aligned B 1 0)) (hZ : bounded Z)
    (hW : bounded W) (hR : bounded R)
    (hHead : T.headD 0=11) (hVdef : V=aligned T 0 1)
    (h54 : phase54Prefix (11::V)=11::B)
    (h56 : phase56Prefix (3::aligned B 1 0)=Z++[16])
    (hZr : exitCarry Z.tail.reverse 1=1) (hWdef : W=aligned Z 0 1)
    (h58 : phase58Prefix W=R++[10]) (hRr : exitCarry R.tail.reverse 1=1) :
    ElevenFiftyEightSources T V B Z W R := by
  have hkeep := phase54_fiftysix_head_eleven_sources T V B Z hT hV hB hI hZ
    hHead hVdef h54 h56 hZr
  have hkeepFull := hkeep
  obtain ⟨hVkeep,h54keep,h56keep,A,C,D,X,H,e,hTword,hVword,hBword,
    hCdef,hDdef,hXdef,hA,hC,hD,hX,hH,hAne,hAr,hA7,hDr,hIword,hedef,he,hZword,hcut⟩ := hkeep
  let h := exitCarry H.reverse 1
  let E := aligned H 1 1
  let b := 4+2*e+h
  have hh : h≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hscalar := eleven_phase58_scalar e h 0 he hh (by decide)
  have hQr : exitCarry ((12+e)::H).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,h] using hscalar.2.1
  have hWword : W=17::b::E := by
    have hstep := aligned_cons (12+e) H 0 1
    change aligned ((12+e)::H) 0 1=
      ((12+e)%10+(12+e+h)%10)::aligned H ((12+e)/10) 1 at hstep
    have hfollowing : aligned ((12+e)::H) 0 1=b::E := by
      simpa only [hscalar.1,hscalar.2.2.1,hscalar.2.2.2.1,
        hscalar.2.2.2.2.1,b,E] using hstep
    have hfirst : aligned Z 0 1=17::aligned ((12+e)::H) 0 1 := by
      rw [hZword]
      simpa only [hQr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using
        (aligned_cons 8 ((12+e)::H) 0 1)
    have hsame := hWdef.trans hfirst
    simpa only [hfollowing] using hsame
  have hbE : bounded (b::E) := by
    intro x hx
    apply hW x
    rw [hWword]
    exact List.mem_cons_of_mem 17 hx
  have hE : bounded E := fun x hx => hbE x (List.mem_cons_of_mem b hx)
  have hu : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hvalues := eleven_phase58_scalar e h (exitCarry E.reverse 1) he hh hu
  have hbr : exitCarry (b::E).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,b] using hvalues.2.2.2.2.2.1
  have h58actual : phase58Prefix (17::b::E)=R++[10] := by
    simpa only [hWword] using h58
  obtain ⟨K,hRword,hK,hcut58,hport⟩ := ffba_six_eleven_phase58_cut b E R hbE hR
    h58actual hRr
  have hRnew : R=14::(12+2*e+h)::K := by
    simpa only [hbr,Nat.add_zero,b,hvalues.2.2.2.2.2.2.2.1] using hRword
  have hcutnew : List.zipWith (·+·) (digits E 0++[4+exitCarry E 0])
      ((4+2*e+h+exitCarry E.reverse 1)::(digits E.reverse 1).reverse)=K++[10] := by
    change List.zipWith (·+·) (digits E ((b+1)/10)++[4+exitCarry E ((b+1)/10)])
      (((b+exitCarry E.reverse 1)%10)::(digits E.reverse 1).reverse)=K++[10] at hcut58
    simpa only [b,hvalues.2.2.2.2.2.2.1,hvalues.2.2.2.2.2.2.2.2] using hcut58
  exact ⟨hkeepFull,hWdef,h58,H,E,K,e,h,hH,hE,hK,he,hh,hZword,rfl,rfl,
    hWword,hRnew,hcutnew⟩

def ElevenActualTrace (Q : Nat → List Nat) : Prop :=
  ∃ V B : List Nat, ElevenFiftyEightSources ((Q 53).tail.tail) V B
    (Q 57) (Q 58) (Q 59)

/-- The generic physical adapter retains all three complete producers.
The phase50 and phase52 maps remain in the unchanged Sixty trace. -/
theorem three_sixty_head_eleven_sources
    (Q : Nat → List Nat) (hSixty : ThreeSixtySourceTrace Q)
    (hUniform : FiftySixSixtyTrace Q) (hRows : FiftySixSixtyHeadRows Q)
    (hFive : (Q 53).tail.headD 0=5)
    (hEleven : (Q 53).tail.tail.headD 0=11) :
    (ThreeSixtySourceTrace Q ∧ FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q) ∧
    ElevenActualTrace Q ∧ (Q 53).tail.tail.tail≠[] ∧
    exitCarry (Q 53).tail.tail.tail.reverse 1=0 ∧
    (Q 53).tail.tail.tail.headD 0≤7 := by
  have hSixtyFull := hSixty
  have hUniformFull := hUniform
  obtain ⟨z,s,t,q,a,d,R0,X0,J0,Y0,S0,T,V,B,
    h49,h50,h51,h52,h53,hST,h54word,h55,h56word,
    hR0,hX0,hJ0,hY0,hS0,hT,hTne,hV,hB,hBne,
    ht,hq,hS0r,hTf,hBf,hVdef,ha,hd,hMap54,hBlen,
    hMap50,hMap52,hRows60,hRows52,hRows50⟩ := hSixty
  have hs : s=5 := by simpa only [h53,hST,List.tail_cons,List.headD_cons] using hFive
  have hTactual : (Q 53).tail.tail=T := by simp only [h53,hST,List.tail_cons]
  have hHead : T.headD 0=11 := by simpa only [hTactual] using hEleven
  have hselected := ffba_six_late_repeated_five_row s t q a d hRows60 hs
  have h54actual : phase54Prefix (11::V)=11::B := by
    simpa only [hselected.2.2.1] using hMap54
  have h56actual : Q 56=3::aligned B 1 0 := by
    simpa only [hselected.2.2.2] using h56word
  obtain ⟨hEdges,h56b,h57b,h58b,h59b,h60b,h61b,
    hMap56,h57f,h57r,h58def,hMap58,h59f,h59r,h60def,hMap60⟩ := hUniform
  have hI : bounded (aligned B 1 0) := by
    intro x hx
    apply h56b x
    rw [h56actual]
    exact List.mem_cons_of_mem 3 hx
  have h56map : phase56Prefix (3::aligned B 1 0)=Q 57++[16] := by
    simpa only [h56actual] using hMap56
  have h56head : (Q 56).headD 0=3 := by simp only [h56actual,List.headD_cons]
  have h57port := ffba_six_late_repeated_phase56_port Q hRows h56head
  have h59port := ffba_six_eleven_phase59_port Q hRows
  have hfull := phase54_fiftyeight_head_eleven_sources T V B (Q 57) (Q 58) (Q 59)
    hT hV hB hI h57b h58b h59b hHead hVdef h54actual h56map
    h57port h58def hMap58 h59port
  have hfollowing := phase54_fiftysix_head_eleven_following T V B (Q 57)
    hT hV hB hI h57b hHead hVdef h54actual h56map h57port
  have hTrace : ElevenActualTrace Q := by
    refine ⟨V,B,?_⟩
    simpa only [hTactual] using hfull
  exact ⟨⟨hSixtyFull,hUniformFull,hRows⟩,hTrace,
    by simpa only [hTactual] using hfollowing.1,
    by simpa only [hTactual] using hfollowing.2.1,
    by simpa only [hTactual] using hfollowing.2.2⟩

def SevenSixZeroLateElevenFacts (Q : Nat → List Nat) : Prop :=
  (Q 53).tail.tail.headD 0=11 →
    ElevenActualTrace Q ∧ (Q 53).tail.tail.tail≠[] ∧
    exitCarry (Q 53).tail.tail.tail.reverse 1=0 ∧
    (Q 53).tail.tail.tail.headD 0≤7

/-- Preserve the complete previous generic result before the new head11
conditional. The same Q53 suffix is used by the shared late adapter. -/
theorem seven_six_zero_late_eleven
    (Q : Nat → List Nat) (hLeading : SevenSixZeroLeadingTrace Q)
    (hSixty : ThreeSixtySourceTrace Q) (hUniform : FiftySixSixtyTrace Q)
    (hHeadRows : FiftySixSixtyHeadRows Q) :
    ((SevenSixZeroLeadingTrace Q ∧ ThreeSixtySourceTrace Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧
      SevenSixZeroLateHeadFacts Q) ∧ SevenSixZeroLateRepeatedFacts Q) ∧
      SevenSixZeroLateElevenFacts Q := by
  have hkeep := seven_six_zero_late_repeated Q hLeading hSixty hUniform hHeadRows
  have hFive : (Q 53).tail.headD 0=5 := by
    obtain ⟨L,M,P,A,K,D,R,E,U,F,T,h43,h44,h45,h46,h47,h48,h49,
      h50,h51,h52,h53,_⟩ := hLeading
    simp only [h53,List.tail_cons,List.headD_cons]
  refine ⟨hkeep,?_⟩
  intro hEleven
  exact (three_sixty_head_eleven_sources Q hSixty hUniform hHeadRows hFive hEleven).2




theorem returning_phase43_seven_six_zero_late_eleven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    (
(
    (
    (((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q) ∧
      SevenSixZeroLeadingTrace Q
    ) ∧ SevenSixZeroLateHeadFacts Q
    ) ∧ SevenSixZeroLateRepeatedFacts Q
    ) ∧ SevenSixZeroLateElevenFacts Q := by
  have hkeep := returning_phase43_seven_six_zero_late_repeated Q h hsix hp hk7 h6
  have hprior := hkeep.1.1
  have hUniform := hprior.1.1.1.2
  have hnew := seven_six_zero_late_eleven Q hprior.2 hprior.1.1.2.2.2
    hUniform.2.1 hUniform.2.2.1
  exact ⟨hkeep,hnew.2⟩

theorem returning_phase12_two_second9_seven_six_zero_late_eleven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    (
(
    (
    (((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q) ∧
      SevenSixZeroLeadingTrace Q
    ) ∧ SevenSixZeroLateHeadFacts Q
    ) ∧ SevenSixZeroLateRepeatedFacts Q
    ) ∧ SevenSixZeroLateElevenFacts Q := by
  have hkeep := returning_phase12_two_second9_seven_six_zero_late_repeated Q h P hrow12 h9 hk7 h6
  have hprior := hkeep.1.1
  have hUniform := hprior.1.1.1.2
  have hnew := seven_six_zero_late_eleven Q hprior.2 hprior.1.1.2.2.2
    hUniform.2.1 hUniform.2.2.1
  exact ⟨hkeep,hnew.2⟩

#print axioms phase54_fiftysix_head_eleven_sources
#print axioms phase54_fiftysix_head_eleven_following
#print axioms phase54_fiftyeight_head_eleven_sources
#print axioms three_sixty_head_eleven_sources
#print axioms seven_six_zero_late_eleven
#print axioms returning_phase43_seven_six_zero_late_eleven
#print axioms returning_phase12_two_second9_seven_six_zero_late_eleven
end PhaseFortyThreeSevenSixZeroLateEleven
end UniformCapLeftTailDynamics
