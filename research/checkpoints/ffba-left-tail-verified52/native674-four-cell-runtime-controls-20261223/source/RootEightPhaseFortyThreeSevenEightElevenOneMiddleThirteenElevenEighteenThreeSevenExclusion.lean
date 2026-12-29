import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeBoundaryHeads

/-! The actual phase38 prefix excludes sixth7 in the u3 Forward row.
Every carry and residual uses the same Q suffix. The complete Boundary
producer and both whole physical parents are retained.
Source-only; independent peer review and native verification are pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen

open PhaseFortyThreeSevenEightElevenOneThirteen

open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows

open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneMiddlePreimages

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleActual
open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
open PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleRemaining
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing


open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFourteenExclusion
open PhaseFortyThreeSevenPhaseFortySources PhaseFortyThreeSevenSevenNoEight
open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenEightSixteenTenSeventeen
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseThirtyEightFortyPrefix PhaseFortyThreeSevenSevenPreimages

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
open PhaseThirtyNinePrefixFilters PhaseThirtyEightZeroScanReverseObstruction
open PhaseEightSixteenPrefix

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPhase44ZeroHeads

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPhase42HeadResidues

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeHeads

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeForwardHeads
open ShiftedNinePadTwo

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeBoundaryHeads


private theorem scan_three_source (a r : Nat)
    (ha : a≤18) (hr : r≤1)
    (hq : (a+r)/10=1) (hm : a%10=3) :
    a=13 ∧ (13+r)%10=3+r := by
  constructor <;> omega

private theorem scan_next_state (r : Nat) : (3+r)+1=4+r := by
  omega

private theorem forward_seven_ports (s q r e p : Nat)
    (hs : s≤1) (hq : q≤1) (hr : r=1+s)
    (he : e=2*r+q) (hp : p=e+2) (hseven : p=7) :
    s=1 ∧ q=1 := by
  constructor <;> omega

private theorem phase42_one_one_head (c v k w : Nat)
    (hc : c≤18) (hv : v≤1) (hw : w≤1)
    (hsource : (c+v)/10=1)
    (hhead : k=(c+1)%10) (htarget : (k+w)/10=1) :
    c=18 := by
  omega

private theorem aligned_eighteen_head (d z : Nat)
    (hz : z≤1) (hzero : (d+z)/10=0)
    (hhead : (d+1)%10+(d+z)%10=18) :
    d=8 ∧ z=1 := by
  constructor <;> omega

private theorem eleven_carry_arithmetic (u : Nat) (hu : u≤1) :
    (11+u)/10=1 ∧ (11+u)%10=1+u := by
  constructor <;> omega

private theorem phase40_eight_head (g a u : Nat)
    (hg : g≤18) (ha : a≤1) (hu : u≤1)
    (hquot : u=(g+a)/10)
    (hhead : 8=(g+1)%10+(1+u)) :
    g=6 ∨ g=15 := by
  have huCases : u=0 ∨ u=1 := by omega
  rcases huCases with hu0 | hu1
  · left
    omega
  · right
    omega

private theorem aligned_six_fifteen_head (b t g : Nat)
    (hb : b≤18) (ht : t≤1) (hquot : (b+t)/10=1)
    (hhead : g=b%10+(b+t)%10) (hset : g=6 ∨ g=15) :
    (b=13 ∧ t=0) ∨ (b=17 ∧ t=1) := by
  rcases hset with h6 | h15
  · left
    constructor <;> omega
  · right
    constructor <;> omega

private theorem eleven_upper_contradiction (b : Nat)
    (hu : b≤11) (hrows : b=13 ∨ b=17) : False := by
  omega

private theorem five_six_after_seven (p : Nat)
    (hlo : 5≤p) (hhi : p≤7) (hne : p≠7) :
    p≤6 ∧ (p=5 ∨ p=6) := by
  constructor <;> omega

/-- The complete phase38 image has state base1 after the actual outputs
18,3,5. Its final pad remains in the remaining image, including its border. -/
theorem phase38_eighteen_three_five_following_upper
    (S B : List Nat) (hS : bounded S)
    (h38 : phase8Prefix S 8=11::6::11::18::3::5::B) :
    B.headD 0≤11 := by
  cases B with
  | nil => exact Nat.zero_le 11
  | cons b B =>
    obtain ⟨A,i,p,hA,hi,hcut,hstate⟩ :=
      phase38_eleven_six_eleven_state S (18::3::5::b::B) hS
        (by intro hn; cases hn) h38
    obtain ⟨C,hC,hCr,hCword⟩ :=
      o17_scan_excess_ten_step A (3::5::b::B) i p 8 hA hi
        (by intro hn; cases hn) hstate hcut.symm
    have hCne : C≠[] := by
      intro hn
      have he : (0:Nat)=1 := by
        simpa only [hn,List.reverse_nil,exitCarry] using hCr
      exact (by decide : (0:Nat)≠1) he
    obtain ⟨c,D,hCshape⟩ := List.exists_cons_of_ne_nil hCne
    have hc : c≤18 := hC c (by rw [hCshape]; exact List.mem_cons_self)
    have hD : bounded D := by
      intro x hx
      exact hC x (by rw [hCshape]; exact List.mem_cons_of_mem c hx)
    have hr : exitCarry D.reverse 0≤1 :=
      exit_bound D.reverse 0 (by decide)
        (fun x hx => hD x (List.mem_reverse.mp hx))
    have hquot : (c+exitCarry D.reverse 0)/10=1 := by
      simpa only [hCshape,List.reverse_cons,exit_append,exitCarry] using hCr
    have hmap : phase38Scan (c::D) 0 0=3::5::b::B := by
      simpa only [hCshape] using hCword.symm
    have he := List.cons.inj ((phase38_scan_cons c D 0 0).symm.trans hmap)
    have hmod : c%10=3 := by simpa only [Nat.add_zero] using he.1
    have hc13 := scan_three_source c (exitCarry D.reverse 0) hc hr hquot hmod
    have hDcut : (5::b::B)=phase38Scan D 1 (3+exitCarry D.reverse 0) := by
      simpa only [hc13.1,Nat.add_zero,Nat.reduceDiv,hc13.2] using he.2.symm
    have hstateD := scan_next_state (exitCarry D.reverse 0)
    obtain ⟨d,E,hDshape,hE,hiE,hEcut,hEstate⟩ :=
      o17_scan_normal_step D (b::B) 1 (3+exitCarry D.reverse 0) 4 5
        hD (by decide) (by intro hn; cases hn) hstateD
        (by decide) (by decide) hDcut.symm
    have hupper := ffba_eleven_opening_scan_upper E ((d+1)/10)
      ((d+exitCarry E.reverse 0)%10) 1 hE hEstate
    simpa only [←hEcut,List.headD_cons,Nat.reduceAdd] using hupper

/-- Exact low1/reflected0 residual after the real phase42 heads11,9
when the reverse-zero outlet of C is1. The final2 pad is not removed. -/
def nineOnePhase42Tail (C : List Nat) : List Nat :=
  List.zipWith (·+·) (digits C 1++[2+exitCarry C 1])
    (0::(digits C.reverse 0).reverse)

theorem phase42_nine_one_complete_factor
    (C : List Nat) (hone : exitCarry C.reverse 0=1) :
    elevenFollowingPhase42 (11::9::C)=5::2::nineOnePhase42Tail C := by
  unfold elevenFollowingPhase42 nineOnePhase42Tail
  rw [ffba_seven_eight_reverse_digits_cons 11 (9::C) 0,
    ffba_seven_eight_reverse_digits_cons 9 C 0] <;>
    simp only [digits,exitCarry,List.reverse_cons,exit_append,hone,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add]

/-- Both stated outlets use reverse inlet0 and equal1.
The complete terminal4 target prevents a final-border cell from being
mistaken for the first cell of the nonempty R.tail. -/
theorem phase42_one_one_source_eighteen
    (C R : List Nat) (hC : bounded C) (hR : bounded R) (hRne : R≠[])
    (hCr : exitCarry C.reverse 0=1)
    (hRtr : exitCarry R.tail.reverse 0=1)
    (h42 : elevenFollowingPhase42 (11::9::C)=(5::R)++[4]) :
    C≠[] ∧ C.headD 0=18 := by
  have hCne : C≠[] := by
    intro hn
    have he : (0:Nat)=1 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hCr
    exact (by decide : (0:Nat)≠1) he
  obtain ⟨c,D,hCshape⟩ := List.exists_cons_of_ne_nil hCne
  obtain ⟨r,T,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hT : bounded T := by
    intro x hx
    exact hR x (by rw [hRshape]; exact List.mem_cons_of_mem r hx)
  have hTr : exitCarry T.reverse 0=1 := by
    simpa only [hRshape,List.tail_cons] using hRtr
  have hTne : T≠[] := by
    intro hn
    have he : (0:Nat)=1 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hTr
    exact (by decide : (0:Nat)≠1) he
  obtain ⟨k,U,hTshape⟩ := List.exists_cons_of_ne_nil hTne
  have hD : bounded D := by
    intro x hx
    exact hC x (by rw [hCshape]; exact List.mem_cons_of_mem c hx)
  have hU : bounded U := by
    intro x hx
    exact hT x (by rw [hTshape]; exact List.mem_cons_of_mem k hx)
  have hc : c≤18 := hC c (by rw [hCshape]; exact List.mem_cons_self)
  have hv : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hw : exitCarry U.reverse 0≤1 := exit_bound U.reverse 0 (by decide)
    (fun x hx => hU x (List.mem_reverse.mp hx))
  have hsource : (c+exitCarry D.reverse 0)/10=1 := by
    simpa only [hCshape,List.reverse_cons,exit_append,exitCarry] using hCr
  have htarget : (k+exitCarry U.reverse 0)/10=1 := by
    simpa only [hTshape,List.reverse_cons,exit_append,exitCarry] using hTr
  have hwhole := (phase42_nine_one_complete_factor C hCr).symm.trans h42
  have hcut : nineOnePhase42Tail C=T++[4] := by
    simpa only [hRshape,List.cons_append,List.tail_cons] using
      congrArg (fun X : List Nat => X.tail.tail) hwhole
  have hhead : k=(c+1)%10 := by
    simpa only [hCshape,hTshape,nineOnePhase42Tail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.add_zero] using
      (congrArg (fun X : List Nat => X.headD 0) hcut).symm
  have hc18 := phase42_one_one_head c (exitCarry D.reverse 0) k
    (exitCarry U.reverse 0) hc hv hw hsource hhead htarget
  exact ⟨hCne,by simpa only [hCshape,List.headD_cons] using hc18⟩

/-- The same low1/high1 aligned source with reverse-one outlet0 is forced
to head8, with following reverse-one outlet1, by the actual aligned head18. -/
theorem aligned_reverse_zero_eighteen_preimage
    (D C : List Nat) (hD : bounded D)
    (hword : C=N152CarrySeparation.NeutralRunInverse.aligned D 1 1)
    (hDr : exitCarry D.reverse 1=0) (hC18 : C.headD 0=18) :
    D≠[] ∧ D.headD 0=8 ∧ exitCarry D.tail.reverse 1=1 := by
  have hDne : D≠[] := by
    intro hn
    have hCnil : C=[] := hword.trans (by rw [hn] <;> rfl)
    have he : (0:Nat)=18 := by simpa only [hCnil,List.headD_nil] using hC18
    exact (by decide : (0:Nat)≠18) he
  obtain ⟨d,E,hDshape⟩ := List.exists_cons_of_ne_nil hDne
  have hE : bounded E := by
    intro x hx
    exact hD x (by rw [hDshape]; exact List.mem_cons_of_mem d hx)
  have hz : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hzero : (d+exitCarry E.reverse 1)/10=0 := by
    simpa only [hDshape,List.reverse_cons,exit_append,exitCarry] using hDr
  have hhead : (d+1)%10+(d+exitCarry E.reverse 1)%10=18 := by
    have hh := (congrArg (fun X : List Nat => X.headD 0) hword).symm.trans hC18
    simpa only [hDshape,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      List.headD_cons] using hh
  have hs := aligned_eighteen_head d (exitCarry E.reverse 1) hz hzero hhead
  refine ⟨hDne,?_⟩
  simpa only [hDshape,List.headD_cons,List.tail_cons] using hs

/-- The full phase40 cut after head11 is itself the existing padded
phase40 residual at inlet11. No terminal10 or reflected digit is omitted. -/
theorem phase40_eleven_complete_factor (H : List Nat) (hH : bounded H) :
    elevenOpeningSevenTail (11::H)=9::elevenFollowingPhase40 11 H := by
  have hu : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hfixed := eleven_carry_arithmetic (exitCarry H.reverse 1) hu
  unfold elevenOpeningSevenTail elevenFollowingPhase40
  rw [ffba_seven_eight_reverse_digits_cons 11 H 1] <;>
    simp only [digits,exitCarry,List.reverse_cons,exit_append,hfixed.1,hfixed.2,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add]

/-- The full phase40 terminal10 cut and actual high1 source give two
correlated B rows. Empty B produces the singleton7, incompatible with
the already-nonempty actual D whose head is8. -/
theorem phase40_eight_following_preimages
    (B H D : List Nat) (hB : bounded B) (hH : bounded H)
    (hBr : exitCarry B.reverse 1=1)
    (hHword : H=N152CarrySeparation.NeutralRunInverse.aligned B 0 1)
    (hDne : D≠[]) (hD8 : D.headD 0=8)
    (h40 : elevenFollowingPhase40 11 H=D++[10]) :
    B≠[] ∧
      ((B.headD 0=13 ∧ exitCarry B.tail.reverse 1=0) ∨
       (B.headD 0=17 ∧ exitCarry B.tail.reverse 1=1)) := by
  obtain ⟨d,D0,hDshape⟩ := List.exists_cons_of_ne_nil hDne
  have hd8 : d=8 := by simpa only [hDshape,List.headD_cons] using hD8
  have hBne : B≠[] := by
    intro hn
    have hHnil : H=[] := hHword.trans (by rw [hn] <;> rfl)
    have he : (7:Nat)=8 := by
      simpa only [hHnil,hDshape,hd8,elevenFollowingPhase40,digits,exitCarry,
        List.reverse_nil,List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] using congrArg (fun X : List Nat => X.headD 0) h40
    exact (by decide : (7:Nat)≠8) he
  obtain ⟨b,B0,hBshape⟩ := List.exists_cons_of_ne_nil hBne
  have hb : b≤18 := hB b (by rw [hBshape]; exact List.mem_cons_self)
  have hB0 : bounded B0 := by
    intro x hx
    exact hB x (by rw [hBshape]; exact List.mem_cons_of_mem b hx)
  have ht : exitCarry B0.reverse 1≤1 := exit_bound B0.reverse 1 (by decide)
    (fun x hx => hB0 x (List.mem_reverse.mp hx))
  have hbquot : (b+exitCarry B0.reverse 1)/10=1 := by
    simpa only [hBshape,List.reverse_cons,exit_append,exitCarry] using hBr
  let g := b%10+(b+exitCarry B0.reverse 1)%10
  let H0 := N152CarrySeparation.NeutralRunInverse.aligned B0 (b/10) 1
  have hHshape : H=g::H0 := by
    simpa only [hBshape,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      Nat.add_zero,g,H0] using hHword
  have hg : g≤18 := hH g (by rw [hHshape]; exact List.mem_cons_self)
  have hH0 : bounded H0 := by
    intro x hx
    exact hH x (by rw [hHshape]; exact List.mem_cons_of_mem g hx)
  have ha : exitCarry H0.reverse 1≤1 := exit_bound H0.reverse 1 (by decide)
    (fun x hx => hH0 x (List.mem_reverse.mp hx))
  have hu : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have huquot : exitCarry H.reverse 1=(g+exitCarry H0.reverse 1)/10 := by
    simp only [hHshape,List.reverse_cons,exit_append,exitCarry]
  have hfixed := eleven_carry_arithmetic (exitCarry H.reverse 1) hu
  have hhead0 : 8=(g+1)%10+(11+(g+exitCarry H0.reverse 1)/10)%10 := by
    simpa only [hDshape,hd8,elevenFollowingPhase40,hHshape,digits,exitCarry,
      List.reverse_cons,exit_append,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.reduceDiv] using
      (congrArg (fun X : List Nat => X.headD 0) h40).symm
  have hhead : 8=(g+1)%10+(1+exitCarry H.reverse 1) := by
    simpa only [←huquot,hfixed.2] using hhead0
  have hset := phase40_eight_head g (exitCarry H0.reverse 1)
    (exitCarry H.reverse 1) hg ha hu huquot hhead
  have hrows := aligned_six_fifteen_head b (exitCarry B0.reverse 1) g
    hb ht hbquot rfl hset
  refine ⟨hBne,?_⟩
  simpa only [hBshape,List.headD_cons,List.tail_cons] using hrows

/-- Actual reverse-zero ports1/1 of the full phase42 map force the same
phase39 following B into13/17. All intervening aligned words and both
padded phase40/42 cuts are retained as premises. -/
theorem phase40_phase42_one_one_preimages
    (B G W Z R : List Nat)
    (hB : bounded B) (hG : bounded G) (hW : bounded W)
    (hZ : bounded Z) (hR : bounded R) (hRne : R≠[])
    (hBr : exitCarry B.reverse 1=1)
    (hGword : G=N152CarrySeparation.NeutralRunInverse.aligned (5::B) 0 1)
    (hW9 : W.headD 0=9) (hWtr : exitCarry W.tail.reverse 1=0)
    (hZword : Z=N152CarrySeparation.NeutralRunInverse.aligned W 1 1)
    (h40 : elevenFollowingPhase40 17 (7::G)=(15::W)++[10])
    (h42 : elevenFollowingPhase42 (11::Z)=(5::R)++[4])
    (hs : exitCarry Z.tail.reverse 0=1)
    (hq : exitCarry R.tail.reverse 0=1) :
    B≠[] ∧
      ((B.headD 0=13 ∧ exitCarry B.tail.reverse 1=0) ∨
       (B.headD 0=17 ∧ exitCarry B.tail.reverse 1=1)) := by
  let H := N152CarrySeparation.NeutralRunInverse.aligned B 0 1
  have hGshape : G=11::H := by
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,hBr,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,H] using hGword
  have hH : bounded H := by
    intro x hx
    exact hG x (by rw [hGshape]; exact List.mem_cons_of_mem 11 hx)
  have hWne : W≠[] := by
    intro hn
    have he : (0:Nat)=9 := by simpa only [hn,List.headD_nil] using hW9
    exact (by decide : (0:Nat)≠9) he
  obtain ⟨w,D,hWcons⟩ := List.exists_cons_of_ne_nil hWne
  have hw9 : w=9 := by simpa only [hWcons,List.headD_cons] using hW9
  have hWshape : W=9::D := hWcons.trans (congrArg (fun n : Nat => n::D) hw9)
  have hD : bounded D := by
    intro x hx
    exact hW x (by rw [hWshape]; exact List.mem_cons_of_mem 9 hx)
  have hDr : exitCarry D.reverse 1=0 := by
    simpa only [hWshape,List.tail_cons] using hWtr
  let C := N152CarrySeparation.NeutralRunInverse.aligned D 1 1
  have hZshape : Z=9::C := by
    simpa only [hWshape,N152CarrySeparation.NeutralRunInverse.aligned_cons,hDr,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,C] using hZword
  have hC : bounded C := by
    intro x hx
    exact hZ x (by rw [hZshape]; exact List.mem_cons_of_mem 9 hx)
  have hCr : exitCarry C.reverse 0=1 := by
    simpa only [hZshape,List.tail_cons] using hs
  have h42selected : elevenFollowingPhase42 (11::9::C)=(5::R)++[4] := by
    simpa only [hZshape] using h42
  have hC18 := phase42_one_one_source_eighteen C R hC hR hRne hCr hq h42selected
  have hD8 := aligned_reverse_zero_eighteen_preimage D C hD rfl hDr hC18.2
  have hfirst := (List.cons.inj
    ((eleven_phase40_seventeen_seven_factor G hG).symm.trans h40)).2
  have hsecond : elevenOpeningSevenTail (11::H)=(9::D)++[10] := by
    simpa only [hGshape,hWshape] using hfirst
  have hcut40 : elevenFollowingPhase40 11 H=D++[10] := by
    exact (List.cons.inj ((phase40_eleven_complete_factor H hH).symm.trans hsecond)).2
  exact phase40_eight_following_preimages B H D hB hH hBr rfl
    hD8.1 hD8.2.1 hcut40

/-- The earlier phase38 prefix and the later phase40/42 cuts concern the
identical B. Their upper11 and correlated13/17 conclusions are incompatible. -/
theorem phase38_phase40_phase42_one_one_impossible
    (S B G W Z R : List Nat)
    (hS : bounded S) (hB : bounded B) (hG : bounded G) (hW : bounded W)
    (hZ : bounded Z) (hR : bounded R) (hRne : R≠[])
    (hBr : exitCarry B.reverse 1=1)
    (hGword : G=N152CarrySeparation.NeutralRunInverse.aligned (5::B) 0 1)
    (hW9 : W.headD 0=9) (hWtr : exitCarry W.tail.reverse 1=0)
    (hZword : Z=N152CarrySeparation.NeutralRunInverse.aligned W 1 1)
    (h38 : phase8Prefix S 8=11::6::11::18::3::5::B)
    (h40 : elevenFollowingPhase40 17 (7::G)=(15::W)++[10])
    (h42 : elevenFollowingPhase42 (11::Z)=(5::R)++[4])
    (hs : exitCarry Z.tail.reverse 0=1)
    (hq : exitCarry R.tail.reverse 0=1) : False := by
  have hupper := phase38_eighteen_three_five_following_upper S B hS h38
  have hpre := phase40_phase42_one_one_preimages B G W Z R
    hB hG hW hZ hR hRne hBr hGword hW9 hWtr hZword h40 h42 hs hq
  have hheads : B.headD 0=13 ∨ B.headD 0=17 := by
    rcases hpre.2 with h13 | h17
    · exact Or.inl h13.1
    · exact Or.inr h17.1
  exact eleven_upper_contradiction (B.headD 0) hupper hheads

abbrev MiddleThirteenElevenEighteenThreeSevenExcludedTrace (Q : Nat → List Nat) : Prop :=
  MiddleThirteenElevenEighteenThreeBoundaryTrace Q ∧
  ((Q 39).tail.tail.tail.tail.headD 0=3 →
    (Q 45).tail.tail.tail.tail.tail.headD 0≠7 ∧
    (Q 45).tail.tail.tail.tail.tail.headD 0≤6 ∧
    ((Q 45).tail.tail.tail.tail.tail.headD 0=5 ∨
     (Q 45).tail.tail.tail.tail.tail.headD 0=6))

/-- The complete Boundary producer remains first. Its full earlier producer
identifies S, B and every phase40/42 word with the original Q. -/
theorem middle_thirteen_eleven_eighteen_three_seven_excluded_sources
    (Q : Nat → List Nat)
    (hKeep : MiddleThirteenElevenEighteenThreeBoundaryTrace Q) :
    MiddleThirteenElevenEighteenThreeSevenExcludedTrace Q := by
  refine ⟨hKeep,?_⟩
  intro hThree
  have hForward := hKeep.1
  have hNoSeven : (Q 45).tail.tail.tail.tail.tail.headD 0≠7 := by
    intro hSeven
    obtain ⟨hZActual,hRhead,hEhead,hPhead,hsBound,hqBound,hp4,hp7⟩ :=
      hForward.2 hThree
    have hports := forward_seven_ports
      (exitCarry (Q 42).tail.tail.tail.tail.tail.tail.reverse 0)
      (exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0)
      ((Q 43).tail.tail.tail.tail.tail.headD 0)
      ((Q 44).tail.tail.tail.tail.tail.headD 0)
      ((Q 45).tail.tail.tail.tail.tail.headD 0)
      hsBound hqBound hRhead hEhead hPhead hSeven
    obtain ⟨hAne,hAfive,hAt,hGeleven,hWnine,hWtail⟩ := hForward.1.2 hThree
    have hResidue : MiddleThirteenElevenPhase42ResidueTrace Q := hForward.1.1
    have hOpening : MiddleThirteenElevenOpeningTrace Q := hResidue.1.1.1
    obtain ⟨hJoined,h37,p,d,u,f,x,y,A,G,W,Z,R,hQ39,hQ40,hQ41,hQ42,hQ43,
      hA,hG,hW,hZ,hR,hRne,hGword,hZword,hRows,hHigh,hOpeningRows,hupper,h40,h42⟩ := hOpening
    have hu : u=3 := by
      simpa only [hQ39,List.tail_cons,List.headD_cons] using hThree
    have selected := eighteen_three_opening_row_select p u (exitCarry A.reverse 1)
      f x (exitCarry W.reverse 1) y hOpeningRows hu
    have hd : d=17 := by
      rcases hRows with h13 | h18
      · have hp13 := h13.1
        have hp18 := selected.1
        exact False.elim ((by decide : (13:Nat)≠18) (hp13.symm.trans hp18))
      · exact h18.2.2.1
    have hA5 : A.headD 0=5 := by
      simpa only [hQ39,List.tail_cons] using hAfive
    have hAne' : A≠[] := by
      simpa only [hQ39,List.tail_cons] using hAne
    obtain ⟨a,B,hAcons⟩ := List.exists_cons_of_ne_nil hAne'
    have ha5 : a=5 := by simpa only [hAcons,List.headD_cons] using hA5
    have hAshape : A=5::B := hAcons.trans (congrArg (fun n : Nat => n::B) ha5)
    have hB : bounded B := by
      intro z hz
      exact hA z (by rw [hAshape]; exact List.mem_cons_of_mem 5 hz)
    have hBr : exitCarry B.reverse 1=1 := by
      simpa only [hQ39,hAshape,List.tail_cons] using hAt
    have hGselected : G=N152CarrySeparation.NeutralRunInverse.aligned (5::B) 0 1 := by
      simpa only [hu,hAshape,Nat.reduceAdd,Nat.reduceDiv] using hGword
    have hW9 : W.headD 0=9 := by simpa only [hQ41,List.tail_cons] using hWnine
    have hWtr : exitCarry W.tail.reverse 1=0 := by
      simpa only [hQ41,List.tail_cons] using hWtail
    have h40selected : elevenFollowingPhase40 17 (7::G)=(15::W)++[10] := by
      simpa only [hd,selected.2.2.1,selected.2.2.2.1] using h40
    have h42selected : elevenFollowingPhase42 (11::Z)=(5::R)++[4] := by
      simpa only [selected.2.2.2.2.2] using h42
    have hs : exitCarry Z.tail.reverse 0=1 := by
      simpa only [hQ42,List.tail_cons] using hports.1
    have hq : exitCarry R.tail.reverse 0=1 := by
      simpa only [hQ43,List.tail_cons] using hports.2
    obtain ⟨T37,S38,L39,hQ37,hT37,hT37ne,hT37f,hT37r,hS38word,
      hS38,hQ38,hL39word,hL39,hQ39actual,hRest37⟩ := h37
    have hQ39selected : Q 39=11::6::11::18::3::5::B := by
      simpa only [selected.1,hu,hAshape] using hQ39
    have h38 : phase8Prefix S38 8=11::6::11::18::3::5::B :=
      hL39word.symm.trans (hQ39actual.symm.trans hQ39selected)
    exact phase38_phase40_phase42_one_one_impossible S38 B G W Z R
      hS38 hB hG hW hZ hR hRne hBr hGselected hW9 hWtr hZword
      h38 h40selected h42selected hs hq
  have hBoundary := hKeep.2 hThree
  have hFiveSix := five_six_after_seven
    ((Q 45).tail.tail.tail.tail.tail.headD 0) hBoundary.2.2.1 hBoundary.2.2.2.1 hNoSeven
  exact ⟨hNoSeven,hFiveSix⟩

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_seven_excluded
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((((((((
(
(
(
(
(
(
  ((
    (
    (
    (
    (((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q)
) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
        (Q 49).tail.tail.tail.headD 0=15)
  ) ∧ (
(((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail
  ) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q)) ∧
    (((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q ∧ MiddleThirteenElevenPhase44ZeroFacts Q))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenPhase42ResidueTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeForwardTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSevenExcludedTrace Q) := by
  have old := returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_boundary Q h hsix hp hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hEleven
  exact middle_thirteen_eleven_eighteen_three_seven_excluded_sources Q
    (old.2 h11 hr hMid h13 hEleven)

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_seven_excluded
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((((((((
(
(
(
(
(
(
  ((
    (
    (
    (
    (((((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q)
) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
        (Q 49).tail.tail.tail.headD 0=15)
  ) ∧ (
(((((SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail
  ) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q)) ∧
    (((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q ∧ MiddleThirteenElevenPhase44ZeroFacts Q))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenPhase42ResidueTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeForwardTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSevenExcludedTrace Q) := by
  have old := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_boundary Q h P hrow12 h9 hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hEleven
  exact middle_thirteen_eleven_eighteen_three_seven_excluded_sources Q
    (old.2 h11 hr hMid h13 hEleven)

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion.phase38_eighteen_three_five_following_upper
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion.phase42_nine_one_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion.phase42_one_one_source_eighteen
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion.aligned_reverse_zero_eighteen_preimage
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion.phase40_eleven_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion.phase40_eight_following_preimages
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion.phase40_phase42_one_one_preimages
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion.phase38_phase40_phase42_one_one_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion.middle_thirteen_eleven_eighteen_three_seven_excluded_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion.returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_seven_excluded
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion.returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_seven_excluded

end PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion
end UniformCapLeftTailDynamics
