import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLeading
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightNineExclusionRaw
import Lean.PrivateName

/-! The same phase52/54/56 words remove two actual following heads.
The phase52 terminal10 and phase56 terminal16 remain complete. The
generic obstruction uses no physical K3 premise or shifted-pad identity.
This source has not been compiled. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenSixRefined PhaseFortyThreeSevenSixReverseZero
open PhaseFortyThreeSevenSevenSameJ PhaseFortyThreeSevenSevenSixtySources
open PhaseFortyThreeSevenSevenSixtyRefined PhaseFortyThreeSevenSixZeroLeading
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_six_zero_late_aligned_high_bound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightNineExclusionRaw
    `UniformCapLeftTailDynamics.PhaseFortyEightNineExclusionRaw.phase48_aligned_high_head_bound))

macro "ffba_six_zero_late_head_eighteen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightNineExclusionRaw
    `UniformCapLeftTailDynamics.PhaseFortyEightNineExclusionRaw.phase48_nine_head_eighteen))

macro "ffba_six_zero_late_leading_bounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLeading
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLeading.leading_row_bounds))

namespace PhaseFortyThreeSevenSixZeroLateHeads

def phase54ElevenFollowingResidual (v : Nat) (C : List Nat) : List Nat :=
  List.zipWith (·+·)
    (digits C ((v+1)/10)++[2+exitCarry C ((v+1)/10)])
    (((v+exitCarry C.reverse 0)%10)::(digits C.reverse 0).reverse)

private theorem nine_fourteen_aligned_scalar (n z v : Nat)
    (hn : n=9 ∨ n=14) (hz : z≤1) (hq : (n+z)/10=1)
    (hv : v=n%10+(n+z)%10) : v=8 ∨ v=9 := by
  rcases hn with rfl | rfl <;> omega

private theorem eight_nine_target_scalar (v e b : Nat)
    (hv : v=8 ∨ v=9) (he : e≤1)
    (hb : b=(v+1)%10+1+e) (hb9 : b≤9) :
    v=9 ∧ (b=1 ∨ b=2) := by
  rcases hv with rfl | rfl
  · simp only [Nat.reduceAdd,Nat.reduceMod] at hb
    omega
  · simp only [Nat.reduceAdd,Nat.reduceMod] at hb
    exact ⟨rfl,by omega⟩

private theorem aligned_one_eighteen_scalar (a z : Nat)
    (ha : a≤18) (hz : z≤1) (hq : (a+z)/10=1)
    (hh : (a+1)%10+(a+z)%10=18) : a=18 := by
  omega

private theorem nine_fourteen_nine_carry (n z : Nat)
    (hn : n=9 ∨ n=14) (hz : z≤1) (hq : (n+z)/10=1)
    (hv : n%10+(n+z)%10=9) : z=1 := by
  rcases hn with rfl | rfl <;> omega

/-- The factor retains the true low inlet after v and the actual
reverse-zero source outlet. Its final coefficient is not replaced. -/
theorem phase54_eleven_following_factor (v : Nat) (C : List Nat)
    (hC : bounded C) (hv : v=8 ∨ v=9) :
    phase54Prefix (11::v::C)=
      11::((v+1)%10+1+exitCarry (v::C).reverse 0)::
        phase54ElevenFollowingResidual v C := by
  have hV : bounded (v::C) := by
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      rcases hv with hv | hv <;> omega
    · exact hC x hx
  have he : exitCarry (v::C).reverse 0≤1 :=
    exit_bound (v::C).reverse 0 (by decide)
      (fun x hx => hV x (List.mem_reverse.mp hx))
  have hmod : (11+exitCarry (v::C).reverse 0)%10=
      1+exitCarry (v::C).reverse 0 := by omega
  have hcarry : exitCarry (11::v::C).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (11+exitCarry (v::C).reverse 0)/10=1
    omega
  unfold phase54Prefix phase54ElevenFollowingResidual
  rw [hcarry,ffba_seven_six_zero_reverse_digits_cons 11 (v::C) 0,
    ffba_seven_six_zero_reverse_digits_cons v C 0]
  simp only [digits,exitCarry,hmod,List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_assoc]

/-- The complete terminal16 map excludes both short target boundaries.
Its actual following reverse-one outlet forces the small second cell6. -/
theorem phase56_three_low_second_one (k : Nat) (X Z : List Nat)
    (hX : bounded X) (hZ : bounded Z) (hk3 : 3≤k) (hk6 : k≤6)
    (hmap : phase56Prefix (3::k::X)=Z++[16])
    (hport : exitCarry Z.tail.reverse 1=1) : k=6 := by
  have he : exitCarry X.reverse 0≤1 := exit_bound X.reverse 0 (by decide)
    (fun x hx => hX x (List.mem_reverse.mp hx))
  have hKr : exitCarry (k::X).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (k+exitCarry X.reverse 0)/10=0
    omega
  have hQr : exitCarry (3::k::X).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (3+exitCarry (k::X).reverse 0)/10=0
    simp only [hKr,Nat.reduceAdd,Nat.reduceDiv]
  have hkmod : k%10=k := Nat.mod_eq_of_lt (by omega)
  have hsecond : (phase56Prefix (3::k::X)).tail.headD 0=k+3 := by
    unfold phase56Prefix
    rw [hQr,ffba_seven_six_zero_reverse_digits_cons 3 (k::X) 0]
    simp only [digits,hKr,hkmod,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero]
  have hlen : Z.length=X.length+2 := by
    have hh := congrArg List.length hmap
    simp only [phase56Prefix,List.length_zipWith,List.length_append,
      List.length_cons,List.length_nil,digits_length,List.length_reverse,
      Nat.add_assoc,Nat.reduceAdd,Nat.min_self] at hh
    omega
  have hZne : Z≠[] := by
    intro hn
    have hh := hlen
    simp only [hn,List.length_nil] at hh
    omega
  obtain ⟨z,A,hZword⟩ := List.exists_cons_of_ne_nil hZne
  have hAne : A≠[] := by
    intro hn
    have hh := hlen
    simp only [hZword,hn,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨a,B,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have ha : a=k+3 := by
    have hh := congrArg (fun W : List Nat => W.tail.headD 0) hmap
    simpa only [hsecond,hZword,hAword,List.cons_append,List.tail_cons,
      List.headD_cons] using hh.symm
  have hB : bounded B := by
    intro x hx
    apply hZ x
    rw [hZword,hAword]
    exact List.mem_cons_of_mem z (List.mem_cons_of_mem a hx)
  have hb : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hquot : (a+exitCarry B.reverse 1)/10=1 := by
    simpa only [hZword,hAword,List.tail_cons,List.reverse_cons,
      exit_append,exitCarry] using hport
  omega

/-- This is a generic actual-word implication. The bounded image is
the same aligned word used by the complete phase56 equation. -/
theorem phase56_one_two_source_port (b : Nat) (D Z : List Nat)
    (hD : bounded D) (hI : bounded (aligned (b::D) 1 0))
    (hZ : bounded Z) (hb : b=1 ∨ b=2)
    (hmap : phase56Prefix (3::aligned (b::D) 1 0)=Z++[16])
    (hport : exitCarry Z.tail.reverse 1=1) :
    b=2 ∧ exitCarry D.reverse 0=1 := by
  have hr : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  let k := 2*b+1+exitCarry D.reverse 0
  let X := aligned D 0 0
  have hbq : (b+1)/10=0 := by rcases hb with hb | hb <;> omega
  have hbm : (b+1)%10=b+1 := by rcases hb with hb | hb <;> omega
  have hbr : (b+exitCarry D.reverse 0)%10=b+exitCarry D.reverse 0 := by
    rcases hb with hb | hb <;> omega
  have hsum : b+1+(b+exitCarry D.reverse 0)=k := by dsimp [k]; omega
  have hword : aligned (b::D) 1 0=k::X := by
    simpa only [hbq,hbm,hbr,hsum,X] using (aligned_cons b D 1 0)
  have hX : bounded X := by
    intro x hx
    apply hI x
    rw [hword]
    exact List.mem_cons_of_mem k hx
  have hk3 : 3≤k := by dsimp [k]; rcases hb with hb | hb <;> omega
  have hk6 : k≤6 := by dsimp [k]; rcases hb with hb | hb <;> omega
  have hm : phase56Prefix (3::k::X)=Z++[16] := by
    simpa only [hword] using hmap
  have hk := phase56_three_low_second_one k X Z hX hZ hk3 hk6 hm hport
  dsimp [k] at hk
  constructor <;> (rcases hb with hb | hb <;> omega)

/-- The complete phase54/56 maps turn either candidate head into one
specific high1 preimage. The head9 case is excluded by the accepted
low0 aligned bound; head14 forces the same following source head18. -/
theorem phase54_fiftysix_nine_fourteen_preimage
    (T V B Z : List Nat)
    (hT : bounded T) (hV : bounded V) (hB : bounded B)
    (hI : bounded (aligned B 1 0)) (hZ : bounded Z)
    (hHeads : T.headD 0=9 ∨ T.headD 0=14)
    (hTr : exitCarry T.reverse 1=1) (hVdef : V=aligned T 0 1)
    (hBr : exitCarry B.reverse 0=0)
    (h54 : phase54Prefix (11::V)=11::B)
    (h56 : phase56Prefix (3::aligned B 1 0)=Z++[16])
    (hport : exitCarry Z.tail.reverse 1=1) :
    ∃ A C D : List Nat,
      T=14::A ∧ V=9::C ∧ B=2::D ∧
      bounded A ∧ bounded C ∧ bounded D ∧
      C=aligned A 1 1 ∧ exitCarry A.reverse 1=1 ∧
      A.headD 0=18 ∧ C.headD 0=18 ∧
      exitCarry C.reverse 0=1 ∧ exitCarry D.reverse 0=1 ∧
      D=List.zipWith (·+·) (digits C 1++[2+exitCarry C 1])
        (0::(digits C.reverse 0).reverse) := by
  have hTne : T≠[] := by
    intro hn
    have hh := hHeads
    simp only [hn,List.headD_nil] at hh
    omega
  obtain ⟨n,A,hTword⟩ := List.exists_cons_of_ne_nil hTne
  have hn : n=9 ∨ n=14 := by
    simpa only [hTword,List.headD_cons] using hHeads
  have hA : bounded A := by
    intro x hx
    apply hT x
    rw [hTword]
    exact List.mem_cons_of_mem n hx
  have hz : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hquot : (n+exitCarry A.reverse 1)/10=1 := by
    simpa only [hTword,List.reverse_cons,exit_append,exitCarry] using hTr
  let v := n%10+(n+exitCarry A.reverse 1)%10
  let C := aligned A (n/10) 1
  have hCdef : C=aligned A (n/10) 1 := rfl
  have hv : v=8 ∨ v=9 :=
    nine_fourteen_aligned_scalar n (exitCarry A.reverse 1) v hn hz hquot rfl
  have hVword : V=v::C := by
    simpa only [hTword,aligned_cons,Nat.add_zero,v,C] using hVdef
  have hC : bounded C := by
    intro x hx
    apply hV x
    rw [hVword]
    exact List.mem_cons_of_mem v hx
  have he : exitCarry V.reverse 0≤1 := exit_bound V.reverse 0 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  let b := (v+1)%10+1+exitCarry V.reverse 0
  let D := phase54ElevenFollowingResidual v C
  have hBword : B=b::D := by
    have hm : phase54Prefix (11::v::C)=11::B := by
      simpa only [hVword] using h54
    have hh := (phase54_eleven_following_factor v C hC hv).symm.trans hm
    have ht := (List.cons.inj hh).2
    simpa only [b,D,hVword] using ht.symm
  have hD : bounded D := by
    intro x hx
    apply hB x
    rw [hBword]
    exact List.mem_cons_of_mem b hx
  have hBquot : (b+exitCarry D.reverse 0)/10=0 := by
    simpa only [hBword,List.reverse_cons,exit_append,exitCarry] using hBr
  have hb9 : b≤9 := by omega
  have hselected := eight_nine_target_scalar v (exitCarry V.reverse 0) b
    hv he rfl hb9
  have hv9 : v=9 := hselected.1
  have hI' : bounded (aligned (b::D) 1 0) := by
    simpa only [hBword] using hI
  have h56' : phase56Prefix (3::aligned (b::D) 1 0)=Z++[16] := by
    simpa only [hBword] using h56
  have hforcing := phase56_one_two_source_port b D Z hD hI' hZ
    hselected.2 h56' hport
  have hb2 : b=2 := hforcing.1
  have hDr : exitCarry D.reverse 0=1 := hforcing.2
  have hbexpr : 2=1+exitCarry V.reverse 0 := by
    simpa only [hv9,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using
      hb2.symm.trans (show b=(v+1)%10+1+exitCarry V.reverse 0 from rfl)
  have hVr : exitCarry V.reverse 0=1 := by omega
  have hcrBound : exitCarry C.reverse 0≤1 := exit_bound C.reverse 0 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hCquot : (9+exitCarry C.reverse 0)/10=1 := by
    simpa only [hVword,hv9,List.reverse_cons,exit_append,exitCarry] using hVr
  have hCr : exitCarry C.reverse 0=1 := by omega
  have hDmap : D=List.zipWith (·+·) (digits C 1++[2+exitCarry C 1])
      (0::(digits C.reverse 0).reverse) := by
    simp only [D,phase54ElevenFollowingResidual,hv9,hCr,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hCne : C≠[] := by
    intro hn
    have hh := hCr
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  have hDne : D≠[] := by
    intro hn
    have hh := hDr
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  obtain ⟨c,N,hCword⟩ := List.exists_cons_of_ne_nil hCne
  obtain ⟨d,E,hDword⟩ := List.exists_cons_of_ne_nil hDne
  have hc : c≤18 := hC c (by rw [hCword]; exact List.mem_cons_self)
  have hr : exitCarry N.reverse 0≤1 := by
    have hh := ffba_seven_even_tail_bound C 0 hC (by decide)
    simpa only [hCword,List.tail_cons] using hh
  have hs : exitCarry E.reverse 0≤1 := by
    have hh := ffba_seven_even_tail_bound D 0 hD (by decide)
    simpa only [hDword,List.tail_cons] using hh
  have hcq : (c+exitCarry N.reverse 0)/10=1 := by
    simpa only [hCword,List.reverse_cons,exit_append,exitCarry] using hCr
  have hdq : (d+exitCarry E.reverse 0)/10=1 := by
    simpa only [hDword,List.reverse_cons,exit_append,exitCarry] using hDr
  have hdhead : d=(c+1)%10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hDmap
    simpa only [hCword,hDword,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.add_zero] using hh
  have hc18 := ffba_six_zero_late_head_eighteen c d
    (exitCarry N.reverse 0) (exitCarry E.reverse 0) hc hr hs hcq hdq hdhead
  have hC18 : C.headD 0=18 := by simpa only [hCword,List.headD_cons] using hc18
  have hAne : A≠[] := by
    intro hn
    apply hCne
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,
      digits,List.reverse_nil,List.zipWith_nil_left] using hCdef
  have hAr : exitCarry A.reverse 1=1 :=
    nine_fourteen_nine_carry n (exitCarry A.reverse 1) hn hz hquot hv9
  obtain ⟨a,J,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have ha : a≤18 := hA a (by rw [hAword]; exact List.mem_cons_self)
  have hj : exitCarry J.reverse 1≤1 := by
    have hh := ffba_seven_even_tail_bound A 1 hA (by decide)
    simpa only [hAword,List.tail_cons] using hh
  have haq : (a+exitCarry J.reverse 1)/10=1 := by
    simpa only [hAword,List.reverse_cons,exit_append,exitCarry] using hAr
  have hAligned : C.headD 0=(a+n/10)%10+(a+exitCarry J.reverse 1)%10 := by
    have hh := ffba_seven_even_aligned_head A C (n/10) 1 hAne hCdef
    simpa only [hAword,List.headD_cons,List.tail_cons] using hh
  have hn14 : n=14 := by
    rcases hn with hn9 | hn14
    · have h17 := ffba_six_zero_late_aligned_high_bound a
        (exitCarry J.reverse 1) ha hj haq
      have h0 : C.headD 0=a%10+(a+exitCarry J.reverse 1)%10 := by
        simpa only [hn9,Nat.reduceDiv,Nat.add_zero] using hAligned
      have hC17 : C.headD 0≤17 := by rw [h0]; exact h17
      omega
    · exact hn14
  have ha18 : a=18 := aligned_one_eighteen_scalar a
    (exitCarry J.reverse 1) ha hj haq (by
      simpa only [hn14,Nat.reduceDiv] using hAligned.symm.trans hC18)
  have hA18 : A.headD 0=18 := by simpa only [hAword,List.headD_cons] using ha18
  refine ⟨A,C,D,?_,?_,?_,hA,hC,hD,?_,hAr,hA18,hC18,hCr,hDr,hDmap⟩
  · simpa only [hn14] using hTword
  · simpa only [hv9] using hVword
  · simpa only [hb2] using hBword
  · simpa only [hn14,Nat.reduceDiv] using hCdef

/-- This endpoint has no phase52, K3, or second6 premise. It can be
applied to any actual phase54/56 words with these complete maps. -/
theorem phase54_fiftysix_head_nine_impossible
    (T V B Z : List Nat)
    (hT : bounded T) (hV : bounded V) (hB : bounded B)
    (hI : bounded (aligned B 1 0)) (hZ : bounded Z)
    (hHead : T.headD 0=9)
    (hTr : exitCarry T.reverse 1=1) (hVdef : V=aligned T 0 1)
    (hBr : exitCarry B.reverse 0=0)
    (h54 : phase54Prefix (11::V)=11::B)
    (h56 : phase56Prefix (3::aligned B 1 0)=Z++[16])
    (hport : exitCarry Z.tail.reverse 1=1) : False := by
  obtain ⟨A,C,D,hTword,hRest⟩ := phase54_fiftysix_nine_fourteen_preimage
    T V B Z hT hV hB hI hZ (Or.inl hHead) hTr hVdef hBr h54 h56 hport
  have hh : (14 : Nat)=9 := by
    simpa only [hTword,List.headD_cons] using hHead
  omega

/-- The complete phase52 terminal10 cut bounds the next target cell,
including either empty following word. The reflected inlet is still1. -/
theorem phase52_four_following_bound (H A : List Nat) (hH : bounded H)
    (hcut : List.zipWith (·+·) (digits (4::H) 1++[4+exitCarry (4::H) 1])
      (9::(digits (4::H).reverse 1).reverse)=(14::A)++[10]) :
    A.headD 0≤14 := by
  cases A with
  | nil => decide
  | cons a K =>
    have he : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
    have hh := congrArg (fun W : List Nat => W.tail.headD 0) hcut
    rw [ffba_seven_six_zero_reverse_digits_cons 4 H 1] at hh
    cases H with
    | nil =>
      simp only [digits,exitCarry,List.reverse_nil,List.cons_append,
        List.nil_append,List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
        Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hh
      simp only [List.headD_cons]
      omega
    | cons x E =>
      have hm : x%10<10 := Nat.mod_lt _ (by decide)
      have hp : (4+exitCarry (x::E).reverse 1)%10≤5 := by omega
      have heq : x%10+(4+exitCarry (x::E).reverse 1)%10=a := by
        simpa only [digits,List.cons_append,List.zipWith_cons_cons,
          List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
          Nat.add_zero] using hh
      simp only [List.headD_cons]
      omega

/-- The head14 case additionally uses the same phase52 word. Its
forced following source18 contradicts that map's actual upper bound14. -/
theorem phase52_fiftysix_nine_fourteen_impossible
    (F T V B Z : List Nat)
    (hF : bounded F) (hT : bounded T) (hV : bounded V) (hB : bounded B)
    (hI : bounded (aligned B 1 0)) (hZ : bounded Z)
    (hFne : F≠[]) (hFr : exitCarry F.reverse 1=0)
    (hHeads : T.headD 0=9 ∨ T.headD 0=14)
    (hThead : T.headD 0=(F.headD 0+1)%10+9)
    (hTr : exitCarry T.reverse 1=1) (hVdef : V=aligned T 0 1)
    (hBr : exitCarry B.reverse 0=0)
    (h52 : List.zipWith (·+·) (digits F 1++[4+exitCarry F 1])
      (9::(digits F.reverse 1).reverse)=T++[10])
    (h54 : phase54Prefix (11::V)=11::B)
    (h56 : phase56Prefix (3::aligned B 1 0)=Z++[16])
    (hport : exitCarry Z.tail.reverse 1=1) : False := by
  obtain ⟨A,C,D,hTword,hVword,hBword,hA,hC,hD,hCdef,hAr,hAhead,
    hChead,hCr,hDr,hDmap⟩ := phase54_fiftysix_nine_fourteen_preimage
      T V B Z hT hV hB hI hZ hHeads hTr hVdef hBr h54 h56 hport
  have hFquot : (F.headD 0+exitCarry F.tail.reverse 1)/10=0 :=
    (ffba_seven_even_reverse_head F 1 hFne).symm.trans hFr
  have hFsmall : F.headD 0≤9 := by omega
  have hfour : F.headD 0=4 := by
    have hh : 14=(F.headD 0+1)%10+9 := by
      simpa only [hTword,List.headD_cons] using hThead
    omega
  obtain ⟨f,H,hFword⟩ := List.exists_cons_of_ne_nil hFne
  have hf : f=4 := by simpa only [hFword,List.headD_cons] using hfour
  have hH : bounded H := by
    intro x hx
    apply hF x
    rw [hFword]
    exact List.mem_cons_of_mem f hx
  have hcut : List.zipWith (·+·) (digits (4::H) 1++[4+exitCarry (4::H) 1])
      (9::(digits (4::H).reverse 1).reverse)=(14::A)++[10] := by
    simpa only [hFword,hf,hTword] using h52
  have hbound := phase52_four_following_bound H A hH hcut
  omega

private theorem late_head_rows (u z f t : Nat)
    (hu : u=9 ∨ u=10 ∨ u=11 ∨ u=12) (hz : z≤1)
    (hq : (u+z)/10=1) (hf : f=u%10+(u+z)%10)
    (ht : t=(f+1)%10+9) (hn9 : t≠9) (hn14 : t≠14) :
    (u=10 ∨ u=11 ∨ u=12) ∧ (u=12 → z=1) ∧
      (t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=15) := by
  have hzset : z=0 ∨ z=1 := by omega
  rcases hu with rfl | rfl | rfl | rfl
  all_goals rcases hzset with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hf
  all_goals subst f
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at ht
  all_goals subst t
  all_goals exact ⟨by omega,(by intro hh; omega),by omega⟩

private theorem sixty_five_row (s t q a d : Nat)
    (h : ThreeSixtyRows s t q a d) (hs : s=5) :
    t=1 ∧ q=0 ∧ a=11 ∧ d=3 := by
  rcases h with h | h | h | h
  all_goals exact ⟨by omega,by omega,by omega,by omega⟩

private theorem phase56_three_following_port
    (Q : Nat → List Nat) (h : FiftySixSixtyHeadRows Q)
    (h3 : (Q 56).headD 0=3) : exitCarry (Q 57).tail.reverse 1=1 := by
  rcases h with h9 | h1 | h3row
  · omega
  · rcases h1.1 with hh | hh <;> omega
  · exact h3row.2.2.1

def SevenSixZeroLateHeadFacts (Q : Nat → List Nat) : Prop :=
  ((Q 53).tail.tail.headD 0=10 ∨ (Q 53).tail.tail.headD 0=11 ∨
    (Q 53).tail.tail.headD 0=12 ∨ (Q 53).tail.tail.headD 0=13 ∨
    (Q 53).tail.tail.headD 0=15) ∧
  ((Q 51).tail.tail.headD 0=10 ∨ (Q 51).tail.tail.headD 0=11 ∨
    (Q 51).tail.tail.headD 0=12) ∧
  ((Q 51).tail.tail.headD 0=12 → exitCarry (Q 51).tail.tail.tail.reverse 1=1)

/-- Both complete source records and both universal records are returned
whole. The Q53 equality identifies the phase54 source with the same T
in the phase52 terminal10 equation before either obstruction is used. -/
theorem seven_six_zero_late_heads
    (Q : Nat → List Nat) (hLeading : SevenSixZeroLeadingTrace Q)
    (hSixty : ThreeSixtySourceTrace Q) (hUniform : FiftySixSixtyTrace Q)
    (hHeadRows : FiftySixSixtyHeadRows Q) :
    SevenSixZeroLeadingTrace Q ∧ ThreeSixtySourceTrace Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧
      SevenSixZeroLateHeadFacts Q := by
  have hLeadingKeep := hLeading
  have hSixtyKeep := hSixty
  have hUniformKeep := hUniform
  have hHeadRowsKeep := hHeadRows
  obtain ⟨L,M,P,A,K,D,R,E,U,F,T,h43,h44,h45,h46,h47,h48,h49,
    h50,h51,h52,h53,hMdef,hAdef,hDdef,hEdef,hFdef,
    hE,hU,hF,hT,hEne,hUne,hFne,hTne,hDr,hUr,hFr,hTr,
    hMap44,hMap46,hMap48,hMap50,hMap52,hCut46,hCut48,hCut50,hCut52,
    hLeadingRows,h46Rows,hLset,hFhead,hThead,hTlo,hThi⟩ := hLeading
  obtain ⟨z,s,t,q,a,d,R0,X0,J0,Y0,S0,T0,V,B,
    h49c,h50c,h51c,h52c,h53c,hSTc,h54c,h55c,h56c,
    hR0,hX0,hJ0,hY0,hS0,hT0,hT0ne,hV,hB,hBne,
    ht,hq,hS0r,hT0f,hBf,hVdef,ha,hd,hMap54,hBlen,
    hMap50c,hMap52c,hRows60,hRows52,hRows50⟩ := hSixty
  have hSsame : S0=5::T := (List.cons.inj (h53c.symm.trans h53)).2
  have hsplit : s::T0=5::T := hSTc.symm.trans hSsame
  have hs : s=5 := (List.cons.inj hsplit).1
  have hTsame : T0=T := (List.cons.inj hsplit).2
  have hselected := sixty_five_row s t q a d hRows60 hs
  have hVactual : V=aligned T 0 1 := by simpa only [hTsame] using hVdef
  have hBzero : exitCarry B.reverse 0=0 := hq.symm.trans hselected.2.1
  have h54actual : phase54Prefix (11::V)=11::B := by
    simpa only [hselected.2.2.1] using hMap54
  have h56actual : Q 56=3::aligned B 1 0 := by
    simpa only [hselected.2.2.2] using h56c
  obtain ⟨hEdges,h56b,h57b,h58b,h59b,h60b,h61b,
    hMap56,h57f,h57r,h58word,hMap58,h59f,h59r,h60word,hMap60⟩ := hUniform
  have hI : bounded (aligned B 1 0) := by
    intro x hx
    apply h56b x
    rw [h56actual]
    exact List.mem_cons_of_mem 3 hx
  have h56map : phase56Prefix (3::aligned B 1 0)=Q 57++[16] := by
    simpa only [h56actual] using hMap56
  have h56head : (Q 56).headD 0=3 := by
    simp only [h56actual,List.headD_cons]
  have hport := phase56_three_following_port Q hHeadRows h56head
  have hnot : ¬ (T.headD 0=9 ∨ T.headD 0=14) := by
    intro hcandidates
    exact phase52_fiftysix_nine_fourteen_impossible F T V B (Q 57)
      hF hT hV hB hI h57b hFne hFr hcandidates hThead hTr hVactual
      hBzero hCut52 h54actual h56map hport
  have hnot9 : T.headD 0≠9 := fun hh => hnot (Or.inl hh)
  have hnot14 : T.headD 0≠14 := fun hh => hnot (Or.inr hh)
  have hOldBounds := ffba_six_zero_late_leading_bounds (K.headD 0)
    (exitCarry K.tail.reverse 1) (D.headD 0) (R.headD 0)
    (exitCarry R.tail.reverse 0) (E.headD 0) (exitCarry E.reverse 0)
    (U.headD 0) (exitCarry U.tail.reverse 1) hLeadingRows
  have hu : exitCarry U.tail.reverse 1≤1 :=
    ffba_seven_even_tail_bound U 1 hU (by decide)
  have hUquot : (U.headD 0+exitCarry U.tail.reverse 1)/10=1 :=
    (ffba_seven_even_reverse_head U 1 hUne).symm.trans hUr
  have hNewRows := late_head_rows (U.headD 0) (exitCarry U.tail.reverse 1)
    (F.headD 0) (T.headD 0) hOldBounds.2 hu hUquot hFhead hThead hnot9 hnot14
  have hFacts : SevenSixZeroLateHeadFacts Q := by
    simpa only [SevenSixZeroLateHeadFacts,h51,h53,List.tail_cons] using
      (show (T.headD 0=10 ∨ T.headD 0=11 ∨ T.headD 0=12 ∨
          T.headD 0=13 ∨ T.headD 0=15) ∧
        (U.headD 0=10 ∨ U.headD 0=11 ∨ U.headD 0=12) ∧
        (U.headD 0=12 → exitCarry U.tail.reverse 1=1) from
        ⟨hNewRows.2.2,hNewRows.1,hNewRows.2.1⟩)
  exact ⟨hLeadingKeep,hSixtyKeep,hUniformKeep,hHeadRowsKeep,hFacts⟩







theorem returning_phase43_seven_six_zero_late_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    (
    (((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q) ∧
      SevenSixZeroLeadingTrace Q
    ) ∧ SevenSixZeroLateHeadFacts Q := by
  have hkeep := returning_phase43_seven_six_zero_leading Q h hsix hp hk7 h6
  have hUniform := hkeep.1.1.1.2
  have hnew := seven_six_zero_late_heads Q hkeep.2 hkeep.1.1.2.2.2
    hUniform.2.1 hUniform.2.2.1
  exact ⟨hkeep,hnew.2.2.2.2⟩


theorem returning_phase12_two_second9_seven_six_zero_late_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    (
    (((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q) ∧
      SevenSixZeroLeadingTrace Q
    ) ∧ SevenSixZeroLateHeadFacts Q := by
  have hkeep := returning_phase12_two_second9_seven_six_zero_leading Q h P hrow12 h9 hk7 h6
  have hUniform := hkeep.1.1.1.2
  have hnew := seven_six_zero_late_heads Q hkeep.2 hkeep.1.1.2.2.2
    hUniform.2.1 hUniform.2.2.1
  exact ⟨hkeep,hnew.2.2.2.2⟩

#print axioms phase54_eleven_following_factor
#print axioms phase56_three_low_second_one
#print axioms phase56_one_two_source_port
#print axioms phase54_fiftysix_nine_fourteen_preimage
#print axioms phase54_fiftysix_head_nine_impossible
#print axioms phase52_four_following_bound
#print axioms phase52_fiftysix_nine_fourteen_impossible
#print axioms seven_six_zero_late_heads
#print axioms returning_phase43_seven_six_zero_late_heads
#print axioms returning_phase12_two_second9_seven_six_zero_late_heads
end PhaseFortyThreeSevenSixZeroLateHeads
end UniformCapLeftTailDynamics
