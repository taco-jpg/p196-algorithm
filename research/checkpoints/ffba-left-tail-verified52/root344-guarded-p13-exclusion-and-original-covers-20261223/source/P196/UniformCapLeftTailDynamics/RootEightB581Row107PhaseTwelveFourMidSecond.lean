import P196.UniformCapLeftTailDynamics.RootEightAlignedLowOnePositiveReverseHead

/-! Exact two-cell phase12 transport after source4 with next coefficient
between5 and8. The target begins14,2*d+s-1, and its latter head is
at least14 because both retained target reverse ports are positive.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates AlignedLowOnePositiveReverseHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseTwelveFourMidSecond

theorem phase12_four_mid_second_prefix
    (d : Nat) (J R : List Nat) (hd5 : 5≤d) (hd8 : d≤8)
    (hMap : AlignedPaddedState (4::d::J) (R++[4]) 0 1 0 6 2 0)
    (hR : bounded R) (hRImage : bounded (aligned R 0 0))
    (hRReverse : exitCarry R.reverse 0=1)
    (hRImageReverse : exitCarry (aligned R 0 0).reverse 0=1) :
    ∃ P, R=14::(2*d+exitCarry J.reverse 1-1)::P ∧
      14≤2*d+exitCarry J.reverse 1-1 ∧
      exitCarry ((2*d+exitCarry J.reverse 1-1)::P).reverse 0=1 ∧
      exitCarry (aligned ((2*d+exitCarry J.reverse 1-1)::P) 1 0).reverse 0=1 := by
  have hJ : bounded J := fun z hz => hMap.source_bounded z
    (List.mem_cons_of_mem 4 (List.mem_cons_of_mem d hz))
  let s := exitCarry J.reverse 1
  have hs : s≤1 := exit_bound J.reverse 1 (by decide)
    (fun z hz => hJ z (List.mem_reverse.mp hz))
  have hdDiv : d/10=0 := by omega
  have hdMod : d%10=d := by omega
  have hdsDiv : (d+s)/10=0 := by omega
  have hdsMod : (d+exitCarry J.reverse 1)%10=d+s := by
    change (d+s)%10=d+s
    omega
  have hDReverse : exitCarry (d::J).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,s] using hdsDiv
  let g := 2*d+s
  let G := aligned J 0 1
  have hSum : d+(d+s)=g := by dsimp only [g]; omega
  have hImage : aligned (4::d::J) 0 1=8::g::G := by
    simp only [aligned_cons,hDReverse,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,hdDiv,hdMod,hdsMod,hSum,G]
  have hG : bounded G := fun z hz => hMap.image_bounded z
    (by rw [hImage]; exact List.mem_cons_of_mem 8 (List.mem_cons_of_mem g hz))
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hgBounds : 10≤g ∧ g≤17 := by dsimp only [g]; omega
  have hImageTailDiv : (g+u)/10=1 := by omega
  have hImageTailReverse : exitCarry (g::G).reverse 0=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,u] using hImageTailDiv
  have hImageReverse : exitCarry (aligned (4::d::J) 0 1).reverse 0=0 := by
    rw [hImage,List.reverse_cons,exit_append]
    change (8+exitCarry (g::G).reverse 0)/10=0
    rw [hImageTailReverse]
    decide
  obtain ⟨i,p,hi,hBalance,hScan⟩ := hMap.scan
  have hBalanceSix : p+i=6 := by
    simpa only [hImageReverse,Nat.add_zero] using hBalance
  have hFirstDiv : (8+i)/10=0 := by omega
  have hFirstHead : (8+i)%10+p=14 := by omega
  have hSecondHead : g%10+9=g-1 := by omega
  have hSecondDiv : g/10=1 := by omega
  have hSecondPad : (g+exitCarry G.reverse 0)%10=g-10+u := by
    change (g+u)%10=g-10+u
    omega
  let T := paddedScan G 1 0 (g-10+u) 2
  have hPrefix : 14::(g-1)::T=R++[4] := by
    simpa only [hImage,padded_scan_cons,hImageTailReverse,hFirstDiv,hFirstHead,
      hSecondHead,hSecondDiv,hSecondPad,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,T] using hScan
  obtain ⟨r,K,hRshape⟩ : ∃ r K, R=r::K := by
    cases R with
    | nil =>
      have hh := congrArg (fun W : List Nat => W.headD 0) hPrefix
      have hBad : (14:Nat)=4 := by
        simpa only [List.nil_append,List.headD_cons] using hh
      omega
    | cons r K => exact ⟨r,K,rfl⟩
  have hrFourteen : r=14 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hPrefix
    have hForward : (14:Nat)=r := by
      simpa only [hRshape,List.cons_append,List.headD_cons] using hh
    exact hForward.symm
  obtain ⟨y,P,hKshape⟩ : ∃ y P, K=y::P := by
    cases K with
    | nil =>
      have hh := congrArg (fun W : List Nat => W.tail.headD 0) hPrefix
      have hBad : g-1=4 := by
        simpa only [hRshape,List.cons_append,List.nil_append,
          List.tail_cons,List.headD_cons] using hh
      omega
    | cons y P => exact ⟨y,P,rfl⟩
  have hyValue : y=g-1 := by
    have hh := congrArg (fun W : List Nat => W.tail.headD 0) hPrefix
    have hForward : g-1=y := by
      simpa only [hRshape,hKshape,List.cons_append,List.tail_cons,
        List.headD_cons] using hh
    exact hForward.symm
  have hRword : R=14::(g-1)::P := by
    simpa only [hrFourteen,hKshape,hyValue] using hRshape
  let W := (g-1)::P
  have hW : bounded W := fun z hz => hR z
    (by rw [hRword]; exact List.mem_cons_of_mem 14 hz)
  let t := exitCarry W.reverse 0
  have ht : t≤1 := exit_bound W.reverse 0 (by decide)
    (fun z hz => hW z (List.mem_reverse.mp hz))
  let H := aligned W 1 0
  have hFourteenMod : (14+exitCarry W.reverse 0)%10=4+t := by
    change (14+t)%10=4+t
    omega
  have hTargetForm : aligned R 0 0=(8+t)::H := by
    have hSum : 4+(4+t)=8+t := by omega
    simp only [hRword,aligned_cons,Nat.add_zero,Nat.reduceMod,Nat.reduceDiv,
      hFourteenMod,hSum,H,W]
  have hH : bounded H := fun z hz => hRImage z
    (by rw [hTargetForm]; exact List.mem_cons_of_mem (8+t) hz)
  let w := exitCarry H.reverse 0
  have hw : w≤1 := exit_bound H.reverse 0 (by decide)
    (fun z hz => hH z (List.mem_reverse.mp hz))
  have hTargetCell : (8+t+w)/10=1 := by
    simpa only [hTargetForm,List.reverse_cons,exit_append,exitCarry,w]
      using hRImageReverse
  have htOne : t=1 := by omega
  have hwOne : w=1 := by omega
  have hLower : 14≤g-1 := by
    have hh := aligned_low_one_double_positive_head_lower W hW hH htOne hwOne
    simpa only [W,List.headD_cons] using hh
  refine ⟨P,?_,?_,?_,?_⟩
  · simpa only [g,s] using hRword
  · simpa only [g,s] using hLower
  · simpa only [t,W,g,s] using htOne
  · simpa only [w,H,W,g,s] using hwOne

end B581Row107PhaseTwelveFourMidSecond
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseTwelveFourMidSecond.phase12_four_mid_second_prefix
