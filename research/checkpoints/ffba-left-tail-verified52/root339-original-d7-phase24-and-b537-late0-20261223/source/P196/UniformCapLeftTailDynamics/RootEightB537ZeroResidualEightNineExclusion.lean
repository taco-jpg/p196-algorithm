import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroResidualTransport

/-! The exact zero-source three-map residual cannot begin8,9.
The proof consumes existing complete tail maps and the current five-case
head contract. All source/image carries remain distinct.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B537Q11ZeroHeadScalar B537Q11ZeroResidualSources B537Q11ZeroResidualTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ZeroResidualEightNineExclusion

theorem aligned_nine_zero_eight_head_seventeen
    (A Y : List Nat) (t : Nat)
    (h : AlignedPaddedState (9::A) Y 0 1 0 8 t 0) :
    Y.headD 0=17 := by
  have hA : bounded A := fun a ha => h.source_bounded a (List.mem_cons_of_mem 9 ha)
  let s := exitCarry A.reverse 1
  have hs : s≤1 := exit_bound A.reverse 1 (by decide)
    (fun a ha => hA a (List.mem_reverse.mp ha))
  have hSource : (9+s)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,s] using h.source_reverse
  have hsZero : s=0 := by omega
  let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
  have hAlign :
      N152CarrySeparation.NeutralRunInverse.aligned (9::A) 0 1=18::G := by
    simp only [aligned_cons,s,hsZero,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hG : bounded G := fun a ha => h.image_bounded a
    (by rw [hAlign]; exact List.mem_cons_of_mem 18 ha)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  obtain ⟨i,p,hi,hBalance,hMap⟩ := h.scan
  have hBalance' : p+i=8+(18+u)/10 := by
    simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,u] using hBalance
  have hHead : (18+i)%10+p=Y.headD 0 := by
    have he := congrArg (fun xs : List Nat => xs.headD 0) hMap
    simpa only [hAlign,padded_scan_cons,List.headD_cons] using he
  omega

theorem aligned_seventeen_one_seven_head_lower
    (A Y : List Nat) (t : Nat)
    (h : AlignedPaddedState (17::A) Y 0 0 0 7 t 1) :
    12≤Y.headD 0 := by
  have hA : bounded A := fun a ha => h.source_bounded a (List.mem_cons_of_mem 17 ha)
  let s := exitCarry A.reverse 0
  have hs : s≤1 := exit_bound A.reverse 0 (by decide)
    (fun a ha => hA a (List.mem_reverse.mp ha))
  let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 0
  have hAlign :
      N152CarrySeparation.NeutralRunInverse.aligned (17::A) 0 0=(14+s)::G := by
    have hsCases : s=0 ∨ s=1 := by omega
    rcases hsCases with hsCase | hsCase
    all_goals
      simp only [aligned_cons,s,hsCase,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hG : bounded G := fun a ha => h.image_bounded a
    (by rw [hAlign]; exact List.mem_cons_of_mem (14+s) ha)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  obtain ⟨i,p,hi,hBalance,hMap⟩ := h.scan
  have hBalance' : p+i=7+(14+s+u)/10 := by
    simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,u] using hBalance
  have hHead : (14+s+i)%10+p=Y.headD 0 := by
    have he := congrArg (fun xs : List Nat => xs.headD 0) hMap
    simpa only [hAlign,padded_scan_cons,List.headD_cons] using he
  omega

theorem b537_zero_residual_eight_nine_impossible
    (R C T E : List Nat)
    (hHeads : B537ZeroResidualHeads R C T E)
    (hMaps : B537ZeroResidualTailMaps R C T E)
    (hPrefix : R.take 2=[8,9]) : False := by
  let A := R.drop 2
  have hRWord : R=8::9::A := by
    simpa only [A,hPrefix,List.cons_append,List.nil_append] using
      (List.take_append_drop 2 R).symm
  have hHeads' : B537ZeroResidualHeads (8::9::A) C T E := by
    rw [←hRWord]
    exact hHeads
  have hMaps' : B537ZeroResidualTailMaps (8::9::A) C T E := by
    rw [←hRWord]
    exact hMaps
  obtain ⟨c,D,hCWord⟩ := List.exists_cons_of_ne_nil hHeads'.2.1
  obtain ⟨t,F,hTWord⟩ := List.exists_cons_of_ne_nil hHeads'.2.2.1
  subst C
  subst T
  have hCases := hHeads'.2.2.2.2
  simp only [List.headD_cons,List.tail_cons] at hCases
  have hFixed : c=7 ∧ exitCarry (9::A).reverse 1=0 := by
    rcases hCases with h6 | h7a | h7b | h8a | h8b <;> omega
  have hFirst : AlignedPaddedState (9::A) (D++[4]) 0 1 0 8 2 0 := by
    simpa only [List.tail_cons,List.headD_cons,hFixed.1,hFixed.2,Nat.reduceAdd]
      using hMaps'.1
  have hDHead := aligned_nine_zero_eight_head_seventeen A (D++[4]) 2 hFirst
  cases D with
  | nil =>
    simp only [List.nil_append,List.headD_cons] at hDHead
    omega
  | cons d D0 =>
    have hd17 : d=17 := by
      simpa only [List.cons_append,List.headD_cons] using hDHead
    subst d
    have hDNotZero : exitCarry (17::D0).reverse 0≠0 := by
      intro hz
      have hz' : (17+exitCarry D0.reverse 0)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hz
      omega
    have hLast : t=6 ∧ exitCarry F.reverse 1=0 := by
      rcases hCases with h6 | h7a | h7b | h8a | h8b <;> omega
    have hDBit : exitCarry (17::D0).reverse 0≤1 := by
      simpa only [List.tail_cons] using hMaps'.2.1.source_reverse_bit
    have hDOne : exitCarry (17::D0).reverse 0=1 := by omega
    have hSecond : AlignedPaddedState (17::D0) (F++[16]) 0 0 0 7 8 1 := by
      simpa only [List.tail_cons,List.headD_cons,hLast.1,hDOne,Nat.reduceAdd]
        using hMaps'.2.1
    have hFHead := aligned_seventeen_one_seven_head_lower D0 (F++[16]) 8 hSecond
    cases F with
    | nil =>
      have hBad := hLast.2
      simp only [List.reverse_nil,exitCarry] at hBad
    | cons f F0 =>
      have hFZero : (f+exitCarry F0.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hLast.2
      have hFLower : 12≤f := by
        simpa only [List.cons_append,List.headD_cons] using hFHead
      omega

#print axioms aligned_nine_zero_eight_head_seventeen
#print axioms aligned_seventeen_one_seven_head_lower
#print axioms b537_zero_residual_eight_nine_impossible
end B537ZeroResidualEightNineExclusion
end UniformCapLeftTailDynamics
