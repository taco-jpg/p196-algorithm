import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneFiftyThreeComplete

/-! The SAME third17 word fixes its earlier phase51 prefix.
The phase51 second9 row gives a following head at most12 by the complete
phase50 map, incompatible with the complete phase52 map. The remaining
second14 row has third13 and a literal state5 tail. Both original
records and the complete phase50/52 maps remain in the result.
This is a necessary-source restriction, not a head13 exclusion.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeSixtySources PhaseFiftyOneFiftyThreeComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenEarlierPrefix

private theorem head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil => simp only [List.headD_nil] at hh; omega
  | cons a A =>
    simp only [List.headD_cons] at hh
    simpa only [List.tail_cons,hh]

private theorem selected52
    (j c y s e : Nat) (hs : s=5)
    (h : ThreeSixtyPhase52Rows j c y s e) :
    (j=9 ∨ j=14) ∧ c=1 ∧ y=9 ∧ e=0 := by
  rcases h with h|h|h|h <;> omega

private theorem selected50_nine
    (z r x j c : Nat) (hj : j=9)
    (h : ThreeSixtyPhase50Rows z r x j c) : x=12 := by
  rcases h with h|h|h|h|h <;> omega

private theorem selected50_fourteen
    (z r x j c : Nat) (hj : j=14)
    (h : ThreeSixtyPhase50Rows z r x j c) :
    (z=4 ∧ r=0 ∧ x=8) ∨ (z=8 ∧ r=1 ∧ x=17) := by
  rcases h with h|h|h|h|h <;> omega

private theorem selected_head_positive (j : Nat) (hj : j=9 ∨ j=14) :
    0<j := by omega

private theorem bit_padding (r : Nat) (hr : r≤1) :
    (12+r)%10=2+r ∧ (15+r)%10=5+r ∧
      (7+r)%10=7+r ∧ (5+r)+1=6+r := by
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

private theorem low_padding_head_bound
    (G P : List Nat) (e : Nat) (he : e≤1)
    (hm : paddedScan G 1 0 (2+e) 8=P++[16]) :
    P.headD 0≤12 := by
  cases P with
  | nil => exact (by decide : (0:Nat)≤12)
  | cons p P =>
    have hh := congrArg (fun W : List Nat => W.headD 0) hm
    cases G with
    | nil =>
      change 9+(2+e)=p at hh
      simp only [List.headD_cons]
      omega
    | cons g G =>
      rw [padded_scan_cons] at hh
      simp only [List.cons_append,List.headD_cons] at hh
      have hmod : (g+1)%10<10 := Nat.mod_lt _ (by decide)
      simp only [List.headD_cons]
      omega

private theorem small_reverse_one_cell
    (p t : Nat) (hp : p≤12) (ht : t≤1)
    (hr : (p+t)/10=1)
    (he : ((p%10+(p+t)%10)+1)%10+9=17) : False := by
  have hpCases : p=9 ∨ p=10 ∨ p=11 ∨ p=12 := by omega
  have htCases : t=0 ∨ t=1 := by omega
  rcases hpCases with rfl|rfl|rfl|rfl <;>
    rcases htCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hr he <;> omega

private theorem small_reverse_one_map_impossible
    (P C : List Nat) (hP : bounded P)
    (hPr : exitCarry P.reverse 1=1) (hp : P.headD 0≤12)
    (hm : paddedScan (aligned P 0 1) 1 1 9 4=(17::C)++[10]) :
    False := by
  cases P with
  | nil =>
    have hh := congrArg (fun W : List Nat => W.headD 0) hm
    change 14=17 at hh
    omega
  | cons p A =>
    have hA : bounded A := fun x hx => hP x (List.mem_cons_of_mem p hx)
    have ht : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hr : (p+exitCarry A.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hPr
    have hp12 : p≤12 := by simpa only [List.headD_cons] using hp
    have hh := congrArg (fun W : List Nat => W.headD 0) hm
    rw [aligned_cons,padded_scan_cons] at hh
    simp only [List.cons_append,List.headD_cons,Nat.add_zero] at hh
    exact small_reverse_one_cell p (exitCarry A.reverse 1) hp12 ht hr hh

private theorem nine_row_impossible
    (X P C : List Nat) (hX : bounded X) (hP : bounded P)
    (hx : X.headD 0=12) (hPr : exitCarry P.reverse 1=1)
    (hMap50 : phase50SevenResidual X 15=(9::P)++[16])
    (hZero : exitCarry (aligned P 0 1).reverse 1=0)
    (hMap52 : phase52FifteenResidual (9::aligned P 0 1)=(5::17::C)++[10]) :
    False := by
  have hXword : X=12::X.tail := head_word X 12 (by decide) hx
  have hXt : bounded X.tail := by
    intro x hx'
    apply hX x
    rw [hXword]
    exact List.mem_cons_of_mem 12 hx'
  have he : exitCarry X.tail.reverse 0≤1 := exit_bound X.tail.reverse 0 (by decide)
    (fun x hx' => hXt x (List.mem_reverse.mp hx'))
  have h50 : paddedScan X.tail 1 0
      (2+exitCarry X.tail.reverse 0) 8=P++[16] := by
    change paddedScan X 1 0 ((15+exitCarry X.reverse 0)%10) 8=(9::P)++[16] at hMap50
    have hh := congrArg List.tail hMap50
    rw [hXword,padded_scan_cons] at hh
    simp only [List.cons_append,List.tail_cons] at hh
    have hm := (bit_padding (exitCarry X.tail.reverse 0) he).1
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hm] using hh
  have hBound := low_padding_head_bound X.tail P (exitCarry X.tail.reverse 0) he h50
  have h52 : paddedScan (aligned P 0 1) 1 1 9 4=(17::C)++[10] := by
    change paddedScan (9::aligned P 0 1) 1 1
      (5+exitCarry (9::aligned P 0 1).reverse 1) 4=(5::17::C)++[10] at hMap52
    have hh := congrArg List.tail hMap52
    rw [padded_scan_cons] at hh
    simpa only [List.cons_append,List.tail_cons,hZero,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  exact small_reverse_one_map_impossible P C hP hPr hBound h52

private theorem thirteen_cell
    (p t g q : Nat) (hp : p≤18) (ht : t≤1)
    (hr : (p+t)/10=1)
    (hg : g=(p+1)%10+(p+t)%10)
    (hq : (g+q)/10=0)
    (he : (g+1)%10+9=17) : p=13 ∧ t=0 ∧ g=7 := by
  have hg7 : g=7 := by omega
  have hpCases : p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨
      p=14 ∨ p=15 ∨ p=16 ∨ p=17 ∨ p=18 := by omega
  have htCases : t=0 ∨ t=1 := by omega
  rcases hpCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases htCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hr hg <;> omega

structure SeventeenPhase51PrefixData
    (Q : Nat → List Nat) (C A : List Nat) : Prop where
  returning : ReturningLeftCap 0 Q
  earlier : ThreeSixtySourceTrace Q
  complete51_53 : FiftyOneFiftyThreeTrace Q
  word53 : Q 53=[9,5,17]++C
  word51 : Q 51=7::14::13::A
  word52 : Q 52=15::9::7::aligned A 1 1
  canonical51 : A=(Q 51).drop 3
  bounded51 : bounded A
  image52_bounded : bounded (aligned A 1 1)
  nonempty51 : A≠[]
  reverse51 : exitCarry A.reverse 1=0
  forward51 : exitCarry A 1=1
  state51 : Terminal16State (A++[16,16]) 5
  residual52 : paddedScan (aligned A 1 1) 0 1
    (7+exitCarry (aligned A 1 1).reverse 1) 4=C++[10]
  residual50 : phase50SevenResidual (Q 50).tail 15=(14::13::A)++[16]
  rows49_50 : ((Q 49).tail.headD 0=4 ∧
      exitCarry ((Q 49).drop 2).reverse 0=0 ∧ (Q 50).tail.headD 0=8) ∨
    ((Q 49).tail.headD 0=8 ∧
      exitCarry ((Q 49).drop 2).reverse 0=1 ∧ (Q 50).tail.headD 0=17)

theorem phase53_seventeen_phase51_complete_prefix
    (Q : Nat → List Nat) (C : List Nat)
    (hReturn : ReturningLeftCap 0 Q)
    (hThree : ThreeSixtySourceTrace Q) (h53 : Q 53=[9,5,17]++C) :
    ∃ A, SeventeenPhase51PrefixData Q C A := by
  have hKeep := returning_phase51_fiftythree_complete Q hReturn
  have hFull := hKeep.2.2
  have hFullKeep : FiftyOneFiftyThreeTrace Q := hFull
  have hThreeKeep : ThreeSixtySourceTrace Q := hThree
  obtain ⟨hEdges,hQ51,hQ52,hQ53,h51f,h51r,hAligned,hMap52Full,hMap53Full,
    h53r,h51Rows,hSuffix⟩ := hFull
  obtain ⟨z,s,t,q,a,d,R,X,J,Y,S,T,V,B,
    hWord49,hWord50,hWord51,hWord52,hWord53Old,hST,h54,h55,h56,hR,hX,hJ,hY,hS,
    hT,hTne,hV,hB,hBne,ht,hq,hSr,hTf,hBf,hVDef,ha,hd,hMap54,hLength54,
    hMap50,hMap52,hRows60,hRows52,hRows50⟩ := hThree
  have hSword : S=5::17::C := by
    have hh := (List.cons.inj (hWord53Old.symm.trans h53)).2
    simpa only [List.cons_append,List.nil_append] using hh
  have hs5 : s=5 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) (hST.symm.trans hSword)
    simpa only [List.headD_cons] using hh
  have hSelected := selected52 (J.headD 0) (exitCarry J.tail.reverse 1)
    (Y.headD 0) s (exitCarry Y.tail.reverse 1) hs5 hRows52
  have hJne : J≠[] := by
    intro hn
    have hh : (0:Nat)<0 := by
      simpa only [hn,List.headD_nil] using selected_head_positive (J.headD 0) hSelected.1
    exact (Nat.lt_irrefl 0) hh
  obtain ⟨j,P,hJword⟩ := List.exists_cons_of_ne_nil hJne
  have hj : j=9 ∨ j=14 := by
    simpa only [hJword,List.headD_cons] using hSelected.1
  have hPr : exitCarry P.reverse 1=1 := by
    simpa only [hJword,List.tail_cons] using hSelected.2.1
  have hP : bounded P := fun x hx => hJ x
    (by rw [hJword]; exact List.mem_cons_of_mem j hx)
  have hJr : exitCarry J.reverse 1=1 := by
    rw [hJword,List.reverse_cons,exit_append]
    change (j+exitCarry P.reverse 1)/10=1
    rcases hj with rfl|rfl <;>
      simp only [hPr,Nat.reduceAdd,Nat.reduceDiv]
  have hYdef : Y=aligned J 0 1 := by
    have hh := hAligned
    rw [hWord52,hWord51,aligned_cons,hJr] at hh
    have he : 15::Y=15::aligned J 0 1 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
    exact (List.cons.inj he).2
  have hj14 : j=14 := by
    rcases hj with hj9|hj14
    · have hx12 : X.headD 0=12 := selected50_nine z (exitCarry R.reverse 0)
        (X.headD 0) (J.headD 0) (exitCarry J.tail.reverse 1)
        (by simpa only [hJword,List.headD_cons] using hj9) hRows50
      have hYword : Y=9::aligned P 0 1 := by
        rw [hYdef,hJword,aligned_cons]
        simp only [hj9,hPr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      have hGzero : exitCarry (aligned P 0 1).reverse 1=0 := by
        simpa only [hYword,List.tail_cons] using hSelected.2.2.2
      have h50nine : phase50SevenResidual X 15=(9::P)++[16] := by
        simpa only [hJword,hj9] using hMap50
      have h52nine : phase52FifteenResidual (9::aligned P 0 1)=(5::17::C)++[10] := by
        simpa only [hYword,hSword] using hMap52
      exact False.elim (nine_row_impossible X P C hX hP hx12 hPr h50nine hGzero h52nine)
    · exact hj14
  have hYword : Y=9::aligned P 1 1 := by
    rw [hYdef,hJword,aligned_cons]
    simp only [hj14,hPr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hGzero : exitCarry (aligned P 1 1).reverse 1=0 := by
    simpa only [hYword,List.tail_cons] using hSelected.2.2.2
  have hCut52 : paddedScan (aligned P 1 1) 1 1 9 4=(17::C)++[10] := by
    change paddedScan Y 1 1 (5+exitCarry Y.reverse 1) 4=S++[10] at hMap52
    have hh := congrArg List.tail hMap52
    rw [hYword,padded_scan_cons,hSword] at hh
    simpa only [List.cons_append,List.tail_cons,hGzero,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  have hPne : P≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by
      simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left,exitCarry] using hGzero
    exact (by decide : ¬((1:Nat)=0)) hh
  obtain ⟨p,A,hPword⟩ := List.exists_cons_of_ne_nil hPne
  have hp : p≤18 := hP p (by rw [hPword]; exact List.mem_cons_self)
  have hA : bounded A := fun x hx => hP x
    (by rw [hPword]; exact List.mem_cons_of_mem p hx)
  have hAbit : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  let g := (p+1)%10+(p+exitCarry A.reverse 1)%10
  let M := aligned A ((p+1)/10) 1
  have hGword : aligned P 1 1=g::M := by
    simp only [hPword,aligned_cons,g,M]
  have hPort : (p+exitCarry A.reverse 1)/10=1 := by
    simpa only [hPword,List.reverse_cons,exit_append,exitCarry] using hPr
  have hImagePort : (g+exitCarry M.reverse 1)/10=0 := by
    simpa only [hGword,List.reverse_cons,exit_append,exitCarry] using hGzero
  have hHead : (g+1)%10+9=17 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut52
    rw [hGword,padded_scan_cons] at hh
    simpa only [List.cons_append,List.headD_cons] using hh
  have hCell := thirteen_cell p (exitCarry A.reverse 1) g (exitCarry M.reverse 1)
    hp hAbit hPort rfl hImagePort hHead
  have hp13 : p=13 := hCell.1
  have hAr : exitCarry A.reverse 1=0 := hCell.2.1
  have hGword13 : aligned P 1 1=7::aligned A 1 1 := by
    rw [hPword,aligned_cons]
    simp only [hp13,hAr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have h51word : Q 51=7::14::13::A := by
    simpa only [hJword,hj14,hPword,hp13] using hWord51
  have h52word : Q 52=15::9::7::aligned A 1 1 := by
    simpa only [hYword,hGword13] using hWord52
  have hImageA : bounded (aligned A 1 1) := fun x hx => hQ52 x
    (by rw [h52word]; exact List.mem_cons_of_mem 15 (List.mem_cons_of_mem 9 (List.mem_cons_of_mem 7 hx)))
  have hImageABit : exitCarry (aligned A 1 1).reverse 1≤1 :=
    exit_bound (aligned A 1 1).reverse 1 (by decide)
      (fun x hx => hImageA x (List.mem_reverse.mp hx))
  have hResidual52 : paddedScan (aligned A 1 1) 0 1
      (7+exitCarry (aligned A 1 1).reverse 1) 4=C++[10] := by
    have hh := congrArg List.tail hCut52
    rw [hGword13,padded_scan_cons] at hh
    simp only [List.cons_append,List.tail_cons] at hh
    have hm := (bit_padding (exitCarry (aligned A 1 1).reverse 1) hImageABit).2.2.1
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hm] using hh
  have hAf : exitCarry A 1=1 := by
    simpa only [h51word,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h51f
  have hXbit : exitCarry X.reverse 0≤1 := exit_bound X.reverse 0 (by decide)
    (fun x hx => hX x (List.mem_reverse.mp hx))
  have hPadding := (bit_padding (exitCarry X.reverse 0) hXbit).2.1
  have hCut50 : paddedScan X 1 0 (5+exitCarry X.reverse 0) 8=J++[16] := by
    change paddedScan X 1 0 ((15+exitCarry X.reverse 0)%10) 8=J++[16] at hMap50
    simpa only [hPadding] using hMap50
  have hJState : Terminal16State (J++[16,16]) 6 := by
    have hh := padded_terminal16_state X (J++[16]) 1 0
      (5+exitCarry X.reverse 0) 8 6 hX (by decide) (by decide) (by decide)
      (bit_padding (exitCarry X.reverse 0) hXbit).2.2.2 hCut50.symm
    simpa only [List.append_assoc,List.cons_append,List.nil_append,Nat.reduceAdd] using hh
  have hPState : Terminal16State (P++[16,16]) 8 := by
    have hh := terminal16_normal_step (P++[16,16]) 6 14
      (by simpa only [hJword,hj14,List.cons_append] using hJState)
      (by decide) (by decide)
    exact hh
  have hAState : Terminal16State (A++[16,16]) 5 := by
    have hh := terminal16_normal_step (A++[16,16]) 8 13
      (by simpa only [hPword,hp13,List.cons_append] using hPState)
      (by decide) (by decide)
    exact hh
  have hAne : A≠[] := by
    intro hn
    have hh : (16:Nat)≤15 := by
      simpa only [hn,List.nil_append,List.cons_append,List.headD_cons,Nat.reduceAdd] using
        (terminal16_head_bounds (A++[16,16]) 5 hAState).2
    exact (by decide : ¬((16:Nat)≤15)) hh
  have hRows := selected50_fourteen z (exitCarry R.reverse 0)
    (X.headD 0) (J.headD 0) (exitCarry J.tail.reverse 1)
    (by simpa only [hJword,List.headD_cons] using hj14) hRows50
  refine ⟨A,hReturn,hThreeKeep,hFullKeep,h53,h51word,h52word,?_,hA,hImageA,hAne,
    hAr,hAf,hAState,hResidual52,?_,?_⟩
  · exact (congrArg (fun W : List Nat => W.drop 3) h51word).symm
  · simpa only [hWord50,hJword,hj14,hPword,hp13,List.tail_cons] using hMap50
  · simpa only [hWord49,hWord50,List.tail_cons,List.headD_cons,List.drop] using hRows

#print axioms phase53_seventeen_phase51_complete_prefix
end PhaseFiftyThreeSeventeenEarlierPrefix
end UniformCapLeftTailDynamics
