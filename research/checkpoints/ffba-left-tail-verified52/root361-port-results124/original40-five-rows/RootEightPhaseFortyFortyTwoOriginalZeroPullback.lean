import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Original40 state5 and complete original42 remove genuine earlier rows.
Every surviving source prefix keeps its full remaining map and terminal state.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseFortyFortyTwoOriginalZeroPullback

def sourceImageHead (x i r : Nat) : Nat := (x+i)%10+(x+r)%10

abbrev PriorOutput (l a d : Nat) : Prop :=
  (l=9 ∧ a=10 ∧ (d=11 ∨ d=15)) ∨
  (l=9 ∧ a=12 ∧ (d=12 ∨ d=14 ∨ d=16 ∨ d=18)) ∨
  (l=14 ∧ a=10 ∧ d=5) ∨
  (l=14 ∧ a=12 ∧ (d=4 ∨ d=6 ∨ d=8 ∨ d=9))

abbrev FirstRows (c l r : Nat) : Prop :=
  (c=6 ∧ l=9 ∧ r=0) ∨ (c=8 ∧ l=14 ∧ r=1)

abbrev SecondRows (c l a v s : Nat) : Prop :=
  (c=6 ∧ l=9 ∧ a=10 ∧ v=3 ∧ s=1) ∨
  (c=6 ∧ l=9 ∧ a=10 ∧ v=8 ∧ s=0) ∨
  (c=6 ∧ l=9 ∧ a=12 ∧ v=9 ∧ s=0) ∨
  (c=8 ∧ l=14 ∧ a=10 ∧ v=11 ∧ s=0) ∨
  (c=8 ∧ l=14 ∧ a=12 ∧ v=12 ∧ s=0)

abbrev SurvivingRows (c l a d v b r : Nat) : Prop :=
  (c=6 ∧ l=9 ∧ a=10 ∧ d=11 ∧ v=3 ∧ b=12 ∧ r=0) ∨
  (c=6 ∧ l=9 ∧ a=10 ∧ d=11 ∧ v=8 ∧ b=6 ∧ r=1) ∨
  (c=6 ∧ l=9 ∧ a=10 ∧ d=15 ∧ v=8 ∧ b=8 ∧ r=1) ∨
  (c=6 ∧ l=9 ∧ a=12 ∧ d=16 ∧ v=9 ∧ b=8 ∧ r=0) ∨
  (c=6 ∧ l=9 ∧ a=12 ∧ d=18 ∧ v=9 ∧ b=9 ∧ r=0)

private theorem three_length (n m : Nat)
    (h : n+1=(m+1+1+1)+1) : n=m+3 := by omega

private theorem first_tail_length (n m : Nat)
    (h : n+1=m+3) : n=m+2 := by omega

private theorem second_tail_length (n m : Nat)
    (h : n+1=m+2) : n=m+1 := by omega

private theorem length_nonempty (W : List Nat) (n k : Nat)
    (hk : 0<k) (h : W.length=n+k) : W≠[] := by
  intro hz
  have hh := h
  simp only [hz,List.length_nil] at hh
  omega

private theorem first_rows
    (c r q l : Nat) (hc : c≤18) (hr : r≤1) (hq : q≤1)
    (hl : l=9 ∨ l=14) (hReverse : (c+r)/10=0)
    (hLower : 5≤c+1)
    (hHead : (sourceImageHead c 0 r+1)%10+5+
      (sourceImageHead c 0 r+q)/10=l) :
    FirstRows c l r ∨ (c=4 ∧ l=14 ∧ r=0) := by
  have hc9 : c≤9 := by omega
  have hcs : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨
    c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  rcases hl with rfl|rfl
  all_goals rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hrs with rfl|rfl
  all_goals rcases hqs with rfl|rfl
  all_goals simp_all only [FirstRows,sourceImageHead,Nat.reduceAdd,
    Nat.reduceDiv,Nat.reduceMod]
  all_goals (first | decide | omega)

private theorem first_coefficients (c l r q : Nat)
    (h : FirstRows c l r) (hq : q≤1) :
    c/10=0 ∧ sourceImageHead c 0 r=2*c+r ∧
      (2*c+r+1)/10=1 ∧ (2*c+r+q)/10=1 ∧
      (2*c+r+q)%10=(2*c+r-10)+q ∧ 5≤c ∧ c≤5+9 := by
  have hqs : q=0 ∨ q=1 := by omega
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals rcases hqs with rfl|rfl
  all_goals decide

private theorem second_rows
    (c l r v s q a : Nat)
    (hFirst : FirstRows c l r) (ha : a=10 ∨ a=12)
    (hv : v≤18) (hs : s≤1) (hq : q≤1)
    (hReverse : (v+s)/10=r)
    (hLo : c-5≤v+1) (hHi : v≤c-5+10)
    (hHead : (sourceImageHead v 0 s+1)%10+(2*c+r-10)+
      (sourceImageHead v 0 s+q)/10=a) :
    SecondRows c l a v s := by
  have hvs : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨
    v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨
    v=13 ∨ v=14 ∨ v=15 ∨ v=16 ∨ v=17 ∨ v=18 := by omega
  have hss : s=0 ∨ s=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  rcases hFirst with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals rcases ha with rfl|rfl
  all_goals rcases hvs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hss with rfl|rfl
  all_goals rcases hqs with rfl|rfl
  all_goals simp_all only [SecondRows,sourceImageHead,Nat.reduceMul,Nat.reduceAdd,
    Nat.reduceSub,Nat.reduceDiv,Nat.reduceMod]
  all_goals (first | decide | omega)

private theorem second_normal (c l a v s : Nat)
    (h : SecondRows c l a v s) :
    c-5≤v ∧ v≤c-5+9 := by
  rcases h with h|h|h|h|h
  all_goals omega

private theorem second_padding (c l a v s q : Nat)
    (h : SecondRows c l a v s) (hq : q≤1) :
    (sourceImageHead v 0 s+q)%10=sourceImageHead v 0 s%10+q := by
  have hqs : q=0 ∨ q=1 := by omega
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals rcases hqs with rfl|rfl
  all_goals decide

private theorem third_rows
    (c l a d v s b r q : Nat)
    (hSecond : SecondRows c l a v s) (hPrior : PriorOutput l a d)
    (hb : b≤18) (hr : r≤1) (hq : q≤1)
    (hReverse : (b+r)/10=s)
    (hLo : v-(c-5)≤b+1) (hHi : b≤v-(c-5)+10)
    (hHead : (sourceImageHead b (v/10) r+
        (sourceImageHead v 0 s+1)/10)%10+
      sourceImageHead v 0 s%10+(sourceImageHead b (v/10) r+q)/10=d) :
    SurvivingRows c l a d v b r ∨
      (c=6 ∧ l=9 ∧ a=12 ∧ d=14 ∧ v=9 ∧ b=7 ∧ r=0) := by
  have hbs : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨
    b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨
    b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  rcases hSecond with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals rcases hbs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hrs with rfl|rfl
  all_goals rcases hqs with rfl|rfl
  all_goals simp_all only [PriorOutput,SurvivingRows,sourceImageHead,
    Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.reduceDiv,Nat.reduceMod]
  all_goals (first | decide | omega)

private theorem surviving_shape (c l a d v b r : Nat)
    (h : SurvivingRows c l a d v b r) :
    c=6 ∧ l=9 ∧ v/10=0 := by
  rcases h with h|h|h|h|h
  all_goals omega

structure OriginalFortyTwoCut
    (C U : List Nat) (l a d v b : Nat) (T : List Nat) : Prop where
  source_word : C=6::v::b::T
  target_first : l=9
  bounded_tail : bounded T
  bounded_image : bounded (aligned T (b/10) 1)
  forward_tail : exitCarry T (b/10)=1
  third_state : Terminal16State ((b::T)++[10,13]) (v-1)
  rows : SurvivingRows 6 l a d v b (exitCarry T.reverse 1)
  original_full42 : paddedScan (aligned C 0 1) 1 0
    (5+exitCarry (aligned C 0 1).reverse 0) 2=(l::a::d::U)++[4]
  full_residual :
    paddedScan (aligned T (b/10) 1)
      ((sourceImageHead b 0 (exitCarry T.reverse 1)+
        (sourceImageHead v 0 (exitCarry (b::T).reverse 1)+1)/10)/10) 0
      ((sourceImageHead b 0 (exitCarry T.reverse 1)+
        exitCarry (aligned T (b/10) 1).reverse 0)%10) 2=U++[4]

private theorem prior_heads (l a d : Nat) (h : PriorOutput l a d) :
    (l=9 ∨ l=14) ∧ (a=10 ∨ a=12) := by
  rcases h with h|h|h|h
  all_goals omega

theorem phase40_phase42_original_zero_pullback
    (C U : List Nat) (l a d : Nat)
    (hC : bounded C) (hN : bounded (aligned C 0 1))
    (hCr : exitCarry C.reverse 1=0) (hCf : exitCarry C 0=1)
    (hState : Terminal16State (C++[10,13]) 5)
    (hPrior : PriorOutput l a d)
    (hMap : paddedScan (aligned C 0 1) 1 0
      (5+exitCarry (aligned C 0 1).reverse 0) 2=(l::a::d::U)++[4]) :
    ∃ v b T, OriginalFortyTwoCut C U l a d v b T := by
  have hHeads := prior_heads l a d hPrior
  have hLength : C.length=U.length+3 := by
    apply three_length
    simpa only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.zero_add,Nat.reduceAdd] using
      congrArg List.length hMap
  have hCne : C≠[] := length_nonempty C U.length 3 (by decide) hLength
  obtain ⟨c,D,hCword⟩ := List.exists_cons_of_ne_nil hCne
  have hD : bounded D := fun n hn => hC n
    (by rw [hCword]; exact List.mem_cons_of_mem c hn)
  have hc : c≤18 := hC c (by rw [hCword]; exact List.mem_cons_self)
  let r0 := exitCarry D.reverse 1
  have hr0 : r0≤1 := exit_bound D.reverse 1 (by decide)
    (fun n hn => hD n (List.mem_reverse.mp hn))
  let G0 := aligned D (c/10) 1
  have hNword0 : aligned C 0 1=sourceImageHead c 0 r0::G0 := by
    simpa only [hCword,G0,sourceImageHead,r0,Nat.add_zero] using aligned_cons c D 0 1
  have hG0 : bounded G0 := fun n hn => hN n
    (by rw [hNword0]; exact List.mem_cons_of_mem (sourceImageHead c 0 r0) hn)
  have hq0 : exitCarry G0.reverse 0≤1 := exit_bound G0.reverse 0 (by decide)
    (fun n hn => hG0 n (List.mem_reverse.mp hn))
  have hCrEq : (c+r0)/10=0 := by
    simpa only [hCword,List.reverse_cons,exit_append,exitCarry,r0] using hCr
  have hStateBounds := terminal16_head_bounds (C++[10,13]) 5 hState
  have hCLower : 5≤c+1 := by
    simpa only [hCword,List.cons_append,List.headD_cons] using hStateBounds.1
  have hFirstHead : (sourceImageHead c 0 r0+1)%10+5+
      (sourceImageHead c 0 r0+exitCarry G0.reverse 0)/10=l := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hMap
    simpa only [hNword0,padded_scan_cons,List.cons_append,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,Nat.add_assoc] using hh
  have hPoss := first_rows c r0 (exitCarry G0.reverse 0) l
    hc hr0 hq0 hHeads.1 hCrEq hCLower hFirstHead
  have hFirst : FirstRows c l r0 := by
    rcases hPoss with hGood|hBad
    · exact hGood
    · obtain ⟨hc4,hl14,hrZero⟩ := hBad
      have hs : Terminal16State (4::(D++[10,13])) 5 := by
        simpa only [hCword,hc4,List.cons_append] using hState
      have hDZero : exitCarry D.reverse 1=0 := hrZero
      have hz : exitCarry (D++[10,13]).reverse 1=0 := by
        simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv,hDZero]
      exact False.elim
        (terminal16_deficit_reverse_zero_impossible (D++[10,13]) 5 (by decide) hs hz)
  obtain ⟨hCDiv,hCoeff,hOuter,hWhole,hPad,hClo,hChi⟩ :=
    first_coefficients c l r0 (exitCarry G0.reverse 0) hFirst hq0
  have hG : bounded (aligned D 0 1) := by simpa only [G0,hCDiv] using hG0
  have hNword : aligned C 0 1=(2*c+r0)::aligned D 0 1 := by
    simpa only [G0,hCDiv,hCoeff] using hNword0
  have hPad' : (2*c+r0+exitCarry (aligned D 0 1).reverse 0)%10=
      (2*c+r0-10)+exitCarry (aligned D 0 1).reverse 0 := by
    simpa only [G0,hCDiv] using hPad
  have hCut1 : paddedScan (aligned D 0 1) 1 0
      ((2*c+r0-10)+exitCarry (aligned D 0 1).reverse 0) 2=
        (a::d::U)++[4] := by
    have hh := congrArg List.tail hMap
    rw [hNword,padded_scan_cons] at hh
    simpa only [List.cons_append,List.tail_cons,hOuter,hPad'] using hh
  have hDState : Terminal16State (D++[10,13]) (c-5) :=
    terminal16_normal_step (D++[10,13]) 5 c
      (by simpa only [hCword,List.cons_append] using hState) hClo hChi
  have hDLength : D.length=U.length+2 := by
    apply first_tail_length
    simpa only [hCword,List.length_cons] using hLength
  have hDne : D≠[] := length_nonempty D U.length 2 (by decide) hDLength
  obtain ⟨v,B,hDword⟩ := List.exists_cons_of_ne_nil hDne
  have hB : bounded B := fun n hn => hD n
    (by rw [hDword]; exact List.mem_cons_of_mem v hn)
  have hv : v≤18 := hD v (by rw [hDword]; exact List.mem_cons_self)
  let s := exitCarry B.reverse 1
  have hs : s≤1 := exit_bound B.reverse 1 (by decide)
    (fun n hn => hB n (List.mem_reverse.mp hn))
  let g := sourceImageHead v 0 s
  let I := aligned B (v/10) 1
  have hGword : aligned D 0 1=g::I := by
    simpa only [hDword,g,I,sourceImageHead,s,Nat.add_zero] using aligned_cons v B 0 1
  have hI : bounded I := fun n hn => hG n
    (by rw [hGword]; exact List.mem_cons_of_mem g hn)
  have hqI : exitCarry I.reverse 0≤1 := exit_bound I.reverse 0 (by decide)
    (fun n hn => hI n (List.mem_reverse.mp hn))
  have hDPort : (v+s)/10=r0 := by
    simp only [r0,hDword,List.reverse_cons,exit_append,exitCarry,s]
  have hDStateBounds := terminal16_head_bounds (D++[10,13]) (c-5) hDState
  have hVLo : c-5≤v+1 := by
    simpa only [hDword,List.cons_append,List.headD_cons] using hDStateBounds.1
  have hVHi : v≤c-5+10 := by
    simpa only [hDword,List.cons_append,List.headD_cons] using hDStateBounds.2
  have hSecondHead : (g+1)%10+(2*c+r0-10)+(g+exitCarry I.reverse 0)/10=a := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut1
    simpa only [hGword,padded_scan_cons,List.cons_append,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,Nat.add_assoc] using hh
  have hSecond := second_rows c l r0 v s (exitCarry I.reverse 0) a
    hFirst hHeads.2 hv hs hqI hDPort hVLo hVHi hSecondHead
  have hVNormal := second_normal c l a v s hSecond
  have hBState : Terminal16State (B++[10,13]) (v-(c-5)) :=
    terminal16_normal_step (B++[10,13]) (c-5) v
      (by simpa only [hDword,List.cons_append] using hDState) hVNormal.1 hVNormal.2
  have hSecondPad : (g+exitCarry I.reverse 0)%10=g%10+exitCarry I.reverse 0 :=
    second_padding c l a v s (exitCarry I.reverse 0) hSecond hqI
  have hCut2 : paddedScan I ((g+1)/10) 0
      (g%10+exitCarry I.reverse 0) 2=(d::U)++[4] := by
    have hh := congrArg List.tail hCut1
    rw [hGword,padded_scan_cons] at hh
    simpa only [List.cons_append,List.tail_cons,hSecondPad] using hh
  have hBLength : B.length=U.length+1 := by
    apply second_tail_length
    simpa only [hDword,List.length_cons] using hDLength
  have hBne : B≠[] := length_nonempty B U.length 1 (by decide) hBLength
  obtain ⟨b,T,hBword⟩ := List.exists_cons_of_ne_nil hBne
  have hT : bounded T := fun n hn => hB n
    (by rw [hBword]; exact List.mem_cons_of_mem b hn)
  have hb : b≤18 := hB b (by rw [hBword]; exact List.mem_cons_self)
  let r := exitCarry T.reverse 1
  have hr : r≤1 := exit_bound T.reverse 1 (by decide)
    (fun n hn => hT n (List.mem_reverse.mp hn))
  let gb := sourceImageHead b (v/10) r
  let J := aligned T ((b+v/10)/10) 1
  have hIword : I=gb::J := by
    simpa only [I,hBword,gb,J,sourceImageHead,r] using aligned_cons b T (v/10) 1
  have hJ : bounded J := fun n hn => hI n
    (by rw [hIword]; exact List.mem_cons_of_mem gb hn)
  have hqJ : exitCarry J.reverse 0≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hBPort : (b+r)/10=s := by
    simp only [s,hBword,List.reverse_cons,exit_append,exitCarry,r]
  have hBStateBounds := terminal16_head_bounds (B++[10,13]) (v-(c-5)) hBState
  have hBLo : v-(c-5)≤b+1 := by
    simpa only [hBword,List.cons_append,List.headD_cons] using hBStateBounds.1
  have hBHi : b≤v-(c-5)+10 := by
    simpa only [hBword,List.cons_append,List.headD_cons] using hBStateBounds.2
  have hThirdHead : (gb+(g+1)/10)%10+g%10+(gb+exitCarry J.reverse 0)/10=d := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut2
    simpa only [hIword,padded_scan_cons,List.cons_append,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,Nat.add_assoc] using hh
  have hPossThird := third_rows c l a d v s b r (exitCarry J.reverse 0)
    hSecond hPrior hb hr hqJ hBPort hBLo hBHi hThirdHead
  have hRows : SurvivingRows c l a d v b r := by
    rcases hPossThird with hGood|hBad
    · exact hGood
    · obtain ⟨hc6,hl9,ha12,hd14,hv9,hb7,hrZero⟩ := hBad
      have hsBad : Terminal16State (7::(T++[10,13])) 8 := by
        simpa only [hBword,hc6,hv9,hb7,List.cons_append,Nat.reduceSub] using hBState
      have hTZero : exitCarry T.reverse 1=0 := hrZero
      have hz : exitCarry (T++[10,13]).reverse 1=0 := by
        simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv,hTZero]
      exact False.elim
        (terminal16_deficit_reverse_zero_impossible (T++[10,13]) 8 (by decide) hsBad hz)
  obtain ⟨hc6,hl9,hVDiv⟩ := surviving_shape c l a d v b r hRows
  have hFinal : paddedScan J ((gb+(g+1)/10)/10) 0
      ((gb+exitCarry J.reverse 0)%10) 2=U++[4] := by
    have hh := congrArg List.tail hCut2
    rw [hIword,padded_scan_cons] at hh
    simpa only [List.cons_append,List.tail_cons] using hh
  have hForward : exitCarry T (b/10)=1 := by
    simpa only [hCword,hDword,hBword,hc6,exitCarry,Nat.reduceAdd,
      Nat.reduceDiv,Nat.add_zero,hVDiv] using hCf
  exact ⟨v,b,T,
    { source_word := by simpa only [hDword,hBword,hc6] using hCword
      target_first := hl9
      bounded_tail := hT
      bounded_image := by simpa only [J,hVDiv,Nat.add_zero] using hJ
      forward_tail := hForward
      third_state := by
        simpa only [hBword,hc6,List.cons_append,Nat.reduceSub] using hBState
      rows := by simpa only [hc6,r] using hRows
      original_full42 := hMap
      full_residual := by
        simpa only [J,gb,g,s,r,hVDiv,hBword,Nat.add_zero] using hFinal }⟩

#print axioms phase40_phase42_original_zero_pullback
end PhaseFortyFortyTwoOriginalZeroPullback
end UniformCapLeftTailDynamics
