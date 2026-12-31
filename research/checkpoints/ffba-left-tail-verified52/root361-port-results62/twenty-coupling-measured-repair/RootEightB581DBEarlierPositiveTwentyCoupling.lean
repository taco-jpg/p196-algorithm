import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Complete earlier B coupling through phases20,22,24,26,28.
The phase20 carry e20 remains distinct from the phase23 carry.
Every source word, own-image inlet, full map, and literal terminal state
is retained. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DBEarlierPositiveTwentyCoupling

/-! Each arithmetic proof below has only explicit Nat parameters.
No word, state, scan, or earlier-record hypothesis enters these tactic contexts.
This is a proposed performance isolation; native timing remains unmeasured. -/

private theorem arithmetic_successor_lower (x b : Nat)
    (h : b+1≤x+1) : b≤x := by omega

private theorem arithmetic_zero_quotient_head (x c : Nat)
    (h : (x+c)/10=0) : x≤9 := by omega

private theorem arithmetic_head_reassociate (a b c d : Nat)
    (h : a+(b+c)=d) : d=a+b+c := by omega

private theorem arithmetic_empty_length (n : Nat)
    (h : 1=n+1) : n=0 := by omega

private theorem arithmetic_low_bit (a u : Nat)
    (ha : a≤8) (hu : u≤1) :
    (a+u)/10=0 ∧ (a+u)%10=a+u := by
  constructor <;> omega

private theorem arithmetic_phase22_first (e c : Nat)
    (he : e≤1) (hc : c≤1) :
    (12+e+1)%10=3+e ∧
    (12+e+c)%10=2+e+c ∧
    (12+e+1)/10=1 ∧
    (3+e)+(2+e+c)=5+2*e+c := by
  refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem arithmetic_phase22_image (e c u : Nat)
    (he : e≤1) (hc : c≤1) (hu : u≤1) :
    (5+2*e+c+u)/10=0 ∧ (5+2*e+c)%10=5+2*e+c := by
  constructor <;> omega

private theorem arithmetic_phase23_head (e c z : Nat)
    (h : (5+2*e+c)+4=z) : z=9+2*e+c := by omega

private theorem arithmetic_phase23_zero (e c z : Nat)
    (he : e≤1) (hc : c≤1)
    (hHead : z=9+2*e+c) (hCases : z=9 ∨ z=11) : c=0 := by omega

private theorem arithmetic_bit_one (u : Nat)
    (hu : u≤1) (hn : u≠0) : u=1 := by omega

private theorem arithmetic_nine_bit (u : Nat)
    (hu : u≤1) : (9+u)/10=u := by omega

private theorem arithmetic_fifteen_bit (u : Nat)
    (hu : u≤1) : (15+u)/10=1 ∧ (15+u)%10=5+u := by
  constructor <;> omega

private theorem arithmetic_seven_bit (u z : Nat)
    (hu : u≤1) (h : z=7+u) : z=7 ∨ z=8 := by omega

private theorem head28_nine_or_ten (x c u y : Nat)
    (hx : x≤13) (hc : c≤1) (hu : u≤1)
    (hSource : (x+c)/10=1) (hy : y≤9)
    (hHead : y=((x%10+(x+c)%10)+1)%10+7+
      (x%10+(x+c)%10+u)/10) : x=9 ∨ x=10 := by
  have hxLow : 9≤x := by
    clear hHead hy hu
    omega
  have hxCases : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 := by
    clear hHead hSource
    omega
  have hcCases : c=0 ∨ c=1 := by
    clear hHead hSource
    omega
  have huCases : u=0 ∨ u=1 := by
    clear hHead hSource
    omega
  rcases hxCases with rfl | rfl | rfl | rfl | rfl
  all_goals rcases hcCases with rfl | rfl
  all_goals rcases huCases with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hHead
  all_goals subst y
  all_goals omega

private theorem head24_head26_rows (x c u y d v f : Nat)
    (hxLow : 9≤x) (hxHigh : x≤12)
    (hc : c≤1) (hu : u≤1) (hd : d≤1) (hv : v≤1)
    (hSource : (x+c)/10=1) (hMiddle : (y+d)/10=0)
    (hF : f=9 ∨ f=10)
    (h24 : y=(x%10+(x+c)%10+1)%10+3+
      (x%10+(x+c)%10+u)/10)
    (h26 : f=(y%10+(y+d)%10+1)%10+2+
      (y%10+(y+d)%10+v)/10) :
    (x=9 ∧ c=1 ∧ y=3 ∧ ((d=0 ∧ f=9) ∨ (d=1 ∧ f=10))) ∨
    (x=11 ∧ c=1 ∧ y=7 ∧ d=1 ∧ f=9) ∨
    (x=12 ∧ c=0 ∧ y=8 ∧ d=0 ∧ f=10) := by
  have hxCases : x=9 ∨ x=10 ∨ x=11 ∨ x=12 := by
    clear hSource hMiddle hF h24 h26
    omega
  have hcCases : c=0 ∨ c=1 := by
    clear hSource hMiddle hF h24 h26
    omega
  have huCases : u=0 ∨ u=1 := by
    clear hSource hMiddle hF h24 h26
    omega
  have hdCases : d=0 ∨ d=1 := by
    clear hSource hMiddle hF h24 h26
    omega
  have hvCases : v=0 ∨ v=1 := by
    clear hSource hMiddle hF h24 h26
    omega
  rcases hxCases with rfl | rfl | rfl | rfl
  all_goals rcases hcCases with rfl | rfl
  all_goals rcases huCases with rfl | rfl
  all_goals rcases hdCases with rfl | rfl
  all_goals rcases hvCases with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at h24
  all_goals subst y
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at h26
  all_goals subst f
  all_goals omega

private theorem head20_zero_row (x c u y : Nat)
    (hxLow : 5≤x) (hc : c≤1) (hu : u≤1)
    (hSource : (x+c)/10=0) (hy : y≤9)
    (hHead : y=((x+1)%10+(x+c)%10)%10+7+
      ((x+1)%10+(x+c)%10+u)/10) : x=5 ∧ c=0 := by
  have hxHigh : x≤9 := by
    clear hHead hy hu
    omega
  have hxCases : x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by
    clear hHead hSource
    omega
  have hcCases : c=0 ∨ c=1 := by
    clear hHead hSource
    omega
  have huCases : u=0 ∨ u=1 := by
    clear hHead hSource
    omega
  rcases hxCases with rfl | rfl | rfl | rfl | rfl
  all_goals rcases hcCases with rfl | rfl
  all_goals rcases huCases with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hHead
  all_goals subst y
  all_goals omega

structure EarlierBData
    (T C U R F N : List Nat) (e20 : Nat) : Prop where
  bounded19 : bounded T
  bounded21_tail : bounded C
  bounded23 : bounded U
  bounded25 : bounded R
  bounded27_tail : bounded F
  bounded29_tail : bounded N
  image20_bounded : bounded (aligned T 1 0)
  image22_bounded : bounded (aligned ((12+e20)::C) 1 1)
  image24_bounded : bounded (aligned U 0 1)
  image26_bounded : bounded (aligned R 0 0)
  image28_bounded : bounded (aligned F 0 1)
  phase20_bit : e20≤1
  phase19_reverse : exitCarry T.reverse 0=e20
  phase23_reverse : exitCarry U.reverse 1=1
  phase25_reverse : exitCarry R.reverse 0=0
  phase27_tail_reverse : exitCarry F.reverse 1=1
  phase29_tail_reverse : exitCarry N.reverse 1=0
  phase19_state : Terminal16State (T++[4,10]) 6
  phase23_state : Terminal16State (U++[13]) 4
  phase25_state : Terminal16State (R++[4,10]) 4
  phase27_tail_state : Terminal16State (F++[16,16]) 3
  phase29_tail_state : Terminal16State (N++[10,13]) 8
  phase20_map : paddedScan (aligned T 1 0) 0 0
    ((7+e20+exitCarry (aligned T 1 0).reverse 0)%10) 8=C++[16]
  phase22_map : paddedScan (aligned ((12+e20)::C) 1 1) 0 1
    (4+exitCarry (aligned ((12+e20)::C) 1 1).reverse 1) 4=U
  phase24_map : paddedScan (aligned U 0 1) 1 0
    (3+exitCarry (aligned U 0 1).reverse 0) 2=R++[4]
  phase26_map : paddedScan (aligned R 0 0) 1 0
    (2+exitCarry (aligned R 0 0).reverse 0) 8=F++[16]
  phase28_map : paddedScan (aligned F 0 1) 1 1
    (7+exitCarry (aligned F 0 1).reverse 1) 4=N++[10]
  source23_lower : 9≤U.headD 0
  source23_upper : U.headD 0≤12

/-- The SAME phase20 map and state6 exclude a zero source port followed
by a zero inlet1 port. The literal [4,10] sends inlet1 to inlet0. -/
theorem phase20_state_six_zero_impossible
    (T C : List Nat)
    (hT : bounded T) (hC : bounded C)
    (hImage : bounded (aligned T 1 0))
    (hState : Terminal16State (T++[4,10]) 6)
    (hTr : exitCarry T.reverse 0=0)
    (hCr : exitCarry C.reverse 1=0)
    (hMap : paddedScan (aligned T 1 0) 0 0
      (7+exitCarry (aligned T 1 0).reverse 0) 8=C++[16]) : False := by
  have hTNe : T≠[] := by
    intro hNil
    have hh := (terminal16_head_bounds (T++[4,10]) 6 hState).1
    have hBad : (6 : Nat)≤5 := by
      simpa only [hNil,List.nil_append,List.cons_append,List.headD_cons,
        Nat.reduceAdd] using hh
    exact (by decide : ¬ ((6 : Nat)≤5)) hBad
  have hCNe : C≠[] := by
    intro hNil
    have hh : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hCr
    exact (by decide : ¬ ((1 : Nat)=0)) hh
  obtain ⟨x,E,hTWord⟩ := List.exists_cons_of_ne_nil hTNe
  obtain ⟨y,D,hCWord⟩ := List.exists_cons_of_ne_nil hCNe
  have hE : bounded E := fun z hz =>
    hT z (by rw [hTWord]; exact List.mem_cons_of_mem x hz)
  let c := exitCarry E.reverse 0
  let G := aligned E ((x+1)/10) 0
  let g := (x+1)%10+(x+c)%10
  let u := exitCarry G.reverse 0
  have hc : c≤1 := exit_bound E.reverse 0 (by decide)
    (fun z hz => hE z (List.mem_reverse.mp hz))
  have hSource : (x+c)/10=0 := by
    simpa only [hTWord,List.reverse_cons,exit_append,exitCarry,c] using hTr
  have hxLow : 5≤x := by
    have hh := (terminal16_head_bounds (T++[4,10]) 6 hState).1
    have hSix : 6≤x+1 := by
      simpa only [hTWord,List.cons_append,List.headD_cons] using hh
    exact arithmetic_successor_lower x 5 hSix
  have hy : y≤9 := by
    have hh : (y+exitCarry D.reverse 1)/10=0 := by
      simpa only [hCWord,List.reverse_cons,exit_append,exitCarry] using hCr
    exact arithmetic_zero_quotient_head y (exitCarry D.reverse 1) hh
  have hImageWord : aligned T 1 0=g::G := by
    rw [hTWord,aligned_cons] <;> rfl
  have hG : bounded G := fun z hz =>
    hImage z (by rw [hImageWord]; exact List.mem_cons_of_mem g hz)
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hImageReverse : exitCarry (aligned T 1 0).reverse 0=(g+u)/10 := by
    rw [hImageWord,List.reverse_cons,exit_append] <;> rfl
  have hHead : y=g%10+7+(g+u)/10 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hMap
    rw [hImageReverse,hImageWord,padded_scan_cons] at hh
    have hEq : g%10+(7+(g+u)/10)=y := by
      simpa only [hCWord,List.cons_append,List.headD_cons,Nat.add_zero] using hh
    exact arithmetic_head_reassociate (g%10) 7 ((g+u)/10) y hEq
  have hRow := head20_zero_row x c u y hxLow hc hu hSource hy
    (by simpa only [g] using hHead)
  have hDeficit : Terminal16State ((6-1)::(E++[4,10])) 6 := by
    simpa only [hTWord,hRow.1,List.cons_append,Nat.reduceSub] using hState
  have hLiteral : exitCarry (E++[4,10]).reverse 1=exitCarry E.reverse 0 := by
    rw [List.reverse_append,exit_append] <;> rfl
  have hEZero : exitCarry E.reverse 0=0 := hRow.2
  exact terminal16_deficit_reverse_zero_impossible (E++[4,10]) 6
    (by decide) hDeficit (hLiteral.trans hEZero)

private theorem phase28_following_head
    (F N : List Nat)
    (hF : bounded F) (hImage : bounded (aligned F 0 1))
    (hState : Terminal16State (F++[16,16]) 3)
    (hFr : exitCarry F.reverse 1=1)
    (hNr : exitCarry N.reverse 1=0)
    (hMap : paddedScan (aligned F 0 1) 1 1
      (7+exitCarry (aligned F 0 1).reverse 1) 4=N++[10]) :
    F.headD 0=9 ∨ F.headD 0=10 := by
  have hFNe : F≠[] := by
    intro hNil
    have hh := (terminal16_head_bounds (F++[16,16]) 3 hState).2
    have hBad : (16 : Nat)≤13 := by
      simpa only [hNil,List.nil_append,List.cons_append,List.headD_cons,
        Nat.reduceAdd] using hh
    exact (by decide : ¬ ((16 : Nat)≤13)) hBad
  have hNNe : N≠[] := by
    intro hNil
    have hh : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hNr
    exact (by decide : ¬ ((1 : Nat)=0)) hh
  obtain ⟨x,E,hFWord⟩ := List.exists_cons_of_ne_nil hFNe
  obtain ⟨y,D,hNWord⟩ := List.exists_cons_of_ne_nil hNNe
  have hE : bounded E := fun z hz =>
    hF z (by rw [hFWord]; exact List.mem_cons_of_mem x hz)
  let c := exitCarry E.reverse 1
  let G := aligned E (x/10) 1
  let g := x%10+(x+c)%10
  let u := exitCarry G.reverse 1
  have hc : c≤1 := exit_bound E.reverse 1 (by decide)
    (fun z hz => hE z (List.mem_reverse.mp hz))
  have hx : x≤13 := by
    simpa only [hFWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using
      (terminal16_head_bounds (F++[16,16]) 3 hState).2
  have hSource : (x+c)/10=1 := by
    simpa only [hFWord,List.reverse_cons,exit_append,exitCarry,c] using hFr
  have hy : y≤9 := by
    have hh : (y+exitCarry D.reverse 1)/10=0 := by
      simpa only [hNWord,List.reverse_cons,exit_append,exitCarry] using hNr
    exact arithmetic_zero_quotient_head y (exitCarry D.reverse 1) hh
  have hImageWord : aligned F 0 1=g::G := by
    rw [hFWord,aligned_cons] <;> rfl
  have hG : bounded G := fun z hz =>
    hImage z (by rw [hImageWord]; exact List.mem_cons_of_mem g hz)
  have hu : u≤1 := exit_bound G.reverse 1 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hImageReverse : exitCarry (aligned F 0 1).reverse 1=(g+u)/10 := by
    rw [hImageWord,List.reverse_cons,exit_append] <;> rfl
  have hHead : y=(g+1)%10+7+(g+u)/10 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hMap
    rw [hImageReverse,hImageWord,padded_scan_cons] at hh
    have hEq : (g+1)%10+(7+(g+u)/10)=y := by
      simpa only [hNWord,List.cons_append,List.headD_cons] using hh
    exact arithmetic_head_reassociate ((g+1)%10) 7 ((g+u)/10) y hEq
  have hCases := head28_nine_or_ten x c u y hx hc hu hSource hy
    (by simpa only [g] using hHead)
  simpa only [hFWord,List.headD_cons] using hCases

private theorem seven_zero_head_contradiction (x c u y : Nat)
    (hx : 7≤x) (hc : c≤1) (hu : u≤1)
    (hSource : (x+c)/10=0) (hy : y≤9)
    (hHead : y=((x+1)%10+(x+c)%10)%10+4+
      ((x+1)%10+(x+c)%10+u)/10) : False := by
  have hxHigh : x≤9 := by
    clear hHead hy hu
    omega
  have hxCases : x=7 ∨ x=8 ∨ x=9 := by
    clear hHead hSource
    omega
  have hcCases : c=0 ∨ c=1 := by
    clear hHead hSource
    omega
  have huCases : u=0 ∨ u=1 := by
    clear hHead hSource
    omega
  rcases hxCases with rfl | rfl | rfl
  all_goals rcases hcCases with rfl | rfl
  all_goals rcases huCases with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hHead
  all_goals subst y
  all_goals omega

private theorem phase24_twelve_tail_impossible
    (E B : List Nat)
    (hE : bounded E) (hImage : bounded (aligned E 1 1))
    (hState : Terminal16State (E++[13]) 8)
    (hEr : exitCarry E.reverse 1=0)
    (hBr : exitCarry B.reverse 0=0)
    (hMap : paddedScan (aligned E 1 1) 0 0
      (4+exitCarry (aligned E 1 1).reverse 0) 2=B++[4]) : False := by
  have hENe : E≠[] := by
    intro hNil
    have hh : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hEr
    exact (by decide : ¬ ((1 : Nat)=0)) hh
  obtain ⟨x,A,hEWord⟩ := List.exists_cons_of_ne_nil hENe
  have hA : bounded A := fun z hz =>
    hE z (by rw [hEWord]; exact List.mem_cons_of_mem x hz)
  let c := exitCarry A.reverse 1
  let G := aligned A ((x+1)/10) 1
  let g := (x+1)%10+(x+c)%10
  let u := exitCarry G.reverse 0
  let y := (B++[4]).headD 0
  have hc : c≤1 := exit_bound A.reverse 1 (by decide)
    (fun z hz => hA z (List.mem_reverse.mp hz))
  have hSource : (x+c)/10=0 := by
    simpa only [hEWord,List.reverse_cons,exit_append,exitCarry,c] using hEr
  have hx : 7≤x := by
    have hh : 8≤x+1 := by
      simpa only [hEWord,List.cons_append,List.headD_cons] using
        (terminal16_head_bounds (E++[13]) 8 hState).1
    exact arithmetic_successor_lower x 7 hh
  have hy : y≤9 := by
    cases B with
    | nil => change (4 : Nat)≤9; decide
    | cons z D =>
      have hh : (z+exitCarry D.reverse 0)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hBr
      change z≤9
      exact arithmetic_zero_quotient_head z (exitCarry D.reverse 0) hh
  have hImageWord : aligned E 1 1=g::G := by
    rw [hEWord,aligned_cons] <;> rfl
  have hG : bounded G := fun z hz =>
    hImage z (by rw [hImageWord]; exact List.mem_cons_of_mem g hz)
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hImageReverse : exitCarry (aligned E 1 1).reverse 0=(g+u)/10 := by
    rw [hImageWord,List.reverse_cons,exit_append] <;> rfl
  have hHead : y=g%10+4+(g+u)/10 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hMap
    rw [hImageReverse,hImageWord,padded_scan_cons] at hh
    have hEq : g%10+(4+(g+u)/10)=y := by
      simpa only [List.headD_cons,Nat.add_zero,y] using hh
    exact arithmetic_head_reassociate (g%10) 4 ((g+u)/10) y hEq
  exact seven_zero_head_contradiction x c u y hx hc hu hSource hy
    (by simpa only [g] using hHead)

private theorem earlier_head_rows
    (T C U R F N : List Nat) (e20 : Nat)
    (h : EarlierBData T C U R F N e20) :
    U=9::U.tail ∨
      (U=11::U.tail ∧ exitCarry U.tail.reverse 1=1 ∧
       R=7::R.tail ∧ exitCarry R.tail.reverse 0=1 ∧ F=9::F.tail) := by
  have hFCases := phase28_following_head F N h.bounded27_tail h.image28_bounded
    h.phase27_tail_state h.phase27_tail_reverse h.phase29_tail_reverse h.phase28_map
  have hFNe : F≠[] := by
    intro hNil
    have hh : (0 : Nat)=9 ∨ (0 : Nat)=10 := by
      simpa only [hNil,List.headD_nil] using hFCases
    exact (by decide : ¬ ((0 : Nat)=9 ∨ (0 : Nat)=10)) hh
  have hRNe : R≠[] := by
    intro hNil
    have hh := congrArg List.length h.phase26_map
    simp only [hNil,padded_scan_length,aligned_length,List.length_nil,
      List.length_append,List.length_cons] at hh
    have hLength : F.length=0 := arithmetic_empty_length F.length hh
    exact hFNe (List.length_eq_zero.mp hLength)
  have hUNe : U≠[] := by
    intro hNil
    have hh : (9 : Nat)≤0 := by
      simpa only [hNil,List.headD_nil] using h.source23_lower
    exact (by decide : ¬ ((9 : Nat)≤0)) hh
  obtain ⟨x,E,hUWord⟩ := List.exists_cons_of_ne_nil hUNe
  obtain ⟨y,D,hRWord⟩ := List.exists_cons_of_ne_nil hRNe
  obtain ⟨f,J,hFWord⟩ := List.exists_cons_of_ne_nil hFNe
  have hE : bounded E := fun z hz =>
    h.bounded23 z (by rw [hUWord]; exact List.mem_cons_of_mem x hz)
  have hD : bounded D := fun z hz =>
    h.bounded25 z (by rw [hRWord]; exact List.mem_cons_of_mem y hz)
  let c := exitCarry E.reverse 1
  let d := exitCarry D.reverse 0
  let G := aligned E (x/10) 1
  let K := aligned D (y/10) 0
  let g := x%10+(x+c)%10
  let k := y%10+(y+d)%10
  let u := exitCarry G.reverse 0
  let v := exitCarry K.reverse 0
  have hc : c≤1 := exit_bound E.reverse 1 (by decide)
    (fun z hz => hE z (List.mem_reverse.mp hz))
  have hd : d≤1 := exit_bound D.reverse 0 (by decide)
    (fun z hz => hD z (List.mem_reverse.mp hz))
  have hxLow : 9≤x := by
    simpa only [hUWord,List.headD_cons] using h.source23_lower
  have hxHigh : x≤12 := by
    simpa only [hUWord,List.headD_cons] using h.source23_upper
  have hSource : (x+c)/10=1 := by
    simpa only [hUWord,List.reverse_cons,exit_append,exitCarry,c]
      using h.phase23_reverse
  have hMiddle : (y+d)/10=0 := by
    simpa only [hRWord,List.reverse_cons,exit_append,exitCarry,d]
      using h.phase25_reverse
  have hImage24 : aligned U 0 1=g::G := by
    rw [hUWord,aligned_cons] <;> rfl
  have hImage26 : aligned R 0 0=k::K := by
    rw [hRWord,aligned_cons] <;> rfl
  have hG : bounded G := fun z hz =>
    h.image24_bounded z (by rw [hImage24]; exact List.mem_cons_of_mem g hz)
  have hK : bounded K := fun z hz =>
    h.image26_bounded z (by rw [hImage26]; exact List.mem_cons_of_mem k hz)
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hv : v≤1 := exit_bound K.reverse 0 (by decide)
    (fun z hz => hK z (List.mem_reverse.mp hz))
  have hImage24Reverse : exitCarry (aligned U 0 1).reverse 0=(g+u)/10 := by
    rw [hImage24,List.reverse_cons,exit_append] <;> rfl
  have hImage26Reverse : exitCarry (aligned R 0 0).reverse 0=(k+v)/10 := by
    rw [hImage26,List.reverse_cons,exit_append] <;> rfl
  have h24 : y=(g+1)%10+3+(g+u)/10 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) h.phase24_map
    rw [hImage24Reverse,hImage24,padded_scan_cons] at hh
    have hEq : (g+1)%10+(3+(g+u)/10)=y := by
      simpa only [hRWord,List.cons_append,List.headD_cons] using hh
    exact arithmetic_head_reassociate ((g+1)%10) 3 ((g+u)/10) y hEq
  have h26 : f=(k+1)%10+2+(k+v)/10 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) h.phase26_map
    rw [hImage26Reverse,hImage26,padded_scan_cons] at hh
    have hEq : (k+1)%10+(2+(k+v)/10)=f := by
      simpa only [hFWord,List.cons_append,List.headD_cons] using hh
    exact arithmetic_head_reassociate ((k+1)%10) 2 ((k+v)/10) f hEq
  have hf : f=9 ∨ f=10 := by
    simpa only [hFWord,List.headD_cons] using hFCases
  have hRows := head24_head26_rows x c u y d v f hxLow hxHigh hc hu hd hv
    hSource hMiddle hf (by simpa only [g] using h24)
      (by simpa only [k] using h26)
  rcases hRows with hNine | hEleven | hTwelve
  · exact Or.inl (by simpa only [hUWord,hNine.1,List.tail_cons])
  · refine Or.inr ⟨?_,?_,?_,?_,?_⟩
    · simpa only [hUWord,hEleven.1,List.tail_cons]
    · simpa only [hUWord,List.tail_cons,c] using hEleven.2.1
    · simpa only [hRWord,hEleven.2.2.1,List.tail_cons]
    · simpa only [hRWord,List.tail_cons,d] using hEleven.2.2.2.1
    · simpa only [hFWord,hEleven.2.2.2.2,List.tail_cons]
  · have hEZero : exitCarry E.reverse 1=0 := hTwelve.2.1
    have hDZero : exitCarry D.reverse 0=0 := hTwelve.2.2.2.1
    have hImageWord : aligned U 0 1=4::aligned E 1 1 := by
      simp only [hUWord,aligned_cons,hTwelve.1,hEZero,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hGE : bounded (aligned E 1 1) := fun z hz =>
      h.image24_bounded z (by rw [hImageWord]; exact List.mem_cons_of_mem 4 hz)
    have huE : exitCarry (aligned E 1 1).reverse 0≤1 :=
      exit_bound (aligned E 1 1).reverse 0 (by decide)
        (fun z hz => hGE z (List.mem_reverse.mp hz))
    have hImageReverse : exitCarry (aligned U 0 1).reverse 0=0 := by
      have hh : (4+exitCarry (aligned E 1 1).reverse 0)/10=0 :=
        (arithmetic_low_bit 4 (exitCarry (aligned E 1 1).reverse 0) (by decide) huE).1
      simpa only [hImageWord,List.reverse_cons,exit_append,exitCarry] using hh
    have hMod : (4+exitCarry (aligned E 1 1).reverse 0)%10=
        4+exitCarry (aligned E 1 1).reverse 0 :=
      (arithmetic_low_bit 4 (exitCarry (aligned E 1 1).reverse 0) (by decide) huE).2
    have hResidual : paddedScan (aligned E 1 1) 0 0
        (4+exitCarry (aligned E 1 1).reverse 0) 2=D++[4] := by
      have hh := h.phase24_map
      rw [hImageReverse,hImageWord,padded_scan_cons] at hh
      have ht := congrArg List.tail hh
      simpa only [hRWord,List.cons_append,List.tail_cons,hMod,
        Nat.reduceAdd,Nat.reduceDiv] using ht
    have hUState : Terminal16State (12::(E++[13])) 4 := by
      simpa only [hUWord,hTwelve.1,List.cons_append] using h.phase23_state
    have hEState : Terminal16State (E++[13]) 8 := by
      simpa only [Nat.reduceSub] using
        terminal16_normal_step (E++[13]) 4 12 hUState (by decide) (by decide)
    exact False.elim (phase24_twelve_tail_impossible E D hE hGE
      hEState hEZero hDZero hResidual)

structure EarlierPositiveHeadsData
    (T C U R F N : List Nat) (e20 : Nat) : Prop where
  earlier : EarlierBData T C U R F N e20
  phase20_one : e20=1
  phase21_tail_zero : exitCarry C.reverse 1=0
  phase20_positive_map : paddedScan (aligned T 1 0) 0 0
    (8+exitCarry (aligned T 1 0).reverse 0) 8=C++[16]
  phase21_tail_state : Terminal16State (C++[16,16]) 8
  phase22_residual : paddedScan (aligned C 1 1) 0 1
    (7+exitCarry (aligned C 1 1).reverse 1) 4=U.tail
  word23 : U=11::U.tail
  following23_bounded : bounded U.tail
  following23_reverse : exitCarry U.tail.reverse 1=1
  following23_state : Terminal16State (U.tail++[13]) 7
  image24_word : aligned U 0 1=3::aligned U.tail 1 1
  following24_image_bounded : bounded (aligned U.tail 1 1)
  image24_reverse : exitCarry (aligned U 0 1).reverse 0=0
  phase24_residual : paddedScan (aligned U.tail 1 1) 0 0
    (3+exitCarry (aligned U.tail 1 1).reverse 0) 2=R.tail++[4]
  word25 : R=7::R.tail
  following25_bounded : bounded R.tail
  following25_reverse : exitCarry R.tail.reverse 0=1
  following25_state : Terminal16State (R.tail++[4,10]) 3
  image26_word : aligned R 0 0=15::aligned R.tail 0 0
  following26_image_bounded : bounded (aligned R.tail 0 0)
  image26_reverse : exitCarry (aligned R 0 0).reverse 0=1
  phase26_residual : paddedScan (aligned R.tail 0 0) 1 0
    (5+exitCarry (aligned R.tail 0 0).reverse 0) 8=F.tail++[16]
  word27_tail : F=9::F.tail
  following27_bounded : bounded F.tail
  following27_reverse : exitCarry F.tail.reverse 1=1
  following27_state : Terminal16State (F.tail++[16,16]) 6
  image28_word : aligned F 0 1=9::aligned F.tail 0 1
  following28_image_bounded : bounded (aligned F.tail 0 1)
  image28_reverse : exitCarry (aligned F 0 1).reverse 1=
    exitCarry (aligned F.tail 0 1).reverse 1
  word29_tail : N=(7+exitCarry (aligned F.tail 0 1).reverse 1)::N.tail
  following29_head : N.headD 0=7 ∨ N.headD 0=8
  phase28_residual : paddedScan (aligned F.tail 0 1) 1 1
    ((9+exitCarry (aligned F.tail 0 1).reverse 1)%10) 4=N.tail++[10]

/-- The earlier complete maps force the positive phase20 carry and the
SAME U23/R25/F27 heads11/7/9. Every full input map and literal state remains. -/
theorem earlier_b_phase20_positive_heads
    (T C U R F N : List Nat) (e20 : Nat)
    (h : EarlierBData T C U R F N e20) :
    EarlierPositiveHeadsData T C U R F N e20 := by
  have hRows := earlier_head_rows T C U R F N e20 h
  let c := exitCarry C.reverse 1
  let G22 := aligned C 1 1
  let u22 := exitCarry G22.reverse 1
  have hc : c≤1 := exit_bound C.reverse 1 (by decide)
    (fun z hz => h.bounded21_tail z (List.mem_reverse.mp hz))
  have he : e20≤1 := h.phase20_bit
  have hFirstArith := arithmetic_phase22_first e20 c he hc
  have hRemLeft : (12+e20+1)%10=3+e20 := hFirstArith.1
  have hRemRight : (12+e20+c)%10=2+e20+c := hFirstArith.2.1
  have hDivLeft : (12+e20+1)/10=1 := hFirstArith.2.2.1
  have hImage22Word : aligned ((12+e20)::C) 1 1=
      (5+2*e20+c)::G22 := by
    rw [aligned_cons]
    change ((12+e20+1)%10+(12+e20+c)%10)::
      aligned C ((12+e20+1)/10) 1=(5+2*e20+c)::G22
    rw [hRemLeft,hRemRight,hDivLeft]
    have hh : (3+e20)+(2+e20+c)=5+2*e20+c := hFirstArith.2.2.2
    rw [hh] <;> rfl
  have hG22 : bounded G22 := fun z hz =>
    h.image22_bounded z
      (by rw [hImage22Word]; exact List.mem_cons_of_mem (5+2*e20+c) hz)
  have hu22 : u22≤1 := exit_bound G22.reverse 1 (by decide)
    (fun z hz => hG22 z (List.mem_reverse.mp hz))
  have hImage22Reverse : exitCarry (aligned ((12+e20)::C) 1 1).reverse 1=0 := by
    have hh : (5+2*e20+c+u22)/10=0 :=
      (arithmetic_phase22_image e20 c u22 he hc hu22).1
    simpa only [hImage22Word,List.reverse_cons,exit_append,exitCarry,u22] using hh
  have hHead23 : U.headD 0=9+2*e20+c := by
    have hh := congrArg (fun A : List Nat => A.headD 0) h.phase22_map
    rw [hImage22Reverse,hImage22Word,padded_scan_cons] at hh
    have hm : (5+2*e20+c)%10=5+2*e20+c :=
      (arithmetic_phase22_image e20 c u22 he hc hu22).2
    have hEq : (5+2*e20+c)+4=U.headD 0 := by
      simpa only [List.headD_cons,Nat.add_zero,hm] using hh
    exact arithmetic_phase23_head e20 c (U.headD 0) hEq
  have hHeads : U.headD 0=9 ∨ U.headD 0=11 := by
    rcases hRows with hNine | hEleven
    · have hh := congrArg (fun A : List Nat => A.headD 0) hNine
      exact Or.inl (by simpa only [List.headD_cons] using hh)
    · have hh := congrArg (fun A : List Nat => A.headD 0) hEleven.1
      exact Or.inr (by simpa only [List.headD_cons] using hh)
  have hcZero : c=0 := arithmetic_phase23_zero e20 c (U.headD 0) he hc hHead23 hHeads
  have hCZero : exitCarry C.reverse 1=0 := hcZero
  have heOne : e20=1 := by
    by_cases heZero : e20=0
    · have hi : exitCarry (aligned T 1 0).reverse 0≤1 :=
        exit_bound (aligned T 1 0).reverse 0 (by decide)
          (fun z hz => h.image20_bounded z (List.mem_reverse.mp hz))
      have hm : (7+exitCarry (aligned T 1 0).reverse 0)%10=
          7+exitCarry (aligned T 1 0).reverse 0 :=
        (arithmetic_low_bit 7 (exitCarry (aligned T 1 0).reverse 0) (by decide) hi).2
      have hMap : paddedScan (aligned T 1 0) 0 0
          (7+exitCarry (aligned T 1 0).reverse 0) 8=C++[16] := by
        simpa only [heZero,Nat.add_zero,hm] using h.phase20_map
      exact False.elim (phase20_state_six_zero_impossible T C h.bounded19
        h.bounded21_tail h.image20_bounded h.phase19_state
        (h.phase19_reverse.trans heZero) hCZero hMap)
    · exact arithmetic_bit_one e20 he heZero
  have hStrong : U=11::U.tail ∧ exitCarry U.tail.reverse 1=1 ∧
      R=7::R.tail ∧ exitCarry R.tail.reverse 0=1 ∧ F=9::F.tail := by
    rcases hRows with hNine | hEleven
    · have hh := congrArg (fun A : List Nat => A.headD 0) hNine
      have hNineHead : U.headD 0=9 := by simpa only [List.headD_cons] using hh
      have hBad : (11 : Nat)=9 := by
        simpa only [heOne,hcZero,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero]
          using hHead23.symm.trans hNineHead
      exact False.elim ((by decide : ¬ ((11 : Nat)=9)) hBad)
    · exact hEleven
  have hUWord := hStrong.1
  have hUReverse := hStrong.2.1
  have hRWord := hStrong.2.2.1
  have hRReverse := hStrong.2.2.2.1
  have hFWord := hStrong.2.2.2.2
  have hUTail : bounded U.tail := fun z hz =>
    h.bounded23 z (List.mem_of_mem_tail hz)
  have hRTail : bounded R.tail := fun z hz =>
    h.bounded25 z (List.mem_of_mem_tail hz)
  have hFTail : bounded F.tail := fun z hz =>
    h.bounded27_tail z (List.mem_of_mem_tail hz)
  have hf : exitCarry F.tail.reverse 1≤1 :=
    exit_bound F.tail.reverse 1 (by decide)
      (fun z hz => hFTail z (List.mem_reverse.mp hz))
  have hFQuot : (9+exitCarry F.tail.reverse 1)/10=1 := by
    have hh := h.phase27_tail_reverse
    rw [hFWord,List.reverse_cons,exit_append] at hh
    simpa only [exitCarry] using hh
  have hFReverse : exitCarry F.tail.reverse 1=1 := by
    have hh := arithmetic_nine_bit (exitCarry F.tail.reverse 1) hf
    exact hh.symm.trans hFQuot
  have hi20 : exitCarry (aligned T 1 0).reverse 0≤1 :=
    exit_bound (aligned T 1 0).reverse 0 (by decide)
      (fun z hz => h.image20_bounded z (List.mem_reverse.mp hz))
  have hMod20 : (8+exitCarry (aligned T 1 0).reverse 0)%10=
      8+exitCarry (aligned T 1 0).reverse 0 :=
    (arithmetic_low_bit 8 (exitCarry (aligned T 1 0).reverse 0) (by decide) hi20).2
  have hMap20 : paddedScan (aligned T 1 0) 0 0
      (8+exitCarry (aligned T 1 0).reverse 0) 8=C++[16] := by
    simpa only [heOne,Nat.reduceAdd,hMod20] using h.phase20_map
  have hCState : Terminal16State (C++[16,16]) 8 := by
    have hh := padded_terminal16_state (aligned T 1 0) (C++[16]) 0 0
      (8+exitCarry (aligned T 1 0).reverse 0) 8 8 h.image20_bounded
      (by decide) (by decide) (by decide) (by rfl) hMap20.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hImage22Seven : aligned ((12+e20)::C) 1 1=7::G22 := by
    simpa only [heOne,hcZero,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hImage22Word
  have hMod22 : (7+u22)%10=7+u22 := (arithmetic_low_bit 7 u22 (by decide) hu22).2
  have hResidual22 : paddedScan (aligned C 1 1) 0 1
      (7+exitCarry (aligned C 1 1).reverse 1) 4=U.tail := by
    have hh := h.phase22_map
    rw [hImage22Reverse,hImage22Seven,padded_scan_cons] at hh
    have ht := congrArg List.tail hh
    change paddedScan G22 ((7+0)/10) 1 ((7+u22)%10) 4=U.tail at ht
    simpa only [hMod22,Nat.reduceAdd,Nat.reduceDiv,G22,u22] using ht
  have hUState : Terminal16State (U.tail++[13]) 7 := by
    have hh := h.phase23_state
    rw [hUWord,List.cons_append] at hh
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (U.tail++[13]) 4 11 hh (by decide) (by decide)
  have hRState : Terminal16State (R.tail++[4,10]) 3 := by
    have hh := h.phase25_state
    rw [hRWord,List.cons_append] at hh
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (R.tail++[4,10]) 4 7 hh (by decide) (by decide)
  have hFState : Terminal16State (F.tail++[16,16]) 6 := by
    have hh := h.phase27_tail_state
    rw [hFWord,List.cons_append] at hh
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (F.tail++[16,16]) 3 9 hh (by decide) (by decide)
  have hImage24 : aligned U 0 1=3::aligned U.tail 1 1 := by
    have hh := congrArg (fun A : List Nat => aligned A 0 1) hUWord
    change aligned U 0 1 = aligned (11::U.tail) 0 1 at hh
    rw [aligned_cons] at hh
    simpa only [hUReverse,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using hh
  have hG24 : bounded (aligned U.tail 1 1) := fun z hz =>
    h.image24_bounded z (by rw [hImage24]; exact List.mem_cons_of_mem 3 hz)
  let u24 := exitCarry (aligned U.tail 1 1).reverse 0
  have hu24 : u24≤1 := exit_bound (aligned U.tail 1 1).reverse 0 (by decide)
    (fun z hz => hG24 z (List.mem_reverse.mp hz))
  have hRev24 : exitCarry (aligned U 0 1).reverse 0=0 := by
    have hh : (3+u24)/10=0 := (arithmetic_low_bit 3 u24 (by decide) hu24).1
    simpa only [hImage24,List.reverse_cons,exit_append,exitCarry,u24] using hh
  have hMod24 : (3+u24)%10=3+u24 := (arithmetic_low_bit 3 u24 (by decide) hu24).2
  have hResidual24 : paddedScan (aligned U.tail 1 1) 0 0
      (3+exitCarry (aligned U.tail 1 1).reverse 0) 2=R.tail++[4] := by
    have hh := h.phase24_map
    rw [hRev24,hImage24,padded_scan_cons,hRWord,List.cons_append] at hh
    have ht := congrArg List.tail hh
    change paddedScan (aligned U.tail 1 1) ((3+1)/10) 0
      ((3+u24)%10) 2=R.tail++[4] at ht
    simpa only [hMod24,Nat.reduceAdd,Nat.reduceDiv,u24] using ht
  have hImage26 : aligned R 0 0=15::aligned R.tail 0 0 := by
    have hh := congrArg (fun A : List Nat => aligned A 0 0) hRWord
    change aligned R 0 0 = aligned (7::R.tail) 0 0 at hh
    rw [aligned_cons] at hh
    simpa only [hRReverse,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using hh
  have hG26 : bounded (aligned R.tail 0 0) := fun z hz =>
    h.image26_bounded z (by rw [hImage26]; exact List.mem_cons_of_mem 15 hz)
  let u26 := exitCarry (aligned R.tail 0 0).reverse 0
  have hu26 : u26≤1 := exit_bound (aligned R.tail 0 0).reverse 0 (by decide)
    (fun z hz => hG26 z (List.mem_reverse.mp hz))
  have hRev26 : exitCarry (aligned R 0 0).reverse 0=1 := by
    have hh : (15+u26)/10=1 := (arithmetic_fifteen_bit u26 hu26).1
    simpa only [hImage26,List.reverse_cons,exit_append,exitCarry,u26] using hh
  have hMod26 : (15+u26)%10=5+u26 := (arithmetic_fifteen_bit u26 hu26).2
  have hResidual26 : paddedScan (aligned R.tail 0 0) 1 0
      (5+exitCarry (aligned R.tail 0 0).reverse 0) 8=F.tail++[16] := by
    have hh := h.phase26_map
    rw [hRev26,hImage26,padded_scan_cons,hFWord,List.cons_append] at hh
    have ht := congrArg List.tail hh
    change paddedScan (aligned R.tail 0 0) ((15+1)/10) 0
      ((15+u26)%10) 8=F.tail++[16] at ht
    simpa only [hMod26,Nat.reduceAdd,Nat.reduceDiv,u26] using ht
  have hImage28 : aligned F 0 1=9::aligned F.tail 0 1 := by
    have hh := congrArg (fun A : List Nat => aligned A 0 1) hFWord
    change aligned F 0 1 = aligned (9::F.tail) 0 1 at hh
    rw [aligned_cons] at hh
    simpa only [hFReverse,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using hh
  have hG28 : bounded (aligned F.tail 0 1) := fun z hz =>
    h.image28_bounded z (by rw [hImage28]; exact List.mem_cons_of_mem 9 hz)
  let u28 := exitCarry (aligned F.tail 0 1).reverse 1
  have hu28 : u28≤1 := exit_bound (aligned F.tail 0 1).reverse 1 (by decide)
    (fun z hz => hG28 z (List.mem_reverse.mp hz))
  have hRev28 : exitCarry (aligned F 0 1).reverse 1=u28 := by
    have hh : (9+u28)/10=u28 := arithmetic_nine_bit u28 hu28
    simpa only [hImage28,List.reverse_cons,exit_append,exitCarry,u28] using hh
  have hFull28 : (7+u28)::paddedScan (aligned F.tail 0 1) 1 1
      ((9+u28)%10) 4=N++[10] := by
    have hh := h.phase28_map
    rw [hRev28,hImage28,padded_scan_cons] at hh
    change ((9+1)%10+(7+u28))::
      paddedScan (aligned F.tail 0 1) ((9+1)/10) 1
        ((9+u28)%10) 4=N++[10] at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add] using hh
  have hNNe : N≠[] := by
    intro hNil
    have hh : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using h.phase29_tail_reverse
    exact (by decide : ¬ ((1 : Nat)=0)) hh
  obtain ⟨n,A,hNWord⟩ := List.exists_cons_of_ne_nil hNNe
  have hn : n=7+u28 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hFull28
    simpa only [hNWord,List.cons_append,List.headD_cons] using hh.symm
  have hNWord0 : N=(7+u28)::A := by simpa only [hn] using hNWord
  have hATail : A=N.tail := by
    simpa only [List.tail_cons] using (congrArg List.tail hNWord0).symm
  have hNShape : N=(7+u28)::N.tail :=
    hNWord0.trans (congrArg (fun L : List Nat => (7+u28)::L) hATail)
  have hNHeads : N.headD 0=7 ∨ N.headD 0=8 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hNShape
    have hHead : N.headD 0=7+u28 := by simpa only [List.headD_cons] using hh
    exact arithmetic_seven_bit u28 (N.headD 0) hu28 hHead
  have hResidual28 : paddedScan (aligned F.tail 0 1) 1 1
      ((9+exitCarry (aligned F.tail 0 1).reverse 1)%10) 4=N.tail++[10] := by
    have hh := hFull28
    rw [hNWord,List.cons_append] at hh
    have ht := congrArg List.tail hh
    simpa only [List.tail_cons,hATail,u28] using ht
  exact {
    earlier := h
    phase20_one := heOne
    phase21_tail_zero := hCZero
    phase20_positive_map := hMap20
    phase21_tail_state := hCState
    phase22_residual := hResidual22
    word23 := hUWord
    following23_bounded := hUTail
    following23_reverse := hUReverse
    following23_state := hUState
    image24_word := hImage24
    following24_image_bounded := hG24
    image24_reverse := hRev24
    phase24_residual := hResidual24
    word25 := hRWord
    following25_bounded := hRTail
    following25_reverse := hRReverse
    following25_state := hRState
    image26_word := hImage26
    following26_image_bounded := hG26
    image26_reverse := hRev26
    phase26_residual := hResidual26
    word27_tail := hFWord
    following27_bounded := hFTail
    following27_reverse := hFReverse
    following27_state := hFState
    image28_word := hImage28
    following28_image_bounded := hG28
    image28_reverse := hRev28
    word29_tail := hNShape
    following29_head := hNHeads
    phase28_residual := hResidual28 }

#print axioms phase20_state_six_zero_impossible
#print axioms earlier_b_phase20_positive_heads
end B581DBEarlierPositiveTwentyCoupling
end UniformCapLeftTailDynamics
