import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact original42 state and full44 backward pullback.
SOURCE_ONLY_NATIVE_PENDING. No whole-C14 exclusion. -/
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
namespace PhaseFortyTwoFortyFourZeroPullback

def pullbackImageHead (a i r : Nat) : Nat := (a+i)%10+(a+r)%10

abbrev OriginalPair (x y : Nat) : Prop :=
  (x=11 ∧ y=4) ∨ (x=15 ∧ y=10) ∨ (x=15 ∧ y=14)

abbrev FirstRow (l x a r b : Nat) : Prop :=
  ((l=9 ∧ r=1) ∨ (l=14 ∧ r=0)) ∧
  ((x=11 ∧ a=10 ∧ b=1) ∨ (x=15 ∧ a=12 ∧ b=5))

abbrev EarlierRows (l x y a d e : Nat) : Prop :=
  (x=11 ∧ y=4 ∧ l=9 ∧ a=10 ∧ d=11 ∧ e=0) ∨
  (x=11 ∧ y=4 ∧ l=9 ∧ a=10 ∧ d=15 ∧ e=1) ∨
  (x=11 ∧ y=4 ∧ l=14 ∧ a=10 ∧ d=5 ∧ e=1) ∨
  (x=15 ∧ y=10 ∧ l=9 ∧ a=12 ∧ d=12 ∧ e=0) ∨
  (x=15 ∧ y=10 ∧ l=9 ∧ a=12 ∧ d=16 ∧ e=1) ∨
  (x=15 ∧ y=10 ∧ l=14 ∧ a=12 ∧ d=6 ∧ e=1) ∨
  (x=15 ∧ y=14 ∧ l=9 ∧ a=12 ∧ d=14 ∧ e=0) ∨
  (x=15 ∧ y=14 ∧ l=9 ∧ a=12 ∧ d=18 ∧ e=1) ∨
  (x=15 ∧ y=14 ∧ l=14 ∧ a=12 ∧ d=4 ∧ e=0) ∨
  (x=15 ∧ y=14 ∧ l=14 ∧ a=12 ∧ d=8 ∧ e=1) ∨
  (x=15 ∧ y=14 ∧ l=14 ∧ a=12 ∧ d=9 ∧ e=0)

private theorem first_row
    (l a r s x : Nat) (hl : l=9 ∨ l=14)
    (hx : x=11 ∨ x=15) (ha : a≤18) (hr : r≤1) (hs : s≤1)
    (hAr : (a+r)/10=1)
    (hIr : (pullbackImageHead a (l/10) r+s)/10=0)
    (hHead : (pullbackImageHead a (l/10) r+1)%10+9=x) :
    FirstRow l x a r (pullbackImageHead a (l/10) r) ∧
      (a+l/10)/10=1 ∧
      (pullbackImageHead a (l/10) r+1)/10=0 ∧
      (pullbackImageHead a (l/10) r+s)%10=
        pullbackImageHead a (l/10) r+s ∧
      l-6≤a ∧ a≤l-6+9 := by
  have haCases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨
      a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨
      a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  have hrCases : r=0 ∨ r=1 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  rcases hl with rfl | rfl
  all_goals rcases hx with rfl | rfl
  all_goals rcases haCases with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases hrCases with rfl | rfl
  all_goals rcases hsCases with rfl | rfl
  all_goals simp_all only [FirstRow,pullbackImageHead,Nat.reduceAdd,
    Nat.reduceSub,Nat.reduceMod,Nat.reduceDiv]
  all_goals (first | decide | omega)

private theorem second_rows
    (l x y a r b d e c : Nat)
    (hMode : OriginalPair x y) (hFirst : FirstRow l x a r b)
    (hd : d≤18) (he : e≤1) (hc : c≤1)
    (hDr : (d+e)/10=r)
    (hLo : a-(l-6)≤d+1) (hHi : d≤a-(l-6)+10)
    (hHead : pullbackImageHead d 1 e%10+b+
      (pullbackImageHead d 1 e+c)/10=y) :
    EarlierRows l x y a d e ∨
      (l=14 ∧ x=11 ∧ a=10 ∧ d=1 ∧ e=0) := by
  have hdCases : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨
      d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨
      d=13 ∨ d=14 ∨ d=15 ∨ d=16 ∨ d=17 ∨ d=18 := by omega
  have heCases : e=0 ∨ e=1 := by omega
  have hcCases : c=0 ∨ c=1 := by omega
  rcases hFirst with ⟨hl,hx⟩
  rcases hl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals rcases hx with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals rcases hMode with ⟨hx4,rfl⟩ | ⟨hx10,rfl⟩ | ⟨hx14,rfl⟩
  all_goals rcases hdCases with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases heCases with rfl | rfl
  all_goals rcases hcCases with rfl | rfl
  all_goals simp_all only [EarlierRows,pullbackImageHead,Nat.reduceAdd,
    Nat.reduceSub,Nat.reduceMod,Nat.reduceDiv]
  all_goals (first | decide | omega)

private theorem rows_normal
    (l x y a d e : Nat) (h : EarlierRows l x y a d e) :
    a-(l-6)≤d ∧ d≤a-(l-6)+9 := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  all_goals omega

private theorem lengths_two (n m : Nat)
    (h : n+1=(m+1+1)+1) : n=m+2 := by omega

private theorem length_tail_positive (n m : Nat)
    (h : n+1=m+2) : 0<n := by omega

structure EarlierZeroPrefixCut
    (A V : List Nat) (l x y a d : Nat) (E : List Nat) : Prop where
  source_word : A=a::d::E
  bounded_tail : bounded E
  bounded_image : bounded (aligned E ((d+1)/10) 0)
  forward_tail : exitCarry E ((d+1)/10)=0
  tail_state : Terminal16State (E++[4,10]) (d-(a-(l-6)))
  rows : EarlierRows l x y a d (exitCarry E.reverse 0)
  full_residual :
    paddedScan (aligned E ((d+1)/10) 0)
      (pullbackImageHead d 1 (exitCarry E.reverse 0)/10) 0
      ((pullbackImageHead d 1 (exitCarry E.reverse 0)+
        exitCarry (aligned E ((d+1)/10) 0).reverse 0)%10) 8=V++[16]

theorem phase44_original_zero_prefix_pullback
    (A V : List Nat) (l x y : Nat)
    (hl : l=9 ∨ l=14) (hMode : OriginalPair x y)
    (hA : bounded A) (hI : bounded (aligned A (l/10) 0))
    (hAr : exitCarry A.reverse 0=1)
    (hAf : exitCarry A (l/10)=0)
    (hState : Terminal16State (A++[4,10]) (l-6))
    (hIr : exitCarry (aligned A (l/10) 0).reverse 0=0)
    (hMap : paddedScan (aligned A (l/10) 0) 1 0 9 8=
      (x::y::V)++[16]) :
    ∃ a d E, EarlierZeroPrefixCut A V l x y a d E := by
  have hx : x=11 ∨ x=15 := by
    rcases hMode with h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact Or.inr h.1
  have hLength : A.length=V.length+2 := by
    apply lengths_two
    simpa only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.zero_add,Nat.reduceAdd] using
      congrArg List.length hMap
  have hAne : A≠[] := by
    intro hnil
    have hh : (0:Nat)=V.length+2 := by
      simpa only [hnil,List.length_nil] using hLength
    exact Nat.noConfusion hh
  obtain ⟨a,D,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have hD : bounded D := fun n hn => hA n
    (by rw [hAword]; exact List.mem_cons_of_mem a hn)
  have ha : a≤18 := hA a (by rw [hAword]; exact List.mem_cons_self)
  have hr : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun n hn => hD n (List.mem_reverse.mp hn))
  let b := pullbackImageHead a (l/10) (exitCarry D.reverse 0)
  let I := aligned D ((a+l/10)/10) 0
  have hIword0 : aligned A (l/10) 0=b::I := by
    simpa only [hAword,b,I,pullbackImageHead] using aligned_cons a D (l/10) 0
  have hIb : bounded I := fun n hn => hI n
    (by rw [hIword0]; exact List.mem_cons_of_mem b hn)
  have hs : exitCarry I.reverse 0≤1 := exit_bound I.reverse 0 (by decide)
    (fun n hn => hIb n (List.mem_reverse.mp hn))
  have hArEq : (a+exitCarry D.reverse 0)/10=1 := by
    simpa only [hAword,List.reverse_cons,exit_append,exitCarry] using hAr
  have hIrEq : (b+exitCarry I.reverse 0)/10=0 := by
    simpa only [hIword0,List.reverse_cons,exit_append,exitCarry] using hIr
  have hHead : (b+1)%10+9=x := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hMap
    simpa only [hIword0,padded_scan_cons,List.cons_append,List.headD_cons] using hh
  obtain ⟨hFirst,hDiv,hOuter,hMod,hLower,hUpper⟩ :=
    first_row l a (exitCarry D.reverse 0) (exitCarry I.reverse 0) x
      hl hx ha hr hs hArEq hIrEq hHead
  have hDState : Terminal16State (D++[4,10]) (a-(l-6)) :=
    terminal16_normal_step (D++[4,10]) (l-6) a
      (by simpa only [hAword,List.cons_append] using hState) hLower hUpper
  have hDForward : exitCarry D 1=0 := by
    simpa only [hAword,exitCarry,hDiv] using hAf
  have hG : bounded (aligned D 1 0) := by
    simpa only [I,hDiv] using hIb
  have hIword : aligned A (l/10) 0=b::aligned D 1 0 := by
    simpa only [I,hDiv] using hIword0
  have hMod' : (b+exitCarry (aligned D 1 0).reverse 0)%10=
      b+exitCarry (aligned D 1 0).reverse 0 := by
    simpa only [I,hDiv] using hMod
  have hCut : paddedScan (aligned D 1 0) 0 0
      (b+exitCarry (aligned D 1 0).reverse 0) 8=(y::V)++[16] := by
    have hh := hMap
    rw [hIword,padded_scan_cons] at hh
    have ht := congrArg List.tail hh
    simpa only [List.cons_append,List.tail_cons,hOuter,hMod'] using ht
  have hDPositive : 0<D.length := by
    apply length_tail_positive D.length V.length
    simpa only [hAword,List.length_cons] using hLength
  have hDne : D≠[] := by
    intro hnil
    have hh : 0<(0:Nat) := by simpa only [hnil,List.length_nil] using hDPositive
    exact (Nat.lt_irrefl 0) hh
  obtain ⟨d,E,hDword⟩ := List.exists_cons_of_ne_nil hDne
  have hE : bounded E := fun n hn => hD n
    (by rw [hDword]; exact List.mem_cons_of_mem d hn)
  have hd : d≤18 := hD d (by rw [hDword]; exact List.mem_cons_self)
  have he : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun n hn => hE n (List.mem_reverse.mp hn))
  let g := pullbackImageHead d 1 (exitCarry E.reverse 0)
  let J := aligned E ((d+1)/10) 0
  have hGword : aligned D 1 0=g::J := by
    simpa only [hDword,g,J,pullbackImageHead] using aligned_cons d E 1 0
  have hJ : bounded J := fun n hn => hG n
    (by rw [hGword]; exact List.mem_cons_of_mem g hn)
  have hc : exitCarry J.reverse 0≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hDr : (d+exitCarry E.reverse 0)/10=exitCarry D.reverse 0 := by
    simp only [hDword,List.reverse_cons,exit_append,exitCarry]
  have hNext : g%10+b+(g+exitCarry J.reverse 0)/10=y := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut
    simpa only [hGword,padded_scan_cons,List.cons_append,List.headD_cons,
      Nat.add_zero,List.reverse_cons,exit_append,exitCarry,Nat.add_assoc] using hh
  have hBounds := terminal16_head_bounds (D++[4,10]) (a-(l-6)) hDState
  have hLo : a-(l-6)≤d+1 := by
    simpa only [hDword,List.cons_append,List.headD_cons] using hBounds.1
  have hHi : d≤a-(l-6)+10 := by
    simpa only [hDword,List.cons_append,List.headD_cons] using hBounds.2
  have hPoss := second_rows l x y a (exitCarry D.reverse 0) b d
    (exitCarry E.reverse 0) (exitCarry J.reverse 0)
    hMode hFirst hd he hc hDr hLo hHi hNext
  have hRows : EarlierRows l x y a d (exitCarry E.reverse 0) := by
    rcases hPoss with hGood | hBad
    · exact hGood
    · obtain ⟨hl14,hx11,ha10,hd1,hEzero⟩ := hBad
      have hBadState : Terminal16State (1::(E++[4,10])) 2 := by
        simpa only [hDword,hl14,ha10,hd1,List.cons_append,Nat.reduceSub] using hDState
      have hZero : exitCarry (E++[4,10]).reverse 1=0 := by
        simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv,hEzero]
      exact False.elim (terminal16_deficit_reverse_zero_impossible
        (E++[4,10]) 2 (by decide) hBadState hZero)
  have hNormal := rows_normal l x y a d (exitCarry E.reverse 0) hRows
  have hEState : Terminal16State (E++[4,10]) (d-(a-(l-6))) :=
    terminal16_normal_step (E++[4,10]) (a-(l-6)) d
      (by simpa only [hDword,List.cons_append] using hDState) hNormal.1 hNormal.2
  have hEf : exitCarry E ((d+1)/10)=0 := by
    simpa only [hDword,exitCarry] using hDForward
  have hFinal : paddedScan J (g/10) 0
      ((g+exitCarry J.reverse 0)%10) 8=V++[16] := by
    have hh := hCut
    rw [hGword,padded_scan_cons] at hh
    simpa only [List.cons_append,List.tail_cons,Nat.add_zero] using congrArg List.tail hh
  exact ⟨a,d,E,
    { source_word := by simpa only [hDword] using hAword
      bounded_tail := hE
      bounded_image := hJ
      forward_tail := hEf
      tail_state := hEState
      rows := hRows
      full_residual := hFinal }⟩

#print axioms phase44_original_zero_prefix_pullback
end PhaseFortyTwoFortyFourZeroPullback
end UniformCapLeftTailDynamics
