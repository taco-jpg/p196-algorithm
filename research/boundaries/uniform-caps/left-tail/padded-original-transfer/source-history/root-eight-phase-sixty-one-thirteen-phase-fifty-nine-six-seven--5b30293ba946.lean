import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeFourteenFifteenTailCoupling
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenEarlierTenExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenEarlierState

/-! The SAME original head13 recurrence has phase59 tail head6 or7.
The earlier C head10 exclusion, the actual state7 from full52, and all
complete54/56/58 maps remove only the small phase59 rows. Both complete
earlier records and the four surviving correlated59/61/63 rows remain.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiftyThreeSeventeenLateRecurrence PhaseSixtyOneThirteenEarlierRows
open PhaseFiftyThreeTenTailCoupling PhaseSixtyOneThirteenEarlierTenExclusion
open PhaseFiftyThreeFourteenFifteenTailCoupling PhaseFiftyThreeSeventeenEarlierState
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenPhaseFiftyNineSixSeven

private theorem first54_predecessors (c s u d t : Nat)
    (hc : c≤17) (hs : s≤1) (hu : u≤1) (ht : t≤1)
    (hcq : (c+s)/10=1) (hdq : (d+t)/10=0)
    (hd : 5≤d) (hcTen : c≠10)
    (he : d=(((c+1)%10+(c+s)%10)+1)%10+5+
      (((c+1)%10+(c+s)%10+u)/10)) :
    (c=14 ∧ d=5) ∨ d=6 ∨ (c=14 ∧ d=7) ∨ (c=15 ∧ d=8) ∨ d=9 := by
  have hcc : c=9 ∨ c=11 ∨ c=12 ∨ c=13 ∨ c=14 ∨ c=15 ∨ c=16 ∨ c=17 := by omega
  have hsc : s=0 ∨ s=1 := by omega
  have huc : u=0 ∨ u=1 := by omega
  rcases hcc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hsc with rfl|rfl <;> rcases huc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hcq he
  all_goals
    subst d
    omega

private theorem first56_58_small_rows (d s u e t v f : Nat)
    (hd5 : 5≤d) (hd9 : d≤9)
    (hs : s≤1) (hu : u≤1) (ht : t≤1) (hv : v≤1)
    (hdq : (d+s)/10=0) (heq : (e+t)/10=1)
    (hf4 : 4≤f) (hf5 : f≤5)
    (h56 : e=((d%10+(d+s)%10)+1)%10+7+
      ((d%10+(d+s)%10+u)/10))
    (h58 : f=((e+1)%10+(e+t)%10)%10+3+
      (((e+1)%10+(e+t)%10+v)/10)) :
    (d=5 ∧ s=1 ∧ e=10) ∨
    (d=7 ∧ s=1 ∧ e=14 ∧ t=1 ∧ f=4) ∨
    (d=8 ∧ s=0 ∧ e=15 ∧ t=0 ∧ f=5) := by
  have hdc : d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 := by omega
  have hsc : s=0 ∨ s=1 := by omega
  have huc : u=0 ∨ u=1 := by omega
  have htc : t=0 ∨ t=1 := by omega
  have hvc : v=0 ∨ v=1 := by omega
  rcases hdc with rfl|rfl|rfl|rfl|rfl <;>
    rcases hsc with rfl|rfl <;> rcases huc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hdq h56
  all_goals
    subst e
    rcases htc with rfl|rfl <;> rcases hvc with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at heq h58 <;> omega

private theorem predecessor_at_five (c d : Nat)
    (h : (c=14 ∧ d=5) ∨ d=6 ∨ (c=14 ∧ d=7) ∨ (c=15 ∧ d=8) ∨ d=9)
    (hd : d=5) : c=14 := by rcases h with h|h|h|h|h <;> omega

private theorem predecessor_at_eight (c d : Nat)
    (h : (c=14 ∧ d=5) ∨ d=6 ∨ (c=14 ∧ d=7) ∨ (c=15 ∧ d=8) ∨ d=9)
    (hd : d=8) : c=15 := by rcases h with h|h|h|h|h <;> omega

private theorem lower_five (x : Nat) (h : 6≤x+1) : 5≤x := by omega
private theorem zero_head_upper (x s : Nat) (h : (x+s)/10=0) : x≤9 := by omega
private theorem not_small_lower (x : Nat) (h : ¬x≤5) : 6≤x := by omega
private theorem six_seven (x : Nat) (h6 : 6≤x) (h7 : x≤7) : x=6 ∨ x=7 := by omega
private theorem six_not_small (x : Nat) (h : x≤5) (hx : x=6) : False := by omega
private theorem seven_not_small (x : Nat) (h : x≤5) (hx : x=7) : False := by omega
private theorem large_not_four (x : Nat) (h : 6≤x) (hx : x=4) : False := by omega
private theorem large_not_five (x : Nat) (h : 6≤x) (hx : x=5) : False := by omega

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem positive_length (n : Nat) : n+1≠0 := by omega

private theorem padded_target_nonempty
    (G Y : List Nat) (i j p t : Nat) (hm : paddedScan G i j p t=Y) :
    Y≠[] := by
  intro hn
  have hh := congrArg List.length hm
  rw [padded_scan_length,hn,List.length_nil] at hh
  exact positive_length G.length hh

private theorem cancel_length (a b : Nat) (h : a+1=b+1) : a=b := by omega

private theorem same_length
    (X Y : List Nat) (l h i j p t u : Nat)
    (hm : paddedScan (aligned X l h) i j p t=Y++[u]) :
    X.length=Y.length := by
  have hh := congrArg List.length hm
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hh
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] at hh
  exact cancel_length X.length Y.length hh

private theorem right_nonempty (X Y : List Nat)
    (hX : X≠[]) (hLen : X.length=Y.length) : Y≠[] := by
  intro hn
  have hh : X.length=0 := by simpa only [hn,List.length_nil] using hLen
  exact hX (List.eq_nil_of_length_eq_zero hh)

private theorem appended_head (X Y : List Nat) (hX : X≠[]) :
    (X++Y).headD 0=X.headD 0 := by
  cases X with
  | nil => exact False.elim (hX rfl)
  | cons x X => rfl

private theorem small_phase59_impossible
    (Q : Nat → List Nat) (C D E F K X R A B : List Nat)
    (h : ThirteenEarlierTenExcludedData Q C D E F K X R A B)
    (h52 : SeventeenPhase52TailStateData Q C)
    (hSmall : F.headD 0≤5) : False := by
  have hLate := h.earlier
  have hFport : exitCarry F.tail.reverse 1=1 := by
    rcases h.head13.rows59_61_63 with h0|h1|h2|h3|h4|h5|h6
    · exact h0.2.1
    · exact h1.2.1
    · exact h2.2.1
    · exact False.elim (six_not_small (F.headD 0) hSmall h3.1)
    · exact False.elim (six_not_small (F.headD 0) hSmall h4.1)
    · exact False.elim (six_not_small (F.headD 0) hSmall h5.1)
    · exact False.elim (seven_not_small (F.headD 0) hSmall h6.1)
  have h54 : paddedScan (aligned C 1 1) 1 0
      (5+exitCarry (aligned C 1 1).reverse 0) 2=D := hLate.residual54
  have h56 : paddedScan (aligned D 0 0) 1 0
      (7+exitCarry (aligned D 0 0).reverse 0) 8=E++[16] := by
    simpa only [Nat.reduceAdd] using hLate.residual56
  have h58 : paddedScan (aligned E 1 1) 0 1
      (3+exitCarry (aligned E 1 1).reverse 1) 4=F++[10] := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using hLate.residual58
  have hDne := padded_target_nonempty (aligned C 1 1) D 1 0
    (5+exitCarry (aligned C 1 1).reverse 0) 2 h54
  have hEne := right_nonempty D E hDne
    (same_length D E 0 0 1 0 (7+exitCarry (aligned D 0 0).reverse 0) 8 16 h56)
  obtain ⟨c,Ct,hCword⟩ := List.exists_cons_of_ne_nil h52.nonempty_tail
  obtain ⟨d,Dt,hDword⟩ := List.exists_cons_of_ne_nil hDne
  obtain ⟨e,Et,hEword⟩ := List.exists_cons_of_ne_nil hEne
  have hCt : bounded Ct := fun x hx => hLate.earlier.bounded_tail x
    (by rw [hCword]; exact List.mem_cons_of_mem c hx)
  have hDt : bounded Dt := fun x hx => hLate.first_bounded x
    (by rw [hDword]; exact List.mem_cons_of_mem d hx)
  have hEt : bounded Et := fun x hx => hLate.second_bounded x
    (by rw [hEword]; exact List.mem_cons_of_mem e hx)
  let s := exitCarry Ct.reverse 1
  let t := exitCarry Dt.reverse 0
  let v := exitCarry Et.reverse 1
  have hs : s≤1 := reverse_bit Ct 1 hCt (by decide)
  have ht : t≤1 := reverse_bit Dt 0 hDt (by decide)
  have hv : v≤1 := reverse_bit Et 1 hEt (by decide)
  have hc17 : c≤17 := by
    simpa only [hCword,List.cons_append,List.headD_cons,Nat.reduceAdd] using
      (terminal16_head_bounds (C++[10,13]) 7 h52.tail_state).2
  have hd5 : 5≤d := lower_five d
    (by simpa only [hDword,List.cons_append,List.headD_cons] using
      (terminal16_head_bounds (D++[10]) 6 hLate.first_state).1)
  have hCq : (c+s)/10=1 := by
    simpa only [hCword,List.reverse_cons,exit_append,exitCarry,s]
      using hLate.earlier.reverse_tail
  have hDq : (d+t)/10=0 := by
    simpa only [hDword,List.reverse_cons,exit_append,exitCarry,t]
      using hLate.first_port.symm
  have hEq : (e+v)/10=1 := by
    simpa only [hEword,List.reverse_cons,exit_append,exitCarry,v]
      using hLate.second_port.symm
  have hcTen : c≠10 := by simpa only [hCword,List.headD_cons] using h.phase53_tail_ne_ten
  let gc := (c+1)%10+(c+s)%10
  let IC := aligned Ct ((c+1)/10) 1
  have hICword : aligned C 1 1=gc::IC := by
    simp only [hCword,aligned_cons,gc,IC,s]
  have hIC : bounded IC := fun x hx => hLate.image54_bounded x
    (by rw [hICword]; exact List.mem_cons_of_mem gc hx)
  let u := exitCarry IC.reverse 0
  have hu : u≤1 := reverse_bit IC 0 hIC (by decide)
  have hICq : exitCarry (aligned C 1 1).reverse 0=(gc+u)/10 := by
    rw [hICword,List.reverse_cons,exit_append] <;> simp only [exitCarry,u]
  have hFirst54 : d=(gc+1)%10+5+(gc+u)/10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h54
    rw [hICq,hICword,padded_scan_cons,hDword] at hh
    simpa only [List.headD_cons,Nat.add_assoc] using hh.symm
  have hPre := first54_predecessors c s u d t hc17 hs hu ht hCq hDq hd5 hcTen
    (by simpa only [gc] using hFirst54)
  let gd := d%10+(d+t)%10
  let ID := aligned Dt (d/10) 0
  have hIDword : aligned D 0 0=gd::ID := by
    simp only [hDword,aligned_cons,Nat.add_zero,gd,ID,t]
  have hID : bounded ID := fun x hx => hLate.image56_bounded x
    (by rw [hIDword]; exact List.mem_cons_of_mem gd hx)
  let w := exitCarry ID.reverse 0
  have hw : w≤1 := reverse_bit ID 0 hID (by decide)
  have hIDq : exitCarry (aligned D 0 0).reverse 0=(gd+w)/10 := by
    rw [hIDword,List.reverse_cons,exit_append] <;> simp only [exitCarry,w]
  have hFirst56 : e=(gd+1)%10+7+(gd+w)/10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h56
    rw [hIDq,hIDword,padded_scan_cons,hEword] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.add_assoc] using hh.symm
  let ge := (e+1)%10+(e+v)%10
  let IE := aligned Et ((e+1)/10) 1
  have hIEword : aligned E 1 1=ge::IE := by
    simp only [hEword,aligned_cons,ge,IE,v]
  have hIE : bounded IE := fun x hx => hLate.image58_bounded x
    (by rw [hIEword]; exact List.mem_cons_of_mem ge hx)
  let z := exitCarry IE.reverse 1
  have hz : z≤1 := reverse_bit IE 1 hIE (by decide)
  have hIEq : exitCarry (aligned E 1 1).reverse 1=(ge+z)/10 := by
    rw [hIEword,List.reverse_cons,exit_append] <;> simp only [exitCarry,z]
  have hFirst58 : F.headD 0=ge%10+3+(ge+z)/10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h58
    rw [hIEq,hIEword,padded_scan_cons] at hh
    simpa only [List.headD_cons,appended_head F [10] h.head13.nonempty59_tail,
      Nat.add_zero,Nat.add_assoc] using hh.symm
  have hRows := first56_58_small_rows d t w e v z (F.headD 0)
    hd5 (zero_head_upper d t hDq) ht hw hv hz hDq hEq h.head13.head59_bounds.1 hSmall
    (by simpa only [gd] using hFirst56) (by simpa only [ge] using hFirst58)
  rcases hRows with hFive|hSeven|hEight
  · have hc14 := predecessor_at_five c d hPre hFive.1
    have hCh : C.headD 0=14 := by simpa only [hCword,List.headD_cons] using hc14
    have hDh : D.headD 0=5 := by simpa only [hDword,List.headD_cons] using hFive.1
    have hDp : exitCarry D.tail.reverse 0=1 := by
      simpa only [hDword,List.tail_cons,t] using hFive.2.1
    exact phase54_fourteen_five_following_impossible C D E F
      hLate.earlier.bounded_tail hLate.first_bounded hLate.second_bounded hLate.third_bounded
      hLate.image54_bounded hLate.image56_bounded hLate.image58_bounded h52.tail_state
      hCh hDh hDp hFport h54 h56 h58
  · have hDh : D.headD 0=7 := by simpa only [hDword,List.headD_cons] using hSeven.1
    have hDp : exitCarry D.tail.reverse 0=1 := by
      simpa only [hDword,List.tail_cons,t] using hSeven.2.1
    have hEh : E.headD 0=14 := by simpa only [hEword,List.headD_cons] using hSeven.2.2.1
    have hEp : exitCarry E.tail.reverse 1=1 := by
      simpa only [hEword,List.tail_cons,v] using hSeven.2.2.2.1
    exact phase56_seven_phase58_four_impossible D E F
      hLate.first_bounded hLate.second_bounded hLate.third_bounded
      hLate.image56_bounded hLate.image58_bounded hLate.first_state
      hDh hDp hEh hEp hSeven.2.2.2.2 hFport h56 h58
  · have hc15 := predecessor_at_eight c d hPre hEight.1
    have hCh : C.headD 0=15 := by simpa only [hCword,List.headD_cons] using hc15
    have hDh : D.headD 0=8 := by simpa only [hDword,List.headD_cons] using hEight.1
    have hDp : exitCarry D.tail.reverse 0=0 := by
      simpa only [hDword,List.tail_cons,t] using hEight.2.1
    have hEp : exitCarry E.tail.reverse 1=0 := by
      simpa only [hEword,List.tail_cons,v] using hEight.2.2.2.1
    exact phase54_fifteen_eight_following_impossible C D E F
      hLate.earlier.bounded_tail hLate.first_bounded hLate.second_bounded hLate.third_bounded
      hLate.image54_bounded hLate.image56_bounded hLate.image58_bounded h52.tail_state
      hCh hDh hDp hEp hFport h54 h56 h58

structure ThirteenPhase59SixSevenData
    (Q : Nat → List Nat) (C D E F K X R A B : List Nat) : Prop where
  earlier : ThirteenEarlierTenExcludedData Q C D E F K X R A B
  phase52 : SeventeenPhase52TailStateData Q C
  head59_cases : F.headD 0=6 ∨ F.headD 0=7
  rows59_61_63 :
    (F.headD 0=6 ∧ exitCarry F.tail.reverse 1=0 ∧
      K.headD 0=7 ∧ exitCarry K.tail.reverse 0=0 ∧ R.headD 0=12) ∨
    (F.headD 0=6 ∧ exitCarry F.tail.reverse 1=0 ∧
      K.headD 0=7 ∧ exitCarry K.tail.reverse 0=1 ∧ R.headD 0=13) ∨
    (F.headD 0=6 ∧ exitCarry F.tail.reverse 1=1 ∧
      K.headD 0=8 ∧ exitCarry K.tail.reverse 0=1 ∧ R.headD 0=15) ∨
    (F.headD 0=7 ∧ exitCarry F.tail.reverse 1=0 ∧
      K.headD 0=9 ∧ exitCarry K.tail.reverse 0=0 ∧ R.headD 0=15)

theorem phase61_thirteen_phase59_six_seven
    (Q : Nat → List Nat) (C D E F K : List Nat)
    (h : SeventeenLateRecurrenceData Q C D E F K 0 1 0) :
    ∃ X R A B, ThirteenPhase59SixSevenData Q C D E F K X R A B := by
  obtain ⟨X,R,A,B,hCut⟩ := phase61_thirteen_phase53_tail_not_ten Q C D E F K h
  have h52 := phase53_seventeen_earlier_tail_state Q C
    h.earlier.returning h.earlier.word53
  have hLower : 6≤F.headD 0 := not_small_lower (F.headD 0)
    (fun hSmall => small_phase59_impossible Q C D E F K X R A B hCut h52 hSmall)
  have hCases := six_seven (F.headD 0) hLower hCut.head13.head59_bounds.2
  refine ⟨X,R,A,B,{
    earlier := hCut
    phase52 := h52
    head59_cases := hCases
    rows59_61_63 := ?_ }⟩
  rcases hCut.head13.rows59_61_63 with h0|h1|h2|h3|h4|h5|h6
  · exact False.elim (large_not_four (F.headD 0) hLower h0.1)
  · exact False.elim (large_not_five (F.headD 0) hLower h1.1)
  · exact False.elim (large_not_five (F.headD 0) hLower h2.1)
  · exact Or.inl h3
  · exact Or.inr (Or.inl h4)
  · exact Or.inr (Or.inr (Or.inl h5))
  · exact Or.inr (Or.inr (Or.inr h6))

#print axioms phase61_thirteen_phase59_six_seven
end PhaseSixtyOneThirteenPhaseFiftyNineSixSeven
end UniformCapLeftTailDynamics
