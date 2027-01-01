import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeTenTailCoupling
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenEarlierPrefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenEarlierRows

/-! The SAME head13/state3 branch cannot have phase53 tail head10.
The complete earlier50/52 record fixes its following reverse outlet0.
The complete54/56/58 maps then give the excluded 7,14,4 row.
Both complete earlier records and the entire original recurrence remain.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiftyThreeSeventeenLateRecurrence
open PhaseFiftyThreeSeventeenEarlierPrefix PhaseSixtyOneThirteenEarlierRows
open PhaseFiftyThreeTenTailCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenEarlierTenExclusion

private theorem head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil => simp only [List.headD_nil] at hh; omega
  | cons x X =>
    simp only [List.headD_cons] at hh
    simpa only [List.tail_cons,hh]

private theorem appended_head (X Y : List Nat) (hX : X≠[]) :
    (X++Y).headD 0=X.headD 0 := by
  cases X with
  | nil => exact False.elim (hX rfl)
  | cons x X => rfl

private theorem length_zero (n : Nat) (h : n+1=1) : n=0 := by omega

private theorem nonempty_target
    (X Y : List Nat) (l h i j p t u : Nat) (hX : X≠[])
    (hm : paddedScan (aligned X l h) i j p t=Y++[u]) : Y≠[] := by
  intro hn
  have hl := congrArg List.length hm
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hl
  have hh : X.length+1=1 := by
    simpa only [hn,List.nil_append,List.length_cons,List.length_nil,Nat.reduceAdd] using hl
  exact hX (List.eq_nil_of_length_eq_zero (length_zero X.length hh))

private theorem one_quotient (u : Nat) (hu : u≤1) : (1+u)/10=0 := by omega

private theorem image_fourteen_fifteen
    (r u : Nat) (hr : r≤1) (hu : u≤1) :
    (7+r)%10=7+r ∧ ((14+r)+u)/10=1 ∧
      ((14+r)+1)%10+8=13+r := by
  constructor
  · omega
  constructor <;> omega

private theorem positive_thirteen (r : Nat) : 0<13+r := by omega

private theorem thirteen_fourteen_cell
    (r s u f : Nat) (hr : r≤1) (hs : s≤1) (hu : u≤1)
    (hf : f≤7)
    (he : ((13+r+1)%10+(13+r+s)%10)%10+3+
      (((13+r+1)%10+(13+r+s)%10+u)/10)=f) :
    r=1 ∧ s=1 ∧ f=4 := by
  have hrCases : r=0 ∨ r=1 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  have huCases : u=0 ∨ u=1 := by omega
  rcases hrCases with rfl|rfl <;>
    rcases hsCases with rfl|rfl <;>
    rcases huCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at he <;> omega

private theorem four_following (f r : Nat)
    (h : (f=4 ∧ r=1) ∨ f=5 ∨ f=6 ∨ f=7) (hf : f=4) : r=1 := by
  rcases h with h|h|h|h <;> omega

structure ThirteenEarlierTenExcludedData
    (Q : Nat → List Nat) (C D E F K X R A B : List Nat) : Prop where
  earlier : SeventeenLateRecurrenceData Q C D E F K 0 1 0
  head13 : ThirteenEarlierRowsData Q C D E F K R A B
  phase51 : SeventeenPhase51PrefixData Q C X
  phase53_tail_ne_ten : C.headD 0≠10

private theorem ten_impossible
    (Q : Nat → List Nat) (C D E F K X R A B : List Nat)
    (hRows : ThirteenEarlierRowsData Q C D E F K R A B)
    (hPrefix : SeventeenPhase51PrefixData Q C X)
    (hChead : C.headD 0=10) : False := by
  have h := hRows.earlier
  have hC := h.earlier.bounded_tail
  have hCzero : exitCarry C.tail.reverse 1=0 :=
    state_five_phase52_ten_following_zero X C hPrefix.bounded51 hC
      hPrefix.image52_bounded hPrefix.state51 hPrefix.reverse51
      hPrefix.residual52 hChead
  have hCword : C=10::C.tail := head_word C 10 (by decide) hChead
  have hImageC : aligned C 1 1=1::aligned C.tail 1 1 := by
    rw [hCword,aligned_cons]
    simp only [hCzero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hG : bounded (aligned C.tail 1 1) := fun x hx => h.image54_bounded x
    (by rw [hImageC]; exact List.mem_cons_of_mem 1 hx)
  have hGbit : exitCarry (aligned C.tail 1 1).reverse 0≤1 :=
    exit_bound (aligned C.tail 1 1).reverse 0 (by decide)
      (fun x hx => hG x (List.mem_reverse.mp hx))
  have hCImageZero : exitCarry (aligned C 1 1).reverse 0=0 := by
    rw [hImageC,List.reverse_cons,exit_append]
    change (1+exitCarry (aligned C.tail 1 1).reverse 0)/10=0
    exact one_quotient _ hGbit
  have hDhead : D.headD 0=7 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h.residual54
    rw [hCImageZero,hImageC,padded_scan_cons] at hh
    have hh' : 7=D.headD 0 := by
      simpa only [List.headD_cons,Nat.reduceAdd,Nat.reduceMod] using hh
    exact hh'.symm
  have hDword : D=7::D.tail := head_word D 7 (by decide) hDhead
  have hDne : D≠[] := by
    intro hn
    have hh : (0:Nat)=7 := by simpa only [hn,List.headD_nil] using hDhead
    exact (by decide : ¬((0:Nat)=7)) hh
  have hDt : bounded D.tail := fun x hx => h.first_bounded x
    (by rw [hDword]; exact List.mem_cons_of_mem 7 hx)
  let r := exitCarry D.tail.reverse 0
  have hr : r≤1 := exit_bound D.tail.reverse 0 (by decide)
    (fun x hx => hDt x (List.mem_reverse.mp hx))
  have hImageD : aligned D 0 0=(14+r)::aligned D.tail 0 0 := by
    rw [hDword,aligned_cons]
    have hm := (image_fourteen_fifteen r 0 hr (by decide)).1
    change ((7+0)%10+(7+r)%10)::aligned D.tail ((7+0)/10) 0=
      (14+r)::aligned D.tail 0 0
    rw [hm] <;>
      simp only [Nat.add_zero,Nat.reduceMod,Nat.reduceDiv,←Nat.add_assoc,Nat.reduceAdd]
  have hJ : bounded (aligned D.tail 0 0) := fun x hx => h.image56_bounded x
    (by rw [hImageD]; exact List.mem_cons_of_mem (14+r) hx)
  have hJbit : exitCarry (aligned D.tail 0 0).reverse 0≤1 :=
    exit_bound (aligned D.tail 0 0).reverse 0 (by decide)
      (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hImageDOne : exitCarry (aligned D 0 0).reverse 0=1 := by
    rw [hImageD,List.reverse_cons,exit_append]
    change ((14+r)+exitCarry (aligned D.tail 0 0).reverse 0)/10=1
    exact (image_fourteen_fifteen r _ hr hJbit).2.1
  have hMap56 : paddedScan (aligned D 0 0) 1 0
      (7+exitCarry (aligned D 0 0).reverse 0) 8=E++[16] := by
    simpa only [Nat.add_zero] using h.residual56
  have hEne : E≠[] := nonempty_target D E 0 0 1 0
    (7+exitCarry (aligned D 0 0).reverse 0) 8 16 hDne hMap56
  have hEhead : E.headD 0=13+r := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hMap56
    rw [hImageDOne,hImageD,padded_scan_cons] at hh
    have hm := (image_fourteen_fifteen r _ hr hJbit).2.2
    have hh' : 13+r=E.headD 0 := by
      simpa only [List.headD_cons,appended_head E [16] hEne,Nat.reduceAdd,hm] using hh
    exact hh'.symm
  have hEword : E=(13+r)::E.tail := head_word E (13+r) (positive_thirteen r) hEhead
  have hEt : bounded E.tail := fun x hx => h.second_bounded x
    (by rw [hEword]; exact List.mem_cons_of_mem (13+r) hx)
  let s := exitCarry E.tail.reverse 1
  have hs : s≤1 := exit_bound E.tail.reverse 1 (by decide)
    (fun x hx => hEt x (List.mem_reverse.mp hx))
  let g := (13+r+1)%10+(13+r+s)%10
  let M := aligned E.tail ((13+r+1)/10) 1
  have hImageE : aligned E 1 1=g::M := by
    calc
      aligned E 1 1=aligned ((13+r)::E.tail) 1 1 :=
        congrArg (fun W : List Nat => aligned W 1 1) hEword
      _=g::M := by rw [aligned_cons]
  have hM : bounded M := fun x hx => h.image58_bounded x
    (by rw [hImageE]; exact List.mem_cons_of_mem g hx)
  have hu : exitCarry M.reverse 1≤1 := exit_bound M.reverse 1 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
  have hImageEPort : exitCarry (aligned E 1 1).reverse 1=
      (g+exitCarry M.reverse 1)/10 := by
    rw [hImageE,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hMap58 : paddedScan (aligned E 1 1) 0 1
      (3+exitCarry (aligned E 1 1).reverse 1) 4=F++[10] := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using h.residual58
  have hFheadEquation : g%10+3+(g+exitCarry M.reverse 1)/10=F.headD 0 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hMap58
    rw [hImageEPort,hImageE,padded_scan_cons] at hh
    simpa only [List.headD_cons,appended_head F [10] hRows.nonempty59_tail,
      Nat.add_zero,Nat.add_assoc] using hh
  have hCell := thirteen_fourteen_cell r s (exitCarry M.reverse 1)
    (F.headD 0) hr hs hu hRows.head59_bounds.2
    (by simpa only [g] using hFheadEquation)
  have hDr : exitCarry D.tail.reverse 0=1 := hCell.1
  have hE14 : E.headD 0=14 := by
    simpa only [hCell.1,Nat.reduceAdd] using hEhead
  have hEr : exitCarry E.tail.reverse 1=1 := hCell.2.1
  have hF4 : F.headD 0=4 := hCell.2.2
  have hPortCases : (F.headD 0=4 ∧ exitCarry F.tail.reverse 1=1) ∨
      F.headD 0=5 ∨ F.headD 0=6 ∨ F.headD 0=7 := by
    rcases hRows.rows59_61_63 with h0|h1|h2|h3|h4|h5|h6
    · exact Or.inl ⟨h0.1,h0.2.1⟩
    · exact Or.inr (Or.inl h1.1)
    · exact Or.inr (Or.inl h2.1)
    · exact Or.inr (Or.inr (Or.inl h3.1))
    · exact Or.inr (Or.inr (Or.inl h4.1))
    · exact Or.inr (Or.inr (Or.inl h5.1))
    · exact Or.inr (Or.inr (Or.inr h6.1))
  have hFr := four_following (F.headD 0) (exitCarry F.tail.reverse 1) hPortCases hF4
  exact phase56_seven_phase58_four_impossible D E F h.first_bounded
    h.second_bounded h.third_bounded h.image56_bounded h.image58_bounded
    h.first_state hDhead hDr hE14 hEr hF4 hFr hMap56 hMap58

theorem phase61_thirteen_phase53_tail_not_ten
    (Q : Nat → List Nat) (C D E F K : List Nat)
    (h : SeventeenLateRecurrenceData Q C D E F K 0 1 0) :
    ∃ X R A B, ThirteenEarlierTenExcludedData Q C D E F K X R A B := by
  obtain ⟨R,A,B,hRows⟩ := phase61_thirteen_earlier_rows Q C D E F K h
  obtain ⟨X,hPrefix⟩ := phase53_seventeen_phase51_complete_prefix Q C
    h.earlier.returning h.earlier.sixty h.earlier.word53
  refine ⟨X,R,A,B,h,hRows,hPrefix,?_⟩
  intro hTen
  exact ten_impossible Q C D E F K X R A B hRows hPrefix hTen

#print axioms phase61_thirteen_phase53_tail_not_ten
end PhaseSixtyOneThirteenEarlierTenExclusion
end UniformCapLeftTailDynamics
