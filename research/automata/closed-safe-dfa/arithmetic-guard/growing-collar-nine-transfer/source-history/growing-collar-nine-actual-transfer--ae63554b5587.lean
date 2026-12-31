import P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate
import P196.CarrySwitchMaximalRuns

/-!
Conditional transport of the existing a9 cap edge on the SAME original row
family. The source profile is an actual cofinal profile, not DFA acceptance.
Its stock coordinate moves from index3 to index4 and loses exactly one cell.
Positive residual stock, zero residual stock, and the distinct zero-input
exit retain their own reduced encodings. No actual source entry, maximality
of the target profile, cycle, or original low-switch bound is asserted.
SOURCE_ONLY_NOT_COMPILED.
-/
namespace P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer

open DecimalDigits FoldedDecimal CarryHistory
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer
open P196.OriginalArithmeticGuard.GrowingCollarNineContinuation
open P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate
open PaperThreeRun
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchMaximalRuns

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def actualWord (q : Nat → Nat) (L t : Nat) :
    Agent107.FoldedTransducer.Word :=
  foldPrefix (fullWidth q L t) (rows q L t)

def seventhRuns (m : Nat) : List Run :=
  [(7,1),(9,1),(11,1),(18,m),(17,1),(8,1),(7,1),(14,1)]

def seventhPattern : List Nat := [7,9,11,18,17,8,7,14]

def seventhProfile (i : Fin 8) : Option Nat :=
  if i.val = 3 then none else some 1

def tenthRuns (n : Nat) : List Run :=
  [(12,1),(11,1),(7,1),(6,1),(18,n),(12,1),(10,1),(9,1),(13,1)]

def tenthPattern : List Nat := [12,11,7,6,18,12,10,9,13]

def tenthProfile (i : Fin 9) : Option Nat :=
  if i.val = 4 then none else some 1

def tenthResidualZeroRuns : List Run :=
  [(12,1),(11,1),(7,1),(6,1),(12,1),(10,1),(9,1),(13,1)]

def tenthInputZeroRuns : List Run :=
  [(12,1),(11,1),(7,1),(0,1),(10,1),(9,1),(13,1)]

private theorem center_fold (q : Nat → Nat) (L : Nat) :
    centerWord q L = (foldPrefix L q).center.toList := by
  by_cases h : L % 2 = 0 <;>
    simp only [centerWord, foldPrefix, inputCenter, h, if_true, if_false,
      Option.toList]

private theorem word_ext
    (u v : Agent107.FoldedTransducer.Word)
    (hp : u.pairs = v.pairs) (hc : u.center = v.center) : u = v := by
  cases u with
  | mk xs c =>
    cases v with
    | mk ys d =>
      change xs = ys at hp
      change c = d at hc
      cases hp
      cases hc
      rfl

private theorem center_none (c : Option Nat) (h : c.toList = []) :
    c = none := by
  cases c with
  | none => rfl
  | some a => simp only [Option.toList, List.cons_ne_nil] at h

private theorem runs_eq_of_labels_lengths (rs ss : List Run)
    (hlabels : rs.map Prod.fst = ss.map Prod.fst)
    (hlengths : ∀ i, i < rs.length →
      (rs.getD i (0,0)).2 = (ss.getD i (0,0)).2) : rs = ss := by
  induction rs generalizing ss with
  | nil =>
    cases ss with
    | nil => rfl
    | cons s ss =>
      exact False.elim (List.cons_ne_nil s.1 (ss.map Prod.fst) hlabels.symm)
  | cons r rs ih =>
    cases ss with
    | nil => simp only [List.map_nil, List.map_cons, List.cons_ne_nil] at hlabels
    | cons s ss =>
      have hparts : r.1 = s.1 ∧ rs.map Prod.fst = ss.map Prod.fst := by
        simpa only [List.map_cons, List.cons.injEq] using hlabels
      have hvalue : r.2 = s.2 := by
        simpa only [List.getD_cons_zero] using
          hlengths 0 (by simp only [List.length_cons]; omega)
      have hrs : rs = ss := ih ss hparts.2 (by
        intro i hi
        have h := hlengths (i+1) (by simp only [List.length_cons]; omega)
        simpa only [List.getD_cons_succ] using h)
      have hrs0 : r = s := Prod.ext hparts.1 hvalue
      rw [hrs0, hrs]

theorem seventh_lengths (m : Nat) (i : Fin 8) :
    ((seventhRuns m).getD i.val (0,0)).2 =
      if i.val = 3 then m else 1 := by
  rcases i with ⟨i,hi⟩
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem tenth_lengths (n : Nat) (i : Fin 9) :
    ((tenthRuns n).getD i.val (0,0)).2 =
      if i.val = 4 then n else 1 := by
  rcases i with ⟨i,hi⟩
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem seventh_expansion (m : Nat) :
    expand (seventhRuns m) = (seventhWord m).pairs := by
  simp only [seventhRuns, expand, seventhWord, stockWord,
    List.replicate_succ, List.replicate_zero, List.nil_append,
    List.cons_append, List.append_assoc]

theorem tenth_positive_encoding (n : Nat) (hn : 0 < n) :
    Reduced (tenthRuns n) ∧
      expand (tenthRuns n) = (tenthWord n).pairs ∧
      (tenthRuns n).map Prod.fst = tenthPattern := by
  refine ⟨?_,?_,rfl⟩
  · cases n with
    | zero => omega
    | succ n =>
      simp [tenthRuns, Reduced, expand, List.replicate_succ]
  · simp only [tenthRuns, expand, tenthWord, stockWord,
      List.replicate_succ, List.replicate_zero, List.nil_append,
      List.cons_append, List.append_assoc]

/-- Residual stock zero has eight runs; zero INPUT has a distinct seven-run exit. -/
theorem tenth_zero_encodings :
    Reduced tenthResidualZeroRuns ∧
    expand tenthResidualZeroRuns = (tenthWord 0).pairs ∧
    Reduced tenthInputZeroRuns ∧
    expand tenthInputZeroRuns = tenthZero.pairs ∧
    tenthResidualZeroRuns.length = 8 ∧ tenthInputZeroRuns.length = 7 := by
  simp [tenthResidualZeroRuns, tenthInputZeroRuns, Reduced, expand,
    tenthWord, tenthZero, stockWord]

theorem actual_word_succ (q : Nat → Nat) (L t : Nat)
    (ha : Admissible L q) :
    actualWord q L (t+1) = stepWord (actualWord q L t) := by
  exact (stepWord_foldPrefix (iterPairs_admissible q L t ha)).symm

private theorem actual_word_three (q : Nat → Nat) (L t : Nat)
    (ha : Admissible L q) :
    actualWord q L (t+3) =
      stepWord (stepWord (stepWord (actualWord q L t))) := by
  calc
    actualWord q L (t+3) = stepWord (actualWord q L (t+2)) :=
      actual_word_succ q L (t+2) ha
    _ = stepWord (stepWord (actualWord q L (t+1))) :=
      congrArg stepWord (actual_word_succ q L (t+1) ha)
    _ = stepWord (stepWord (stepWord (actualWord q L t))) :=
      congrArg (fun w => stepWord (stepWord w)) (actual_word_succ q L t ha)

/-- The supplied cap entry is an equality on the SAME original time t. -/
theorem actual_three_edge (q : Nat → Nat) (L t n : Nat)
    (ha : Admissible L q)
    (hentry : actualWord q L t = seventhWord (n+1)) :
    actualWord q L (t+3) = tenthWord n := by
  rw [actual_word_three q L t ha, hentry]
  exact three_edge_positive n

theorem actual_three_edge_input_zero (q : Nat → Nat) (L t : Nat)
    (ha : Admissible L q)
    (hentry : actualWord q L t = seventhWord 0) :
    actualWord q L (t+3) = tenthZero := by
  rw [actual_word_three q L t ha, hentry]
  exact three_edge_zero

/-- The actual target label list has nine coordinates, center [0], and
exactly the residual stock at coordinate4; its other coordinates equal1. -/
theorem actual_tenth_coordinates (q : Nat → Nat) (L t n : Nat)
    (ha : Admissible L q) (hn : 0 < n)
    (hentry : actualWord q L t = seventhWord (n+1)) :
    actualRuns q L (t+3) = tenthRuns n ∧
    centerWord (rows q L (t+3)) (fullWidth q L (t+3)) = [0] ∧
    ∀ i : Fin 9, actualLengths q L 9 (t+3) i =
      if i.val = 4 then n else 1 := by
  have hw := actual_three_edge q L t n ha hentry
  have hp : halfWord (rows q L (t+3)) (fullWidth q L (t+3)) =
      (tenthWord n).pairs := congrArg
        (fun w : Agent107.FoldedTransducer.Word => w.pairs) hw
  have he := tenth_positive_encoding n hn
  have hr : actualRuns q L (t+3) = tenthRuns n :=
    reducedRuns_eq _ _ he.1 (he.2.1.trans hp.symm)
  refine ⟨hr,?_,?_⟩
  · rw [center_fold]
    change (actualWord q L (t+3)).center.toList = [0]
    rw [hw]
    rfl
  · intro i
    change ((actualRuns q L (t+3)).getD i.val (0,0)).2 = _
    rw [hr]
    exact tenth_lengths n i

/-- The source profile's labels and literal finite values recover the
actual folded entry. This is stronger evidence than acceptance in a DFA. -/
theorem actual_seventh_of_match (q : Nat → Nat) (L threshold t K : Nat)
    (hcontrol : ActualControl q L threshold seventhPattern [] K t)
    (hfits : ∀ i : Fin 8,
      coordinateMatch (seventhProfile i) K (actualLengths q L 8 t i)) :
    let m := actualLengths q L 8 t ⟨3,by decide⟩
    K ≤ m ∧ actualWord q L t = seventhWord m := by
  let m := actualLengths q L 8 t ⟨3,by decide⟩
  have hm : K ≤ m := by
    exact hfits ⟨3,by decide⟩
  have hlen : (actualRuns q L t).length = 8 := by
    have h := congrArg List.length hcontrol.2.1
    simpa only [List.length_map, seventhPattern, List.length_cons,
      List.length_nil] using h
  have hr : actualRuns q L t = seventhRuns m := by
    apply runs_eq_of_labels_lengths
    · exact hcontrol.2.1
    · intro i hi
      have hi8 : i < 8 := by omega
      let j : Fin 8 := ⟨i,hi8⟩
      by_cases h3 : i = 3
      · subst i
        rfl
      · have h1 : actualLengths q L 8 t j = 1 := by
          simpa only [seventhProfile, show j.val = i from rfl,
            if_neg h3, coordinateMatch] using hfits j
        have h2 : ((seventhRuns m).getD i (0,0)).2 = 1 := by
          simpa only [show j.val = i from rfl, if_neg h3] using
            seventh_lengths m j
        exact h1.trans h2.symm
  have hexp := (reducedRuns_spec
    (halfWord (rows q L t) (fullWidth q L t))).2
  change expand (actualRuns q L t) =
    halfWord (rows q L t) (fullWidth q L t) at hexp
  rw [hr] at hexp
  have hp : (actualWord q L t).pairs = (seventhWord m).pairs :=
    hexp.symm.trans (seventh_expansion m)
  have hc : (actualWord q L t).center = none :=
    center_none _ ((center_fold (rows q L t) (fullWidth q L t)).symm.trans
      hcontrol.2.2)
  exact ⟨hm, word_ext _ _ hp hc⟩

/-- An actual cofinal source node supplies an actual cofinal target node.
The infinite coordinate is identified explicitly: source3 becomes target4.
No maximality of this target profile or existence of the source node follows. -/
theorem cofinal_seventh_to_tenth (q : Nat → Nat) (L threshold : Nat)
    (ha : Admissible L q)
    (hsource : Profile (ActualControl q L threshold seventhPattern [])
      (actualLengths q L 8) seventhProfile) :
    Profile (ActualControl q L threshold tenthPattern [0])
      (actualLengths q L 9) tenthProfile := by
  intro K
  obtain ⟨t,ht,hcontrol,hfits⟩ := hsource (K+2)
  let m := actualLengths q L 8 t ⟨3,by decide⟩
  have hs := actual_seventh_of_match q L threshold t (K+2) hcontrol hfits
  have hm : K+2 ≤ m := hs.1
  let n := m-1
  have hsplit : m = n+1 := by omega
  have hn : 0 < n := by omega
  have hentry : actualWord q L t = seventhWord (n+1) := by
    rw [← hsplit]
    exact hs.2
  obtain ⟨hr,hcenter,hlengths⟩ :=
    actual_tenth_coordinates q L t n ha hn hentry
  refine ⟨t+3,by omega,?_,?_⟩
  · refine ⟨by have h := hcontrol.1; omega,?_,hcenter⟩
    rw [hr]
    rfl
  · intro i
    rw [hlengths i]
    by_cases hi : i.val = 4
    · simpa only [tenthProfile, if_pos hi, coordinateMatch] using
        (show K ≤ n by omega)
    · simp only [tenthProfile, if_neg hi, coordinateMatch]

#print axioms seventh_lengths
#print axioms tenth_lengths
#print axioms seventh_expansion
#print axioms tenth_positive_encoding
#print axioms tenth_zero_encodings
#print axioms actual_word_succ
#print axioms actual_three_edge
#print axioms actual_three_edge_input_zero
#print axioms actual_tenth_coordinates
#print axioms actual_seventh_of_match
#print axioms cofinal_seventh_to_tenth

end P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer
