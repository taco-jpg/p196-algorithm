import P196.OriginalMotifNineRightCore
import P196.OriginalMotifCycleSign

/-!
Finite observed-prefix soundness for complete original right-cap edges.
The observed all-nine case retains an arbitrary unobserved suffix and its
original terminal: it gives only a lower bound on the removed-nine count.
A visible strict coefficient fixes that count exactly. The complete true
center contributes to the exact cap-width debt.

No cap-size bound, finite-table coverage, graph exclusion, or complete
return is asserted by an observed prefix. Source only, not compiled.
The five private list/path adapters below are literal qualified reuse from
OriginalMotifCycleBudget, OriginalMotifNineRightCore, and NineReturnSigns.
-/
namespace P196.OriginalMotifNineCapWindow

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifSquare
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifCarryBudget
open P196.OriginalMotifCycleSign
open P196.OriginalMotifNineRightCore

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem path_length {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) : ys.length = xs.length := by
  induction h with
  | nil s => rfl
  | cons he ht ih =>
    simpa only [List.length_cons] using congrArg Nat.succ ih

private theorem power_length (B : List Nat) (n : Nat) :
    (motifPower B n).length = B.length * n := by
  induction n with
  | zero => simp [motifPower]
  | succ n ih =>
    simp only [motifPower, List.length_append, ih, Nat.mul_succ]
    omega

private theorem power_append (B : List Nat) (m n : Nat) :
    motifPower B m ++ motifPower B n = motifPower B (m + n) := by
  induction m with
  | zero => simp only [motifPower, List.nil_append, Nat.zero_add]
  | succ m ih =>
      rw [motifPower, List.append_assoc, ih]
      simpa only [Nat.succ_add] using
        (show B ++ motifPower B (m + n) =
          motifPower B ((m + n) + 1) from rfl)

private theorem prefix_count_le (n m : Nat) (X Y : List Nat)
    (hstop : ∀ S : List Nat, Y ≠ 9 :: S)
    (h : motifPower [9] n ++ X = motifPower [9] m ++ Y) :
    n ≤ m := by
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => exact Nat.le_refl 0
      | succ n =>
          change 9 :: (motifPower [9] n ++ X) = Y at h
          exact False.elim (hstop _ h.symm)
  | succ m ih =>
      cases n with
      | zero => exact Nat.zero_le _
      | succ n =>
          change 9 :: (motifPower [9] n ++ X) =
            9 :: (motifPower [9] m ++ Y) at h
          exact Nat.succ_le_succ (ih n (List.cons.inj h).2)

/-- Full symmetric right-cap width, including the true center. -/
def capWidth (a : Frame) : Nat :=
  2 * a.right.length + a.center.toList.length

/-- Count only nines actually present in the supplied observed output. -/
def observedNines (Y : List Nat) : Nat :=
  rightNineCount (⟨[], [9], Y, none⟩ : Frame)

/-- The visible residual after those observed nines. -/
def observedCore (Y : List Nat) : List Nat :=
  (rightNineCore (⟨[], [9], Y, none⟩ : Frame)).right

/-- An upper bound on complete cap-width change, not an exact debt in the
all-nine observed case. -/
def observedWeight (g : Nat) (Y : List Nat) : Int :=
  (g : Int) - 2 * (observedNines Y : Int)

private theorem observed_spec (Y : List Nat) :
    Y = motifPower [9] (observedNines Y) ++ observedCore Y ∧
      ∀ R : List Nat, observedCore Y ≠ 9 :: R := by
  have h := right_nine_core_spec (⟨[], [9], Y, none⟩ : Frame)
  exact ⟨h.1, h.2.1⟩

private theorem stop_append (V S : List Nat)
    (hstop : ∀ R : List Nat, V ≠ 9 :: R) (hne : V ≠ []) :
    ∀ R : List Nat, V ++ S ≠ 9 :: R := by
  cases V with
  | nil => exact False.elim (hne rfl)
  | cons q V =>
      intro R h
      have hq : q = 9 := (List.cons.inj h).1
      apply hstop V
      exact congrArg (fun x : Nat => x :: V) hq

private theorem path_high {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) : s.high ≤ 1 → t.high ≤ 1 := by
  induction hp with
  | nil s => exact fun h => h
  | cons he ht ih =>
      intro _
      exact ih he.2.2.1

private theorem path_overflow {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    t.overflow = s.overflow := by
  induction hp with
  | nil s => rfl
  | @cons s t u q xs ys he ht ih =>
    have hnext := congrArg State.overflow he.2.2.2.2
    change t.overflow = s.overflow at hnext
    exact ih.trans hnext

private theorem transition_delay_bounds {s t : State} {q : Nat}
    (he : Transition s q t) :
    (-1 : Int) ≤ t.delay ∧ t.delay.toNat ≤ 9 := by
  rw [he.2.2.2.2]
  change (-1 : Int) ≤
      (if s.overflow = 0 then (-1 : Int)
        else Int.ofNat ((q + t.high) % 10)) ∧
    (if s.overflow = 0 then (-1 : Int)
      else Int.ofNat ((q + t.high) % 10)).toNat ≤ 9
  by_cases hz : s.overflow = 0
  · rw [if_pos hz]
    decide
  · rw [if_neg hz]
    change (-1 : Int) ≤ Int.ofNat ((q + t.high) % 10) ∧
      (q + t.high) % 10 ≤ 9
    have hNonneg : (0 : Int) ≤ Int.ofNat ((q + t.high) % 10) := by
      change Int.NonNeg (Int.ofNat ((q + t.high) % 10))
      exact Int.NonNeg.mk _
    constructor <;> omega

private theorem path_window_bounds {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    ((-1 : Int) ≤ s.delay ∧ s.delay.toNat ≤ 9) →
      (∀ q ∈ xs, q ≤ 18) ∧ (∀ q ∈ ys, q ≤ 18) ∧
        (-1 : Int) ≤ t.delay ∧ t.delay.toNat ≤ 9 := by
  induction hp with
  | nil s =>
      intro hs
      refine ⟨?_, ?_, hs.1, hs.2⟩
      · intro q h
        cases h
      · intro q h
        cases h
  | @cons s t u q xs ys he ht ih =>
      intro hs
      obtain ⟨hxs, hys, hlu, hu⟩ := ih (transition_delay_bounds he)
      have hem : emit s q t.high ≤ 18 := by
        have hd := hs.2
        unfold emit
        split <;> omega
      refine ⟨?_, ?_, hlu, hu⟩
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with h | h
        · rw [h]
          exact he.1
        · exact hxs a h
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with h | h
        · rw [h]
          exact hem
        · exact hys a h

/-- Exact right-cap width debt from the existing original layout and
true-center balance. The left cap and original terminal are not discarded. -/
theorem edge_right_cap_width {a b : Frame} (e : MotifEdge a b)
    (hMotif : b.motif = [9]) (hBridge : e.bridge = []) :
    capWidth b + 2 * e.rightAdded = capWidth a + e.overflow := by
  have ht := edge_total_budget e
  have hl := edge_left_budget e
  have hc := edge_center_overflow_balance e
  have hs := e.added_split
  rw [hMotif] at ht hl
  simp only [hBridge, List.length_cons, List.length_nil,
    Nat.one_mul, Nat.add_zero] at ht hl
  dsimp [capWidth]
  omega

/-- The unseen remainder is explicit in both branches. A visible strict
coefficient fixes the actual removed-nine count; an all-nine observation
does not locate the first unseen strict coefficient or the true center. -/
theorem nine_output_prefix_split (Y S R : List Nat) (r : Nat)
    (hStop : ∀ U : List Nat, R ≠ 9 :: U)
    (hWhole : Y ++ S = motifPower [9] r ++ R) :
    observedNines Y ≤ r ∧
      (observedCore Y ≠ [] →
        r = observedNines Y ∧ R = observedCore Y ++ S) ∧
      (observedCore Y = [] →
        Y = motifPower [9] (observedNines Y) ∧
        observedNines Y = Y.length ∧
        S = motifPower [9] (r - observedNines Y) ++ R) := by
  have hY := observed_spec Y
  have hh : motifPower [9] (observedNines Y) ++
      (observedCore Y ++ S) = motifPower [9] r ++ R := by
    rw [← List.append_assoc, ← hY.1]
    exact hWhole
  have hle := prefix_count_le (observedNines Y) r
    (observedCore Y ++ S) R hStop hh
  refine ⟨hle, ?_, ?_⟩
  · intro hv
    have hge := prefix_count_le r (observedNines Y) R
      (observedCore Y ++ S) (stop_append _ _ hY.2 hv) hh.symm
    have he : r = observedNines Y := by omega
    refine ⟨he, ?_⟩
    have hc : motifPower [9] (observedNines Y) ++
        (observedCore Y ++ S) =
      motifPower [9] (observedNines Y) ++ R := by
      simpa only [he] using hh
    exact (List.append_cancel_left hc).symm
  · intro hv
    have hy : Y = motifPower [9] (observedNines Y) := by
      simpa only [hv, List.append_nil] using hY.1
    have hn : observedNines Y + (r - observedNines Y) = r := by omega
    have hp : motifPower [9] r =
        motifPower [9] (observedNines Y) ++
          motifPower [9] (r - observedNines Y) := by
      rw [power_append, hn]
    refine ⟨hy, ?_, ?_⟩
    · have hlen := congrArg List.length hy
      simp only [power_length, List.length_cons, List.length_nil,
        Nat.one_mul] at hlen
      omega
    · apply List.append_cancel_left (as := motifPower [9] (observedNines Y))
      calc
        motifPower [9] (observedNines Y) ++ S =
            motifPower [9] r ++ R := by
          simpa only [hv, List.nil_append] using hh
        _ = (motifPower [9] (observedNines Y) ++
            motifPower [9] (r - observedNines Y)) ++ R := by rw [hp]
        _ = motifPower [9] (observedNines Y) ++
            (motifPower [9] (r - observedNines Y) ++ R) :=
          List.append_assoc _ _ _

/-- A bounded observation of a complete original edge. The actual cut
state has binary low and reverse carries, and the full untouched suffix,
finish, terminal coefficient, and true center remain explicit.
The observed weight is exact after a visible strict output, but only an
upper bound when the observed output consists entirely of nines. -/
theorem nine_cap_window_sound {a b : Frame} (e : MotifEdge a b)
    (hMotif : b.motif = [9]) (hBridge : e.bridge = [])
    (hCore : ∀ R : List Nat, b.right ≠ 9 :: R) (K : Nat) :
    ∃ (u : State) (Y Z : List Nat),
      PairPath e.port (a.right.take K) Y u ∧
      PairPath u (a.right.drop K) Z e.finish ∧
      e.outRight = Y ++ Z ∧
      Y.length = (a.right.take K).length ∧ Y.length ≤ K ∧
      u.overflow = e.overflow ∧ u.low ≤ 1 ∧ u.high ≤ 1 ∧
      (-1 : Int) ≤ u.delay ∧ u.delay ≤ 9 ∧
      (∀ q ∈ a.right.take K, q ≤ 18) ∧ (∀ q ∈ Y, q ≤ 18) ∧
      Terminal e.finish a.center ∧
      b.center = terminalCenter e.finish a.center ∧
      observedNines Y ≤ e.rightAdded ∧
      (observedCore Y ≠ [] →
        e.rightAdded = observedNines Y ∧
        b.right = observedCore Y ++
          (Z ++ (terminalExtra e.finish a.center).toList) ∧
        (capWidth b : Int) - (capWidth a : Int) =
          observedWeight e.overflow Y) ∧
      (observedCore Y = [] →
        Y = motifPower [9] (observedNines Y) ∧
        observedNines Y = Y.length ∧
        Z ++ (terminalExtra e.finish a.center).toList =
          motifPower [9] (e.rightAdded - observedNines Y) ++ b.right) ∧
      (capWidth b : Int) - (capWidth a : Int) ≤
        observedWeight e.overflow Y ∧
      -(2 * (K : Int)) ≤ observedWeight e.overflow Y ∧
      observedWeight e.overflow Y ≤ 1 := by
  have hp : PairPath e.port (a.right.take K ++ a.right.drop K)
      e.outRight e.finish := by
    rw [List.take_append_drop]
    exact e.suffix
  obtain ⟨u, Y, Z, hYZ, hY, hZ⟩ := pairPath_split hp
  obtain ⟨_, _, _, _, hpl⟩ := path_charge_budget e.prefixPath
    (by simp [initial])
  obtain ⟨_, _, _, _, hul⟩ := path_charge_budget hY hpl
  have hph : e.port.high ≤ 1 := path_high e.prefixPath
    (by change e.overflow ≤ 1; exact e.start_valid)
  have huh : u.high ≤ 1 := path_high hY hph
  have hd0 : (-1 : Int) ≤ (initial e.overflow).delay ∧
      (initial e.overflow).delay.toNat ≤ 9 := by
    change (-1 : Int) ≤ (if e.overflow = 0 then (-1 : Int) else 1) ∧
      (if e.overflow = 0 then (-1 : Int) else 1).toNat ≤ 9
    by_cases hz : e.overflow = 0
    · simp only [if_pos hz] <;> decide
    · simp only [if_neg hz] <;> decide
  have hdp := (path_window_bounds e.prefixPath hd0).2.2
  obtain ⟨hxs, hys, huld, hud⟩ := path_window_bounds hY hdp
  have huhd : u.delay ≤ 9 := by omega
  have hpo := path_overflow e.prefixPath
  change e.port.overflow = e.overflow at hpo
  have huo : u.overflow = e.overflow := (path_overflow hY).trans hpo
  have hylen := path_length hY
  have hyK : Y.length ≤ K := by
    rw [hylen, List.length_take]
    omega
  have hright : Y ++ (Z ++ (terminalExtra e.finish a.center).toList) =
      motifPower [9] e.rightAdded ++ b.right := by
    have h := e.right_layout
    simpa only [hBridge, List.nil_append, hMotif, hYZ,
      List.append_assoc] using h
  have hobs := nine_output_prefix_split Y
    (Z ++ (terminalExtra e.finish a.center).toList)
    b.right e.rightAdded hCore hright
  have hwidth := edge_right_cap_width e hMotif hBridge
  have hnlen : observedNines Y ≤ Y.length := by
    have h := congrArg List.length (observed_spec Y).1
    simp only [List.length_append, power_length, List.length_cons,
      List.length_nil, Nat.one_mul] at h
    omega
  have hweight : (capWidth b : Int) - (capWidth a : Int) ≤
      observedWeight e.overflow Y := by
    have hn := hobs.1
    dsimp [observedWeight]
    omega
  have hlo : -(2 * (K : Int)) ≤ observedWeight e.overflow Y := by
    dsimp [observedWeight]
    omega
  have hhi : observedWeight e.overflow Y ≤ 1 := by
    have hg := e.start_valid
    dsimp [observedWeight]
    omega
  refine ⟨u, Y, Z, hY, hZ, hYZ, hylen, hyK, huo, hul, huh, huld, huhd,
    hxs, hys, e.terminal, e.center_layout.symm, hobs.1, ?_,
    hobs.2.2, hweight, hlo, hhi⟩
  intro hv
  obtain ⟨hr, hb⟩ := hobs.2.1 hv
  refine ⟨hr, hb, ?_⟩
  dsimp [observedWeight]
  omega

#print axioms P196.OriginalMotifNineCapWindow.capWidth
#print axioms P196.OriginalMotifNineCapWindow.observedNines
#print axioms P196.OriginalMotifNineCapWindow.observedCore
#print axioms P196.OriginalMotifNineCapWindow.observedWeight
#print axioms P196.OriginalMotifNineCapWindow.edge_right_cap_width
#print axioms P196.OriginalMotifNineCapWindow.nine_output_prefix_split
#print axioms P196.OriginalMotifNineCapWindow.nine_cap_window_sound

end P196.OriginalMotifNineCapWindow
