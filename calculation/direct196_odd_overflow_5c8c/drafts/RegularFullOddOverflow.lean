import P196.Direct196Overflow.RegularInverse
import P196.Agent107FoldedTransducer.Agent107TransducerOutput
import P196.Agent2OverflowFibers.Agent2OverflowActual
import P196.Foundations.Agent1PeriodicZeroNumeric
import P196.Drafts.Agent9NooverflowHorizon.Agent9HorizonCounts

/-!
Exact target-language product for an odd-width source whose actual
reverse-add step overflows. The original Agent107 transition and terminal
supply every carry and centre condition. This module composes that existing
transducer with an arbitrary target relation and retains literal Agent8
whole-word semantics. It constructs no inverse census or orbit invariant.
-/
namespace Direct196Overflow.RegularFullOddOverflow

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open P196.Agent9.InverseFibers (mirror mirror_injective)
open P196.Agent2.OverflowFibers (ActualOverflowFiber)

universe u
variable {Q : Type u}

/-- The unchanged physical transition, synchronized with one target letter. -/
def InvEdge (δ : Q → Nat → Q → Prop)
    (s : State × Q) (x : Nat) (t : State × Q) : Prop :=
  Transition s.1 x t.1 ∧ δ s.2 (emit s.1 x t.1.high) t.2

/-- The actual odd centre is consumed once. Overflow produces one extra
target half-letter and no target centre. -/
def InvFinal (δ : Q → Nat → Q → Prop) (F : Q → Prop)
    (z : Nat) (s : State × Q) : Prop :=
  Terminal s.1 (some z) ∧
    ∃ b, δ s.2 ((z + s.1.low) % 10 + s.1.delay.toNat) b ∧ F b

/-- Complete source-half acceptance. Its initial state fixes low carry zero,
high carry one, and delayed digit one. The centre is the same input's q k. -/
def productAccept (δ : Q → Nat → Q → Prop) (F : Q → Prop)
    (a : Q) (k : Nat) (q : Nat → Nat) : Prop :=
  RegularInverse.Accepts (InvEdge δ) (InvFinal δ F (q k))
    (initial 1, a) (List.ofFn (fun i : Fin k => q i.val))

private theorem getD_ofFn (f : Nat → Nat) (k i : Nat) (hi : i < k) :
    ((List.ofFn (fun j : Fin k => f j.val))[i]?).getD 0 = f i := by
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hi)]
  simp only [Option.getD_some, List.getElem_ofFn]

/-- A list run retains one coherent sequence of product states. -/
private theorem run_trace_iff {A : Type u}
    (δ : A → Nat → A → Prop) (xs : List Nat) (a b : A) :
    RegularInverse.Run δ a xs b ↔
      ∃ f : Nat → A, f 0 = a ∧ f xs.length = b ∧
        ∀ i, i < xs.length → δ (f i) ((xs[i]?).getD 0) (f (i+1)) := by
  induction xs generalizing a with
  | nil =>
      constructor
      · intro h
        change a = b at h
        exact ⟨fun _ => a, rfl, h, by intro i hi; simp at hi⟩
      · rintro ⟨f, h0, hb, _⟩
        change a = b
        exact h0.symm.trans hb
  | cons x xs ih =>
      constructor
      · rintro ⟨c, he, hr⟩
        obtain ⟨f, h0, hb, hf⟩ := (ih c).mp hr
        let g : Nat → A := fun i => match i with
          | 0 => a
          | j+1 => f j
        refine ⟨g, rfl, ?_, ?_⟩
        · exact hb
        · intro i hi
          cases i with
          | zero =>
              change δ a x (f 0)
              simpa only [h0] using he
          | succ i =>
              change δ (f i) ((xs[i]?).getD 0) (f (i+1))
              exact hf i (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi)
      · rintro ⟨f, h0, hb, hf⟩
        refine ⟨f 1, ?_, (ih (f 1)).mpr ?_⟩
        · have he := hf 0 (by simp)
          simpa only [List.getElem?_cons_zero, Option.getD_some, h0] using he
        · refine ⟨fun i => f (i+1), rfl, ?_, ?_⟩
          · simpa only [List.length_cons] using hb
          · intro i hi
            have he := hf (i+1) (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi)
            simpa only [List.getElem?_cons_succ] using he

private theorem run_ofFn (δ : Q → Nat → Q → Prop)
    (f : Nat → Nat) (p : Nat → Q) (k : Nat)
    (he : ∀ i, i < k → δ (p i) (f i) (p (i+1))) :
    RegularInverse.Run δ (p 0) (List.ofFn (fun i : Fin k => f i.val)) (p k) := by
  apply (run_trace_iff δ _ _ _).mpr
  refine ⟨p, rfl, by simp only [List.length_ofFn], ?_⟩
  intro i hi
  have hik : i < k := by simpa only [List.length_ofFn] using hi
  rw [getD_ofFn f k i hik]
  exact he i hik

private theorem run_append (δ : Q → Nat → Q → Prop)
    (xs ys : List Nat) (a b c : Q)
    (hx : RegularInverse.Run δ a xs b)
    (hy : RegularInverse.Run δ b ys c) :
    RegularInverse.Run δ a (xs ++ ys) c := by
  induction xs generalizing a with
  | nil =>
      change a = b at hx
      subst a
      exact hy
  | cons x xs ih =>
      rcases hx with ⟨d, he, hr⟩
      exact ⟨d, he, ih d hr⟩

/-- Thin compatibility of the two existing carry presentations. -/
private theorem carryAt_eq_carry (w : List Nat) (i : Nat) (hi : i ≤ w.length) :
    P196.Agent2.OverflowFibers.carryAt w 0 i =
      carry (fun j => (w[j]?).getD 0) i := by
  induction i with
  | zero =>
      simpa only [carry] using P196.Agent2.OverflowFibers.carryAt_zero w 0
  | succ i ih =>
      rw [P196.Agent2.OverflowFibers.carryAt_succ w 0 i (by omega),
        carry, ih (by omega),
        P196.Agent2.OverflowFibers.getElemBang_eq w i (by omega),
        List.getElem?_eq_getElem (by omega), Option.getD_some]

private theorem canonical_admissible (w : List Nat)
    (hw : P196.Agent2.OverflowFibers.Canonical w) :
    Admissible w.length (fun i => (w[i]?).getD 0) := by
  have hL : 0 < w.length := by
    cases w with
    | nil => simp [P196.Agent2.OverflowFibers.Canonical] at hw
    | cons x xs => simp
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · cases w with
    | nil => simp at hL
    | cons x xs => exact hw.2.2.1
  · intro i hi
    simpa only [List.getElem?_eq_getElem hi, Option.getD_some] using
      hw.2.1 w[i] (List.getElem_mem hi)
  · intro i hi
    simpa only [List.getElem!_eq_getElem?_getD] using
      (P196.Agent2.OverflowFibers.symmetric_getElemBang w hw.1 i hi).symm
  · intro i hi he
    have hodd : w.length % 2 = 1 := by omega
    have hc : i = w.length / 2 := by omega
    simpa only [hc, List.getElem!_eq_getElem?_getD] using hw.2.2.2 hodd

private theorem inputCenter_odd (k : Nat) (q : Nat → Nat) :
    inputCenter (2*k+1) q = some (q k) := by
  have hd : (2*k+1)/2 = k := by omega
  have hm : (2*k+1)%2 = 1 := by omega
  simp only [inputCenter, hd, hm, Nat.one_ne_zero, if_false]

private theorem output_pairs_odd (k : Nat) (q : Nat → Nat)
    (p : Nat → State) (hp : (p k).overflow = 1) :
    (pathOutput (2*k+1) q p).pairs =
      List.ofFn (fun i : Fin k => emit (p i.val) (q i.val) (p (i.val+1)).high) ++
        [(q k + (p k).low) % 10 + (p k).delay.toNat] := by
  have hd : (2*k+1)/2 = k := by omega
  have hhalf :
      (List.ofFn (fun i : Fin ((2*k+1)/2) =>
        emit (p i.val) (q i.val) (p (i.val+1)).high)) =
      List.ofFn (fun i : Fin k =>
        emit (p i.val) (q i.val) (p (i.val+1)).high) := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hd
    · intro i hi hj
      simp only [List.getElem_ofFn]
  change (List.ofFn (fun i : Fin ((2*k+1)/2) =>
      emit (p i.val) (q i.val) (p (i.val+1)).high)) ++
      (terminalExtra (p ((2*k+1)/2)) (inputCenter (2*k+1) q)).toList =
    List.ofFn (fun i : Fin k =>
      emit (p i.val) (q i.val) (p (i.val+1)).high) ++
      [(q k + (p k).low) % 10 + (p k).delay.toNat]
  rw [hhalf, hd, inputCenter_odd]
  simp only [terminalExtra, hp, Nat.one_ne_zero, if_false] <;> rfl

/-- Existing output and symmetric reconstruction identify the full literal
successor, not merely its emitted lower prefix. -/
private theorem full_output (w : List Nat) (k : Nat)
    (hlen : w.length = 2*k+1)
    (hw : P196.Agent2.OverflowFibers.Canonical w)
    (hc : carry (fun i => (w[i]?).getD 0) w.length = 1)
    (p : Nat → State)
    (hp : Agent107.FoldedTransducer.Accepts w.length
      (fun i => (w[i]?).getD 0) p) :
    Agent8.stepWord w =
      mirror (pathOutput w.length (fun i => (w[i]?).getD 0) p).pairs := by
  have ha := canonical_admissible w hw
  have hn : nextWidth (fun i => (w[i]?).getD 0) w.length = 2*(k+1) := by
    unfold nextWidth
    rw [hc]
    simp only [Nat.one_ne_zero, if_false]
    omega
  have hl : (Agent8.stepWord w).length = 2*(k+1) :=
    (Agent1.Periodic.stepWord_length_nextWidth w).trans hn
  have hm := P196.Agent9.NoOverflowHorizon.mirror_of_symmetric_even
    (Agent8.stepWord w) (k+1) hl (Agent8.pair_symmetric (Agent8.normalize w 0))
  have hout := congrArg Word.pairs
    (accepting_output w.length (fun i => (w[i]?).getD 0) p ha hp)
  change (pathOutput w.length (fun i => (w[i]?).getD 0) p).pairs =
    List.ofFn (fun i : Fin (nextWidth (fun j => (w[j]?).getD 0) w.length / 2) =>
      nextColumns (fun j => (w[j]?).getD 0) w.length i.val) at hout
  have hd : 2*(k+1)/2 = k+1 := by omega
  rw [hn, hd] at hout
  have hhalf : (pathOutput w.length (fun i => (w[i]?).getD 0) p).pairs =
      (Agent8.stepWord w).take (k+1) := by
    rw [hout]
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_take, hl]
      omega
    · intro i hi hj
      have hik : i < k+1 := by simpa only [List.length_ofFn] using hi
      have hiw : i < (Agent8.stepWord w).length := by omega
      have he := Agent1.Periodic.stepWord_getD_nextColumns w i hiw
      simp only [List.getElem?_eq_getElem hiw, Option.getD_some] at he
      simpa only [List.getElem_ofFn, List.getElem_take] using he.symm
  rw [hhalf]
  exact hm.symm

/-- Exact odd-source overflowing regular product. The literal canonical
source is fixed on both sides; the target is its complete even pairword.
No acceptance of an unexamined, unrelated high half is asserted. -/
theorem productAccept_iff_actual
    (δ : Q → Nat → Q → Prop) (F : Q → Prop) (a : Q)
    (w : List Nat) (k : Nat) (hlen : w.length = 2*k+1)
    (hw : P196.Agent2.OverflowFibers.Canonical w) :
    productAccept δ F a k (fun i => (w[i]?).getD 0) ↔
      ∃ ys : List Nat, RegularInverse.Accepts δ F a ys ∧
        ActualOverflowFiber w.length (mirror ys) w := by
  let q : Nat → Nat := fun i => (w[i]?).getD 0
  have ha : Admissible (2*k+1) q := by
    rw [← hlen]
    exact canonical_admissible w hw
  have hd : (2*k+1)/2 = k := by omega
  constructor
  · rintro ⟨u, hrun, hfinal⟩
    obtain ⟨f, hf0, hfk, hfe⟩ :=
      (run_trace_iff (InvEdge δ)
        (List.ofFn (fun i : Fin k => q i.val)) (initial 1, a) u).mp hrun
    have hfk' : f k = u := by
      simpa only [List.length_ofFn] using hfk
    have he : ∀ i, i < k → InvEdge δ (f i) (q i) (f (i+1)) := by
      intro i hi
      have hh := hfe i (by simpa only [List.length_ofFn] using hi)
      rw [getD_ofFn q k i hi] at hh
      exact hh
    let p : Nat → State := fun i => (f i).1
    let b : Nat → Q := fun i => (f i).2
    have hp0 : p 0 = initial 1 := congrArg Prod.fst hf0
    have hb0 : b 0 = a := congrArg Prod.snd hf0
    have ht : Terminal (p k) (some (q k)) := by
      simpa only [p, hfk'] using hfinal.1
    have hp : Agent107.FoldedTransducer.Accepts (2*k+1) q p := by
      refine ⟨⟨1, by decide, hp0⟩, ?_, ?_⟩
      · intro i hi
        exact (he i (by omega)).1
      · simpa only [hd, inputCenter_odd] using ht
    have hc : carry q (2*k+1) = 1 := by
      have hh := (accepting_carries (2*k+1) q p ha hp).2 0 (by omega)
      simpa only [hp0, initial, Nat.sub_zero] using hh.symm
    have hpov : (p k).overflow = 1 := by
      have hh := congrArg State.overflow
        (accepting_state_eq_actual (2*k+1) q p ha hp k (by omega))
      simpa only [actualState, hc] using hh
    obtain ⟨r, hlast, hF⟩ := hfinal.2
    have hlast' : δ (b k) ((q k + (p k).low) % 10 + (p k).delay.toNat) r := by
      simpa only [p, b, hfk'] using hlast
    let e : Nat → Nat := fun i => emit (p i) (q i) (p (i+1)).high
    have hr0 : RegularInverse.Run δ a
        (List.ofFn (fun i : Fin k => e i.val)) (b k) := by
      have hh := run_ofFn δ e b k (fun i hi => (he i hi).2)
      simpa only [hb0] using hh
    have hr1 := run_append δ
      (List.ofFn (fun i : Fin k => e i.val))
      [(q k + (p k).low) % 10 + (p k).delay.toNat]
      a (b k) r hr0 ⟨r, hlast', rfl⟩
    refine ⟨(pathOutput (2*k+1) q p).pairs, ⟨r, ?_, hF⟩,
      rfl, hw, ?_, ?_⟩
    · rw [output_pairs_odd k q p hpov]
      exact hr1
    · rw [carryAt_eq_carry w w.length (Nat.le_refl _), hlen]
      exact hc
    · have hp' : Agent107.FoldedTransducer.Accepts w.length q p := by
        simpa only [hlen] using hp
      have hc' : carry q w.length = 1 := by simpa only [hlen] using hc
      have hh := full_output w k hlen hw hc' p hp'
      simpa only [hlen] using hh
  · rintro ⟨ys, ⟨r, hrun, hF⟩, hactual⟩
    have hc : carry q (2*k+1) = 1 := by
      have hh := hactual.2.2.1
      rw [carryAt_eq_carry w w.length (Nat.le_refl _), hlen] at hh
      exact hh
    have hc' : carry q w.length = 1 := by simpa only [hlen] using hc
    have hyslen : ys.length = k+1 := by
      have hh := congrArg List.length hactual.2.2.2
      rw [Agent1.Periodic.stepWord_length_nextWidth w] at hh
      change nextWidth q w.length = (mirror ys).length at hh
      unfold nextWidth at hh
      rw [hc'] at hh
      simp only [Nat.one_ne_zero, if_false, mirror,
        List.length_append, List.length_reverse] at hh
      omega
    let p : Nat → State := actualState (2*k+1) q
    have hp : Agent107.FoldedTransducer.Accepts (2*k+1) q p :=
      actual_accepts (2*k+1) q ha
    have hp0 : p 0 = initial 1 := by
      change actualState (2*k+1) q 0 = initial 1
      rw [actual_initial (2*k+1) q ha, hc]
    have hpov : (p k).overflow = 1 := hc
    have hp' : Agent107.FoldedTransducer.Accepts w.length q p := by
      simpa only [hlen] using hp
    have hout : Agent8.stepWord w = mirror (pathOutput (2*k+1) q p).pairs := by
      simpa only [hlen] using full_output w k hlen hw hc' p hp'
    have hys : ys = (pathOutput (2*k+1) q p).pairs :=
      mirror_injective _ _ (hactual.2.2.2.symm.trans hout)
    let e : Nat → Nat := fun i => emit (p i) (q i) (p (i+1)).high
    let last : Nat := (q k + (p k).low) % 10 + (p k).delay.toNat
    have hys' : ys = List.ofFn (fun i : Fin k => e i.val) ++ [last] :=
      hys.trans (output_pairs_odd k q p hpov)
    obtain ⟨b, hb0, hbend, hbe⟩ := (run_trace_iff δ ys a r).mp hrun
    have hbend' : b (k+1) = r := by simpa only [hyslen] using hbend
    have he : ∀ i, i < k → δ (b i) (e i) (b (i+1)) := by
      intro i hi
      have hh := hbe i (by rw [hyslen]; omega)
      rw [hys',
        List.getElem?_append_left (by simpa only [List.length_ofFn] using hi),
        getD_ofFn e k i hi] at hh
      exact hh
    have hlast : δ (b k) last (b (k+1)) := by
      have hh := hbe k (by rw [hyslen]; omega)
      rw [hys', List.getElem?_append_right (by simpa only [List.length_ofFn] using Nat.le_refl k),
        List.length_ofFn, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hh
      exact hh
    refine ⟨(p k, b k), ?_, ?_⟩
    · have hh := run_ofFn (InvEdge δ) q (fun i => (p i, b i)) k
        (fun i hi => ⟨hp.2.1 i (by omega), he i hi⟩)
      simpa only [hp0, hb0] using hh
    · refine ⟨?_, b (k+1), hlast, ?_⟩
      · simpa only [hd, inputCenter_odd] using hp.2.2
      · rw [hbend']
        exact hF

#print axioms productAccept_iff_actual
end Direct196Overflow.RegularFullOddOverflow
