import P196.Automata.FoldedTransducer.ArithmeticGuard.Numeric
import P196.Automata.FoldedTransducer.ExactGraph.TransducerInput

/-!
List paths for the unchanged original folded transducer.
Every complete path reconstructs an admissible input and its exact step.
No graph table or bounded-word enumeration is used.
-/
namespace P196.OriginalForwardImage
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard (ready_foldPrefix stepWord_foldPrefix)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

inductive PairPath : State → List Nat → List Nat → State → Prop
  | nil (s : State) : PairPath s [] [] s
  | cons {s t u : State} {q : Nat} {xs ys : List Nat}
      (edge : Transition s q t) (tail : PairPath t xs ys u) :
      PairPath s (q :: xs) (emit s q t.high :: ys) u

theorem PairPath.ofFn (k : Nat) (q : Nat → Nat) (p : Nat → State)
    (hp : ∀ i, i < k → Transition (p i) (q i) (p (i+1))) :
    PairPath (p 0) (List.ofFn (fun i : Fin k => q i.val))
      (List.ofFn (fun i : Fin k => emit (p i.val) (q i.val) (p (i.val+1)).high))
      (p k) := by
  induction k generalizing q p with
  | zero => exact PairPath.nil _
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    apply PairPath.cons (hp 0 (by omega))
    have ht := ih (fun i => q (i+1)) (fun i => p (i+1))
      (fun i hi => hp (i+1) (by omega))
    simpa only [Fin.val_succ, Nat.add_assoc] using ht

theorem PairPath.realization {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) :
    ∃ p : Nat → State,
      p 0 = s ∧ p xs.length = t ∧
      (∀ i, i < xs.length →
        Transition (p i) (xs.getD i 0) (p (i+1))) ∧
      ys = List.ofFn (fun i : Fin xs.length =>
        emit (p i.val) (xs.getD i.val 0) (p (i.val+1)).high) := by
  induction h with
  | nil s =>
    refine ⟨fun _ => s, rfl, rfl, ?_, rfl⟩
    intro i hi
    simp only [List.length_nil] at hi
    omega
  | @cons s t u q xs ys he ht ih =>
    obtain ⟨p, h0, hend, htrans, hout⟩ := ih
    let p' : Nat → State
      | 0 => s
      | i+1 => p i
    refine ⟨p', rfl, ?_, ?_, ?_⟩
    · exact hend
    · intro i hi
      cases i with
      | zero =>
        change Transition s q (p 0)
        rw [h0]
        exact he
      | succ i =>
        change Transition (p i) (xs.getD i 0) (p (i+1))
        apply htrans i
        simp only [List.length_cons] at hi
        omega
    · change emit s q t.high :: ys =
        List.ofFn (fun i : Fin (xs.length+1) =>
          emit (p' i.val) ((q :: xs).getD i.val 0) (p' (i.val+1)).high)
      rw [List.ofFn_succ]
      change emit s q t.high :: ys =
        emit s q (p 0).high ::
          List.ofFn (fun i : Fin xs.length =>
            emit (p i.val) (xs.getD i.val 0) (p (i.val+1)).high)
      rw [h0, ← hout]

def inputWidth (xs : List Nat) (c : Option Nat) : Nat :=
  2 * xs.length + c.toList.length

def inputRow (xs : List Nat) (c : Option Nat) (i : Nat) : Nat :=
  if i < xs.length then xs.getD i 0 else c.getD 0

theorem inputWidth_half (xs : List Nat) (c : Option Nat) :
    inputWidth xs c / 2 = xs.length := by
  cases c <;> simp only [inputWidth, Option.toList, List.length_nil,
    List.length_cons] <;> omega

theorem inputCenter_row (xs : List Nat) (c : Option Nat) :
    inputCenter (inputWidth xs c) (inputRow xs c) = c := by
  unfold inputCenter
  rw [inputWidth_half]
  cases c with
  | none =>
    have hm : inputWidth xs none % 2 = 0 := by
      simp only [inputWidth, Option.toList, List.length_nil]
      omega
    rw [if_pos hm]
  | some v =>
    have hm : inputWidth xs (some v) % 2 ≠ 0 := by
      simp only [inputWidth, Option.toList, List.length_cons, List.length_nil]
      omega
    rw [if_neg hm]
    simp only [inputRow, Nat.lt_irrefl, if_false, Option.getD_some]

theorem ofFn_getD (xs : List Nat) :
    List.ofFn (fun i : Fin xs.length => xs.getD i.val 0) = xs := by
  apply List.ext_getElem
  · exact List.length_ofFn
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some]

theorem foldPrefix_inputRow (xs : List Nat) (c : Option Nat) :
    foldPrefix (inputWidth xs c) (inputRow xs c) = ⟨xs, c⟩ := by
  unfold foldPrefix
  rw [inputWidth_half, inputCenter_row]
  have he : List.ofFn (fun i : Fin xs.length => inputRow xs c i.val) = xs := by
    calc
      _ = List.ofFn (fun i : Fin xs.length => xs.getD i.val 0) := by
        congr 1
        funext i
        exact if_pos i.isLt
      _ = xs := ofFn_getD xs
  rw [he]

theorem pairPath_semantics (b : Nat) (hb : b ≤ 1)
    (xs ys : List Nat) (t : State) (c : Option Nat)
    (hp : PairPath (initial b) xs ys t) (ht : Terminal t c) :
    Ready (⟨xs, c⟩ : Word) ∧
      stepWord (⟨xs, c⟩ : Word) =
        ⟨ys ++ (terminalExtra t c).toList, terminalCenter t c⟩ := by
  obtain ⟨p, h0, hend, htrans, hout⟩ := hp.realization
  let L := inputWidth xs c
  let q := inputRow xs c
  have hhalf : L / 2 = xs.length := inputWidth_half xs c
  have hcenter : inputCenter L q = c := inputCenter_row xs c
  have hfold : foldPrefix L q = (⟨xs, c⟩ : Word) := foldPrefix_inputRow xs c
  have hp' : Accepts L q p := by
    refine ⟨⟨b, hb, h0⟩, ?_, ?_⟩
    · intro i hi
      have hix : i < xs.length := by simpa only [hhalf] using hi
      change Transition (p i) (inputRow xs c i) (p (i+1))
      rw [inputRow, if_pos hix]
      exact htrans i hix
    · rw [hhalf, hend, hcenter]
      exact ht
  have ha := reconstructed_admissible L q p hp'
  have hin : foldPrefix L (symmetrize L q) = (⟨xs, c⟩ : Word) :=
    (foldPrefix_symmetrize L q).trans hfold
  have hout' : pathOutput L q p =
      (⟨ys ++ (terminalExtra t c).toList, terminalCenter t c⟩ : Word) := by
    unfold pathOutput
    rw [hhalf, hcenter, hend]
    have he : List.ofFn (fun i : Fin xs.length =>
        emit (p i.val) (q i.val) (p (i.val+1)).high) = ys := by
      rw [hout]
      congr 1
      funext i
      change emit (p i.val) (inputRow xs c i.val) (p (i.val+1)).high = _
      rw [inputRow, if_pos i.isLt]
    rw [he]
  refine ⟨?_, ?_⟩
  · rw [← hin]
    exact ready_foldPrefix ha
  · rw [← hin, stepWord_foldPrefix ha,
      ← accepting_output L (symmetrize L q) p ha
        ((accepts_symmetrize L q p).mpr hp'),
      pathOutput_symmetrize]
    exact hout'

theorem terminalExtra_some_center (s : State) (c : Option Nat) (o : Nat)
    (he : terminalExtra s c = some o) : terminalCenter s c = none := by
  by_cases hs : s.overflow = 0
  · simp only [terminalExtra, hs, if_true] at he
    contradiction
  · cases c with
    | none =>
      simp only [terminalExtra, hs, if_false, Option.map_none] at he
      contradiction
    | some v => simp only [terminalCenter, hs, if_false]

inductive OutputRun {N : Nat} (A : DFA N) :
    Fin N → State → List Nat → Option Nat → Prop
  | finish {a : Fin N} {s : State} {c : Option Nat}
      (terminal : Terminal s c) (accepted : A.final a c = true)
      (extra : terminalExtra s c = none) :
      OutputRun A a s [] (terminalCenter s c)
  | extra {a : Fin N} {s : State} {c : Option Nat} {o : Nat}
      (terminal : Terminal s c) (accepted : A.final a c = true)
      (extra : terminalExtra s c = some o) :
      OutputRun A a s [o] (terminalCenter s c)
  | next {a : Fin N} {s t : State} {q : Nat}
      {ys : List Nat} {oc : Option Nat}
      (edge : Transition s q t)
      (tail : OutputRun A (A.step a q) t ys oc) :
      OutputRun A a s (emit s q t.high :: ys) oc

theorem PairPath.toOutputRun {N : Nat} (A : DFA N)
    {s t : State} {xs ys : List Nat} (hp : PairPath s xs ys t)
    (a : Fin N) (c : Option Nat)
    (hf : A.final (A.run a xs) c = true) (ht : Terminal t c) :
    OutputRun A a s (ys ++ (terminalExtra t c).toList)
      (terminalCenter t c) := by
  induction hp generalizing a with
  | nil s =>
    cases he : terminalExtra s c with
    | none =>
      simpa only [he, Option.toList_none, List.nil_append] using
        (OutputRun.finish ht hf he)
    | some o =>
      simpa only [he, Option.toList_some, List.nil_append] using
        (OutputRun.extra ht hf he)
  | @cons s t u q xs ys hedge hpath ih =>
    exact OutputRun.next hedge (ih (A.step a q) hf ht)

theorem OutputRun.toPairPath {N : Nat} {A : DFA N}
    {a : Fin N} {s : State} {zs : List Nat} {oc : Option Nat}
    (h : OutputRun A a s zs oc) :
    ∃ xs ys t c,
      PairPath s xs ys t ∧ A.final (A.run a xs) c = true ∧
      Terminal t c ∧
      (⟨zs, oc⟩ : Word) =
        ⟨ys ++ (terminalExtra t c).toList, terminalCenter t c⟩ := by
  induction h with
  | @finish a s c ht hf he =>
    refine ⟨[], [], s, c, PairPath.nil s, hf, ht, ?_⟩
    simp only [he, Option.toList_none, List.nil_append]
  | @extra a s c o ht hf he =>
    refine ⟨[], [], s, c, PairPath.nil s, hf, ht, ?_⟩
    simp only [he, Option.toList_some, List.nil_append]
  | @next a s t q zs oc he htail ih =>
    obtain ⟨xs, ys, u, c, hp, hf, ht, hw⟩ := ih
    refine ⟨q :: xs, emit s q t.high :: ys, u, c,
      PairPath.cons he hp, hf, ht, ?_⟩
    have hys := congrArg Word.pairs hw
    have hc := congrArg Word.center hw
    change zs = ys ++ (terminalExtra u c).toList at hys
    change oc = terminalCenter u c at hc
    simp only [List.cons_append, hys, hc]

def OutputRelation {N : Nat} (A : DFA N) (v : Word) : Prop :=
  ∃ b, b ≤ 1 ∧ OutputRun A A.start (initial b) v.pairs v.center

theorem outputRelation_iff_step {N : Nat} (A : DFA N) (v : Word) :
    OutputRelation A v ↔
      ∃ w : Word, Ready w ∧ A.accepts w ∧ v = stepWord w := by
  constructor
  · rintro ⟨b, hb, hrun⟩
    obtain ⟨xs, ys, t, c, hp, hf, ht, hv⟩ := hrun.toPairPath
    have hs := pairPath_semantics b hb xs ys t c hp ht
    refine ⟨⟨xs, c⟩, hs.1, hf, ?_⟩
    exact hv.trans hs.2.symm
  · rintro ⟨w, hr, hw, rfl⟩
    let L := width w
    let q := columns w
    let p := actualState L q
    have ha : Admissible L q := ready_admissible hr
    have hp : Accepts L q p := actual_accepts L q ha
    obtain ⟨b, hb, h0⟩ := hp.1
    have hpath := PairPath.ofFn (L/2) q p hp.2.1
    rw [h0] at hpath
    have hf : A.final
        (A.run A.start (List.ofFn (fun i : Fin (L/2) => q i.val)))
        (inputCenter L q) = true := by
      change A.accepts (foldPrefix L q)
      rw [ready_fold hr]
      exact hw
    have ho : OutputRun A A.start (initial b)
        (pathOutput L q p).pairs (pathOutput L q p).center :=
      PairPath.toOutputRun A hpath A.start (inputCenter L q) hf hp.2.2
    have hout : pathOutput L q p = stepWord w := actual_output L q ha
    refine ⟨b, hb, ?_⟩
    rw [← hout]
    exact ho

#print axioms PairPath.ofFn
#print axioms PairPath.realization
#print axioms inputWidth_half
#print axioms inputCenter_row
#print axioms foldPrefix_inputRow
#print axioms pairPath_semantics
#print axioms terminalExtra_some_center
#print axioms PairPath.toOutputRun
#print axioms OutputRun.toPairPath
#print axioms outputRelation_iff_step

end P196.OriginalForwardImage
