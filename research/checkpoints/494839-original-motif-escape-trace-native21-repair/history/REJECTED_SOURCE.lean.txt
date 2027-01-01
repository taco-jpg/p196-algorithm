import P196.OriginalMotifCycleBudget

/-!
Exact complete-port obstruction at the literal escape Word.
A closed input motif must join two equal states in the full original
accepting trace. Its only possible nonempty span is the third input
coefficient 9, whose output is 0. Thus every complete outgoing edge has
zero target motif mass. No central-defect hypothesis is used.

The proof joins finite PairPath traces with both marked cut positions,
then calls the qualified accepting_state_eq_actual theorem. The only
closed comparisons are the six original transitions and the seven
resulting complete ports. No external grid or arithmetic search is used.
path_append/loop_power are literal private adapters from MotifCertificate;
nat_sum_append is literal accepted reuse from PositiveMass.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifEscapeTrace

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem path_append {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    ∀ {u : State} {zs ws : List Nat}, PairPath t zs ws u →
      PairPath s (xs ++ zs) (ys ++ ws) u := by
  induction hp with
  | nil s =>
      intro u zs ws hq
      exact hq
  | cons he ht ih =>
      intro u zs ws hq
      exact PairPath.cons he (ih hq)

private theorem loop_power {s : State} {B C : List Nat}
    (h : PairPath s B C s) (n : Nat) :
    PairPath s (motifPower B n) (motifPower C n) s := by
  induction n with
  | zero => exact PairPath.nil s
  | succ n ih => exact path_append h ih

private theorem nat_sum_append (xs ys : List Nat) :
    (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil =>
      simp only [List.nil_append,List.sum_nil,Nat.zero_add]
  | cons a xs ih =>
      simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

/-- Prefix extension preserves every later trace state, including the
marked end of the first motif copy. -/
private theorem path_prepend_trace {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    ∀ (zs : List Nat) (p : Nat → State), p 0 = t →
      (∀ i, i < zs.length →
        Transition (p i) (zs.getD i 0) (p (i + 1))) →
      ∃ r : Nat → State,
        r 0 = s ∧
        (∀ j, r (xs.length + j) = p j) ∧
        ∀ i, i < (xs ++ zs).length →
          Transition (r i) ((xs ++ zs).getD i 0) (r (i + 1)) := by
  induction hp with
  | nil s =>
      intro zs p h0 htrace
      refine ⟨p, h0, ?_, ?_⟩
      · intro j
        simp only [List.length_nil, Nat.zero_add]
      · exact htrace
  | @cons s t u q xs ys he ht ih =>
      intro zs p h0 htrace
      obtain ⟨r, hr0, hrshift, hrtrace⟩ := ih zs p h0 htrace
      let r' : Nat → State
        | 0 => s
        | i + 1 => r i
      refine ⟨r', rfl, ?_, ?_⟩
      · intro j
        change r' ((xs.length + 1) + j) = p j
        rw [show (xs.length + 1) + j = (xs.length + j) + 1 by omega]
        exact hrshift j
      · intro i hi
        cases i with
        | zero =>
            change Transition s q (r 0)
            rw [hr0]
            exact he
        | succ i =>
            change Transition (r i) ((xs ++ zs).getD i 0) (r (i + 1))
            apply hrtrace i
            simp only [List.cons_append, List.length_cons] at hi
            omega

private def escapePairs : List Nat := [17,9,9,10,9,8]

private def escapeWord : Word := ⟨escapePairs, none⟩

private def escapeTrace : Nat → State
  | 0 => ⟨1,0,1,1,false⟩
  | 1 => ⟨1,1,1,8,true⟩
  | 2 => ⟨1,1,1,0,true⟩
  | 3 => ⟨1,1,1,0,true⟩
  | 4 => ⟨1,1,0,0,true⟩
  | 5 => ⟨1,1,0,9,true⟩
  | _ => ⟨1,0,0,8,true⟩

private theorem escape_columns :
    ∀ i : Fin 6, columns escapeWord i.val = escapePairs.getD i.val 0 := by
  decide

private theorem escape_trace_accepts :
    Accepts (width escapeWord) (columns escapeWord) escapeTrace := by
  refine ⟨⟨1, by decide, rfl⟩, ?_, ?_⟩
  · have h : ∀ i : Fin 6,
        Transition (escapeTrace i.val) (columns escapeWord i.val)
          (escapeTrace (i.val + 1)) := by
      decide
    intro i hi
    exact h ⟨i, hi⟩
  · decide

private theorem escape_trace_collision :
    ∀ l r : Fin 7, l.val < r.val →
      escapeTrace l.val = escapeTrace r.val →
      l.val = 2 ∧ r.val = 3 := by
  decide

private theorem singleton_loop_output {s : State} {q : Nat} {ys : List Nat}
    (h : PairPath s [q] ys s) :
    ys = [emit s q s.high] := by
  cases h with
  | cons he ht =>
      cases ht
      rfl

/-- Every nonempty input loop representing the escape Word has the exact
left cap [17,9], input motif [9], full port (1,1,1,0,true), and output [0].
The supplied original edge retains both layouts, the full suffix, and
the true terminal center throughout this classification. -/
theorem escape_edge_loop_data
    (a b : Frame) (k : Nat)
    (hNonempty : a.motif ≠ [])
    (hWord : a.word k = (⟨[17,9,9,10,9,8], none⟩ : Word))
    (e : MotifEdge a b) :
    a.left = [17,9] ∧ a.motif = [9] ∧
      e.port = (⟨1,1,1,0,true⟩ : State) ∧ e.outMotif = [0] := by
  have hpairs :
      (a.left ++ motifPower a.motif (k + 1)) ++ a.right = escapePairs :=
    congrArg Word.pairs hWord
  have hcenter : a.center = none := congrArg Word.center hWord
  have hwords :
      a.left ++ (a.motif ++ (motifPower a.motif k ++ a.right)) = escapePairs := by
    simpa only [motifPower, List.append_assoc] using hpairs
  have htail := path_append (loop_power e.loop k) e.suffix
  obtain ⟨pt, ht0, htEnd, htTrace, _⟩ := htail.realization
  obtain ⟨pl, hl0, hlShift, hlTrace⟩ :=
    path_prepend_trace e.loop (motifPower a.motif k ++ a.right)
      pt ht0 htTrace
  obtain ⟨p, h0, hShift, hTrace⟩ :=
    path_prepend_trace e.prefixPath
      (a.motif ++ (motifPower a.motif k ++ a.right)) pl hl0 hlTrace
  have hPortLeft : p a.left.length = e.port := by
    simpa only [Nat.add_zero, hl0] using hShift 0
  have hPortRight : p (a.left.length + a.motif.length) = e.port := by
    calc
      p (a.left.length + a.motif.length) = pl a.motif.length :=
        hShift a.motif.length
      _ = pt 0 := by simpa only [Nat.add_zero] using hlShift 0
      _ = e.port := ht0
  have hend :
      p (a.left.length +
        (a.motif.length + (motifPower a.motif k ++ a.right).length)) = e.finish :=
    (hShift _).trans ((hlShift _).trans htEnd)
  have hlen :
      a.left.length +
        (a.motif.length + (motifPower a.motif k ++ a.right).length) = 6 := by
    simpa only [List.length_append] using congrArg List.length hwords
  rw [hlen] at hend
  rw [hwords] at hTrace
  have hp : Accepts (width escapeWord) (columns escapeWord) p := by
    refine ⟨⟨e.overflow, e.start_valid, h0⟩, ?_, ?_⟩
    · intro j hj
      rw [escape_columns ⟨j, hj⟩]
      exact hTrace j hj
    · change Terminal (p 6) none
      rw [hend, ← hcenter]
      exact e.terminal
  have hr : Ready escapeWord := by
    have hs := (motif_edge_sound e k).1
    rw [hWord] at hs
    exact hs
  have ha := ready_admissible hr
  have hagree : ∀ j, j ≤ 6 → p j = escapeTrace j := by
    intro j hj
    exact (accepting_state_eq_actual _ _ p ha hp j hj).trans
      (accepting_state_eq_actual _ _ escapeTrace ha escape_trace_accepts j hj).symm
  have hmpos : 0 < a.motif.length := List.length_pos_iff.mpr hNonempty
  have hportEq :
      escapeTrace a.left.length =
        escapeTrace (a.left.length + a.motif.length) := by
    rw [← hagree a.left.length (by omega),
      ← hagree (a.left.length + a.motif.length) (by omega),
      hPortLeft, hPortRight]
  obtain ⟨hl2, hlm3⟩ :=
    escape_trace_collision
      ⟨a.left.length, by omega⟩
      ⟨a.left.length + a.motif.length, by omega⟩ (by omega) hportEq
  have hm1 : a.motif.length = 1 := by omega
  have hleft : a.left = [17,9] := by
    have htake : escapePairs.take a.left.length = a.left := by
      rw [← hpairs, List.append_assoc, List.take_left]
    rw [hl2] at htake
    exact htake.symm
  have hmotif : a.motif = [9] := by
    have htake :
        (escapePairs.drop a.left.length).take a.motif.length = a.motif := by
      rw [← hpairs, List.append_assoc, List.drop_left]
      change ((a.motif ++ motifPower a.motif k) ++ a.right).take a.motif.length =
        a.motif
      rw [List.append_assoc, List.take_left]
    rw [hl2, hm1] at htake
    exact htake.symm
  have hport : e.port = (⟨1,1,1,0,true⟩ : State) := by
    have hp2 : p 2 = e.port := by simpa only [hl2] using hPortLeft
    exact hp2.symm.trans (hagree 2 (by decide))
  have hloop :
      PairPath (⟨1,1,1,0,true⟩ : State) [9] e.outMotif
        (⟨1,1,1,0,true⟩ : State) := by
    simpa only [hmotif, hport] using e.loop
  have hemit : emit (⟨1,1,1,0,true⟩ : State) 9 1 = 0 := by decide
  have hout : e.outMotif = [emit (⟨1,1,1,0,true⟩ : State) 9 1] :=
    singleton_loop_output hloop
  rw [hemit] at hout
  exact ⟨hleft, hmotif, hport, hout⟩

/-- Any complete original edge representing this escape Word with a
nonempty input motif has zero target motif mass. No central-defect or
return assumption is needed. This is compatible with one outgoing edge,
but conflicts with qualified positive motif mass for a finite carrier
attached to the literal 196 orbit. -/
theorem escape_edge_target_motif_zero
    (a b : Frame) (k : Nat)
    (hNonempty : a.motif ≠ [])
    (hWord : a.word k = (⟨[17,9,9,10,9,8], none⟩ : Word))
    (e : MotifEdge a b) :
    b.motif.sum = 0 := by
  obtain ⟨_, _, _, hout⟩ := escape_edge_loop_data a b k hNonempty hWord e
  have hs := congrArg List.sum e.bridge_layout
  rw [nat_sum_append, nat_sum_append, hout] at hs
  simp only [List.sum_cons, List.sum_nil, Nat.zero_add, Nat.add_zero] at hs
  omega

#print axioms P196.OriginalMotifEscapeTrace.escape_edge_loop_data
#print axioms P196.OriginalMotifEscapeTrace.escape_edge_target_motif_zero

end P196.OriginalMotifEscapeTrace
