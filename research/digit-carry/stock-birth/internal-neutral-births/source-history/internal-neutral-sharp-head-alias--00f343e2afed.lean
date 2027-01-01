import InternalNeutralSharpBirth
namespace Fusion196.InternalNeutralSharpHeadAlias
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.NestedZeroGluing
open Fusion196.MultiwallRecharge (Phase)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! In G, a matched11 nine stock can couple directly to a strict-high
inner head instead of paying a two-cell guard. The first emitted pair agrees
because the initial G delay1 is compensated by incoming low1. All later
physical states and the genuine center are identical. -/
def matchedG : State := ⟨1,1,1,0,true⟩

theorem matched_head_transition (x : Nat) (t : State) (hx : 10 ≤ x)
    (h : Transition (initial 1) x t) :
    Transition matchedG x t ∧
      emit matchedG x t.high = emit (initial 1) x t.high := by
  obtain ⟨hq,hpos,hh,he,ht⟩ := h
  have hdiv : x / 10 = 1 := by omega
  have hdiv' : (x+1)/10=1 := by omega
  refine ⟨⟨hq,by simp [matchedG],hh,he,?_⟩,?_⟩
  · rw [ht]
    simp [nextState,initial,matchedG,hdiv,hdiv']
  · simp [emit,matchedG,initial]
    omega

theorem matched_head_walk {x : Nat} {xs ys : List Nat} {s : State}
    (hx : 10 ≤ x) (h : Walk (initial 1) s (x::xs) ys) :
    Walk matchedG s (x::xs) ys := by
  cases h with
  | cons ht hw =>
      obtain ⟨hT,hE⟩ := matched_head_transition _ _ hx ht
      simpa only [hE] using Walk.cons hT hw

def phases : List Phase := [
  ⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>99999400000",none,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDDDDD000000",0⟩,
  ⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:664999999900000",none,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D000000000000000",0⟩,
  ⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<8BBBBBBB00000",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFCWWWWWWL0000;",1⟩,
  ⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A4547;ABBBBBB90000",none,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND000:NNNNNNNDD0000",0⟩,
  ⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<8BBBBBBB99999",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFCWWWWWWWNNNNN",1⟩
]
def phase (t : Nat) : Phase := phases.getD t ⟨"",none,"",0⟩
def outerPrefix (t u v : Nat) : List Nat :=
  Fusion196.BlockCutMacro.stretch (phase t) 0
    (Fusion196.NeutralSharpBirth.param u v) Fusion196.NeutralSharpBirth.cuts

def row (t u v : Nat) (a : Word) : Word := ⟨outerPrefix t u v ++ a.pairs,a.center⟩

theorem valid0 :
    Fusion196.BlockCutMacro.CutCheck (phase 0) (phase 1) 0
        (initial (phase 0).g) Fusion196.NeutralSharpBirth.cuts ∧
      Fusion196.MultiwallCutMacro.endState (phase 0) = started (initial 0) :=
    by decide +kernel
theorem walk0 (u v : Nat) :
    Walk (initial 0) (started (initial 0))
      (outerPrefix 0 u v) (outerPrefix 1 u v) := by
  obtain ⟨hw,ho⟩ := Fusion196.BlockCutMacro.cut_walk _ _ _ _
    (Fusion196.NeutralSharpBirth.param u v) _ valid0.1
  have he : Fusion196.MultiwallCutMacro.extra (phase 0) = [] := by decide +kernel
  rw [he,List.append_nil] at ho
  simpa only [outerPrefix, valid0.2, ho] using hw

theorem clock0 (u v : Nat) (a b : Word) (h : ClockStep 0 a b) :
    ClockStep 0 (row 0 u v a) (row 1 u v b) :=
  Fusion196.InternalNeutralSharpBirth.embed_clock (walk0 u v) h

theorem valid1 :
    Fusion196.BlockCutMacro.CutCheck (phase 1) (phase 2) 0
        (initial (phase 1).g) Fusion196.NeutralSharpBirth.cuts ∧
      Fusion196.MultiwallCutMacro.endState (phase 1) = started (initial 0) :=
    by decide +kernel
theorem walk1 (u v : Nat) :
    Walk (initial 0) (started (initial 0))
      (outerPrefix 1 u v) (outerPrefix 2 u v) := by
  obtain ⟨hw,ho⟩ := Fusion196.BlockCutMacro.cut_walk _ _ _ _
    (Fusion196.NeutralSharpBirth.param u v) _ valid1.1
  have he : Fusion196.MultiwallCutMacro.extra (phase 1) = [] := by decide +kernel
  rw [he,List.append_nil] at ho
  simpa only [outerPrefix, valid1.2, ho] using hw

theorem clock1 (u v : Nat) (a b : Word) (h : ClockStep 0 a b) :
    ClockStep 0 (row 1 u v a) (row 2 u v b) :=
  Fusion196.InternalNeutralSharpBirth.embed_clock (walk1 u v) h

theorem valid2 :
    Fusion196.BlockCutMacro.CutCheck (phase 2) (phase 3) 0
        (initial (phase 2).g) Fusion196.NeutralSharpBirth.cuts ∧
      Fusion196.MultiwallCutMacro.endState (phase 2) = started (initial 1) :=
    by decide +kernel
theorem walk2 (u v : Nat) :
    Walk (initial 1) (started (initial 1))
      (outerPrefix 2 u v) (outerPrefix 3 u v) := by
  obtain ⟨hw,ho⟩ := Fusion196.BlockCutMacro.cut_walk _ _ _ _
    (Fusion196.NeutralSharpBirth.param u v) _ valid2.1
  have he : Fusion196.MultiwallCutMacro.extra (phase 2) = [] := by decide +kernel
  rw [he,List.append_nil] at ho
  simpa only [outerPrefix, valid2.2, ho] using hw

theorem clock2 (u v : Nat) (a b : Word) (h : ClockStep 1 a b) :
    ClockStep 1 (row 2 u v a) (row 3 u v b) :=
  Fusion196.InternalNeutralSharpBirth.embed_clock (walk2 u v) h

theorem valid4 :
    Fusion196.BlockCutMacro.CutCheck (phase 4) (phase 3) 0
        (initial (phase 4).g) Fusion196.NeutralSharpBirth.cuts ∧
      Fusion196.MultiwallCutMacro.endState (phase 4) = matchedG :=
    by decide +kernel
theorem walk4 (u v : Nat) :
    Walk (initial 1) (matchedG)
      (outerPrefix 4 u v) (outerPrefix 3 u v) := by
  obtain ⟨hw,ho⟩ := Fusion196.BlockCutMacro.cut_walk _ _ _ _
    (Fusion196.NeutralSharpBirth.param u v) _ valid4.1
  have he : Fusion196.MultiwallCutMacro.extra (phase 4) = [] := by decide +kernel
  rw [he,List.append_nil] at ho
  simpa only [outerPrefix, valid4.2, ho] using hw

theorem clock4 (u v : Nat) (a b : Word) (x : Nat) (xs : List Nat)
    (ha : a.pairs = x::xs) (hx : 10 ≤ x) (h : ClockStep 1 a b) :
    ClockStep 1 (row 4 u v a) (row 3 u v b) := by
  obtain ⟨s,ys,hw,ht,ho,hc⟩ := h
  have hw' : Walk (initial 1) s (x::xs) ys := by simpa only [ha] using hw
  have hh := matched_head_walk hx hw'
  rw [←ha] at hh
  refine ⟨s,outerPrefix 3 u v++ys,appendWalk (walk4 u v) hh,ht,?_,hc⟩
  change (outerPrefix 3 u v++ys)++(terminalExtra s a.center).toList=
    outerPrefix 3 u v++b.pairs
  simp only [List.append_assoc,ho]

theorem safe0 (u v : Nat) (a : Word) : SafeWord (row 0 u v a) := by
  exact ⟨17,List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (by decide +kernel :
      17 ∈ Fusion196.MultiwallCutMacro.segment (phase 0) 0 55))),by decide,by decide⟩

theorem safe1 (u v : Nat) (a : Word) : SafeWord (row 1 u v a) := by
  exact ⟨16,List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (by decide +kernel :
      16 ∈ Fusion196.MultiwallCutMacro.segment (phase 1) 0 55))),by decide,by decide⟩

theorem safe2 (u v : Nat) (a : Word) : SafeWord (row 2 u v a) := by
  exact ⟨10,List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (by decide +kernel :
      10 ∈ Fusion196.MultiwallCutMacro.segment (phase 2) 0 55))),by decide,by decide⟩

theorem safe3 (u v : Nat) (a : Word) : SafeWord (row 3 u v a) := by
  exact ⟨10,List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (by decide +kernel :
      10 ∈ Fusion196.MultiwallCutMacro.segment (phase 3) 0 55))),by decide,by decide⟩

theorem safe4 (u v : Nat) (a : Word) : SafeWord (row 4 u v a) := by
  exact ⟨10,List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (by decide +kernel :
      10 ∈ Fusion196.MultiwallCutMacro.segment (phase 4) 0 55))),by decide,by decide⟩

theorem birth (u v : Nat) (a b c d : Word)
    (h0 : ClockStep 0 a b) (h1 : ClockStep 0 b c) (h2 : ClockStep 1 c d) :
    SafeClockPath [0,0,1] (row 0 u v a) (row 3 u v d) := by
  exact SafeClockPath.cons (by decide) (safe0 u v a) (clock0 u v a b h0)
    (SafeClockPath.cons (by decide) (safe1 u v b) (clock1 u v b c h1)
      (SafeClockPath.cons (by decide) (safe2 u v c) (clock2 u v c d h2)
        (SafeClockPath.nil _ (safe3 u v d))))

theorem folded_coalescence (u v : Nat) (a b : Word) (x : Nat) (xs : List Nat)
    (ha : a.pairs=x::xs) (hx : 10≤x) (h : ClockStep 1 a b) :
    ClockStep 1 (row 2 u v a) (row 3 u v b) ∧
      ClockStep 1 (row 4 u v a) (row 3 u v b) :=
  ⟨clock2 u v a b h,clock4 u v a b x xs ha hx h⟩

#print axioms matched_head_transition
#print axioms matched_head_walk
#print axioms birth
#print axioms folded_coalescence
end Fusion196.InternalNeutralSharpHeadAlias
