import Lean.PrivateName
import P196.NeutralNineCap.EightBulkCoherentMiddleSplice
import P196.NeutralNineCap.EightBulkSuccessor

/-! Canonical complete-edge interfaces for interior deletion.
Only six actual fields are needed. The discarded synthetic head is never
required to be a separate accepted coefficient: the retained left window
and retained right-window tail come from the original complete edge.
Every cut is inside the free cap, so the entire eight-cell bulk and a
nonempty original outer suffix remain. No finite table is evaluated. -/
namespace NeutralNineCap.EightBulkActualInterfaceSplice
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

macro "existingActualInterfaceShape" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCoherentMiddleSplice
    `NeutralNineCap.EightBulkCoherentMiddleSplice.actual_shape))
macro "existingActualInterfaceLeftWindowLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.PeriodicCapGluing.Core
    `PeriodicCapGluing.left_window_length))
macro "existingActualInterfaceLeftTargetLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.PeriodicCapGluing.Core
    `PeriodicCapGluing.left_target_length))

structure Interface where
  lo : Nat
  hi : Nat
  lowFirst : Nat
  highFirst : Nat
  highLast : Nat
  targetFirst : Nat
  deriving DecidableEq

def InterfaceBound (p : Interface) : Prop :=
  p.lo<2 ∧ p.hi<2 ∧ p.lowFirst<10 ∧ p.highFirst<10 ∧
    p.highLast<10 ∧ p.targetFirst<19

structure CutData (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (A B ZA ZB : List Nat) (p : Interface) : Prop where
  sourceLow : exitCarry A f.lowIn=p.lo
  sourceHigh : exitCarry B.reverse f.highIn=p.hi
  lowFirst : ∃ D, digits B p.lo=p.lowFirst::D
  highFirst : ∃ D, (digits B.reverse f.highIn).reverse=p.highFirst::D
  highLast : ∃ D, (digits A.reverse p.hi).reverse=D++[p.highLast]
  targetFirst : ∃ D, ZB=p.targetFirst::D
  width : A.length=ZA.length

/-- These are actual source carries/digits and an actual target digit. -/
def canonicalInterface (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (A B ZB : List Nat) : Interface :=
  { lo := exitCarry A f.lowIn
    hi := exitCarry B.reverse f.highIn
    lowFirst := (digits B (exitCarry A f.lowIn)).headD 0
    highFirst := (digits B.reverse f.highIn).reverse.headD 0
    highLast := (digits A.reverse (exitCarry B.reverse f.highIn)).reverse.getLastD 0
    targetFirst := ZB.headD 0 }

private theorem head_witness (L : List Nat) (hn : L≠[]) :
    ∃ T, L=L.headD 0::T := by
  cases L with
  | nil => exact False.elim (hn rfl)
  | cons a T => exact ⟨T,rfl⟩

private theorem last_witness (L : List Nat) (hn : L≠[]) :
    ∃ T, L=T++[L.getLastD 0] := by
  rcases List.eq_nil_or_concat L with hz|⟨T,a,hL⟩
  · exact False.elim (hn hz)
  · rw [List.concat_eq_append] at hL
    refine ⟨T,?_⟩
    have ha : L.getLastD 0=a := by
      rw [hL]
      exact List.getLastD_concat
    simpa only [ha] using hL

private theorem normalized_nonempty (A : List Nat) (c : Nat) (hn : A≠[]) :
    digits A c≠[] := by
  intro hz
  have hl := congrArg List.length hz
  simp only [digits_length,List.length_nil] at hl
  exact hn (List.length_eq_zero_iff.mp hl)

private theorem reflected_nonempty (A : List Nat) (c : Nat) (hn : A≠[]) :
    (digits A.reverse c).reverse≠[] := by
  intro hz
  have hl := congrArg List.length hz
  simp only [List.length_reverse,digits_length,List.length_nil] at hl
  exact hn (List.length_eq_zero_iff.mp hl)

private theorem canonical_data (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (A B ZA ZB : List Nat)
    (hA : A≠[]) (hB : B≠[]) (hZB : ZB≠[]) (hw : A.length=ZA.length) :
    CutData f A B ZA ZB (canonicalInterface f A B ZB) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_,hw⟩
  · exact head_witness _ (normalized_nonempty B _ hB)
  · exact head_witness _ (reflected_nonempty B _ hB)
  · exact last_witness _ (reflected_nonempty A _ hA)
  · exact head_witness ZB hZB

private theorem digit_lt_ten (A : List Nat) (c x : Nat)
    (hx : x∈digits A c) : x<10 := by
  induction A generalizing c with
  | nil => simp only [digits,List.not_mem_nil] at hx
  | cons a A ih =>
      simp only [digits,List.mem_cons] at hx
      rcases hx with hx|hx
      · subst x
        exact Nat.mod_lt _ (by decide)
      · exact ih _ hx

private theorem canonical_bound (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (hf : Shape f)
    (A B ZA ZB : List Nat) (p : Interface)
    (hd : CutData f A B ZA ZB p)
    (hb : bounded (A++B)) (hz : bounded ZB) : InterfaceBound p := by
  have hlo : p.lo≤1 := by
    rw [←hd.sourceLow]
    exact exit_bound A f.lowIn hf.lowIn
      (fun x hx => hb x (List.mem_append_left B hx))
  have hhi : p.hi≤1 := by
    rw [←hd.sourceHigh]
    exact exit_bound B.reverse f.highIn hf.highIn
      (fun x hx => hb x (List.mem_append_right A (List.mem_reverse.mp hx)))
  obtain ⟨DL,hDL⟩ := hd.lowFirst
  obtain ⟨HR,hHR⟩ := hd.highFirst
  obtain ⟨HL,hHL⟩ := hd.highLast
  obtain ⟨ZT,hZT⟩ := hd.targetFirst
  have hlow : p.lowFirst<10 := digit_lt_ten B p.lo p.lowFirst
    (by rw [hDL]; exact List.mem_cons_self)
  have hhigh : p.highFirst<10 := digit_lt_ten B.reverse f.highIn p.highFirst
    (List.mem_reverse.mp (by rw [hHR]; exact List.mem_cons_self))
  have hlast : p.highLast<10 := digit_lt_ten A.reverse p.hi p.highLast
    (List.mem_reverse.mp (by rw [hHL]; simp))
  have htarget : p.targetFirst≤18 := hz _ (by rw [hZT]; exact List.mem_cons_self)
  exact ⟨by omega,by omega,hlow,hhigh,hlast,by omega⟩

/-- Original acceptance supplies both retained pieces of the window.
There is no extra condition on the omitted synthetic boundary cell. -/
private theorem retained_window_parts (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (hf : Shape f)
    (A B ZA ZB : List Nat) (p : Interface)
    (hd : CutData f A B ZA ZB p)
    (h : Accept f (A++B) (ZA++ZB)) :
    frameWindow (PeriodicCapGluing.leftFrame f p.hi p.lowFirst p.highFirst p.targetFirst) A=
      f.targetLeft++ZA++List.replicate f.targetRight.length p.targetFirst ∧
    (frameWindow (PeriodicCapGluing.rightFrame f p.lo p.highLast 0) B).tail=
      (List.replicate f.targetLeft.length 0++ZB++f.targetRight).tail := by
  let FL := PeriodicCapGluing.leftFrame f p.hi p.lowFirst p.highFirst p.targetFirst
  let FR := PeriodicCapGluing.rightFrame f p.lo p.highLast 0
  let WL := FL.targetLeft++ZA++FL.targetRight
  let WR := FR.targetLeft++ZB++FR.targetRight
  have hj := PeriodicCapGluing.frameWindow_join f A B
    p.lo p.hi p.lowFirst p.highFirst p.highLast p.targetFirst 0
    hf.highLeft hf.highRight hf.highSum hf.targetSum
    hd.sourceLow hd.sourceHigh hd.lowFirst hd.highFirst hd.highLast
  have ht := PeriodicCapGluing.target_join f.targetLeft f.targetRight ZA ZB
    p.targetFirst 0 hf.targetSum hd.targetFirst
  have he : frameWindow FL A++(frameWindow FR B).tail=WL++WR.tail :=
    hj.symm.trans (h.2.2.1.trans ht.symm)
  have hl : (frameWindow FL A).length=WL.length := by
    change (frameWindow (PeriodicCapGluing.leftFrame f p.hi p.lowFirst
      p.highFirst p.targetFirst) A).length=
      ((PeriodicCapGluing.leftFrame f p.hi p.lowFirst p.highFirst p.targetFirst).targetLeft++
      ZA++(PeriodicCapGluing.leftFrame f p.hi p.lowFirst p.highFirst p.targetFirst).targetRight).length
    rw [existingActualInterfaceLeftWindowLength f A p.hi p.lowFirst
      p.highFirst p.targetFirst hf.highLeft hf.highRight hf.highSum hf.targetSum,
      existingActualInterfaceLeftTargetLength f ZA p.hi p.lowFirst
      p.highFirst p.targetFirst hf.highLeft hf.highRight hf.highSum hf.targetSum,hd.width]
  exact ⟨List.append_inj_left he hl,List.append_inj_right he hl⟩

/-- Two equal actual interfaces remove an interior block in the original
complete edge, including both exterior guards and the real moving crop. -/
theorem accept_delete_equal_actual_interfaces
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (hf : Shape f) (A M B ZA ZM ZB : List Nat) (p : Interface)
    (hnear : CutData f A (M++B) ZA (ZM++ZB) p)
    (hfar : CutData f (A++M) B (ZA++ZM) ZB p)
    (h : Accept f (A++(M++B)) (ZA++(ZM++ZB))) :
    Accept f (A++B) (ZA++ZB) := by
  have hn := retained_window_parts f hf A (M++B) ZA (ZM++ZB) p hnear h
  have hfull : Accept f ((A++M)++B) ((ZA++ZM)++ZB) := by
    simpa only [List.append_assoc] using h
  have hfr := retained_window_parts f hf (A++M) B (ZA++ZM) ZB p hfar hfull
  have nnew := PeriodicCapGluing.normalizations_join A B f.lowIn f.highIn
    p.lo p.hi hnear.sourceLow hfar.sourceHigh
  have nnear := PeriodicCapGluing.normalizations_join A (M++B) f.lowIn f.highIn
    p.lo p.hi hnear.sourceLow hnear.sourceHigh
  have nfar := PeriodicCapGluing.normalizations_join (A++M) B f.lowIn f.highIn
    p.lo p.hi hfar.sourceLow hfar.sourceHigh
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact h.1 x (List.mem_append_left (M++B) hx)
    · exact h.1 x (List.mem_append_right A (List.mem_append_right M hx))
  · have hp := h.2.1
    rw [nnear.2.2.2] at hp
    simpa only [nnew.2.2.2] using hp
  · rw [PeriodicCapGluing.frameWindow_join f A B
      p.lo p.hi p.lowFirst p.highFirst p.highLast p.targetFirst 0
      hf.highLeft hf.highRight hf.highSum hf.targetSum
      hnear.sourceLow hfar.sourceHigh hfar.lowFirst hfar.highFirst hnear.highLast,
      hn.1,hfr.2]
    exact PeriodicCapGluing.target_join f.targetLeft f.targetRight ZA ZB
      p.targetFirst 0 hf.targetSum hfar.targetFirst
  · have hs := hfull.2.2.2
    rw [nfar.2.2.1] at hs
    simpa only [nnew.2.2.1] using hs

/-- A fixed spatial cut into the free cap, with its true modular target. -/
def rowInterface (period : Nat) (R : Nat → List Nat) (t i : Nat) : Interface :=
  canonicalInterface (rightFrameAt t) (word t++(R t).take i) ((R t).drop i)
    ((R ((t+1)%period)).drop i)

private theorem word_length_eight (t : Nat) : (word t).length=8 := by
  have hw : wordAt 0 t=word t := by
    simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
      using wordAt_time 0 t
  simpa only [hw] using wordAt_length 0 t

/-- Width is derived from the original accepted edges. -/
theorem returning_width (period : Nat) (R : Nat → List Nat)
    (h : EightBulkMass.ReturningRightCaps period R) :
    ∀ t, t<period → (R t).length=(R 0).length := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
      intro ht
      have hprev : t<period := by omega
      have hw := EightBulkSmallCaps.accepted_cap_length_all t
        (R t) (R ((t+1)%period)) (h t hprev)
      rw [Nat.mod_eq_of_lt ht] at hw
      exact hw.trans (ih hprev)

/-- Every genuine interior cut has a bounded interface. No recurrence or
root-only inference is used to produce the fields at other times. -/
theorem actual_cut_data (period : Nat) (R : Nat → List Nat) (hp : 0<period)
    (h : EightBulkMass.ReturningRightCaps period R)
    (t i : Nat) (ht : t<period) (hi : i<(R 0).length) :
    CutData (rightFrameAt t) (word t++(R t).take i) ((R t).drop i)
      (word (next t)++(R ((t+1)%period)).take i) ((R ((t+1)%period)).drop i)
      (rowInterface period R t i) ∧ InterfaceBound (rowInterface period R t i) := by
  let n := (t+1)%period
  have hn : n<period := Nat.mod_lt _ hp
  have hwt := returning_width period R h t ht
  have hwn := returning_width period R h n hn
  have hiT : i<(R t).length := by omega
  have hiN : i<(R n).length := by omega
  have hA : word t++(R t).take i≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_append,word_length_eight,List.length_nil] at hl
    omega
  have hB : (R t).drop i≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_drop,List.length_nil] at hl
    omega
  have hZB : (R n).drop i≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_drop,List.length_nil] at hl
    omega
  have hw : (word t++(R t).take i).length=
      (word (next t)++(R n).take i).length := by
    simp only [List.length_append,word_length_eight,List.length_take]
    omega
  have hd := canonical_data (rightFrameAt t)
    (word t++(R t).take i) ((R t).drop i)
    (word (next t)++(R n).take i) ((R n).drop i) hA hB hZB hw
  have hb : bounded ((word t++(R t).take i)++(R t).drop i) := by
    simpa only [List.append_assoc,List.take_append_drop] using (h t ht).1
  have hz : bounded ((R n).drop i) := by
    intro x hx
    exact (h n hn).1 x (List.mem_append_right (word n) (List.mem_of_mem_drop hx))
  exact ⟨hd,canonical_bound (rightFrameAt t) (existingActualInterfaceShape t)
    _ _ _ _ _ hd hb hz⟩

private theorem split_interval (L : List Nat) (i j : Nat) (hij : i≤j) :
    L.take j=L.take i++(L.drop i).take (j-i) ∧
    L.drop i=(L.drop i).take (j-i)++L.drop j := by
  have he : i+(j-i)=j := by omega
  constructor
  · simpa only [he] using (List.take_add (l:=L) (i:=i) (j:=j-i))
  · have hh := List.take_append_drop (j-i) (L.drop i)
    simpa only [List.drop_drop,he] using hh.symm

/-- Actual equality at every edge, including the closing edge, is enough
to remove the same spatial interval from the original returned family.
The cut positions lie in the free cap; both original exterior pieces stay. -/
theorem returning_erase_equal_actual_interfaces
    (period : Nat) (R : Nat → List Nat) (hp : 0<period)
    (h : EightBulkMass.ReturningRightCaps period R)
    (i j : Nat) (hij : i<j) (hj : j<(R 0).length)
    (heq : ∀ t, t<period → rowInterface period R t i=rowInterface period R t j) :
    EightBulkMass.ReturningRightCaps period
      (fun t => (R t).take i++(R t).drop j) ∧
      ((R 0).take i++(R 0).drop j).length<(R 0).length := by
  let M : Nat → List Nat := fun t => ((R t).drop i).take (j-i)
  have hsplit : ∀ t, (R t).take j=(R t).take i++M t ∧
      (R t).drop i=M t++(R t).drop j :=
    fun t => split_interval (R t) i j (by omega)
  have hrows : ∀ t, R t=(R t).take i++(M t++(R t).drop j) := by
    intro t
    rw [←(hsplit t).2]
    exact (List.take_append_drop i (R t)).symm
  have hret : EightBulkMass.ReturningRightCaps period
      (fun t => (R t).take i++(R t).drop j) := by
    intro t ht
    let n := (t+1)%period
    let p := rowInterface period R t i
    have hnear0 := (actual_cut_data period R hp h t i ht (by omega)).1
    have hfar0 := (actual_cut_data period R hp h t j ht hj).1
    have he := heq t ht
    have hnear : CutData (rightFrameAt t)
        (word t++(R t).take i) (M t++(R t).drop j)
        (word (next t)++(R n).take i) (M n++(R n).drop j) p := by
      change CutData (rightFrameAt t) (word t++(R t).take i) ((R t).drop i)
        (word (next t)++(R n).take i) ((R n).drop i) p at hnear0
      rw [(hsplit t).2,(hsplit n).2] at hnear0
      exact hnear0
    have hfar : CutData (rightFrameAt t)
        ((word t++(R t).take i)++M t) ((R t).drop j)
        ((word (next t)++(R n).take i)++M n) ((R n).drop j) p := by
      have hh : CutData (rightFrameAt t) (word t++(R t).take j) ((R t).drop j)
          (word (next t)++(R n).take j) ((R n).drop j) p := by
        change CutData (rightFrameAt t) (word t++(R t).take j) ((R t).drop j)
          (word (next t)++(R n).take j) ((R n).drop j)
          (rowInterface period R t i)
        rw [he]
        exact hfar0
      simpa only [(hsplit t).1,(hsplit n).1,List.append_assoc] using hh
    have hfull : Accept (rightFrameAt t)
        ((word t++(R t).take i)++(M t++(R t).drop j))
        ((word (next t)++(R n).take i)++(M n++(R n).drop j)) := by
      have hs : word t++R t=
          (word t++(R t).take i)++(M t++(R t).drop j) := by
        simpa only [List.append_assoc] using
          congrArg (fun L : List Nat => word t++L) (hrows t)
      have hz : word (next t)++R n=
          (word (next t)++(R n).take i)++(M n++(R n).drop j) := by
        simpa only [List.append_assoc] using
          congrArg (fun L : List Nat => word (next t)++L) (hrows n)
      rw [←hs,←hz]
      exact h t ht
    have hs := accept_delete_equal_actual_interfaces (rightFrameAt t)
      (existingActualInterfaceShape t)
      (word t++(R t).take i) (M t) ((R t).drop j)
      (word (next t)++(R n).take i) (M n) ((R n).drop j)
      p hnear hfar hfull
    simpa only [List.append_assoc] using hs
  refine ⟨hret,?_⟩
  simp only [List.length_append,List.length_take,List.length_drop]
  omega

#print axioms accept_delete_equal_actual_interfaces
#print axioms returning_width
#print axioms actual_cut_data
#print axioms returning_erase_equal_actual_interfaces
end NeutralNineCap.EightBulkActualInterfaceSplice
