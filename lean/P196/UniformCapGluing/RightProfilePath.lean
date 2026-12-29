import P196.UniformCapGluing.RightPeriodSplit

/-! Source only, uncompiled.
A spatial path retains complete coefficient/carry profiles at all 228 clocks.
Its local edges retain both horizontal carry recurrences and the exact physical
output alignment. Its terminal predicate retains the original high inlet,
exit-selected pads, suffix guard, and the closing clock. No path is asserted
to exist, and no relaxed-prefix or solver evidence is used. -/
namespace N76RightProfilePath
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing

set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

abbrev Clock := Fin 228

structure Cell where
  coefficient : Nat
  forward : Nat
  reverse : Nat
  deriving DecidableEq, Repr

abbrev Profile := Clock → Cell

def nextClock (t : Clock) : Clock :=
  ⟨(t.val+1)%228,Nat.mod_lt _ (by decide)⟩

private def physical (t : Clock) : CapFrame := tableFrame (t.val%76)

private def shifted (t : Clock) : Prop := (physical t).highLeft0.length=1
private def moving (t : Clock) : Prop := (physical t).targetLeft.length=1

private instance shifted_decidable (t : Clock) : Decidable (shifted t) := by
  unfold shifted
  infer_instance

private instance moving_decidable (t : Clock) : Decidable (moving t) := by
  unfold moving
  infer_instance

/-- The forty-symbol legal domain, with all three decoded fields retained. -/
def Legal (P : Profile) : Prop :=
  ∀ t,(P t).coefficient≤18 ∧ (P t).forward≤1 ∧ (P t).reverse≤1 ∧
    ((P t).coefficient+(P t).forward)/10=(P t).forward

def symbol (P : Profile) (t : Clock) : Nat :=
  2*((P t).coefficient+(P t).forward)+(P t).reverse

def bulk (rotation : Nat) : Profile := fun t =>
  ⟨sixValue rotation t.val,sixCarry rotation t.val,sixCarry rotation t.val⟩

private def loValue (t : Clock) (l : Nat) : Nat :=
  (if l=0 then (physical t).lowHead0 else (physical t).lowHead1).headD 0

private def hiValue (t : Clock) (l : Nat) : Nat :=
  (if l=0 then (physical t).highRight0 else (physical t).highRight1).headD 0

private def suffixOK (t : Clock) (l : Nat) : Prop :=
  (if l=0 then (physical t).suffix0 else (physical t).suffix1)=true

def outputCell (t : Clock) (P Q : Profile) : Nat :=
  ((Q t).coefficient+(P t).forward)%10+
    if shifted t then ((P t).coefficient+(P t).reverse)%10
    else ((Q t).coefficient+(Q t).reverse)%10

def terminalValue (t : Clock) (P : Profile) : Nat :=
  loValue t (P t).forward+
    if shifted t then ((P t).coefficient+(P t).reverse)%10
    else hiValue t (P t).forward

/-- A moving target uses the predecessor column at the next clock.
The clock index is modulo 228, including the original 227-to-zero edge. -/
def Step (P Q : Profile) : Prop :=
  Legal Q ∧ ∀ t,
    (Q t).forward=((Q t).coefficient+(P t).forward)/10 ∧
    (P t).reverse=((Q t).coefficient+(Q t).reverse)/10 ∧
    outputCell t P Q=
      if moving t then (P (nextClock t)).coefficient
      else (Q (nextClock t)).coefficient

/-- A terminal vertex retains the actual physical end, not an omitted tail. -/
def Terminal (P : Profile) : Prop :=
  ∀ t,(P t).reverse=(physical t).highIn ∧ suffixOK t (P t).forward ∧
    terminalValue t P=
      if moving t then (P (nextClock t)).coefficient
      else (physical t).targetRight.headD 0

def Walk : Profile → List Profile → Prop
  | P,[] => Terminal P
  | P,Q::A => Step P Q ∧ Walk Q A

/-- The first vertex is the second uniform collar cell. -/
def AcceptingPath (rotation : Nat) (P : Profile) (A : List Profile) : Prop :=
  Legal (bulk rotation) ∧
    (∀ t,(P t).coefficient=sixValue rotation t.val) ∧
    Step (bulk rotation) P ∧ Walk P A

def rows (A : List Profile) (t : Nat) : List Nat :=
  A.map (fun P => (P ⟨t%228,Nat.mod_lt _ (by decide)⟩).coefficient)

private def atRow (A : List Profile) (t : Clock) : List Nat :=
  A.map (fun P => (P t).coefficient)

private def lastProfile : Profile → List Profile → Profile
  | P,[] => P
  | _,Q::A => lastProfile Q A

private def Coherent : Profile → List Profile → Prop
  | _,[] => True
  | P,Q::A =>
      (∀ t,(Q t).forward=((Q t).coefficient+(P t).forward)/10 ∧
        (P t).reverse=((Q t).coefficient+(Q t).reverse)/10) ∧
      Coherent Q A

private def rawSum (t : Clock) : Profile → List Profile → List Nat
  | P,[] => [terminalValue t P]
  | P,Q::A => outputCell t P Q::rawSum t Q A

private theorem reverse_exit_cons (a : Nat) (A : List Nat) (h : Nat) :
    exitCarry (a::A).reverse h=(a+exitCarry A.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem reverse_digits_cons (a : Nat) (A : List Nat) (h : Nat) :
    (digits (a::A).reverse h).reverse =
      (a+exitCarry A.reverse h)%10 :: (digits A.reverse h).reverse := by
  simp only [List.reverse_cons,digits_append,List.reverse_append,digits,
    List.reverse_nil,List.nil_append,List.append_nil,List.singleton_append]

private theorem window_aligned_cons (a : Nat) (A : List Nat)
    (l h : Nat) (L R : List Nat) :
    window (a::A) l h L [] R =
      ((a+l)%10+(a+exitCarry A.reverse h)%10) ::
        window A ((a+l)/10) h L [] R := by
  simp only [window,digits,reverse_digits_cons,List.cons_append,
    List.nil_append,List.zipWith_cons_cons]

private theorem window_shifted_cons (a : Nat) (A : List Nat)
    (l h b : Nat) (L R : List Nat) :
    window (a::A) l h L [b] R =
      ((a+l)%10+b) ::
        window A ((a+l)/10) h L [(a+exitCarry A.reverse h)%10] R := by
  simp only [window,digits,reverse_digits_cons,List.cons_append,
    List.nil_append,List.zipWith_cons_cons]

private theorem carry_bound (rotation t : Nat) : sixCarry rotation t≤1 := by
  have hu := six_bound rotation t
  dsimp only [sixCarry]
  omega

private theorem singleton_of_length (A : List Nat) (h : A.length=1) :
    A=[A.headD 0] := by
  cases A with
  | nil => simp at h
  | cons a A =>
    have hz : A.length=0 := by
      simp only [List.length_cons] at h
      omega
    have he : A=[] := List.length_eq_zero_iff.mp hz
    subst A
    rfl

private theorem physical_pads (t : Clock) (l d v : Nat) :
    (if l=0 then (physical t).lowHead0 else (physical t).lowHead1)=[loValue t l] ∧
    (if l=0 then (physical t).highRight0 else (physical t).highRight1)=
      (if shifted t then [] else [hiValue t l]) ∧
    List.replicate (physical t).highLeft0.length d=
      (if shifted t then [d] else []) ∧
    List.replicate (physical t).targetLeft.length v=
      (if moving t then [v] else []) ∧
    (physical t).targetRight=
      (if moving t then [] else [(physical t).targetRight.headD 0]) := by
  have hs := table_shape (t.val%76) (Nat.mod_lt _ (by decide))
  change Shape (physical t) at hs
  have hlo : (if l=0 then (physical t).lowHead0 else
      (physical t).lowHead1).length=1 := by
    split
    · exact hs.lowHead0
    · exact hs.lowHead1
  have hhi : (if l=0 then (physical t).highRight0 else
      (physical t).highRight1).length=(physical t).highRight0.length := by
    split
    · rfl
    · exact hs.highRight
  refine ⟨singleton_of_length _ hlo,?_,?_,?_,?_⟩
  · by_cases hh : shifted t
    · have he : (if l=0 then (physical t).highRight0 else
          (physical t).highRight1)=[] := by
        apply List.length_eq_zero_iff.mp
        have hsum := hs.highSum
        dsimp only [shifted] at hh
        omega
      simpa only [if_pos hh] using he
    · have he : (if l=0 then (physical t).highRight0 else
          (physical t).highRight1).length=1 := by
        have hsum := hs.highSum
        dsimp only [shifted] at hh
        omega
      simpa only [if_neg hh] using singleton_of_length _ he
  · by_cases hh : shifted t
    · have hn : (physical t).highLeft0.length=1 := hh
      simp only [hn,if_pos hh,List.replicate_succ,List.replicate_zero]
    · have hn : (physical t).highLeft0.length=0 := by
        have hsum := hs.highSum
        dsimp only [shifted] at hh
        omega
      simp only [hn,if_neg hh,List.replicate_zero]
  · by_cases hm : moving t
    · have hn : (physical t).targetLeft.length=1 := hm
      simp only [hn,if_pos hm,List.replicate_succ,List.replicate_zero]
    · have hn : (physical t).targetLeft.length=0 := by
        have hsum := hs.targetSum
        dsimp only [moving] at hm
        omega
      simp only [hn,if_neg hm,List.replicate_zero]
  · by_cases hm : moving t
    · have hn : (physical t).targetRight.length=0 := by
        have hsum := hs.targetSum
        dsimp only [moving] at hm
        omega
      simpa only [if_pos hm] using List.length_eq_zero_iff.mp hn
    · have hn : (physical t).targetRight.length=1 := by
        have hsum := hs.targetSum
        dsimp only [moving] at hm
        omega
      simpa only [if_neg hm] using singleton_of_length _ hn

/-- The triple is recovered exactly from its forty-symbol code. -/
theorem symbol_exact (P : Profile) (h : Legal P) (t : Clock) :
    symbol P t<40 ∧
      (P t).forward=symbol P t/20 ∧
      (P t).coefficient=symbol P t/2-symbol P t/20 ∧
      (P t).reverse=symbol P t%2 := by
  obtain ⟨ha,hl,hh,hf⟩ := h t
  dsimp only [symbol]
  omega

private theorem walk_coherent (P : Profile) (A : List Profile) (h : Walk P A) :
    Coherent P A := by
  induction A generalizing P with
  | nil => trivial
  | cons Q A ih =>
    refine ⟨fun t => ⟨(h.1.2 t).1,(h.1.2 t).2.1⟩,ih Q h.2⟩

private theorem walk_terminal (P : Profile) (A : List Profile) (h : Walk P A) :
    Terminal (lastProfile P A) := by
  induction A generalizing P with
  | nil => exact h
  | cons Q A ih => exact ih Q h.2

private theorem coherent_low (P : Profile) (A : List Profile)
    (hc : Coherent P A) (t : Clock) :
    exitCarry (atRow A t) (P t).forward=(lastProfile P A t).forward := by
  induction A generalizing P with
  | nil => rfl
  | cons Q A ih =>
    change exitCarry (atRow A t)
      (((Q t).coefficient+(P t).forward)/10)=_
    rw [←(hc.1 t).1]
    exact ih Q hc.2

private theorem coherent_high (P : Profile) (A : List Profile)
    (hc : Coherent P A)
    (hh : ∀ t,(lastProfile P A t).reverse=(physical t).highIn) (t : Clock) :
    exitCarry (atRow A t).reverse (physical t).highIn=(P t).reverse := by
  induction A generalizing P with
  | nil => exact (hh t).symm
  | cons Q A ih =>
    change exitCarry ((Q t).coefficient::atRow A t).reverse _=_
    rw [reverse_exit_cons,ih Q hc.2 hh]
    exact (hc.1 t).2.symm

private theorem tail_window (P : Profile) (A : List Profile)
    (hc : Coherent P A)
    (hh : ∀ t,(lastProfile P A t).reverse=(physical t).highIn) (t : Clock) :
    window (atRow A t) (P t).forward (physical t).highIn
      [loValue t (lastProfile P A t).forward]
      (if shifted t then [((P t).coefficient+(P t).reverse)%10] else [])
      (if shifted t then [] else [hiValue t (lastProfile P A t).forward]) =
        rawSum t P A := by
  induction A generalizing P with
  | nil =>
    by_cases hs : shifted t <;>
      simp only [atRow,List.map_nil,lastProfile,rawSum,terminalValue,window,
        digits,List.reverse_nil,List.nil_append,hs,
        List.zipWith_cons_cons,List.zipWith_nil_left] <;> rfl
  | cons Q A ih =>
    have eh := coherent_high Q A hc.2 hh t
    have el := (hc.1 t).1
    change window ((Q t).coefficient::atRow A t) (P t).forward _
      [loValue t (lastProfile Q A t).forward]
      (if shifted t then [((P t).coefficient+(P t).reverse)%10] else [])
      (if shifted t then [] else [hiValue t (lastProfile Q A t).forward])=_
    by_cases hs : shifted t
    · simp only [if_pos hs]
      rw [window_shifted_cons,eh,←el]
      have tail := ih Q hc.2 hh
      simp only [if_pos hs] at tail
      rw [tail]
      simp only [rawSum,outputCell,if_pos hs]
    · simp only [if_neg hs]
      rw [window_aligned_cons,eh,←el]
      have tail := ih Q hc.2 hh
      simp only [if_neg hs] at tail
      rw [tail]
      simp only [rawSum,outputCell,if_neg hs]

private theorem raw_target (P : Profile) (A : List Profile) (h : Walk P A)
    (t : Clock) :
    rawSum t P A=
      if moving t then atRow (P::A) (nextClock t)
      else atRow A (nextClock t)++[(physical t).targetRight.headD 0] := by
  induction A generalizing P with
  | nil =>
    have he := (h t).2.2
    by_cases hm : moving t
    · simpa only [rawSum,atRow,List.map_nil,List.map_cons,List.nil_append,
        if_pos hm] using congrArg (fun a : Nat => [a]) he
    · simpa only [rawSum,atRow,List.map_nil,List.map_cons,List.nil_append,
        if_neg hm] using congrArg (fun a : Nat => [a]) he
  | cons Q A ih =>
    have he := (h.1.2 t).2.2
    have tail := ih Q h.2
    by_cases hm : moving t
    · simp only [if_pos hm] at he tail ⊢
      change outputCell t P Q::rawSum t Q A=_
      rw [he,tail]
      rfl
    · simp only [if_neg hm] at he tail ⊢
      change outputCell t P Q::rawSum t Q A=_
      rw [he,tail]
      rfl

private theorem bulk_legal (rotation : Nat) : Legal (bulk rotation) := by
  intro t
  exact ⟨six_bound rotation t.val,carry_bound rotation t.val,
    carry_bound rotation t.val,
    six_reset rotation t.val (sixCarry rotation t.val) (carry_bound rotation t.val)⟩

private theorem rows_clock (A : List Profile) (t : Clock) :
    rows A t.val=atRow A t := by
  simp only [rows,Nat.mod_eq_of_lt t.isLt]
  rfl

private theorem physical_forward (rotation : Nat) (A : List Profile)
    (hc : Coherent (bulk rotation) A) (t : Clock) :
    exitCarry (sixValue rotation t.val::atRow A t) (sixCarry rotation t.val)=
      (lastProfile (bulk rotation) A t).forward := by
  have reset := six_reset rotation t.val (sixCarry rotation t.val)
    (carry_bound rotation t.val)
  change exitCarry (atRow A t)
    ((sixValue rotation t.val+sixCarry rotation t.val)/10)=_
  rw [reset]
  exact coherent_low (bulk rotation) A hc t

/-- Reused window cons algebra is applied to a complete source, including
its terminal pad. No source-length case is dropped. -/
private theorem physical_window (rotation : Nat) (A : List Profile)
    (hc : Coherent (bulk rotation) A)
    (hh : ∀ t,(lastProfile (bulk rotation) A t).reverse=(physical t).highIn)
    (t : Clock) :
    frameWindow
      (rightFrame (physical t) (sixCarry rotation t.val) (sixDigit rotation t.val)
        (sixValue rotation (nextClock t).val))
      (sixValue rotation t.val::atRow A t)=
        sixValue rotation (nextClock t).val::rawSum t (bulk rotation) A := by
  let u := sixValue rotation t.val
  let c := sixCarry rotation t.val
  let d := sixDigit rotation t.val
  let v := sixValue rotation (nextClock t).val
  have reset : (u+c)/10=c := six_reset rotation t.val c (carry_bound rotation t.val)
  have hd : (u+c)%10=d := rfl
  have hv : v=d+d := six_next228 rotation t.val
  have el := physical_forward rotation A hc t
  have eh := coherent_high (bulk rotation) A hc hh t
  change exitCarry (atRow A t).reverse (physical t).highIn=c at eh
  have pads := physical_pads t (lastProfile (bulk rotation) A t).forward
    (sixDigit rotation t.val) (sixValue rotation (nextClock t).val)
  have tail := tail_window (bulk rotation) A hc hh t
  change window (atRow A t) c (physical t).highIn
    [loValue t (lastProfile (bulk rotation) A t).forward]
    (if shifted t then [(u+c)%10] else [])
    (if shifted t then [] else [hiValue t (lastProfile (bulk rotation) A t).forward])=
      rawSum t (bulk rotation) A at tail
  simp only [frameWindow,rightFrame,ite_self]
  simp only [el,pads.1,pads.2.1,pads.2.2.1]
  by_cases hs : shifted t
  · simp only [if_pos hs] at tail ⊢
    rw [window_shifted_cons,eh,reset,hd]
    rw [hd] at tail
    rw [tail]
    exact congrArg (fun a : Nat => a::rawSum t (bulk rotation) A) hv.symm
  · simp only [if_neg hs] at tail ⊢
    rw [window_aligned_cons,eh,reset,hd,tail]
    exact congrArg (fun a : Nat => a::rawSum t (bulk rotation) A) hv.symm

private theorem walk_legal (P : Profile) (A : List Profile) (h : Walk P A) :
    ∀ Q∈A,Legal Q := by
  induction A generalizing P with
  | nil => intro Q hq; cases hq
  | cons Q A ih =>
    intro B hb
    rcases List.mem_cons.mp hb with he|he
    · subst B
      exact h.1.1
    · exact ih Q h.2 B he

/-- A supplied local path constructs a genuine complete Right228 cap.
Its length is unrestricted, including the empty cap case. -/
theorem right228_of_accepting_path
    (rotation : Nat) (P : Profile) (A : List Profile)
    (h : AcceptingPath rotation P A) :
    Right228 (rows A) rotation := by
  have hw : Walk (bulk rotation) (P::A) := ⟨h.2.2.1,h.2.2.2⟩
  have hc := walk_coherent (bulk rotation) (P::A) hw
  have he := walk_terminal (bulk rotation) (P::A) hw
  have hh : ∀ t,(lastProfile (bulk rotation) (P::A) t).reverse=
      (physical t).highIn := fun t => (he t).1
  intro n hn
  let t : Clock := ⟨n,hn⟩
  let u := sixValue rotation t.val
  let c := sixCarry rotation t.val
  let d := sixDigit rotation t.val
  let v := sixValue rotation (nextClock t).val
  have sourceEq : u::atRow (P::A) t=u::u::atRow A t := by
    simp only [atRow,List.map_cons,h.2.1 t]
    rfl
  have targetEq : atRow (P::A) (nextClock t)=v::atRow A (nextClock t) := by
    simp only [atRow,List.map_cons,h.2.1 (nextClock t)]
    rfl
  have er := rows_clock A t
  have en := rows_clock A (nextClock t)
  change Accept (rightFrame (physical t) c d v)
    ([u,u]++rows A t.val) ([v,v]++rows A (nextClock t).val)
  rw [er,en]
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl|rfl)|hx
    · exact six_bound rotation t.val
    · exact six_bound rotation t.val
    · obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hx
      exact (walk_legal P A h.2.2.2 Q hQ t).1
  · simp only [rightFrame,ite_self]
  · have out := physical_window rotation (P::A) hc hh t
    rw [sourceEq,raw_target (bulk rotation) (P::A) hw t] at out
    have pads := physical_pads t 0 d v
    change frameWindow _ (u::u::atRow A t)=
      List.replicate (physical t).targetLeft.length v++
        ([v,v]++atRow A (nextClock t))++(physical t).targetRight
    rw [pads.2.2.2.1,pads.2.2.2.2]
    by_cases hm : moving t
    · simp only [if_pos hm,List.append_nil] at out ⊢
      change frameWindow _ (u::u::atRow A t)=v::v::v::atRow A (nextClock t)
      rw [out]
      change v::v::atRow (P::A) (nextClock t)=_
      rw [targetEq]
    · simp only [if_neg hm] at out ⊢
      change frameWindow _ (u::u::atRow A t)=
        v::v::(atRow A (nextClock t)++[(physical t).targetRight.headD 0])
      rw [out,targetEq]
      rfl
  · have el := physical_forward rotation (P::A) hc t
    rw [sourceEq] at el
    change (if exitCarry (u::u::atRow A t) c=0 then
      (physical t).suffix0 else (physical t).suffix1)=true
    rw [el]
    exact (he t).2.1


private theorem walk_of_raw
    (P : Profile) (A : List Profile)
    (hl : ∀ Q∈A,Legal Q) (hc : Coherent P A)
    (hh : ∀ t,(lastProfile P A t).reverse=(physical t).highIn)
    (hs : ∀ t,suffixOK t (lastProfile P A t).forward)
    (ho : ∀ t,rawSum t P A=
      if moving t then atRow (P::A) (nextClock t)
      else atRow A (nextClock t)++[(physical t).targetRight.headD 0]) :
    Walk P A := by
  induction A generalizing P with
  | nil =>
    intro t
    refine ⟨hh t,hs t,?_⟩
    have eq := ho t
    by_cases hm : moving t
    · simp only [if_pos hm] at eq ⊢
      exact congrArg (fun L : List Nat => L.headD 0) eq
    · simp only [if_neg hm] at eq ⊢
      exact congrArg (fun L : List Nat => L.headD 0) eq
  | cons Q A ih =>
    have tail : ∀ t,rawSum t Q A=
        if moving t then atRow (Q::A) (nextClock t)
        else atRow A (nextClock t)++[(physical t).targetRight.headD 0] := by
      intro t
      have eq := ho t
      by_cases hm : moving t
      · simp only [if_pos hm] at eq ⊢
        exact (List.cons.inj eq).2
      · simp only [if_neg hm] at eq ⊢
        exact (List.cons.inj eq).2
    refine ⟨⟨hl Q (by simp),?_⟩,
      ih Q (fun B hb => hl B (by simp [hb])) hc.2 hh hs tail⟩
    intro t
    refine ⟨(hc.1 t).1,(hc.1 t).2,?_⟩
    have eq := ho t
    by_cases hm : moving t
    · simp only [if_pos hm] at eq ⊢
      exact congrArg (fun L : List Nat => L.headD 0) eq
    · simp only [if_neg hm] at eq ⊢
      exact congrArg (fun L : List Nat => L.headD 0) eq

private def decorate : List Nat → Nat → Nat → List Cell
  | [],_,_ => []
  | a::A,l,h =>
      ⟨a,(a+l)/10,exitCarry A.reverse h⟩::decorate A ((a+l)/10) h

private def cellCoherent : Cell → List Cell → Prop
  | _,[] => True
  | P,Q::A =>
      (Q.forward=(Q.coefficient+P.forward)/10 ∧
        P.reverse=(Q.coefficient+Q.reverse)/10) ∧ cellCoherent Q A

private def lastCell : Cell → List Cell → Cell
  | P,[] => P
  | _,Q::A => lastCell Q A

private theorem decorate_length (Q : List Nat) (l h : Nat) :
    (decorate Q l h).length=Q.length := by
  induction Q generalizing l with
  | nil => rfl
  | cons a Q ih =>
    simp only [decorate,List.length_cons,ih]

private theorem decorate_coefficients (Q : List Nat) (l h : Nat) :
    (decorate Q l h).map Cell.coefficient=Q := by
  induction Q generalizing l with
  | nil => rfl
  | cons a Q ih =>
    simp only [decorate,List.map_cons,ih]

private theorem decorate_coherent (P : Cell) (Q : List Nat) (h : Nat)
    (hp : P.reverse=exitCarry Q.reverse h) :
    cellCoherent P (decorate Q P.forward h) := by
  induction Q generalizing P with
  | nil => trivial
  | cons a Q ih =>
    refine ⟨⟨rfl,?_⟩,ih ⟨a,(a+P.forward)/10,exitCarry Q.reverse h⟩ rfl⟩
    exact hp.trans (reverse_exit_cons a Q h)

private theorem decorate_high_end (P : Cell) (Q : List Nat) (h : Nat)
    (hp : P.reverse=exitCarry Q.reverse h) :
    (lastCell P (decorate Q P.forward h)).reverse=h := by
  induction Q generalizing P with
  | nil => exact hp
  | cons a Q ih =>
    exact ih ⟨a,(a+P.forward)/10,exitCarry Q.reverse h⟩ rfl

private theorem decorate_legal (Q : List Nat) (l h : Nat)
    (hq : bounded Q) (hl : l≤1) (hh : h≤1) :
    ∀ C∈decorate Q l h,
      C.coefficient≤18 ∧ C.forward≤1 ∧ C.reverse≤1 ∧
        (C.coefficient+C.forward)/10=C.forward := by
  induction Q generalizing l with
  | nil => intro C hc; cases hc
  | cons a Q ih =>
    have ha := hq a (by simp)
    have htail : bounded Q := fun x hx => hq x (by simp [hx])
    have hf : (a+l)/10≤1 := by omega
    have hr : exitCarry Q.reverse h≤1 :=
      exit_bound _ _ hh (by simpa only [bounded,List.mem_reverse] using htail)
    intro C hc
    rcases List.mem_cons.mp hc with he|he
    · subst C
      exact ⟨ha,hf,hr,by dsimp only; omega⟩
    · exact ih ((a+l)/10) htail hf C he

private def collect (F : Clock → List Cell) : Nat → List Profile
  | 0 => []
  | n+1 => (fun t => (F t).headD ⟨0,0,0⟩)::
      collect (fun t => (F t).tail) n

private theorem collect_at (F : Clock → List Cell) (n : Nat) (t : Clock)
    (hn : (F t).length=n) :
    (collect F n).map (fun P => P t)=F t := by
  induction n generalizing F with
  | zero =>
    have he : F t=[] := List.length_eq_zero_iff.mp hn
    simp only [collect,List.map_nil,he]
  | succ n ih =>
    cases he : F t with
    | nil => simp only [he,List.length_nil] at hn; omega
    | cons C A =>
      have ha : A.length=n := by
        simp only [he,List.length_cons] at hn
        omega
      have ht : ((fun s => (F s).tail) t).length=n := by
        change (F t).tail.length=n
        rw [he]
        exact ha
      have rec := ih (fun s => (F s).tail) ht
      change (F t).headD ⟨0,0,0⟩::
        (collect (fun s => (F s).tail) n).map (fun P => P t)=C::A
      rw [rec]
      exact congrArg (fun V : List Cell => V.headD ⟨0,0,0⟩::V.tail) he

private theorem coherent_of_cells (P : Profile) (A : List Profile)
    (h : ∀ t,cellCoherent (P t) (A.map (fun Q => Q t))) :
    Coherent P A := by
  induction A generalizing P with
  | nil => trivial
  | cons Q A ih =>
    exact ⟨fun t => (h t).1,ih Q (fun t => (h t).2)⟩

private theorem last_at (P : Profile) (A : List Profile) (t : Clock) :
    lastCell (P t) (A.map (fun Q => Q t))=lastProfile P A t := by
  induction A generalizing P with
  | nil => rfl
  | cons Q A ih => exact ih Q

private theorem row_bound (R : Nat → List Nat) (rotation t : Nat)
    (h : Right228 R rotation) (ht : t<228) : bounded (R t) := by
  intro x hx
  exact (h t ht).1 x (List.mem_append.mpr (Or.inr hx))

private theorem right_shape (f : CapFrame) (c d v : Nat)
    (hf : Shape f) (hc : c≤1) : Shape (rightFrame f c d v) where
  lowIn := hc
  highIn := hf.highIn
  lowHead0 := hf.lowHead0
  lowHead1 := hf.lowHead1
  highLeft := rfl
  highRight := hf.highRight
  highSum := by
    simpa only [rightFrame,List.length_replicate] using hf.highSum
  targetSum := by
    simpa only [rightFrame,List.length_replicate] using hf.targetSum

private theorem accepted_length (f : CapFrame) (Q Z : List Nat)
    (hf : Shape f) (h : Accept f Q Z) : Z.length=Q.length := by
  have hh := selected_hi_length f Q hf
  have he := selected_end_length f Q hf
  have hl := selected_lo_length f Q hf
  have hs := hf.highSum
  have ht := hf.targetSum
  have eq := congrArg List.length h.2.2.1
  rw [frameWindow_operands] at eq
  simp only [List.length_zipWith,lowOperand,highOperand,List.length_append,
    List.length_reverse,digits_length] at eq
  rw [hh,he,hl] at eq
  omega

private theorem common_width (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) : ∀ t,t<228→(R t).length=(R 0).length := by
  have edge : ∀ t,t<228→(R ((t+1)%228)).length=(R t).length := by
    intro t ht
    have eq := accepted_length
      (rightFrame (tableFrame (t%76)) (sixCarry rotation t)
        (sixDigit rotation t) (sixValue rotation ((t+1)%228)))
      ([sixValue rotation t,sixValue rotation t]++R t)
      ([sixValue rotation ((t+1)%228),sixValue rotation ((t+1)%228)]++
        R ((t+1)%228))
      (right_shape _ _ _ _ (table_shape _ (Nat.mod_lt _ (by decide)))
        (carry_bound rotation t)) (h t ht)
    simp only [List.length_append,List.length_cons,List.length_nil] at eq
    omega
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have he := edge t (by omega)
    rw [Nat.mod_eq_of_lt ht] at he
    exact he.trans (ih (by omega))

/-- Every actual cap yields a boundary-complete path of its actual cut
profiles. The profiles are reconstructed from the original normalizations. -/
theorem accepting_path_of_right228
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation) :
    ∃ P : Profile,∃ A : List Profile,AcceptingPath rotation P A ∧
      A.length=(R 0).length ∧ ∀ t,t<228→rows A t=R t := by
  let n := (R 0).length
  let F : Clock → List Cell := fun t =>
    decorate (sixValue rotation t.val::R t.val) (sixCarry rotation t.val)
      (physical t).highIn
  let P : Profile := fun t => (F t).headD ⟨0,0,0⟩
  let A : List Profile := collect (fun t => (F t).tail) n
  have hlen : ∀ t,(F t).length=n+1 := by
    intro t
    change (decorate (_::R t.val) _ _).length=n+1
    rw [decorate_length]
    simp only [List.length_cons,common_width R rotation h t.val t.isLt,n]
  have heq : ∀ t,(P::A).map (fun Q => Q t)=F t := by
    intro t
    exact collect_at F (n+1) t (hlen t)
  have hinitial : ∀ t,(P t).coefficient=sixValue rotation t.val := by
    intro t
    rfl
  have hrows : ∀ t,atRow A t=R t.val := by
    intro t
    have eq := congrArg (List.map Cell.coefficient) (heq t)
    rw [show F t=decorate (sixValue rotation t.val::R t.val)
      (sixCarry rotation t.val) (physical t).highIn from rfl,
      decorate_coefficients] at eq
    simp only [List.map_map,Function.comp_def,List.map_cons] at eq
    change (P t).coefficient::atRow A t=sixValue rotation t.val::R t.val at eq
    rw [hinitial t] at eq
    exact (List.cons.inj eq).2
  have hentry : ∀ t,(bulk rotation t).reverse=
      exitCarry (sixValue rotation t.val::R t.val).reverse (physical t).highIn := by
    intro t
    have hr : exitCarry (R t.val).reverse (physical t).highIn≤1 :=
      exit_bound _ _ (table_shape _ (Nat.mod_lt _ (by decide))).highIn
        (by simpa only [bounded,List.mem_reverse] using
          row_bound R rotation t.val h t.isLt)
    rw [reverse_exit_cons]
    exact (six_reset rotation t.val _ hr).symm
  have hc : Coherent (bulk rotation) (P::A) := by
    apply coherent_of_cells
    intro t
    rw [heq t]
    exact decorate_coherent (bulk rotation t)
      (sixValue rotation t.val::R t.val) (physical t).highIn (hentry t)
  have hh : ∀ t,(lastProfile (bulk rotation) (P::A) t).reverse=
      (physical t).highIn := by
    intro t
    rw [←last_at,heq t]
    exact decorate_high_end (bulk rotation t)
      (sixValue rotation t.val::R t.val) (physical t).highIn (hentry t)
  have hl : ∀ Q∈P::A,Legal Q := by
    intro Q hQ t
    have hm : Q t∈F t := by
      rw [←heq t]
      exact List.mem_map.mpr ⟨Q,hQ,rfl⟩
    apply decorate_legal (sixValue rotation t.val::R t.val)
      (sixCarry rotation t.val) (physical t).highIn ?_
      (carry_bound rotation t.val)
      (table_shape _ (Nat.mod_lt _ (by decide))).highIn (Q t) hm
    intro a ha
    rcases List.mem_cons.mp ha with he|he
    · subst a
      exact six_bound rotation t.val
    · exact row_bound R rotation t.val h t.isLt a he
  have hs : ∀ t,suffixOK t (lastProfile (bulk rotation) (P::A) t).forward := by
    intro t
    have actual := (h t.val t.isLt).2.2.2
    have low := physical_forward rotation (P::A) hc t
    have sourceEq : sixValue rotation t.val::atRow (P::A) t=
        [sixValue rotation t.val,sixValue rotation t.val]++R t.val := by
      change _::(P t).coefficient::atRow A t=_
      rw [hinitial t,hrows t]
      rfl
    rw [sourceEq] at low
    change (if exitCarry ([sixValue rotation t.val,sixValue rotation t.val]++
      R t.val) (sixCarry rotation t.val)=0 then (physical t).suffix0
      else (physical t).suffix1)=true at actual
    rw [low] at actual
    exact actual
  have ho : ∀ t,rawSum t (bulk rotation) (P::A)=
      if moving t then atRow (bulk rotation::P::A) (nextClock t)
      else atRow (P::A) (nextClock t)++[(physical t).targetRight.headD 0] := by
    intro t
    let u := sixValue rotation t.val
    let c := sixCarry rotation t.val
    let d := sixDigit rotation t.val
    let v := sixValue rotation (nextClock t).val
    have actual := (h t.val t.isLt).2.2.1
    have out := physical_window rotation (P::A) hc hh t
    have sourceEq : u::atRow (P::A) t=[u,u]++R t.val := by
      change u::(P t).coefficient::atRow A t=_
      rw [hinitial t,hrows t]
      rfl
    rw [sourceEq] at out
    change frameWindow (rightFrame (physical t) c d v) ([u,u]++R t.val)=
      List.replicate (physical t).targetLeft.length v++
        ([v,v]++R (nextClock t).val)++(physical t).targetRight at actual
    rw [out,←hrows (nextClock t)] at actual
    have pads := physical_pads t 0 d v
    rw [pads.2.2.2.1,pads.2.2.2.2] at actual
    by_cases hm : moving t
    · simp only [if_pos hm,List.append_nil] at actual ⊢
      have eq := (List.cons.inj actual).2
      change rawSum t (bulk rotation) (P::A)=
        v::(P (nextClock t)).coefficient::atRow A (nextClock t)
      rw [hinitial (nextClock t)]
      exact eq
    · simp only [if_neg hm] at actual ⊢
      have eq := (List.cons.inj actual).2
      change rawSum t (bulk rotation) (P::A)=
        (P (nextClock t)).coefficient::
          (atRow A (nextClock t)++[(physical t).targetRight.headD 0])
      rw [hinitial (nextClock t)]
      exact eq
  have hw := walk_of_raw (bulk rotation) (P::A) hl hc hh hs ho
  refine ⟨P,A,⟨bulk_legal rotation,hinitial,hw.1,hw.2⟩,?_,?_⟩
  · have eq := congrArg List.length (hrows (0 : Clock))
    simp only [atRow,List.length_map] at eq
    exact eq
  · intro t ht
    have eq := hrows (⟨t,ht⟩ : Clock)
    rw [←rows_clock] at eq
    exact eq

private theorem coherent_append (P : Profile) (A B : List Profile)
    (hc : Coherent P (A++B)) :
    Coherent P A ∧ Coherent (lastProfile P A) B := by
  induction A generalizing P with
  | nil => exact ⟨True.intro,hc⟩
  | cons Q A ih =>
    have tail := ih Q hc.2
    exact ⟨⟨hc.1,tail.1⟩,tail.2⟩

private theorem last_append (P : Profile) (A B : List Profile) :
    lastProfile P (A++B)=lastProfile (lastProfile P A) B := by
  induction A generalizing P with
  | nil => rfl
  | cons Q A ih => exact ih Q

/-- Every carry stored in a supplied path is an actual normalization exit.
The decomposition may select any collar or cap column. -/
theorem accepting_path_actual_carries
    (rotation : Nat) (P : Profile) (A B C : List Profile) (Q : Profile)
    (h : AcceptingPath rotation P A) (he : P::A=B++Q::C) (t : Clock) :
    (Q t).forward=exitCarry ((B++[Q]).map (fun U => (U t).coefficient))
      (sixCarry rotation t.val) ∧
    (Q t).reverse=exitCarry (C.map (fun U => (U t).coefficient)).reverse
      (tableFrame (t.val%76)).highIn := by
  have hw : Walk (bulk rotation) (P::A) := ⟨h.2.2.1,h.2.2.2⟩
  have hc := walk_coherent (bulk rotation) (P::A) hw
  have hh := walk_terminal (bulk rotation) (P::A) hw
  have hfactor : P::A=(B++[Q])++C := by
    simpa only [List.append_assoc,List.singleton_append] using he
  rw [hfactor] at hc hh
  have split := coherent_append (bulk rotation) (B++[Q]) C hc
  have hlast : lastProfile (bulk rotation) (B++[Q])=Q := by
    rw [last_append]
    rfl
  rw [hlast] at split
  have hhigh : ∀ s,(lastProfile Q C s).reverse=(physical s).highIn := by
    rw [last_append,hlast] at hh
    exact fun s => (hh s).1
  have low := coherent_low (bulk rotation) (B++[Q]) split.1 t
  rw [hlast] at low
  exact ⟨low.symm,(coherent_high Q C split.2 hhigh t).symm⟩

/-- Exact reachability formulation, with no presumed accepting path. -/
theorem right228_exists_iff_accepting_path (rotation : Nat) :
    (∃ R : Nat → List Nat,Right228 R rotation) ↔
      ∃ P : Profile,∃ A : List Profile,AcceptingPath rotation P A := by
  constructor
  · rintro ⟨R,h⟩
    obtain ⟨P,A,ha,_hlen,_hrows⟩ := accepting_path_of_right228 R rotation h
    exact ⟨P,A,ha⟩
  · rintro ⟨P,A,h⟩
    exact ⟨rows A,right228_of_accepting_path rotation P A h⟩

def Marked (A : List Profile) : Prop :=
  ∃ P∈A,(P (0 : Clock)).coefficient≠(P (114 : Clock)).coefficient

private theorem map_eq_iff (A : List Profile) (f g : Profile → Nat) :
    A.map f=A.map g ↔ ∀ P∈A,f P=g P := by
  induction A with
  | nil => simp
  | cons P A ih =>
    constructor
    · intro he Q hq
      rcases List.mem_cons.mp hq with eq|eq
      · subst Q
        exact (List.cons.inj he).1
      · exact ih.mp (List.cons.inj he).2 Q eq
    · intro he
      have hp := he P (by simp)
      have ht := ih.mpr (fun Q hq => he Q (by simp [hq]))
      change f P::A.map f=g P::A.map g
      rw [hp,ht]

private theorem marked_iff (A : List Profile) :
    Marked A ↔ rows A 0≠rows A 114 := by
  classical
  change Marked A ↔ atRow A (0 : Clock)≠atRow A (114 : Clock)
  constructor
  · rintro ⟨P,hP,hne⟩ he
    exact hne ((map_eq_iff A _ _).mp he P hP)
  · intro hne
    apply Classical.byContradiction
    intro none
    apply hne
    apply (map_eq_iff A _ _).mpr
    intro P hP
    by_cases he : (P (0 : Clock)).coefficient=(P (114 : Clock)).coefficient
    · exact he
    · exact False.elim (none ⟨P,hP,he⟩)

/-- A non-114 cap is exactly a boundary-complete path that visits a column
whose coefficients differ at the two half-period roots. -/
theorem right228_non114_exists_iff_marked_path (rotation : Nat) :
    (∃ R : Nat → List Nat,Right228 R rotation ∧ R 0≠R 114) ↔
      ∃ P : Profile,∃ A : List Profile,
        AcceptingPath rotation P A ∧ Marked A := by
  constructor
  · rintro ⟨R,h,hn⟩
    obtain ⟨P,A,ha,_hlen,hr⟩ := accepting_path_of_right228 R rotation h
    refine ⟨P,A,ha,(marked_iff A).mpr ?_⟩
    rw [hr 0 (by decide),hr 114 (by decide)]
    exact hn
  · rintro ⟨P,A,ha,hm⟩
    exact ⟨rows A,right228_of_accepting_path rotation P A ha,(marked_iff A).mp hm⟩

/-- The remaining obstruction is stated explicitly, not discharged here. -/
theorem right228_halves_of_no_marked_path (rotation : Nat)
    (hno : ¬∃ P : Profile,∃ A : List Profile,
      AcceptingPath rotation P A ∧ Marked A)
    (R : Nat → List Nat) (h : Right228 R rotation) :
    Right114 R rotation ∧ ∀ t,t<114→R t=R (t+114) := by
  have eq : R 0=R 114 := by
    apply Classical.byContradiction
    intro hn
    exact hno ((right228_non114_exists_iff_marked_path rotation).mp ⟨R,h,hn⟩)
  exact ⟨right114_of_middle_eq R rotation h eq,
    right228_halves_of_root_eq R rotation h eq⟩

#print axioms symbol_exact
#print axioms right228_of_accepting_path
#print axioms accepting_path_of_right228
#print axioms accepting_path_actual_carries
#print axioms right228_exists_iff_accepting_path
#print axioms right228_non114_exists_iff_marked_path
#print axioms right228_halves_of_no_marked_path
end N76RightProfilePath
