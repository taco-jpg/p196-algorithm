import CompactSpatialTwoLayerMeeting
import W20Spatial.Inverse
import Lean.PrivateName

/-! An executable four-state cyclic meeting operator for prescribed full
Time240 profiles. The sixty groups are phases2/3/0/1. One inner state
contains its two odd bits. The recovered middle profile uses one state;
the outer test reads that state and the next one, including59→0.
The dynamic program retains witnesses and checks the closing edge.
No choice is canonicalized and no satisfying donor input is assumed. -/
namespace Rec0Rotation.CompactSpatialMeetingCycle
open W20Spatial
open Rec0Rotation.CompactSpatialIncomingTransfer
open Rec0Rotation.CompactSpatialIncomingGroups
open Rec0Rotation.CompactSpatialTwoLayerMeeting
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

macro "cycleFour" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.four_cases))
macro "cycleGroupAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.group_at))
macro "cycleAtRecover" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.at_recover))
macro "cyclePhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.at_phase))
macro "cycleParity" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.at_parity))
macro "cycleAfterPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.after_phase))
macro "cycleTick0" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.tick_zero))
macro "cycleTick1" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.tick_one))
macro "cycleTick2" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.tick_two))
macro "cycleTick3" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.tick_three))
macro "cycleColumnAgree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.column_agree))
macro "cycleNextAgree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.next_column_agree))
macro "cycleProfileAgree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.profile_agree))
macro "cycleArithmeticAgree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.arithmetic_agree))
macro "cyclePair3" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.pair3_pack))
macro "cyclePair1" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingGroups
    `Rec0Rotation.CompactSpatialIncomingGroups.pair1_pack))

abbrev State := Fin 4
abbrev Word := CompactSpatialIncomingGroups.Group → State
abbrev Trace := Fin 61 → State

def nextGroup (b : CompactSpatialIncomingGroups.Group) :
    CompactSpatialIncomingGroups.Group := ⟨(b.val+1)%60,by omega⟩

def stateOdd (e : State) (i : Time) : Fin 2 :=
  if i.val%4=3 then pairOdd3 e else pairOdd1 e

def oddWord (W : Word) (i : Time) : Fin 2 := stateOdd (W (groupOf i)) i

def middle (p q : Profile) (W : Word) : Profile :=
  predecessorProfile q (oddWord W) (recoveredLow p q (oddWord W))

/-- A local two-state patch. Values outside these two groups are irrelevant. -/
def patchWord (b : CompactSpatialIncomingGroups.Group) (e f : State) : Word :=
  fun c => if c=b then e else if c=nextGroup b then f else 0

private theorem next_ne (b : CompactSpatialIncomingGroups.Group) : nextGroup b≠b := by
  intro h
  have hv:=congrArg Fin.val h
  have hb:=b.isLt
  dsimp [nextGroup] at hv
  omega

private theorem after_next (b : CompactSpatialIncomingGroups.Group) :
    afterTime b=atTime (nextGroup b) 0 := by
  apply Fin.ext
  have hb:=b.isLt
  dsimp [afterTime,atTime,nextGroup]
  omega

private theorem patch_here (b : CompactSpatialIncomingGroups.Group) (e f : State) :
    patchWord b e f b=e := by simp [patchWord]

private theorem patch_next (b : CompactSpatialIncomingGroups.Group) (e f : State) :
    patchWord b e f (nextGroup b)=f := by simp [patchWord,next_ne]

private theorem odd_agree (W V : Word) (b : CompactSpatialIncomingGroups.Group)
    (h : W b=V b) :
    oddWord W (atTime b 1)=oddWord V (atTime b 1) ∧
    oddWord W (atTime b 3)=oddWord V (atTime b 3) := by
  constructor <;> simp only [oddWord,cycleGroupAt,h]

private theorem recovered_agree (p q : Profile) (O P : Time → Fin 2)
    (b : CompactSpatialIncomingGroups.Group)
    (h3 : O (atTime b 1)=P (atTime b 1))
    (h1 : O (atTime b 3)=P (atTime b 3)) :
    recoveredLow p q O (atTime b 0)=recoveredLow p q P (atTime b 0) ∧
    recoveredLow p q O (atTime b 2)=recoveredLow p q P (atTime b 2) := by
  have hx0:=cycleColumnAgree q O P b h3 h1 (0 : Fin 4)
  have hx1:=cycleColumnAgree q O P b h3 h1 (1 : Fin 4)
  have hx2:=cycleColumnAgree q O P b h3 h1 (2 : Fin 4)
  constructor
  · simp [recoveredLow,recoveredLowValue,growingNumerator,beforeDeleting,
      middleHigh,predecessorLow,cyclePhase,cycleParity,cycleTick0,cycleTick1,
      hx0,hx1,hx2]
  · simp [recoveredLow,recoveredLowValue,cyclePhase]

/-- Exact one-group support of the actual middle profile and inner column. -/
theorem middle_group_support (p q : Profile) (W V : Word)
    (b : CompactSpatialIncomingGroups.Group) (h : W b=V b) (r : Fin 4) :
    middle p q W (atTime b r)=middle p q V (atTime b r) ∧
    predecessorColumn q (oddWord W) (atTime b r)=
      predecessorColumn q (oddWord V) (atTime b r) := by
  rcases odd_agree W V b h with ⟨h3,h1⟩
  rcases recovered_agree p q (oddWord W) (oddWord V) b h3 h1 with ⟨h2,h0⟩
  exact ⟨cycleProfileAgree q (oddWord W) (recoveredLow p q (oddWord W))
    (oddWord V) (recoveredLow p q (oddWord V)) b h3 h1 h2 h0 r,
    cycleColumnAgree q (oddWord W) (oddWord V) b h3 h1 r⟩

private theorem inner_arithmetic_support (p q : Profile) (W V : Word)
    (b : CompactSpatialIncomingGroups.Group) (h : W b=V b) (r : Fin 4) :
    ArithmeticAt q (oddWord W) (recoveredLow p q (oddWord W)) (atTime b r) ↔
      ArithmeticAt q (oddWord V) (recoveredLow p q (oddWord V)) (atTime b r) := by
  rcases odd_agree W V b h with ⟨h3,h1⟩
  rcases recovered_agree p q (oddWord W) (oddWord V) b h3 h1 with ⟨h2,h0⟩
  exact cycleArithmeticAgree q (oddWord W) (recoveredLow p q (oddWord W))
    (oddWord V) (recoveredLow p q (oddWord V)) b h3 h1 h2 h0 r

private theorem target_column_support (q r : Profile) (O : Time → Fin 2)
    (b : CompactSpatialIncomingGroups.Group)
    (h : ∀ s : Fin 4, q (atTime b s)=r (atTime b s))
    (ha : q (afterTime b)=r (afterTime b)) (s : Fin 4) :
    predecessorColumn q O (atTime b s)=predecessorColumn r O (atTime b s) := by
  have h0:=h 0
  have h1:=h 1
  have h2:=h 2
  have h3:=h 3
  rcases cycleFour s with rfl | rfl | rfl | rfl
  all_goals
    simp [predecessorColumn,cyclePhase,cycleTick0,cycleTick1,cycleTick2,
      cycleTick3,h0,h1,h2,h3,ha]

private theorem target_next_support (q r : Profile) (O : Time → Fin 2)
    (b : CompactSpatialIncomingGroups.Group)
    (h : ∀ s : Fin 4, q (atTime b s)=r (atTime b s))
    (ha : q (afterTime b)=r (afterTime b)) (s : Fin 4) :
    predecessorColumn q O (tick (atTime b s))=
      predecessorColumn r O (tick (atTime b s)) := by
  rcases cycleFour s with rfl | rfl | rfl | rfl
  · simpa only [cycleTick0] using target_column_support q r O b h ha 1
  · simpa only [cycleTick1] using target_column_support q r O b h ha 2
  · simpa only [cycleTick2] using target_column_support q r O b h ha 3
  · simp only [cycleTick3,predecessorColumn,cycleAfterPhase,ha]

private theorem target_profile_support (q r : Profile) (O M : Time → Fin 2)
    (b : CompactSpatialIncomingGroups.Group)
    (h : ∀ s : Fin 4, q (atTime b s)=r (atTime b s))
    (ha : q (afterTime b)=r (afterTime b)) (s : Fin 4) :
    predecessorProfile q O M (atTime b s)=predecessorProfile r O M (atTime b s) := by
  have hx:=target_column_support q r O b h ha s
  have hy:=target_next_support q r O b h ha s
  simp only [predecessorProfile,predecessorLow,hx,hy,h s]

private theorem target_arithmetic_support (q r : Profile) (O M : Time → Fin 2)
    (b : CompactSpatialIncomingGroups.Group)
    (h : ∀ s : Fin 4, q (atTime b s)=r (atTime b s))
    (ha : q (afterTime b)=r (afterTime b)) (s : Fin 4) :
    ArithmeticAt q O M (atTime b s) ↔ ArithmeticAt r O M (atTime b s) := by
  have hx:=target_column_support q r O b h ha s
  have hy:=target_next_support q r O b h ha s
  simp only [ArithmeticAt,predecessorLow,hx,hy,h s]

private theorem target_matches_support (p q r : Profile)
    (b : CompactSpatialIncomingGroups.Group)
    (h : ∀ s : Fin 4, q (atTime b s)=r (atTime b s))
    (ha : q (afterTime b)=r (afterTime b)) (c : Choice) :
    GroupMatches p q b c ↔ GroupMatches p r b c := by
  constructor
  · rintro ⟨hc,hp⟩
    refine ⟨fun s => (target_arithmetic_support q r (localOdd c) (localLow c)
      b h ha s).mp (hc s),?_⟩
    intro s
    exact (hp s).trans (target_profile_support q r (localOdd c) (localLow c)
      b h ha s)
  · rintro ⟨hc,hp⟩
    refine ⟨fun s => (target_arithmetic_support q r (localOdd c) (localLow c)
      b h ha s).mpr (hc s),?_⟩
    intro s
    exact (hp s).trans (target_profile_support q r (localOdd c) (localLow c)
      b h ha s).symm

def Residual (p q : Profile) (hp : ∀ i, (p i).lo≤1)
    (W : Word) (b : CompactSpatialIncomingGroups.Group) : Prop :=
  (∀ s : Fin 4,
    ArithmeticAt q (oddWord W) (recoveredLow p q (oddWord W)) (atTime b s)) ∧
  ∃ e : OddChoice, GroupMatches p (middle p q W) b (prescribedChoice p hp b e)

/-- The outer residual reads precisely the current and next inner states. -/
theorem residual_support (p q : Profile) (hp : ∀ i, (p i).lo≤1)
    (W V : Word) (b : CompactSpatialIncomingGroups.Group)
    (h : W b=V b) (hn : W (nextGroup b)=V (nextGroup b)) :
    Residual p q hp W b ↔ Residual p q hp V b := by
  have hm (s : Fin 4) := (middle_group_support p q W V b h s).1
  have ha : middle p q W (afterTime b)=middle p q V (afterTime b) := by
    rw [after_next]
    exact (middle_group_support p q W V (nextGroup b) hn 0).1
  constructor
  · rintro ⟨hc,e,he⟩
    exact ⟨fun s => (inner_arithmetic_support p q W V b h s).mp (hc s),
      e,(target_matches_support p (middle p q W) (middle p q V) b hm ha
        (prescribedChoice p hp b e)).mp he⟩
  · rintro ⟨hc,e,he⟩
    exact ⟨fun s => (inner_arithmetic_support p q W V b h s).mpr (hc s),
      e,(target_matches_support p (middle p q W) (middle p q V) b hm ha
        (prescribedChoice p hp b e)).mpr he⟩

def allFour (f : State → Bool) : Bool := (f 0 && f 1) && (f 2 && f 3)
def anyFour (f : State → Bool) : Bool := (f 0 || f 1) || (f 2 || f 3)

private theorem allFour_true (f : State → Bool) :
    allFour f=true ↔ ∀ s : State, f s=true := by
  simp only [allFour,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h0,h1⟩,⟨h2,h3⟩⟩ s
    rcases cycleFour s with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨⟨h 0,h 1⟩,⟨h 2,h 3⟩⟩

private theorem anyFour_true (f : State → Bool) :
    anyFour f=true ↔ ∃ s : State, f s=true := by
  simp only [anyFour,Bool.or_eq_true]
  constructor
  · rintro ((h | h) | (h | h))
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨s,h⟩
    rcases cycleFour s with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- Explicit Boolean tests keep each decidability instance small. -/
def arithmeticB (q : Profile) (O M : Time → Fin 2) (i : Time) : Bool :=
  let x:=predecessorColumn q O i
  let y:=predecessorColumn q O (tick i)
  let l:=predecessorLow q O M i
  decide (x≤18 ∧ (x+l)/10=(q i).lo) &&
  if i.val%2=0 then
    if i.val%4=0 then decide ((q i).delay≤y ∧ y≤(q i).delay+9)
    else decide ((q i).delay≤9 ∧ (x+l)%10≤y ∧ y≤(x+l)%10+9)
  else
    decide ((q i).delay=0) &&
    if (O i).val=1 then decide (y=9 ∧ (q i).lo≠(q i).hi)
    else decide ((q i).hi≤y+20*(q i).lo ∧ (x+(q i).hi)/10=(q i).lo)

private theorem arithmeticB_true (q : Profile) (O M : Time → Fin 2) (i : Time) :
    arithmeticB q O M i=true ↔ ArithmeticAt q O M i := by
  by_cases he : i.val%2=0
  · by_cases hm : i.val%4=0
    · simp [arithmeticB,ArithmeticAt,he,hm,and_assoc]
    · simp [arithmeticB,ArithmeticAt,he,hm,and_assoc]
  · by_cases ho : (O i).val=1
    · simp [arithmeticB,ArithmeticAt,he,ho,and_assoc]
    · simp [arithmeticB,ArithmeticAt,he,ho,and_assoc]

def matchesB (p q : Profile) (b : CompactSpatialIncomingGroups.Group)
    (c : Choice) : Bool :=
  allFour (fun s => arithmeticB q (localOdd c) (localLow c) (atTime b s)) &&
  allFour (fun s => decide
    (p (atTime b s)=predecessorProfile q (localOdd c) (localLow c) (atTime b s)))

private theorem matchesB_true (p q : Profile)
    (b : CompactSpatialIncomingGroups.Group) (c : Choice) :
    matchesB p q b c=true ↔ GroupMatches p q b c := by
  simp only [matchesB,Bool.and_eq_true,allFour_true,arithmeticB_true,decide_eq_true_eq,
    GroupMatches,GroupCompatible]

def meetingEdge (p q : Profile) (hp : ∀ i, (p i).lo≤1)
    (b : CompactSpatialIncomingGroups.Group) (e f : State) : Bool :=
  let W:=patchWord b e f
  allFour (fun s => arithmeticB q (oddWord W)
    (recoveredLow p q (oddWord W)) (atTime b s)) &&
  anyFour (fun a => matchesB p (middle p q W) b (prescribedChoice p hp b a))

private theorem edge_local (p q : Profile) (hp : ∀ i, (p i).lo≤1)
    (b : CompactSpatialIncomingGroups.Group) (e f : State) :
    meetingEdge p q hp b e f=true ↔ Residual p q hp (patchWord b e f) b := by
  simp only [meetingEdge,Bool.and_eq_true,allFour_true,anyFour_true,
    arithmeticB_true,matchesB_true,Residual]

private theorem edge_global (p q : Profile) (hp : ∀ i, (p i).lo≤1)
    (W : Word) (b : CompactSpatialIncomingGroups.Group) :
    meetingEdge p q hp b (W b) (W (nextGroup b))=true ↔ Residual p q hp W b := by
  exact (edge_local p q hp b (W b) (W (nextGroup b))).trans
    (residual_support p q hp (patchWord b (W b) (W (nextGroup b))) W b
      (patch_here b _ _) (patch_next b _ _))

abbrev EdgeTable := CompactSpatialIncomingGroups.Group → State → State → Bool

def Cycle (E : EdgeTable) (W : Word) : Prop :=
  ∀ b : CompactSpatialIncomingGroups.Group, E b (W b) (W (nextGroup b))=true

private theorem residual_all (p q : Profile) (hp : ∀ i, (p i).lo≤1) (W : Word) :
    (∀ b, Residual p q hp W b) ↔
      CarryCompatible q (oddWord W) (recoveredLow p q (oddWord W)) ∧
      ∀ b : CompactSpatialIncomingGroups.Group, ∃ e : OddChoice,
        GroupMatches p (middle p q W) b (prescribedChoice p hp b e) := by
  constructor
  · intro h
    refine ⟨?_,fun b => (h b).2⟩
    intro i
    change ArithmeticAt q (oddWord W) (recoveredLow p q (oddWord W)) i
    simpa only [cycleAtRecover] using (h (groupOf i)).1 (positionOf i)
  · rintro ⟨hc,ho⟩ b
    exact ⟨fun s => hc (atTime b s),ho b⟩

/-- The table is exactly the original two-layer problem, without low pruning. -/
theorem cycle_meeting_iff (p q : Profile) (hp : ∀ i, (p i).lo≤1)
    (hq : ∀ i, (q i).hi≤1) (W : Word) :
    Cycle (meetingEdge p q hp) W ↔
      ∃ M : Time → Fin 2, ∃ x : Column,
        CarryCompatible q (oddWord W) M ∧
        Link p x (predecessorProfile q (oddWord W) M) := by
  constructor
  · intro h
    apply (two_layer_meeting_iff p q (oddWord W) hp hq).mpr
    exact (residual_all p q hp W).mp (fun b => (edge_global p q hp W b).mp (h b))
  · intro h
    have hr := (residual_all p q hp W).mpr
      ((two_layer_meeting_iff p q (oddWord W) hp hq).mp h)
    exact fun b => (edge_global p q hp W b).mpr (hr b)

structure Four (α : Type) where
  zero : α
  one : α
  two : α
  three : α

def tabulate {α : Type} (f : State → α) : Four α := ⟨f 0,f 1,f 2,f 3⟩

def readFour {α : Type} (v : Four α) (s : State) : α :=
  match s.val with
  | 0 => v.zero
  | 1 => v.one
  | 2 => v.two
  | _ => v.three

private theorem read_tabulate {α : Type} (f : State → α) (s : State) :
    readFour (tabulate f) s=f s := by
  rcases cycleFour s with rfl | rfl | rfl | rfl
  all_goals rfl

def firstSome {α : Type} (a b : Option α) : Option α :=
  match a with
  | some v => some v
  | none => b

def pickFour {α : Type} (f : State → Option α) : Option α :=
  firstSome (f 0) (firstSome (f 1) (firstSome (f 2) (f 3)))

private theorem first_sound {α : Type} (a b : Option α) (v : α)
    (h : firstSome a b=some v) : a=some v ∨ b=some v := by
  cases ha : a with
  | none => exact Or.inr (by simpa [firstSome,ha] using h)
  | some w => exact Or.inl (by simpa [firstSome,ha] using h)

private theorem first_complete {α : Type} (a b : Option α)
    (h : (∃ v, a=some v) ∨ (∃ v, b=some v)) :
    ∃ v, firstSome a b=some v := by
  rcases h with ⟨v,hv⟩ | ⟨v,hv⟩
  · exact ⟨v,by simp [firstSome,hv]⟩
  · cases ha : a with
    | none => exact ⟨v,by simp [firstSome,ha,hv]⟩
    | some w => exact ⟨w,by simp [firstSome,ha]⟩

private theorem pick_sound {α : Type} (f : State → Option α) (v : α)
    (h : pickFour f=some v) : ∃ s : State, f s=some v := by
  rcases first_sound (f 0) _ v h with h0 | h1
  · exact ⟨0,h0⟩
  · rcases first_sound (f 1) _ v h1 with h1 | h2
    · exact ⟨1,h1⟩
    · rcases first_sound (f 2) (f 3) v h2 with h2 | h3
      · exact ⟨2,h2⟩
      · exact ⟨3,h3⟩

private theorem pick_complete {α : Type} (f : State → Option α) (s : State)
    (v : α) (h : f s=some v) : ∃ w, pickFour f=some w := by
  rcases cycleFour s with rfl | rfl | rfl | rfl
  · exact first_complete _ _ (Or.inl ⟨v,h⟩)
  · exact first_complete _ _ (Or.inr (first_complete _ _ (Or.inl ⟨v,h⟩)))
  · exact first_complete _ _ (Or.inr (first_complete _ _
      (Or.inr (first_complete _ _ (Or.inl ⟨v,h⟩)))))
  · exact first_complete _ _ (Or.inr (first_complete _ _
      (Or.inr (first_complete _ _ (Or.inr ⟨v,h⟩)))))

def groupIndex (n : Nat) : CompactSpatialIncomingGroups.Group := ⟨n%60,by omega⟩

def writeTrace (w : Trace) (n : Nat) (t : State) : Trace :=
  fun i => if i.val=n then t else w i

def initial (s : State) : Four (Option Trace) :=
  tabulate (fun t => if t=s then some (fun _ => s) else none)

def advance (E : EdgeTable) (n : Nat) (old : Four (Option Trace)) :
    Four (Option Trace) :=
  tabulate (fun t => pickFour (fun a =>
    match readFour old a with
    | none => none
    | some w => if E (groupIndex n) a t then some (writeTrace w (n+1) t) else none))

/-- The recursive call returns the entire shared four-entry frontier. -/
def sweep (E : EdgeTable) (s : State) : Nat → Four (Option Trace)
  | 0 => initial s
  | n+1 => advance E n (sweep E s n)

/-- All four starts are tried; the endpoint must equal its SAME start. -/
def searchTrace (E : EdgeTable) : Option Trace :=
  pickFour (fun s => readFour (sweep E s 60) s)

def traceWord (w : Trace) : Word :=
  fun b => w ⟨b.val,by have hb:=b.isLt; omega⟩

def Prefix (E : EdgeTable) (s : State) (n : Nat) (t : State) (w : Trace) : Prop :=
  w 0=s ∧ (∀ i : Fin 61, i.val=n → w i=t) ∧
  ∀ b : CompactSpatialIncomingGroups.Group, b.val<n →
    E b (w ⟨b.val,by have hb:=b.isLt; omega⟩)
      (w ⟨b.val+1,by have hb:=b.isLt; omega⟩)=true

private theorem prefix_zero (E : EdgeTable) (s : State) :
    Prefix E s 0 s (fun _ => s) := by
  exact ⟨rfl,fun _ _ => rfl,fun _ h => False.elim (by omega)⟩

private theorem prefix_extend (E : EdgeTable) (s a t : State) (n : Nat)
    (w : Trace) (hn : n<60) (h : Prefix E s n a w)
    (he : E (groupIndex n) a t=true) :
    Prefix E s (n+1) t (writeTrace w (n+1) t) := by
  refine ⟨?_,?_,?_⟩
  · simpa [writeTrace] using h.1
  · intro i hi
    simp [writeTrace,hi]
  · intro b hb
    by_cases hbn : b.val<n
    · have hne0 : b.val≠n+1 := by omega
      have hne1 : b.val+1≠n+1 := by omega
      simpa [writeTrace,hne0,hne1] using h.2.2 b hbn
    · have hval : b.val=n := by omega
      have hidx : b=groupIndex n := by
        apply Fin.ext
        dsimp [groupIndex]
        rw [Nat.mod_eq_of_lt hn]
        exact hval
      have hprev:=h.2.1 (⟨b.val,by have hh:=b.isLt; omega⟩ : Fin 61) hval
      have hne : b.val≠n+1 := by omega
      have hx : writeTrace w (n+1) t
          (⟨b.val,by have hh:=b.isLt; omega⟩ : Fin 61)=a := by
        simpa only [writeTrace,hne,ite_false] using hprev
      have hy : writeTrace w (n+1) t
          (⟨b.val+1,by have hh:=b.isLt; omega⟩ : Fin 61)=t := by
        simp [writeTrace,hval]
      rw [hx,hy]
      simpa only [hidx] using he

private theorem sweep_sound (E : EdgeTable) (s : State) (n : Nat)
    (t : State) (w : Trace) (hn : n≤60)
    (h : readFour (sweep E s n) t=some w) : Prefix E s n t w := by
  induction n generalizing t w with
  | zero =>
    by_cases ht : t=s
    · subst t
      have hw : (fun _ : Fin 61 => s)=w :=
        Option.some.inj (by simpa [sweep,initial,read_tabulate] using h)
      rw [← hw]
      exact prefix_zero E s
    · simp [sweep,initial,read_tabulate,ht] at h
  | succ n ih =>
    have hh : pickFour (fun a =>
        match readFour (sweep E s n) a with
        | none => none
        | some v => if E (groupIndex n) a t
          then some (writeTrace v (n+1) t) else none)=some w := by
      simpa only [sweep,advance,read_tabulate] using h
    rcases pick_sound _ w hh with ⟨a,ha⟩
    cases hv : readFour (sweep E s n) a with
    | none => simp [hv] at ha
    | some v =>
      by_cases he : E (groupIndex n) a t=true
      · have hw : writeTrace v (n+1) t=w :=
          Option.some.inj (by simpa [hv,he] using ha)
        rw [← hw]
        exact prefix_extend E s a t n v (by omega)
          (ih a v (by omega) hv) he
      · simp [hv,he] at ha

private theorem sweep_complete (E : EdgeTable) (s : State) (n : Nat)
    (t : State) (w : Trace) (hn : n≤60) (h : Prefix E s n t w) :
    ∃ v : Trace, readFour (sweep E s n) t=some v := by
  induction n generalizing t w with
  | zero =>
    have ht : t=s := (h.2.1 0 rfl).symm.trans h.1
    subst t
    exact ⟨fun _ => s,by simp [sweep,initial,read_tabulate]⟩
  | succ n ih =>
    have hnlt : n<60 := by omega
    let i0 : Fin 61 := ⟨n,by omega⟩
    let i1 : Fin 61 := ⟨n+1,by omega⟩
    let a : State := w i0
    have hpre : Prefix E s n a w := by
      refine ⟨h.1,?_,fun b hb => h.2.2 b (by omega)⟩
      intro i hi
      have hei : i=i0 := Fin.ext hi
      exact congrArg w hei
    rcases ih a w (by omega) hpre with ⟨v,hv⟩
    have hg : (groupIndex n).val=n := Nat.mod_eq_of_lt hnlt
    have he0:=h.2.2 (groupIndex n) (by rw [hg]; omega)
    have hi0 : (⟨(groupIndex n).val,by have hh:=(groupIndex n).isLt; omega⟩ : Fin 61)=i0 :=
      Fin.ext hg
    have hi1 : (⟨(groupIndex n).val+1,by have hh:=(groupIndex n).isLt; omega⟩ : Fin 61)=i1 :=
      Fin.ext (by
        change (groupIndex n).val+1=n+1
        exact congrArg (fun k : Nat => k+1) hg)
    have he : E (groupIndex n) a t=true := by
      rw [hi0,hi1,h.2.1 i1 rfl] at he0
      exact he0
    have hpick := pick_complete (fun b =>
      match readFour (sweep E s n) b with
      | none => none
      | some z => if E (groupIndex n) b t
        then some (writeTrace z (n+1) t) else none)
      a (writeTrace v (n+1) t) (by simp [hv,he])
    simpa only [sweep,advance,read_tabulate] using hpick

private theorem prefix_closed (E : EdgeTable) (s : State) (w : Trace)
    (h : Prefix E s 60 s w) : Cycle E (traceWord w) := by
  intro b
  have hb:=b.isLt
  have he:=h.2.2 b hb
  have hnext : w (⟨b.val+1,by omega⟩ : Fin 61)=traceWord w (nextGroup b) := by
    by_cases hlt : b.val<59
    · apply congrArg w
      apply Fin.ext
      dsimp [nextGroup]
      omega
    · have hlast : b.val=59 := by omega
      have hh:=h.2.1 (⟨b.val+1,by omega⟩ : Fin 61) (by
        change b.val+1=60
        omega)
      rw [hh]
      have hz : (⟨(nextGroup b).val,by have hn:=(nextGroup b).isLt; omega⟩ : Fin 61)=0 := by
        apply Fin.ext
        dsimp [nextGroup]
        omega
      simpa only [traceWord,hz] using h.1.symm
  rw [hnext] at he
  exact he

/-- Every returned trace contains the complete closing edge59→0. -/
theorem searchTrace_sound (E : EdgeTable) (w : Trace)
    (h : searchTrace E=some w) : Cycle E (traceWord w) := by
  rcases pick_sound _ w h with ⟨s,hs⟩
  exact prefix_closed E s w (sweep_sound E s 60 s w (by omega) hs)

def embedWord (W : Word) : Trace :=
  fun i => W ⟨i.val%60,by omega⟩

private theorem embed_prefix (E : EdgeTable) (W : Word) (h : Cycle E W) :
    Prefix E (W 0) 60 (W 0) (embedWord W) := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    simp [embedWord,hi]
  · intro b _
    have hb:=b.isLt
    have hfirst : (⟨b.val%60,by omega⟩ : CompactSpatialIncomingGroups.Group)=b :=
      Fin.ext (Nat.mod_eq_of_lt hb)
    simpa only [embedWord,hfirst,nextGroup] using h b

/-- Completeness of the witness-carrying four-state dynamic program. -/
theorem searchTrace_complete (E : EdgeTable) (W : Word) (h : Cycle E W) :
    ∃ w : Trace, searchTrace E=some w := by
  rcases sweep_complete E (W 0) 60 (W 0) (embedWord W) (by omega)
      (embed_prefix E W h) with ⟨v,hv⟩
  exact pick_complete (fun s => readFour (sweep E s 60) s) (W 0) v hv

-- Keep symbolic consumer proofs from evaluating the sixty-step executable search.
attribute [local irreducible] searchTrace

def observedWord (O : Time → Fin 2) : Word :=
  fun b => packOddPair (O (atTime b 1)) (O (atTime b 3))

private theorem observed_odd (O : Time → Fin 2)
    (b : CompactSpatialIncomingGroups.Group) :
    O (atTime b 1)=oddWord (observedWord O) (atTime b 1) ∧
    O (atTime b 3)=oddWord (observedWord O) (atTime b 3) := by
  have hthree : (3 : Fin 4).val=3 := rfl
  simp [oddWord,stateOdd,observedWord,cycleGroupAt,cyclePhase,
    cyclePair3,cyclePair1,hthree]

private theorem normalize_odd (q : Profile) (O M : Time → Fin 2)
    (hc : CarryCompatible q O M) :
    predecessorProfile q O M=predecessorProfile q (oddWord (observedWord O)) M ∧
    CarryCompatible q (oddWord (observedWord O)) M := by
  constructor
  · funext i
    rcases observed_odd O (groupOf i) with ⟨h3,h1⟩
    have hh:=cycleProfileAgree q O M (oddWord (observedWord O)) M
      (groupOf i) h3 h1 rfl rfl (positionOf i)
    simpa only [cycleAtRecover] using hh
  · intro i
    rcases observed_odd O (groupOf i) with ⟨h3,h1⟩
    have hh := (cycleArithmeticAgree q O M (oddWord (observedWord O)) M
      (groupOf i) h3 h1 rfl rfl (positionOf i)).mp
      (hc (atTime (groupOf i) (positionOf i)))
    simpa only [cycleAtRecover] using hh

structure Meeting where
  choices : Word
  middleProfile : Profile
  outerColumn : Column
  innerColumn : Column

def buildMeeting (p q : Profile) (W : Word) : Meeting :=
  ⟨W,middle p q W,rebuild p (middle p q W),predecessorColumn q (oddWord W)⟩

/-- This returns explicit choices, the SAME middle profile, and both columns. -/
def solveMeeting (p q : Profile) (hp : ∀ i, (p i).lo≤1) : Option Meeting :=
  match searchTrace (meetingEdge p q hp) with
  | none => none
  | some w => some (buildMeeting p q (traceWord w))

theorem solveMeeting_sound (p q : Profile) (hp : ∀ i, (p i).lo≤1)
    (hq : ∀ i, (q i).hi≤1) (m : Meeting)
    (h : solveMeeting p q hp=some m) :
    Link p m.outerColumn m.middleProfile ∧
    Link m.middleProfile m.innerColumn q ∧
    m.innerColumn=predecessorColumn q (oddWord m.choices) ∧
    m.outerColumn=rebuild p m.middleProfile ∧
    Cycle (meetingEdge p q hp) m.choices := by
  have hmatchMap (z : Option Trace) (f : Trace → Meeting) :
      (match z with
       | none => (none : Option Meeting)
       | some v => some (f v)) = z.map f := by
    cases z <;> rfl
  have hmap :
      (searchTrace (meetingEdge p q hp)).map
        (fun w : Trace => buildMeeting p q (traceWord w))=some m :=
    Eq.trans
      (hmatchMap (searchTrace (meetingEdge p q hp))
        (fun w : Trace => buildMeeting p q (traceWord w))).symm h
  rcases Option.map_eq_some'.mp hmap with ⟨w,hs,hm⟩
  have hcy:=searchTrace_sound (meetingEdge p q hp) w hs
  rcases (cycle_meeting_iff p q hp hq (traceWord w)).mp hcy with ⟨M,x,hM,hx⟩
  obtain ⟨_,_,_,ho,hi⟩:=
    recover_same_middle p q (oddWord (traceWord w)) M x hq hM hx
  have hout : Link p (rebuild p (middle p q (traceWord w)))
      (middle p q (traceWord w)) := by
    rw [rebuild_eq p (middle p q (traceWord w)) x ho]
    exact ho
  exact Eq.mp
    (congrArg
      (fun z : Meeting =>
        Link p z.outerColumn z.middleProfile ∧
        Link z.middleProfile z.innerColumn q ∧
        z.innerColumn=predecessorColumn q (oddWord z.choices) ∧
        z.outerColumn=rebuild p z.middleProfile ∧
        Cycle (meetingEdge p q hp) z.choices) hm)
    ⟨hout,hi,rfl,rfl,hcy⟩

/-- Every actual two-Link meeting is represented, with all odd choices retained. -/
theorem solveMeeting_complete (p q r : Profile) (x y : Column)
    (hp : ∀ i, (p i).lo≤1) (hq : ∀ i, (q i).hi≤1)
    (hout : Link p x r) (hin : Link r y q) :
    ∃ m : Meeting, solveMeeting p q hp=some m := by
  rcases (incoming_transfer_iff r q y hq).mp hin with ⟨O,M,hr,_,_,_,hc⟩
  have ho : Link p x (predecessorProfile q O M) := by simpa only [hr] using hout
  rcases normalize_odd q O M hc with ⟨heq,hnew⟩
  have hout' : Link p x (predecessorProfile q (oddWord (observedWord O)) M) := by
    simpa only [heq] using ho
  have hcy : Cycle (meetingEdge p q hp) (observedWord O) :=
    (cycle_meeting_iff p q hp hq (observedWord O)).mpr ⟨M,x,hnew,hout'⟩
  rcases searchTrace_complete (meetingEdge p q hp) (observedWord O) hcy with ⟨w,hw⟩
  have hresult : solveMeeting p q hp=some (buildMeeting p q (traceWord w)) :=
    congrArg
      (fun z : Option Trace =>
        match z with
        | none => (none : Option Meeting)
        | some v => some (buildMeeting p q (traceWord v))) hw
  exact ⟨buildMeeting p q (traceWord w),hresult⟩

/-- Exact success criterion for the executable full-profile meeting operator. -/
theorem solveMeeting_iff (p q : Profile) (hp : ∀ i, (p i).lo≤1)
    (hq : ∀ i, (q i).hi≤1) :
    (∃ m : Meeting, solveMeeting p q hp=some m) ↔
      ∃ r : Profile, ∃ x y : Column, Link p x r ∧ Link r y q := by
  constructor
  · rintro ⟨m,hm⟩
    have h:=solveMeeting_sound p q hp hq m hm
    exact ⟨m.middleProfile,m.outerColumn,m.innerColumn,h.1,h.2.1⟩
  · rintro ⟨r,x,y,ho,hi⟩
    exact solveMeeting_complete p q r x y hp hq ho hi

#print axioms middle_group_support
#print axioms residual_support
#print axioms cycle_meeting_iff
#print axioms searchTrace_sound
#print axioms searchTrace_complete
#print axioms solveMeeting_sound
#print axioms solveMeeting_complete
#print axioms solveMeeting_iff
end Rec0Rotation.CompactSpatialMeetingCycle
