import P196.Boundaries.Seam152.CarrySeparation.NeutralEvenBarrier

/-! Exact five-frame synchronized prefix relation. Only local raw words,
    no numerical full-cycle query or assumption of seam closure. -/
namespace N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

structure JointState where
  p0 : Port
  p1 : Port
  p2 : Port
  p3 : Port
  p4 : Port
  deriving DecidableEq, Repr

def advance (odd : Bool) (s : Port) (x g : Nat) : Port :=
  ⟨(x+s.lo)/10,g,if odd then 0 else (x+g)%10⟩

def value (odd : Bool) (s : Port) (x g : Nat) : Nat :=
  (x+s.lo)%10+(if odd then (x+g)%10 else s.prev)

def column (odd : Bool) (s : Port) (x g : Nat) : Option (Port × Nat) :=
  if x≤18 ∧ (x+g)/10=s.hi then some (advance odd s x g,value odd s x g) else none

def joint (s : JointState) (x g0 g1 g2 g3 g4 : Nat) : Option (JointState × Nat) := do
  let (p0,y0) ← column false s.p0 x g0
  let (p1,y1) ← column true s.p1 y0 g1
  let (p2,y2) ← column false s.p2 y1 g2
  let (p3,y3) ← column true s.p3 y2 g3
  let (p4,y4) ← column false s.p4 y3 g4
  pure (⟨p0,p1,p2,p3,p4⟩,y4)

def states0 : List JointState := [⟨⟨1,0,3⟩,⟨1,1,0⟩,⟨0,0,4⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,
  ⟨⟨1,0,3⟩,⟨1,1,0⟩,⟨0,0,4⟩,⟨1,1,0⟩,⟨0,1,2⟩⟩,
  ⟨⟨1,0,3⟩,⟨1,1,0⟩,⟨0,1,5⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,
  ⟨⟨1,0,3⟩,⟨1,1,0⟩,⟨0,1,5⟩,⟨1,1,0⟩,⟨0,1,2⟩⟩,
  ⟨⟨1,1,4⟩,⟨1,1,0⟩,⟨0,0,4⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,
  ⟨⟨1,1,4⟩,⟨1,1,0⟩,⟨0,0,4⟩,⟨1,1,0⟩,⟨0,1,2⟩⟩,
  ⟨⟨1,1,4⟩,⟨1,1,0⟩,⟨0,1,5⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,
  ⟨⟨1,1,4⟩,⟨1,1,0⟩,⟨0,1,5⟩,⟨1,1,0⟩,⟨0,1,2⟩⟩]

def states1 : List JointState := [⟨⟨0,0,8⟩,⟨1,1,0⟩,⟨0,0,6⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨0,0,8⟩,⟨1,1,0⟩,⟨0,0,6⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨0,0,8⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨0,0,8⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨0,1,9⟩,⟨1,1,0⟩,⟨0,0,6⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨0,1,9⟩,⟨1,1,0⟩,⟨0,0,6⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨0,1,9⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨0,1,9⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨1,0,7⟩,⟨1,1,0⟩,⟨0,0,6⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨1,0,7⟩,⟨1,1,0⟩,⟨0,0,6⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨1,0,7⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨1,0,7⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨1,1,8⟩,⟨1,1,0⟩,⟨0,0,6⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨1,1,8⟩,⟨1,1,0⟩,⟨0,0,6⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨1,1,8⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨1,1,8⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩]

def states2 : List JointState := [⟨⟨0,0,3⟩,⟨1,1,0⟩,⟨0,0,4⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨0,0,3⟩,⟨1,1,0⟩,⟨0,0,4⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨0,0,3⟩,⟨1,1,0⟩,⟨0,1,5⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨0,0,3⟩,⟨1,1,0⟩,⟨0,1,5⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨0,0,6⟩,⟨1,0,0⟩,⟨0,0,9⟩,⟨1,0,0⟩,⟨1,0,1⟩⟩,
  ⟨⟨0,0,6⟩,⟨1,0,0⟩,⟨0,0,9⟩,⟨1,0,0⟩,⟨1,1,2⟩⟩,
  ⟨⟨0,0,8⟩,⟨1,0,0⟩,⟨1,0,3⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨0,0,8⟩,⟨1,0,0⟩,⟨1,0,3⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨0,0,8⟩,⟨1,0,0⟩,⟨1,1,4⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨0,0,8⟩,⟨1,0,0⟩,⟨1,1,4⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨0,1,0⟩,⟨1,1,0⟩,⟨1,0,8⟩,⟨1,0,0⟩,⟨1,0,1⟩⟩,
  ⟨⟨0,1,0⟩,⟨1,1,0⟩,⟨1,0,8⟩,⟨1,0,0⟩,⟨1,1,2⟩⟩,
  ⟨⟨0,1,0⟩,⟨1,1,0⟩,⟨1,1,9⟩,⟨1,0,0⟩,⟨1,0,1⟩⟩,
  ⟨⟨0,1,0⟩,⟨1,1,0⟩,⟨1,1,9⟩,⟨1,0,0⟩,⟨1,1,2⟩⟩,
  ⟨⟨0,1,4⟩,⟨1,1,0⟩,⟨0,0,4⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨0,1,4⟩,⟨1,1,0⟩,⟨0,0,4⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨0,1,4⟩,⟨1,1,0⟩,⟨0,1,5⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨0,1,4⟩,⟨1,1,0⟩,⟨0,1,5⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨0,1,7⟩,⟨1,0,0⟩,⟨0,0,9⟩,⟨1,0,0⟩,⟨1,0,1⟩⟩,
  ⟨⟨0,1,7⟩,⟨1,0,0⟩,⟨0,0,9⟩,⟨1,0,0⟩,⟨1,1,2⟩⟩,
  ⟨⟨0,1,9⟩,⟨1,0,0⟩,⟨1,0,3⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨0,1,9⟩,⟨1,0,0⟩,⟨1,0,3⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨0,1,9⟩,⟨1,0,0⟩,⟨1,1,4⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨0,1,9⟩,⟨1,0,0⟩,⟨1,1,4⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨1,0,2⟩,⟨1,1,0⟩,⟨0,0,4⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨1,0,2⟩,⟨1,1,0⟩,⟨0,0,4⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨1,0,2⟩,⟨1,1,0⟩,⟨0,1,5⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨1,0,2⟩,⟨1,1,0⟩,⟨0,1,5⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨1,0,5⟩,⟨1,0,0⟩,⟨0,0,9⟩,⟨1,0,0⟩,⟨1,0,1⟩⟩,
  ⟨⟨1,0,5⟩,⟨1,0,0⟩,⟨0,0,9⟩,⟨1,0,0⟩,⟨1,1,2⟩⟩,
  ⟨⟨1,0,7⟩,⟨1,0,0⟩,⟨1,0,3⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨1,0,7⟩,⟨1,0,0⟩,⟨1,0,3⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨1,0,7⟩,⟨1,0,0⟩,⟨1,1,4⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨1,0,7⟩,⟨1,0,0⟩,⟨1,1,4⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨1,1,3⟩,⟨1,1,0⟩,⟨0,0,4⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨1,1,3⟩,⟨1,1,0⟩,⟨0,0,4⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨1,1,3⟩,⟨1,1,0⟩,⟨0,1,5⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨1,1,3⟩,⟨1,1,0⟩,⟨0,1,5⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨1,1,6⟩,⟨1,0,0⟩,⟨0,0,9⟩,⟨1,0,0⟩,⟨1,0,1⟩⟩,
  ⟨⟨1,1,6⟩,⟨1,0,0⟩,⟨0,0,9⟩,⟨1,0,0⟩,⟨1,1,2⟩⟩,
  ⟨⟨1,1,8⟩,⟨1,0,0⟩,⟨1,0,3⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨1,1,8⟩,⟨1,0,0⟩,⟨1,0,3⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩,
  ⟨⟨1,1,8⟩,⟨1,0,0⟩,⟨1,1,4⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,
  ⟨⟨1,1,8⟩,⟨1,0,0⟩,⟨1,1,4⟩,⟨1,1,0⟩,⟨0,1,3⟩⟩]

def states3 : List JointState := []

def Good (T : List JointState) (y : Nat) (r : Option (JointState × Nat)) : Prop :=
  match r with
  | none => True
  | some (t,z) => z=y → t∈T

instance (T : List JointState) (y : Nat) (r : Option (JointState × Nat)) : Decidable (Good T y r) := by
  cases r with
  | none => exact isTrue trivial
  | some p => cases p; unfold Good; infer_instance

def Closed (S T : List JointState) (y : Nat) : Prop :=
  ∀ s∈S, ∀ x : Fin 19, ∀ a b c d e : Fin 2,
    Good T y (joint s x.val a.val b.val c.val d.val e.val)

instance (S T : List JointState) (y : Nat) : Decidable (Closed S T y) := by
  unfold Closed; infer_instance


theorem closed_joint {S T : List JointState} {s t : JointState} {x a b c d e y : Nat}
    (hc : Closed S T y) (hs : s∈S) (hx : x≤18)
    (ha : a≤1) (hb : b≤1) (hd : c≤1) (he : d≤1) (hf : e≤1)
    (hj : joint s x a b c d e=some (t,y)) : t∈T := by
  have h := hc s hs ⟨x,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ ⟨e,by omega⟩
  change Good T y (joint s x a b c d e) at h
  rw [hj] at h
  exact h rfl

-- The even emit includes the genuine last border. The odd emit is the
-- aligned part only, after separately removing its genuine last border.
def emit (odd : Bool) (k : Nat) (s : Port) (h : Nat) (A : List Nat) : List Nat :=
  if odd then NeutralRunInverse.aligned A s.lo h else window A s.lo h [k+exitCarry A s.lo] [s.prev] []

theorem emit_length (odd : Bool) (k : Nat) (s : Port) (h : Nat) (A : List Nat) :
    (emit odd k s h A).length = A.length + (if odd then 0 else 1) := by
  cases odd <;> simp [emit,NeutralRunInverse.aligned,window,List.length_zipWith,digits_length,Nat.add_comm]

theorem emit_cons (odd : Bool) (k : Nat) (s : Port) (h x : Nat) (A : List Nat) :
    emit odd k s h (x::A) =
      value odd s x (exitCarry A.reverse h) ::
      emit odd k (advance odd s x (exitCarry A.reverse h)) h A := by
  cases odd
  · simp only [emit,Bool.false_eq_true,if_false,window_cons,advance,value,exitCarry]
  · simp only [emit,if_true,aligned_cons,advance,value]

theorem high_cons (a : Nat) (A : List Nat) (h : Nat) :
    exitCarry (a::A).reverse h=(a+exitCarry A.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]; rfl

theorem column_actual (odd : Bool) (s : Port) (x : Nat) (A : List Nat) (h : Nat)
    (hx : x≤18) (hh : s.hi=exitCarry (x::A).reverse h) :
    column odd s x (exitCarry A.reverse h)=some
       (advance odd s x (exitCarry A.reverse h),value odd s x (exitCarry A.reverse h)) := by
  unfold column
  rw [high_cons] at hh
  rw [if_pos ⟨hx,hh.symm⟩]

structure Linked (s : JointState) (A B C D E F : List Nat) : Prop where
  b0 : ∀ x∈A,x≤18
  b1 : ∀ x∈B,x≤18
  b2 : ∀ x∈C,x≤18
  b3 : ∀ x∈D,x≤18
  b4 : ∀ x∈E,x≤18
  h0 : s.p0.hi=exitCarry A.reverse 1
  h1 : s.p1.hi=exitCarry B.reverse 0
  h2 : s.p2.hi=exitCarry C.reverse 1
  h3 : s.p3.hi=exitCarry D.reverse 0
  h4 : s.p4.hi=exitCarry E.reverse 0
  w0 : emit false 0 s.p0 1 A=B++[5]
  w1 : emit true 5 s.p1 0 B=C
  w2 : emit false 0 s.p2 1 C=D++[2]
  w3 : emit true 2 s.p3 0 D=E
  w4 : emit false 4 s.p4 0 E=F++[5]

theorem linked_lengths {s A B C D E F} (h : Linked s A B C D E F) :
    A.length=B.length ∧ B.length=C.length ∧ C.length=D.length ∧ D.length=E.length ∧ E.length=F.length := by
  have h0 := congrArg List.length h.w0
  have h1 := congrArg List.length h.w1
  have h2 := congrArg List.length h.w2
  have h3 := congrArg List.length h.w3
  have h4 := congrArg List.length h.w4
  simp only [emit_length, List.length_append,List.length_cons,List.length_nil,Nat.zero_add,if_true,Bool.false_eq_true,if_false] at h0 h1 h2 h3 h4
  omega



end N152CarrySeparation.TerminalPrefixProduct
