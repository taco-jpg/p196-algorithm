import P196.NeutralNineCap.EightBulkLocalColumns

/-! A width-four countercontrol for the phase-one/phase-two scalar test.
Every carry below is the scan of the displayed complete eight-cell bulk
plus four-cell cap. Both middle columns and all four following even
columns are retained. No carry is independently chosen.

The family has exact alternating charge17, hence residue6 modulo11.
Its masses23+2*t, for0<=t<=8, cover all nine residues modulo9.
The two reverse bulk interfaces and both terminal equations hold.

This is LOCAL CONSISTENCY ONLY. It asserts neither complete Accept
edges nor a positive304*k physical return, the closing edge, an exterior
completion, or the remaining302 edges. It does not import the pending
PhaseOneCharge or EvenTerminalBoundary modules. Its sole direct import
is the accepted LocalColumns02 API. SOURCE ONLY, UNCOMPILED.
-/
namespace NeutralNineCap.EightBulkWidthFourLocalCountercontrol

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open Agent2Exterior
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

structure Row4 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Row4.coefficients (Q : Row4) : List Nat := [Q.a,Q.b,Q.c,Q.d]

def Bound (Q : Row4) : Prop :=
  Q.a<=18 ∧ Q.b<=18 ∧ Q.c<=18 ∧ Q.d<=18

def fullAt (u : Nat) (Q : Row4) : List Nat := word u++Q.coefficients

/-- Carries before each of the four displayed cells and after the last. -/
def lowTrace (u : Nat) (Q : Row4) : List Nat :=
  [lowAt (fullAt u Q) (rightFrameAt u).lowIn 8,
   lowAt (fullAt u Q) (rightFrameAt u).lowIn 9,
   lowAt (fullAt u Q) (rightFrameAt u).lowIn 10,
   lowAt (fullAt u Q) (rightFrameAt u).lowIn 11,
   lowAt (fullAt u Q) (rightFrameAt u).lowIn 12]

/-- Reverse carries including each displayed cell, followed by the inlet. -/
def highTrace (u : Nat) (Q : Row4) : List Nat :=
  [highAt (fullAt u Q) (rightFrameAt u).highIn 8,
   highAt (fullAt u Q) (rightFrameAt u).highIn 9,
   highAt (fullAt u Q) (rightFrameAt u).highIn 10,
   highAt (fullAt u Q) (rightFrameAt u).highIn 11,
   highAt (fullAt u Q) (rightFrameAt u).highIn 12]

def forwardTrace (Q : Row4) (z : Nat) : List Nat :=
  [z,(Q.a+z)/10,(Q.b+(Q.a+z)/10)/10,
   (Q.c+(Q.b+(Q.a+z)/10)/10)/10,
   (Q.d+(Q.c+(Q.b+(Q.a+z)/10)/10)/10)/10]

def reverseTrace (Q : Row4) (z : Nat) : List Nat :=
  [(Q.a+(Q.b+(Q.c+(Q.d+z)/10)/10)/10)/10,
   (Q.b+(Q.c+(Q.d+z)/10)/10)/10,
   (Q.c+(Q.d+z)/10)/10,(Q.d+z)/10,z]

def oddStep (Q : Row4) : Row4 :=
  ⟨Q.a%10+(Q.a+(Q.b+(Q.c+Q.d/10)/10)/10)%10,
   (Q.b+Q.a/10)%10+(Q.b+(Q.c+Q.d/10)/10)%10,
   (Q.c+(Q.b+Q.a/10)/10)%10+(Q.c+Q.d/10)%10,
   (Q.d+(Q.c+(Q.b+Q.a/10)/10)/10)%10+Q.d%10⟩

def evenStep (Q : Row4) : Row4 :=
  ⟨(Q.a+1)%10+
      (9+(Q.a+(Q.b+(Q.c+(Q.d+1)/10)/10)/10)/10)%10,
   (Q.b+(Q.a+1)/10)%10+
      (Q.a+(Q.b+(Q.c+(Q.d+1)/10)/10)/10)%10,
   (Q.c+(Q.b+(Q.a+1)/10)/10)%10+
      (Q.b+(Q.c+(Q.d+1)/10)/10)%10,
   (Q.d+(Q.c+(Q.b+(Q.a+1)/10)/10)/10)%10+
      (Q.c+(Q.d+1)/10)%10⟩

def oddActualColumns (Q : Row4) : List Nat :=
  [(cell (fullAt 1 Q) 8+lowAt (fullAt 1 Q) (rightFrameAt 1).lowIn 8)%10+
      (cell (fullAt 1 Q) 8+highAt (fullAt 1 Q) (rightFrameAt 1).highIn 9)%10,
   (cell (fullAt 1 Q) 9+lowAt (fullAt 1 Q) (rightFrameAt 1).lowIn 9)%10+
      (cell (fullAt 1 Q) 9+highAt (fullAt 1 Q) (rightFrameAt 1).highIn 10)%10,
   (cell (fullAt 1 Q) 10+lowAt (fullAt 1 Q) (rightFrameAt 1).lowIn 10)%10+
      (cell (fullAt 1 Q) 10+highAt (fullAt 1 Q) (rightFrameAt 1).highIn 11)%10,
   (cell (fullAt 1 Q) 11+lowAt (fullAt 1 Q) (rightFrameAt 1).lowIn 11)%10+
      (cell (fullAt 1 Q) 11+highAt (fullAt 1 Q) (rightFrameAt 1).highIn 12)%10]

def evenActualColumns (Q : Row4) : List Nat :=
  [(cell (fullAt 2 Q) 8+lowAt (fullAt 2 Q) (rightFrameAt 2).lowIn 8)%10+
      (cell (fullAt 2 Q) 7+highAt (fullAt 2 Q) (rightFrameAt 2).highIn 8)%10,
   (cell (fullAt 2 Q) 9+lowAt (fullAt 2 Q) (rightFrameAt 2).lowIn 9)%10+
      (cell (fullAt 2 Q) 8+highAt (fullAt 2 Q) (rightFrameAt 2).highIn 9)%10,
   (cell (fullAt 2 Q) 10+lowAt (fullAt 2 Q) (rightFrameAt 2).lowIn 10)%10+
      (cell (fullAt 2 Q) 9+highAt (fullAt 2 Q) (rightFrameAt 2).highIn 10)%10,
   (cell (fullAt 2 Q) 11+lowAt (fullAt 2 Q) (rightFrameAt 2).lowIn 11)%10+
      (cell (fullAt 2 Q) 10+highAt (fullAt 2 Q) (rightFrameAt 2).highIn 11)%10]

/-- The complete finite scalar test. These conditions do not assert
Accept or ReturningRightCaps. The carry trace and update fields use
actual scans of the displayed complete rows. -/
structure LocalCountercontrol (Q S T : Row4) : Prop where
  source_bound : Bound Q
  middle_bound : Bound S
  target_bound : Bound T
  source_low_scan : lowTrace 1 Q=forwardTrace Q 0
  source_high_scan : highTrace 1 Q=reverseTrace Q 0
  middle_low_scan : lowTrace 2 S=forwardTrace S 1
  middle_high_scan : highTrace 2 S=reverseTrace S 1
  carry_bounds : ∀ z∈(lowTrace 1 Q++highTrace 1 Q)++
      (lowTrace 2 S++highTrace 2 S), z<=1
  odd_columns : S.coefficients=oddActualColumns Q
  even_columns : T.coefficients=evenActualColumns S
  reverse_interface_one : highAt (fullAt 1 Q) (rightFrameAt 1).highIn 8=1
  reverse_interface_two : highAt (fullAt 2 S) (rightFrameAt 2).highIn 8=0
  terminal_one : 10=5+exitCarry (fullAt 1 Q) (rightFrameAt 1).lowIn+5
  terminal_two : 2=exitCarry (fullAt 2 S) (rightFrameAt 2).lowIn+
    ((fullAt 2 S).reverse.headD 0+(rightFrameAt 2).highIn)%10
  charge_exact : alternatingSum Q.coefficients=17
  charge_six : alternatingSum Q.coefficients%11=6

private theorem word_one : word 1=[10,7,12,13,11,5,7,4] := by rfl
private theorem word_two : word 2=[0,16,5,8,3,11,14,9] := by rfl
private theorem low_one : (rightFrameAt 1).lowIn=0 := by rfl
private theorem low_two : (rightFrameAt 2).lowIn=1 := by rfl
private theorem high_one : (rightFrameAt 1).highIn=0 := by
  change (tableFrame 1).highIn=0
  rw [frame1_eq] <;> rfl
private theorem high_two : (rightFrameAt 2).highIn=1 := by
  change (tableFrame 2).highIn=1
  rw [frame2_eq] <;> rfl

private theorem scans_one (Q : Row4) :
    lowTrace 1 Q=forwardTrace Q 0 ∧ highTrace 1 Q=reverseTrace Q 0 := by
  simp only [lowTrace,highTrace,fullAt,word_one,low_one,high_one,
    Row4.coefficients,forwardTrace,reverseTrace]
  exact ⟨rfl,rfl⟩

private theorem scans_two (Q : Row4) :
    lowTrace 2 Q=forwardTrace Q 1 ∧ highTrace 2 Q=reverseTrace Q 1 := by
  simp only [lowTrace,highTrace,fullAt,word_two,low_two,high_two,
    Row4.coefficients,forwardTrace,reverseTrace]
  exact ⟨rfl,rfl⟩

private theorem odd_actual (Q : Row4) :
    (oddStep Q).coefficients=oddActualColumns Q := by
  simp only [oddStep,Row4.coefficients,oddActualColumns,fullAt,
    word_one,low_one,high_one]
  rfl

private theorem even_actual (Q : Row4) :
    (evenStep Q).coefficients=evenActualColumns Q := by
  simp only [evenStep,Row4.coefficients,evenActualColumns,fullAt,
    word_two,low_two,high_two]
  rfl

private theorem reverse_one (Q : Row4) :
    highAt (fullAt 1 Q) (rightFrameAt 1).highIn 8=
      (Q.a+(Q.b+(Q.c+Q.d/10)/10)/10)/10 := by
  simp only [fullAt,word_one,high_one,Row4.coefficients]
  rfl

private theorem reverse_two (Q : Row4) :
    highAt (fullAt 2 Q) (rightFrameAt 2).highIn 8=
      (Q.a+(Q.b+(Q.c+(Q.d+1)/10)/10)/10)/10 := by
  simp only [fullAt,word_two,high_two,Row4.coefficients]
  rfl

private theorem exit_one (Q : Row4) :
    exitCarry (fullAt 1 Q) (rightFrameAt 1).lowIn=
      (Q.d+(Q.c+(Q.b+Q.a/10)/10)/10)/10 := by
  simp only [fullAt,word_one,low_one,Row4.coefficients]
  rfl

private theorem exit_two (Q : Row4) :
    exitCarry (fullAt 2 Q) (rightFrameAt 2).lowIn=
      (Q.d+(Q.c+(Q.b+(Q.a+1)/10)/10)/10)/10 := by
  simp only [fullAt,word_two,low_two,Row4.coefficients]
  rfl

private theorem last_two (Q : Row4) : (fullAt 2 Q).reverse.headD 0=Q.d := by
  simp only [fullAt,word_two,Row4.coefficients]
  rfl

private theorem step_bounds (Q : Row4) : Bound (oddStep Q) ∧ Bound (evenStep Q) := by
  constructor
  · dsimp only [Bound,oddStep]
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  · dsimp only [Bound,evenStep]
    refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem traces_binary (Q : Row4) (hQ : Bound Q) (v : Nat) (hv : v<=1) :
    ∀ z∈forwardTrace Q v++reverseTrace Q v, z<=1 := by
  rcases hQ with ⟨ha,hb,hc,hd⟩
  have hf1 : (Q.a+v)/10<=1 := by omega
  have hf2 : (Q.b+(Q.a+v)/10)/10<=1 := by omega
  have hf3 : (Q.c+(Q.b+(Q.a+v)/10)/10)/10<=1 := by omega
  have hf4 : (Q.d+(Q.c+(Q.b+(Q.a+v)/10)/10)/10)/10<=1 := by omega
  have hr1 : (Q.d+v)/10<=1 := by omega
  have hr2 : (Q.c+(Q.d+v)/10)/10<=1 := by omega
  have hr3 : (Q.b+(Q.c+(Q.d+v)/10)/10)/10<=1 := by omega
  have hr4 : (Q.a+(Q.b+(Q.c+(Q.d+v)/10)/10)/10)/10<=1 := by omega
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · simp only [forwardTrace,List.mem_cons,List.mem_nil_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | hfalse
    · exact hv
    · exact hf1
    · exact hf2
    · exact hf3
    · exact hf4
    · exact False.elim hfalse
  · simp only [reverseTrace,List.mem_cons,List.mem_nil_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | hfalse
    · exact hr4
    · exact hr3
    · exact hr2
    · exact hr1
    · exact hv
    · exact False.elim hfalse

def family (t : Nat) : Row4 := ⟨10,3+t,10+t,0⟩

def middle (t : Nat) : Row4 :=
  ⟨(4+t)/10,2*((4+t)%10),(t+(4+t)/10)%10+t,1⟩

private theorem family_bound (t : Nat) (ht : t<=8) : Bound (family t) := by
  dsimp only [Bound,family]
  omega

private theorem family_middle (t : Nat) (ht : t<=8) :
    oddStep (family t)=middle t := by
  have hB : (4+t)/10<=1 := by omega
  have hC : (10+t+(4+t)/10)/10=1 := by omega
  dsimp only [oddStep,family,middle]
  congr 1 <;> omega

private theorem family_charge (t : Nat) :
    alternatingSum (family t).coefficients=17 := by
  simp only [family,Row4.coefficients,alternatingSum,Int.sub_zero]
  omega

private theorem family_mass (t : Nat) :
    (family t).coefficients.sum=23+2*t := by
  simp only [family,Row4.coefficients,List.sum_cons,List.sum_nil,Nat.add_zero]
  omega

/-- Every member of the nine-residue family satisfies the full local
test with actual scans. The following even row is computed from all
four cells of the same middle row; it is not chosen independently. -/
theorem family_local_countercontrol (t : Nat) (ht : t<=8) :
    LocalCountercontrol (family t) (oddStep (family t))
      (evenStep (oddStep (family t))) ∧
    oddStep (family t)=middle t ∧
    (family t).coefficients.sum=23+2*t := by
  have hQ := family_bound t ht
  have hS := (step_bounds (family t)).1
  have hT := (step_bounds (oddStep (family t))).2
  have hmid := family_middle t ht
  have hB : (4+t)/10<=1 := by omega
  have hrem : t+(4+t)/10<=9 := by omega
  have hp : (middle t).a<=1 := hB
  have hq : (middle t).b<=18 := by
    have hh := hS
    rw [hmid] at hh
    exact hh.2.1
  have hr : (middle t).c<=18 := by
    have hh := hS
    rw [hmid] at hh
    exact hh.2.2.1
  have hx : (middle t).d=1 := rfl
  have hrevMiddle :
      ((middle t).a+((middle t).b+
        ((middle t).c+((middle t).d+1)/10)/10)/10)/10=0 := by
    have he : ((middle t).d+1)/10=0 := by rw [hx]
    have hf : ((middle t).c+((middle t).d+1)/10)/10<=1 := by omega
    have hg : ((middle t).b+
      ((middle t).c+((middle t).d+1)/10)/10)/10<=1 := by omega
    omega
  have hlowMiddle :
      ((middle t).d+((middle t).c+
        ((middle t).b+((middle t).a+1)/10)/10)/10)/10=0 := by
    have he : ((middle t).a+1)/10=0 := by omega
    have hf : ((middle t).b+((middle t).a+1)/10)/10<=1 := by omega
    have hg : ((middle t).c+
      ((middle t).b+((middle t).a+1)/10)/10)/10<=1 := by omega
    omega
  refine ⟨?_,hmid,family_mass t⟩
  refine {
    source_bound := hQ
    middle_bound := hS
    target_bound := hT
    source_low_scan := (scans_one (family t)).1
    source_high_scan := (scans_one (family t)).2
    middle_low_scan := (scans_two (oddStep (family t))).1
    middle_high_scan := (scans_two (oddStep (family t))).2
    carry_bounds := ?_
    odd_columns := odd_actual (family t)
    even_columns := even_actual (oddStep (family t))
    reverse_interface_one := ?_
    reverse_interface_two := ?_
    terminal_one := ?_
    terminal_two := ?_
    charge_exact := family_charge t
    charge_six := ?_ }
  · intro z hz
    rw [(scans_one (family t)).1,(scans_one (family t)).2,
      (scans_two (oddStep (family t))).1,
      (scans_two (oddStep (family t))).2] at hz
    rcases List.mem_append.mp hz with hz | hz
    · exact traces_binary (family t) hQ 0 (by omega) z hz
    · exact traces_binary (oddStep (family t)) hS 1 (by omega) z hz
  · rw [reverse_one]
    dsimp only [family]
    omega
  · rw [reverse_two,hmid]
    exact hrevMiddle
  · rw [exit_one]
    dsimp only [family]
    omega
  · rw [exit_two,last_two,high_two,hmid,hlowMiddle,hx]
  · rw [family_charge]
    rfl

/-- No residue is excluded by this finite local system. The parameter
is constructed by a linear congruence, not by a state enumeration.
This statement still does not assert a complete physical return. -/
theorem every_residue_has_local_countercontrol (r : Fin 9) :
    ∃ t : Nat, t<=8 ∧
      LocalCountercontrol (family t) (oddStep (family t))
        (evenStep (oddStep (family t))) ∧
      alternatingSum (family t).coefficients=17 ∧
      (family t).coefficients.sum%9=r.val := by
  let t := (5*r.val+2)%9
  have ht : t<=8 := by dsimp only [t]; omega
  refine ⟨t,ht,(family_local_countercontrol t ht).1,family_charge t,?_⟩
  rw [family_mass]
  dsimp only [t]
  have hr := r.isLt
  omega

#print axioms family_local_countercontrol
#print axioms every_residue_has_local_countercontrol

end NeutralNineCap.EightBulkWidthFourLocalCountercontrol
