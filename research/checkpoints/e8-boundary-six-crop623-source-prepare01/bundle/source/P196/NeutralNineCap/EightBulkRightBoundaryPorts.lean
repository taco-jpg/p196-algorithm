import P196.NeutralNineCap.EightBulkLocalColumns
import P196.NeutralNineCap.EightBulkEvenTerminalBoundary

/-! RIGHT terminal ports for one SAME positive E8 return.
The complete cap end is N=8+width. The existing four-edge coordinates at
r=width use phase2 at N-2, phase3/4 at N-1, and phase5 at N.
An interior interval end keeps its actual omitted suffix; it is never
assigned the complete-end ports directly. No local cycle is asserted to
occur, no spatial periodicity is assumed, and no return is constructed.

SOURCE ONLY: this module is uncompiled and outside the frozen six-module
eighteen-endpoint cohort. It imports accepted suppliers only.
-/
namespace NeutralNineCap.EightBulkRightBoundaryPorts

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkEvenTerminalBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingRightEndCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))

macro "existingRightEndLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))

macro "existingRightEndHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

macro "existingRightEndLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))

macro "existingRightEndHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))

macro "existingRightEndActual" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))

macro "existingRightEndWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))

macro "existingRightEndPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

macro "existingRightEndFields" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkMass
    `NeutralNineCap.EightBulkMass.right_fields))

macro "existingRightEndZipTerminal" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkEvenTerminalBoundary
    `NeutralNineCap.EightBulkEvenTerminalBoundary.zip_prefix_terminal))

macro "existingRightEndAppendGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.append_get_right))

/-- The last complete-row coefficient, at 7+width. -/
def tailCell (k : Nat) (R : Nat → List Nat) (u : Nat) : Nat :=
  cell (fullRow k R u) (7+(R 0).length)

def tailLow (k : Nat) (R : Nat → List Nat) (u : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn (7+(R 0).length)

/-- The actual complete low exit, at 8+width. -/
def endLow (k : Nat) (R : Nat → List Nat) (u : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn (8+(R 0).length)

def endHigh (k : Nat) (R : Nat → List Nat) (u : Nat) : Nat :=
  highAt (fullRow k R u) (rightFrameAt u).highIn (8+(R 0).length)

/-- Correlated necessary alternatives at the complete cap end. -/
def TerminalProfile (k : Nat) (R : Nat → List Nat) : Prop :=
  ((tailCell k R 2=1 ∧ endLow k R 2=0) ∨
    (tailCell k R 2=10 ∧ endLow k R 2=1)) ∧
  endLow k R 3=0 ∧
  ((tailCell k R 3=0 ∧ tailLow k R 3=1 ∧
      tailCell k R 4=1 ∧ endLow k R 4=0) ∨
    (tailCell k R 3=5 ∧ tailLow k R 3=0 ∧
      tailCell k R 4=10 ∧ endLow k R 4=1)) ∧
  endLow k R 5=0 ∧
  ((tailCell k R 5=2 ∧ tailLow k R 5=0 ∧
      tailCell k R 6=4 ∧ endLow k R 6=0) ∨
    (tailCell k R 5=6 ∧ tailLow k R 5=1 ∧
      tailCell k R 6=13 ∧ endLow k R 6=1)) ∧
  (endHigh k R 2=1 ∧ endHigh k R 3=0 ∧ endHigh k R 4=0 ∧
    endHigh k R 5=0 ∧ endHigh k R 6=1)

private theorem actual_length (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (u : Nat) :
    (fullRow k R u).length=8+(R 0).length := by
  have hw : (word u).length=8 := (existingRightEndPorts u).1
  have hp := existingRightEndWidth k R hk h u
  simp only [fullRow,List.length_append,hw,hp]

private theorem end_low_eq (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (u : Nat) :
    endLow k R u=exitCarry (fullRow k R u) (lowIn u) := by
  unfold endLow
  rw [← actual_length k R hk h u]
  simpa only [lowAt,List.take_length]

private theorem end_high_eq (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (u : Nat) :
    endHigh k R u=(rightFrameAt u).highIn := by
  unfold endHigh
  rw [← actual_length k R hk h u]
  simp only [highAt,List.drop_length,List.reverse_nil,exitCarry]

private theorem reverse_head_last (Q : List Nat) (j : Nat)
    (hlen : Q.length=j+1) : Q.reverse.headD 0=cell Q j := by
  cases hr : Q.reverse with
  | nil =>
    have hQ : Q=[] := by
      have hh := congrArg List.reverse hr
      simpa only [List.reverse_reverse,List.reverse_nil] using hh
    rw [hQ] at hlen
    simp only [List.length_nil] at hlen
    omega
  | cons a P =>
    have hQ : Q=P.reverse++[a] := by
      have hh := congrArg List.reverse hr
      simpa only [List.reverse_reverse,List.reverse_cons] using hh
    have hj : P.reverse.length=j := by
      have hh := congrArg List.length hQ
      simp only [List.length_append,List.length_cons,List.length_nil] at hh
      omega
    have hc := existingRightEndAppendGet P.reverse [a] 0
    rw [hj,Nat.add_zero] at hc
    have hcell : cell Q j=a := by
      rw [hQ]
      exact hc
    rw [hr]
    exact hcell.symm

private theorem odd_window_terminal (Q R : List Nat)
    (li hi lowPad : Nat) (hR : R≠[]) :
    ((window Q li hi [lowPad] [] R).drop Q.length).headD 0=
      lowPad+R.headD 0 := by
  cases R with
  | nil => exact False.elim (hR rfl)
  | cons a R =>
    have hz := existingRightEndZipTerminal
      (digits Q li) (digits Q.reverse hi).reverse lowPad a [] R
      (by simp only [digits_length,List.length_reverse])
    simpa only [window,List.nil_append,digits_length] using hz

/-- The odd raw terminal column uses the complete window, not the
interior-column rule at the out-of-range index source.length. -/
private theorem odd_edge_last_output (t : Nat) (R Z : List Nat)
    (h : Accept (rightFrameAt t) (word t++R) Z)
    (hleft : (tableFrame (t%76)).targetLeft.length=0)
    (hodd : (tableFrame (t%76)).highLeft0.length=0)
    (hlen : (word t++R).length=Z.length) :
    (tableFrame (t%76)).targetRight.headD 0=
      (tableFrame (t%76)).lowHead0.headD 0+
        exitCarry (word t++R) (lowIn t)+
        (tableFrame (t%76)).highRight0.headD 0 := by
  let f := tableFrame (t%76)
  let X := word t++R
  have hH : f.highLeft0.length=0 := hodd
  have hc : f.targetLeft.length=0 := hleft
  have hlenX : X.length=Z.length := hlen
  have hF := existingRightEndFields
    (show Fin 76 from ⟨t%76,Nat.mod_lt _ (by decide)⟩)
  change f.lowHead0=[f.lowHead0.headD 0] ∧
    f.lowHead1=[f.lowHead0.headD 0+1] ∧ f.highRight1=f.highRight0 at hF
  have hs := (table_shape (t%76) (Nat.mod_lt _ (by decide))).highSum
  have hright : f.highRight0.length=1 := by
    change f.highLeft0.length+f.highRight0.length=1 at hs
    omega
  have hR : f.highRight0≠[] := by
    intro hn
    rw [hn] at hright
    simp only [List.length_nil] at hright
    omega
  have he : exitCarry X (lowIn t)≤1 :=
    exit_bound X (lowIn t) (low_in_le t) h.1
  have hpad : (if exitCarry X (lowIn t)=0 then f.lowHead0 else f.lowHead1)=
      [f.lowHead0.headD 0+exitCarry X (lowIn t)] := by
    have hb : exitCarry X (lowIn t)=0 ∨ exitCarry X (lowIn t)=1 := by omega
    rcases hb with hb | hb
    · simpa only [hb,ite_true,Nat.add_zero] using hF.1
    · simpa only [hb,Nat.one_ne_zero,ite_false] using hF.2.1
  have hwin : frameWindow (rightFrameAt t) X=
      window X (lowIn t) f.highIn
        [f.lowHead0.headD 0+exitCarry X (lowIn t)] [] f.highRight0 := by
    change window X (lowIn t) f.highIn
      (if exitCarry X (lowIn t)=0 then f.lowHead0 else f.lowHead1)
      (if exitCarry X.reverse f.highIn=0 then
          List.replicate f.highLeft0.length (highA t)
        else List.replicate f.highLeft0.length (highA t))
      (if exitCarry X (lowIn t)=0 then f.highRight0 else f.highRight1)=_
    simp only [ite_self,hpad,hF.2.2,hH,List.replicate_zero]
  have hout : frameWindow (rightFrameAt t) X=Z++f.targetRight := by
    have hh := h.2.2.1
    change frameWindow (rightFrameAt t) X=
      List.replicate f.targetLeft.length (vPrev t)++Z++f.targetRight at hh
    simpa only [hc,List.replicate_zero,List.nil_append] using hh
  have ht := odd_window_terminal X f.highRight0 (lowIn t) f.highIn
    (f.lowHead0.headD 0+exitCarry X (lowIn t)) hR
  rw [← hwin,hout,hlenX] at ht
  have hdrop : (Z++f.targetRight).drop Z.length=f.targetRight :=
    List.drop_left (l₁ := Z) (l₂ := f.targetRight)
  rw [hdrop] at ht
  exact ht

private theorem even_two_fiber (a l e : Nat) (ha : a≤18) (hl : l≤1)
    (he : e=(a+l)/10) (ht : 2=e+(a+1)%10) :
    (a=1 ∧ e=0) ∨ (a=10 ∧ e=1) := by
  by_cases hs : a≤8
  · left
    constructor <;> omega
  · by_cases hn : a=9
    · subst a
      omega
    · right
      constructor <;> omega

private theorem even_four_fiber (a l e : Nat) (ha : a≤18) (hl : l≤1)
    (he : e=(a+l)/10) (ht : 5=4+e+a%10) :
    (a=1 ∧ e=0) ∨ (a=10 ∧ e=1) := by
  by_cases hs : a≤8
  · left
    constructor <;> omega
  · by_cases hn : a=9
    · subst a
      omega
    · right
      constructor <;> omega

private theorem even_six_fiber (a l e : Nat) (ha : a≤18) (hl : l≤1)
    (he : e=(a+l)/10) (ht : 5=e+(a+1)%10) :
    (a=4 ∧ e=0) ∨ (a=13 ∧ e=1) := by
  by_cases hs : a≤8
  · left
    constructor <;> omega
  · by_cases hn : a=9
    · subst a
      omega
    · right
      constructor <;> omega

private theorem odd_three_fiber (a l b e : Nat) (_ha : a≤18) (hl : l≤1)
    (hexit : (a+l)/10=0)
    (hout : b=(a+l)%10+a%10)
    (hb : (b=1 ∧ e=0) ∨ (b=10 ∧ e=1)) :
    (a=0 ∧ l=1 ∧ b=1 ∧ e=0) ∨
    (a=5 ∧ l=0 ∧ b=10 ∧ e=1) := by
  have hsmall : a+l<10 := by omega
  have hlinear : b=2*a+l := by omega
  rcases hb with hb | hb
  · left
    rcases hb with ⟨hb,he⟩
    exact ⟨by omega,by omega,hb,he⟩
  · right
    rcases hb with ⟨hb,he⟩
    exact ⟨by omega,by omega,hb,he⟩

private theorem odd_five_fiber (a l b e : Nat) (_ha : a≤18) (hl : l≤1)
    (hexit : (a+l)/10=0)
    (hout : b=(a+l)%10+a%10)
    (hb : (b=4 ∧ e=0) ∨ (b=13 ∧ e=1)) :
    (a=2 ∧ l=0 ∧ b=4 ∧ e=0) ∨
    (a=6 ∧ l=1 ∧ b=13 ∧ e=1) := by
  have hsmall : a+l<10 := by omega
  have hlinear : b=2*a+l := by omega
  rcases hb with hb | hb
  · left
    rcases hb with ⟨hb,he⟩
    exact ⟨by omega,by omega,hb,he⟩
  · right
    rcases hb with ⟨hb,he⟩
    exact ⟨by omega,by omega,hb,he⟩

/-- The complete terminal profile is supplied by the SAME actual return.
The width premise only guarantees a nonempty cap for the accepted even
terminal API. All terminal columns retain their original literal pads. -/
theorem returning_phase_two_six_terminal_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) : TerminalProfile k R := by
  have hedge (u : Nat) := existingRightEndActual k R hk h u
  have hlen (u : Nat) := actual_length k R hk h u
  have hp (u : Nat) : 0<(periodicRow (304*k) R u).length := by
    rw [existingRightEndWidth k R hk h u]
    exact hw
  have hnext : 7+(R 0).length+1=8+(R 0).length := by omega
  have hhead (u : Nat) :
      (fullRow k R u).reverse.headD 0=tailCell k R u :=
    reverse_head_last _ _ (by rw [hlen]; omega)
  have hab (u : Nat) : tailCell k R u≤18 :=
    existingRightEndCellBound _ (hedge u).1 _
  have hlb (u : Nat) : tailLow k R u≤1 :=
    existingRightEndLowBound _ (hedge u).1 _ _ (low_in_le u)
  have hlow (u : Nat) :
      endLow k R u=(tailCell k R u+tailLow k R u)/10 := by
    have e := existingRightEndLowSucc (fullRow k R u)
      (rightFrameAt u).lowIn (7+(R 0).length) (by rw [hlen]; omega)
    simpa only [endLow,tailCell,tailLow,hnext] using e
  have hhigh2 : endHigh k R 2=1 :=
    (end_high_eq k R hk h 2).trans rfl
  have hhigh3 : endHigh k R 3=0 :=
    (end_high_eq k R hk h 3).trans rfl
  have hhigh4 : endHigh k R 4=0 :=
    (end_high_eq k R hk h 4).trans rfl
  have hhigh5 : endHigh k R 5=0 :=
    (end_high_eq k R hk h 5).trans rfl
  have hhigh6 : endHigh k R 6=1 :=
    (end_high_eq k R hk h 6).trans rfl
  have e2 := even_edge_last_output 2 (periodicRow (304*k) R 2)
    (fullRow k R 3) (hp 2) (hedge 2) (by rfl) (by rfl)
    (by change (fullRow k R 2).length=(fullRow k R 3).length; rw [hlen,hlen])
  change 2=0+exitCarry (fullRow k R 2) (lowIn 2)+
    ((fullRow k R 2).reverse.headD 0+1)%10 at e2
  simp only [Nat.zero_add,← end_low_eq k R hk h 2,hhead 2] at e2
  have e4 := even_edge_last_output 4 (periodicRow (304*k) R 4)
    (fullRow k R 5) (hp 4) (hedge 4) (by rfl) (by rfl)
    (by change (fullRow k R 4).length=(fullRow k R 5).length; rw [hlen,hlen])
  change 5=4+exitCarry (fullRow k R 4) (lowIn 4)+
    ((fullRow k R 4).reverse.headD 0+0)%10 at e4
  simp only [Nat.add_zero,← end_low_eq k R hk h 4,hhead 4] at e4
  have e6 := even_edge_last_output 6 (periodicRow (304*k) R 6)
    (fullRow k R 7) (hp 6) (hedge 6) (by rfl) (by rfl)
    (by change (fullRow k R 6).length=(fullRow k R 7).length; rw [hlen,hlen])
  change 5=0+exitCarry (fullRow k R 6) (lowIn 6)+
    ((fullRow k R 6).reverse.headD 0+1)%10 at e6
  simp only [Nat.zero_add,← end_low_eq k R hk h 6,hhead 6] at e6
  have e3 := odd_edge_last_output 3 (periodicRow (304*k) R 3)
    (fullRow k R 4) (hedge 3) (by rfl) (by rfl)
    (by change (fullRow k R 3).length=(fullRow k R 4).length; rw [hlen,hlen])
  change 4=2+exitCarry (fullRow k R 3) (lowIn 3)+2 at e3
  rw [← end_low_eq k R hk h 3] at e3
  have exit3 : endLow k R 3=0 := by omega
  have e5 := odd_edge_last_output 5 (periodicRow (304*k) R 5)
    (fullRow k R 6) (hedge 5) (by rfl) (by rfl)
    (by change (fullRow k R 5).length=(fullRow k R 6).length; rw [hlen,hlen])
  change 10=5+exitCarry (fullRow k R 5) (lowIn 5)+5 at e5
  rw [← end_low_eq k R hk h 5] at e5
  have exit5 : endLow k R 5=0 := by omega
  have row3 : tailCell k R 4=
      (tailCell k R 3+tailLow k R 3)%10+tailCell k R 3%10 := by
    have crop : (rightFrameAt 3).targetLeft.length=0 := rfl
    have e := right_cap_interior_step 3 (7+(R 0).length)
      (fullRow k R 3) (fullRow k R 4) (hedge 3) (by omega)
      (by rw [hlen]; omega) (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,hlen]; omega)
    rw [if_neg (show ¬3%2=0 from by decide),crop,Nat.sub_zero,hnext] at e
    have hz : highAt (fullRow k R 3) (rightFrameAt 3).highIn
        (8+(R 0).length)=0 := hhigh3
    rw [hz,Nat.add_zero] at e
    simpa only [tailCell,tailLow,cell] using e
  have row5 : tailCell k R 6=
      (tailCell k R 5+tailLow k R 5)%10+tailCell k R 5%10 := by
    have crop : (rightFrameAt 5).targetLeft.length=0 := rfl
    have e := right_cap_interior_step 5 (7+(R 0).length)
      (fullRow k R 5) (fullRow k R 6) (hedge 5) (by omega)
      (by rw [hlen]; omega) (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,hlen]; omega)
    rw [if_neg (show ¬5%2=0 from by decide),crop,Nat.sub_zero,hnext] at e
    have hz : highAt (fullRow k R 5) (rightFrameAt 5).highIn
        (8+(R 0).length)=0 := hhigh5
    rw [hz,Nat.add_zero] at e
    simpa only [tailCell,tailLow,cell] using e
  have pair2 := even_two_fiber _ _ _ (hab 2) (hlb 2) (hlow 2) e2
  have pair4 := even_four_fiber _ _ _ (hab 4) (hlb 4) (hlow 4) e4
  have pair6 := even_six_fiber _ _ _ (hab 6) (hlb 6) (hlow 6) e6
  have pair34 := odd_three_fiber _ _ _ _ (hab 3) (hlb 3)
    ((hlow 3).symm.trans exit3) row3 pair4
  have pair56 := odd_five_fiber _ _ _ _ (hab 5) (hlb 5)
    ((hlow 5).symm.trans exit5) row5 pair6
  exact ⟨pair2,exit3,pair34,exit5,pair56,
    hhigh2,hhigh3,hhigh4,hhigh5,hhigh6⟩

private theorem right_state_scalar (x l b c h : Nat)
    (hx : x≤18) (hl : l≤1) (hb : b=1 ∨ b=10)
    (hc : c=0 ∨ c=5)
    (hh : h=(x+(b+1)/10)/10)
    (hout : c=(b+(x+l)/10)%10+(x+(b+1)/10)%10) :
    (x=9 ∧ l=0 ∧ h=1 ∧ c=0) ∨
    (((x=4 ∧ h=0) ∨ (x=13 ∧ h=1)) ∧ c=5) := by
  have hq : (x+l)/10≤1 := by omega
  rcases hb with hb | hb
  · subst b
    by_cases hs : x≤8
    · right
      exact ⟨Or.inl ⟨by omega,by omega⟩,by omega⟩
    · by_cases hn : x=9
      · subst x
        rcases hc with hc | hc <;> omega
      · right
        exact ⟨Or.inr ⟨by omega,by omega⟩,by omega⟩
  · subst b
    by_cases hs : x≤8
    · right
      exact ⟨Or.inl ⟨by omega,by omega⟩,by omega⟩
    · by_cases hn : x=9
      · left
        exact ⟨hn,by omega,by omega,by omega⟩
      · right
        exact ⟨Or.inr ⟨by omega,by omega⟩,by omega⟩

/-- The complete-end state in the shifted four-edge coordinates.
The phase2 coefficient and scans are at N-2; phase3 coefficient/low and
phase4 scans are at N-1; phase3 high and phase5 scans are at N.
The two low bits left free by this necessary projection are not witnesses. -/
def RightEndpointProfile (k : Nat) (R : Nat → List Nat) : Prop :=
  lowAt (fullRow k R 2) (rightFrameAt 2).lowIn (6+(R 0).length)≤1 ∧
  tailLow k R 4≤1 ∧
  endHigh k R 3=0 ∧ endLow k R 5=0 ∧ endHigh k R 5=0 ∧
  ((cell (fullRow k R 2) (6+(R 0).length)=4 ∧
      highAt (fullRow k R 2) (rightFrameAt 2).highIn (6+(R 0).length)=0 ∧
      tailCell k R 3=5 ∧ tailLow k R 3=0 ∧
      highAt (fullRow k R 4) (rightFrameAt 4).highIn (7+(R 0).length)=1) ∨
    (cell (fullRow k R 2) (6+(R 0).length)=9 ∧
      lowAt (fullRow k R 2) (rightFrameAt 2).lowIn (6+(R 0).length)=0 ∧
      highAt (fullRow k R 2) (rightFrameAt 2).highIn (6+(R 0).length)=1 ∧
      tailCell k R 3=0 ∧ tailLow k R 3=1 ∧
      highAt (fullRow k R 4) (rightFrameAt 4).highIn (7+(R 0).length)=0) ∨
    (cell (fullRow k R 2) (6+(R 0).length)=13 ∧
      highAt (fullRow k R 2) (rightFrameAt 2).highIn (6+(R 0).length)=1 ∧
      tailCell k R 3=5 ∧ tailLow k R 3=0 ∧
      highAt (fullRow k R 4) (rightFrameAt 4).highIn (7+(R 0).length)=1))

/-- Exact necessary right-end alternatives for the SAME actual return.
No pending FourEdge source is imported, and no arbitrary reverse inlet
is supplied. The two phase2 high recurrences attach the shifted scans. -/
theorem returning_phase_two_four_terminal_state
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) : RightEndpointProfile k R := by
  have hedge (u : Nat) := existingRightEndActual k R hk h u
  have hlen (u : Nat) := actual_length k R hk h u
  have hp := returning_phase_two_six_terminal_profile k R hk h hw
  rcases hp with ⟨pair2,_exit3,pair34,exit5,_pair56,
    high2,high3,high4,high5,_high6⟩
  have ix : 6+(R 0).length+1=7+(R 0).length := by omega
  have iy : 7+(R 0).length+1=8+(R 0).length := by omega
  have ip : 7+(R 0).length-1=6+(R 0).length := by omega
  have l2 : lowAt (fullRow k R 2) (rightFrameAt 2).lowIn
      (6+(R 0).length)≤1 :=
    existingRightEndLowBound _ (hedge 2).1 _ _ (low_in_le 2)
  have l4 : tailLow k R 4≤1 :=
    existingRightEndLowBound _ (hedge 4).1 _ _ (low_in_le 4)
  have xbound : cell (fullRow k R 2) (6+(R 0).length)≤18 :=
    existingRightEndCellBound _ (hedge 2).1 _
  have low2 := existingRightEndLowSucc (fullRow k R 2)
    (rightFrameAt 2).lowIn (6+(R 0).length) (by rw [hlen]; omega)
  rw [ix] at low2
  have high2last := existingRightEndHighSucc (fullRow k R 2)
    (rightFrameAt 2).highIn (7+(R 0).length) (by rw [hlen]; omega)
  rw [iy] at high2last
  have hz2 : highAt (fullRow k R 2) (rightFrameAt 2).highIn
      (8+(R 0).length)=1 := high2
  rw [hz2] at high2last
  have high2prev := existingRightEndHighSucc (fullRow k R 2)
    (rightFrameAt 2).highIn (6+(R 0).length) (by rw [hlen]; omega)
  rw [ix,high2last] at high2prev
  have crop2 : (rightFrameAt 2).targetLeft.length=0 := rfl
  have row2 := right_cap_interior_step 2 (7+(R 0).length)
    (fullRow k R 2) (fullRow k R 3) (hedge 2) (by omega)
    (by rw [hlen]; omega) (by rw [crop2]; omega)
    (by rw [crop2,Nat.sub_zero,hlen]; omega)
  rw [if_pos (show 2%2=0 from by decide),crop2,Nat.sub_zero,ip,
    low2,high2last] at row2
  have hb : tailCell k R 2=1 ∨ tailCell k R 2=10 :=
    pair2.elim (fun h2 => Or.inl h2.1) (fun h2 => Or.inr h2.1)
  have hc : tailCell k R 3=0 ∨ tailCell k R 3=5 :=
    pair34.elim (fun h34 => Or.inl h34.1) (fun h34 => Or.inr h34.1)
  have projection := right_state_scalar
    (cell (fullRow k R 2) (6+(R 0).length))
    (lowAt (fullRow k R 2) (rightFrameAt 2).lowIn (6+(R 0).length))
    (tailCell k R 2) (tailCell k R 3)
    (highAt (fullRow k R 2) (rightFrameAt 2).highIn (6+(R 0).length))
    xbound l2 hb hc high2prev (by simpa only [tailCell,cell] using row2)
  have high4last := existingRightEndHighSucc (fullRow k R 4)
    (rightFrameAt 4).highIn (7+(R 0).length) (by rw [hlen]; omega)
  rw [iy] at high4last
  have hz4 : highAt (fullRow k R 4) (rightFrameAt 4).highIn
      (8+(R 0).length)=0 := high4
  rw [hz4,Nat.add_zero] at high4last
  change highAt (fullRow k R 4) (rightFrameAt 4).highIn
    (7+(R 0).length)=tailCell k R 4/10 at high4last
  refine ⟨l2,l4,high3,exit5,high5,?_⟩
  rcases projection with hzero | ⟨hf,hfive⟩
  · rcases pair34 with h34 | h34
    · right
      left
      exact ⟨hzero.1,hzero.2.1,hzero.2.2.1,h34.1,h34.2.1,
        by rw [high4last,h34.2.2.1]⟩
    · have : False := by omega
      exact this.elim
  · rcases pair34 with h34 | h34
    · have : False := by omega
      exact this.elim
    · have hh4 : highAt (fullRow k R 4) (rightFrameAt 4).highIn
          (7+(R 0).length)=1 := by rw [high4last,h34.2.2.1]
      rcases hf with hf | hf
      · left
        exact ⟨hf.1,hf.2,h34.1,h34.2.1,hh4⟩
      · right
        right
        exact ⟨hf.1,hf.2,h34.1,h34.2.1,hh4⟩

private theorem drop_append_prefix (A B : List Nat) (e : Nat) :
    (A++B).drop (A.length+e)=B.drop e := by
  induction A with
  | nil => simp only [List.nil_append,List.length_nil,Nat.zero_add]
  | cons a A ih =>
    have hs : (a::A).length+e=(A.length+e)+1 := by
      simp only [List.length_cons]
      omega
    rw [hs]
    change (A++B).drop (A.length+e)=B.drop e
    exact ih

private theorem low_suffix_transport (Q : List Nat) (li j : Nat) :
    exitCarry (Q.drop j) (lowAt Q li j)=exitCarry Q li := by
  have hh := (exit_append (Q.take j) (Q.drop j) li).symm
  simpa only [lowAt,List.take_append_drop] using hh

/-- An arbitrary interval end is attached to the complete endpoint by
its SAME omitted suffix. The reverse scan retains the literal phase inlet;
the forward scan retains the actual incoming low carry at that cut.
The complete terminal profile is not substituted for an interior port. -/
theorem returning_interval_end_actual_suffix_ports
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) (r n : Nat)
    (hmargin : r+n≤(R 0).length) :
    TerminalProfile k R ∧
    ∀ u : Nat,
      8+(r+n)≤(fullRow k R u).length ∧
      ((periodicRow (304*k) R u).drop (r+n)).length=(R 0).length-(r+n) ∧
      bounded ((periodicRow (304*k) R u).drop (r+n)) ∧
      lowAt (fullRow k R u) (rightFrameAt u).lowIn (8+(r+n))≤1 ∧
      highAt (fullRow k R u) (rightFrameAt u).highIn (8+(r+n))≤1 ∧
      exitCarry ((periodicRow (304*k) R u).drop (r+n))
        (lowAt (fullRow k R u) (rightFrameAt u).lowIn (8+(r+n)))=
          endLow k R u ∧
      highAt (fullRow k R u) (rightFrameAt u).highIn (8+(r+n))=
        exitCarry ((periodicRow (304*k) R u).drop (r+n)).reverse
          (rightFrameAt u).highIn := by
  refine ⟨returning_phase_two_six_terminal_profile k R hk h hw,?_⟩
  intro u
  have ha := existingRightEndActual k R hk h u
  have hn := actual_length k R hk h u
  have hp := existingRightEndWidth k R hk h u
  have hwlen : (word u).length=8 := (existingRightEndPorts u).1
  have hd : (fullRow k R u).drop (8+(r+n))=
      (periodicRow (304*k) R u).drop (r+n) := by
    have hh := drop_append_prefix (word u) (periodicRow (304*k) R u) (r+n)
    simpa only [fullRow,hwlen] using hh
  have hbhi : (rightFrameAt u).highIn≤1 :=
    (table_shape (u%76) (Nat.mod_lt _ (by decide))).highIn
  refine ⟨by rw [hn]; omega,?_,?_,
    existingRightEndLowBound _ ha.1 _ _ (low_in_le u),
    existingRightEndHighBound _ ha.1 _ _ hbhi,?_,?_⟩
  · simp only [List.length_drop,hp]
  · intro x hx
    exact ha.1 x (List.mem_append_right _ (List.mem_of_mem_drop hx))
  · have hh := low_suffix_transport (fullRow k R u)
      (rightFrameAt u).lowIn (8+(r+n))
    rw [hd] at hh
    exact hh.trans (end_low_eq k R hk h u).symm
  · change exitCarry ((fullRow k R u).drop (8+(r+n))).reverse
        (rightFrameAt u).highIn=_
    rw [hd]

end NeutralNineCap.EightBulkRightBoundaryPorts

#print axioms NeutralNineCap.EightBulkRightBoundaryPorts.returning_phase_two_six_terminal_profile
#print axioms NeutralNineCap.EightBulkRightBoundaryPorts.returning_phase_two_four_terminal_state
#print axioms NeutralNineCap.EightBulkRightBoundaryPorts.returning_interval_end_actual_suffix_ports
