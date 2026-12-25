import P196.NeutralNineCap.EightBulkPrefixReturn

/-! The terminal output of one complete even-shape right-cap edge.
The raw index is the complete source length, so this proof uses the full
window equality and its zip/append boundary, not an interior-column rule.
All exits are scans of the actual source row. No clock table is evaluated,
no inlet is replaced, and no cap exclusion or period reduction is claimed.

SOURCE ONLY: this new module has not been compiled.
-/
namespace NeutralNineCap.EightBulkEvenTerminalBoundary

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingTerminalRightFields" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkMass
    `NeutralNineCap.EightBulkMass.right_fields))

/-- A synchronized zip reads the first two suffix entries immediately
after the two equally long prefixes. -/
private theorem zip_prefix_terminal (A B : List Nat) (a b : Nat)
    (L R : List Nat) (hlen : A.length=B.length) :
    ((List.zipWith Nat.add (A++a::L) (B++b::R)).drop A.length).headD 0=a+b := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons y B =>
      simp only [List.length_nil,List.length_cons] at hlen <;> omega
  | cons x A ih =>
    cases B with
    | nil =>
      simp only [List.length_nil,List.length_cons] at hlen <;> omega
    | cons y B =>
      have htail : A.length=B.length := by
        simp only [List.length_cons] at hlen <;> omega
      change ((List.zipWith Nat.add (A++a::L) (B++b::R)).drop A.length).headD 0=a+b
      exact ih B htail

/-- The initial reverse scan digit of the last source cell becomes the
last displayed reverse digit. The extra high-left entry puts it exactly
at raw index source.length. -/
private theorem window_last_output (P : List Nat) (a li hi highPad lowPad : Nat)
    (L R : List Nat) :
    ((window (P++[a]) li hi (lowPad::L) [highPad] R).drop (P++[a]).length).headD 0=
      lowPad+(a+hi)%10 := by
  have hreverse :
      (digits (P++[a]).reverse hi).reverse=
        (digits P.reverse ((a+hi)/10)).reverse++[(a+hi)%10] := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits]
  change ((List.zipWith Nat.add (digits (P++[a]) li++lowPad::L)
    (highPad::((digits (P++[a]).reverse hi).reverse++R))).drop (P++[a]).length).headD 0=_
  rw [hreverse]
  have hlen : (digits (P++[a]) li).length=
      (highPad::(digits P.reverse ((a+hi)/10)).reverse).length := by
    simp only [digits_length,List.length_append,List.length_cons,
      List.length_nil,List.length_reverse] <;> omega
  have hzip := zip_prefix_terminal (digits (P++[a]) li)
    (highPad::(digits P.reverse ((a+hi)/10)).reverse)
    lowPad ((a+hi)%10) L R hlen
  simpa only [List.append_assoc,List.singleton_append,digits_length] using hzip

private theorem window_terminal_head (Q L R : List Nat) (li hi highPad : Nat)
    (hQ : Q≠[]) (hL : L≠[]) :
    ((window Q li hi L [highPad] R).drop Q.length).headD 0=
      L.headD 0+(Q.reverse.headD 0+hi)%10 := by
  cases hreverse : Q.reverse with
  | nil =>
    have hnil : Q=[] := by
      have hh := congrArg List.reverse hreverse
      simpa only [List.reverse_reverse,List.reverse_nil] using hh
    exact False.elim (hQ hnil)
  | cons a P =>
    have hsplit : Q=P.reverse++[a] := by
      have hh := congrArg List.reverse hreverse
      simpa only [List.reverse_reverse,List.reverse_cons] using hh
    cases L with
    | nil => exact False.elim (hL rfl)
    | cons lowPad L =>
      change ((window Q li hi (lowPad::L) [highPad] R).drop Q.length).headD 0=
        lowPad+(a+hi)%10
      rw [hsplit]
      exact window_last_output P.reverse a li hi highPad lowPad L R

private theorem terminal_of_window (Q Z L R targetRight : List Nat)
    (li hi highPad : Nat) (hQ : Q≠[]) (hL : L≠[])
    (hlen : Q.length=Z.length)
    (hout : window Q li hi L [highPad] R=Z++targetRight) :
    targetRight.headD 0=L.headD 0+(Q.reverse.headD 0+hi)%10 := by
  have hlast := window_terminal_head Q L R li hi highPad hQ hL
  rw [hout,hlen] at hlast
  have hdrop : (Z++targetRight).drop Z.length=targetRight := by
    induction Z with
    | nil => rfl
    | cons z Z ih => exact ih
  rw [hdrop] at hlast
  exact hlast

/-- New terminal boundary equality for the SAME complete physical edge.
The cap is nonempty, the target-left crop is zero, the actual high-left
shape has one entry, and the complete target has the source length.
The last source value is written as source.reverse.headD 0.

The original accepted right_fields theorem supplies the actual low-head
selection. This statement does not assume or establish a two-edge fiber
bound, return existence, period shortening, or a global cap exclusion. -/
theorem even_edge_last_output (t : Nat) (R Z : List Nat)
    (hR : 0<R.length)
    (h : Accept (rightFrameAt t) (word t++R) Z)
    (hleft : (tableFrame (t%76)).targetLeft.length=0)
    (heven : (tableFrame (t%76)).highLeft0.length=1)
    (hlen : (word t++R).length=Z.length) :
    (tableFrame (t%76)).targetRight.headD 0=
      (tableFrame (t%76)).lowHead0.headD 0+
        exitCarry (word t++R) (lowIn t)+
        ((word t++R).reverse.headD 0+(tableFrame (t%76)).highIn)%10 := by
  let f := tableFrame (t%76)
  let X := word t++R
  have hF := existingTerminalRightFields
    (show Fin 76 from ⟨t%76,Nat.mod_lt _ (by omega)⟩)
  change f.lowHead0=[f.lowHead0.headD 0] ∧
    f.lowHead1=[f.lowHead0.headD 0+1] ∧ f.highRight1=f.highRight0 at hF
  have hH : f.highLeft0.length=1 := heven
  have hc : f.targetLeft.length=0 := hleft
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
        [f.lowHead0.headD 0+exitCarry X (lowIn t)] [highA t] f.highRight0 := by
    change window X (lowIn t) f.highIn
      (if exitCarry X (lowIn t)=0 then f.lowHead0 else f.lowHead1)
      (if exitCarry X.reverse f.highIn=0 then
          List.replicate f.highLeft0.length (highA t)
        else List.replicate f.highLeft0.length (highA t))
      (if exitCarry X (lowIn t)=0 then f.highRight0 else f.highRight1)=_
    simp only [ite_self,hpad,hF.2.2,hH,
      List.replicate_succ,List.replicate_zero]
  have hout : frameWindow (rightFrameAt t) X=Z++f.targetRight := by
    have hh := h.2.2.1
    change frameWindow (rightFrameAt t) X=
      List.replicate f.targetLeft.length (vPrev t)++Z++f.targetRight at hh
    simpa only [hc,List.replicate_zero,List.nil_append] using hh
  rw [hwin] at hout
  have hX : X≠[] := by
    intro hn
    have hz : X.length=0 := congrArg List.length hn
    simp only [X,List.length_append] at hz <;> omega
  have hL : [f.lowHead0.headD 0+exitCarry X (lowIn t)]≠[] := by
    intro hn
    cases hn
  have hterminal := terminal_of_window X Z
    [f.lowHead0.headD 0+exitCarry X (lowIn t)] f.highRight0 f.targetRight
    (lowIn t) f.highIn (highA t) hX hL hlen hout
  exact hterminal

#print axioms even_edge_last_output

end NeutralNineCap.EightBulkEvenTerminalBoundary
