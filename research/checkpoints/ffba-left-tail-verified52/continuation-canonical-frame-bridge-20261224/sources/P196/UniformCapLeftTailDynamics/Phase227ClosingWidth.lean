import P196.UniformCapLeftTailDynamics.Phase227ClosingSuffix

/-! A symbolic minimum width for the selected uniform-six LEFT branch.
The paired actual prefix exits rule out zero and one preceding cells.
For two cells, the full closing target-left border13 contradicts an even
first output. No finite census or extra periodic-cap premise is used. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The actual preceding prefix needs at least three coefficients.
Its coefficient bounds are inherited from the complete physical Accept;
the two displayed ports belong to that same prefix. -/
theorem phase227_closing_prefix_length_ge_three (P Z : List Nat)
    (h : Accept (leftFrame (tableFrame 75) 1 1 2)
      (P++[9,12,12,10,10]) Z)
    (hlo : exitCarry P 1=1) (hhi : exitCarry P.reverse 1=0) :
    3≤P.length := by
  cases P with
  | nil => simp [exitCarry] at hhi
  | cons a A =>
    cases A with
    | nil =>
      change (a+1)/10=1 at hlo
      change (a+1)/10=0 at hhi
      omega
    | cons b B =>
      cases B with
      | cons c C => simp
      | nil =>
        have ha18 : a≤18 := h.1 a (by simp)
        have hb18 : b≤18 := h.1 b (by simp)
        change (b+(a+1)/10)/10=1 at hlo
        change (a+(b+1)/10)/10=0 at hhi
        have ha8 : a≤8 := by omega
        have hb10 : 10≤b := by omega
        have hcb : (b+1)/10=1 := by omega
        have ham : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
        have hl : (tableFrame 75).lowIn=1 := rfl
        have hH0 : (tableFrame 75).highLeft0=[] := rfl
        have hH1 : (tableFrame 75).highLeft1=[] := rfl
        have hR : (tableFrame 75).highRight0.length=1 := rfl
        have hTL : (tableFrame 75).targetLeft=[13] := rfl
        have hTR : (tableFrame 75).targetRight=[] := rfl
        have hw : window ([a,b]++[9,12,12,10,10]) 1 1 [1] [] [1] =
            [13]++Z := by
          simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
            List.length_nil,List.replicate_succ,List.replicate_zero,
            ite_self,List.append_nil] using h.2.2.1
        have hh := congrArg (fun W : List Nat => W.headD 0) hw
        change (a+1)%10+(a+(b+1)/10)%10=13 at hh
        have hhead : (a+1)+(a+1)=13 := by
          simpa only [hcb,ham] using hh
        omega

/-- The selected actual closing/opening pattern requires at least six
free root coefficients. Both prefix ports and the closing suffix are
reused from the same original 227-to-zero edge. -/
theorem returning_left_closing_width_ge_six
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 P1 : List Nat)
    (hs0 : Q 0=P0++[6,6,2]) (hs1 : Q 1=P1++[6,12,8]) :
    6≤(Q 0).length := by
  obtain ⟨P,_,hsource,_,_,hlo,hhi⟩ :=
    returning_left_closing_prefix_ports Q h P0 P1 hs0 hs1
  have h227 := h 227 (by decide)
  change leftCapStep 227 0 (Q 227) (Q 0) at h227
  have hwidth := left_cap_step_width 227 0 (Q 227) (Q 0) h227
  have hA : Accept (leftFrame (tableFrame 75) 1 1 2)
      (P++[9,12,12,10,10]) (Q 0++[2,2]) := by
    change Accept (leftFrame (tableFrame 75) 1 1 2)
      (Q 227++[10,10]) (Q 0++[2,2]) at h227
    rw [hsource] at h227
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h227
  have hlen := phase227_closing_prefix_length_ge_three P (Q 0++[2,2]) hA hlo hhi
  rw [hsource] at hwidth
  simp only [List.length_append,List.length_cons,List.length_nil] at hwidth
  omega

#print axioms phase227_closing_prefix_length_ge_three
#print axioms returning_left_closing_width_ge_six
end UniformCapLeftTailDynamics
