import P196.Boundaries.Seam228.SpatialThreeBulk.Caps
import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.Width
import P196.Boundaries.UniformCaps.UniformCapAccounting.LeftPhase
import Lean

/-! Alternating charge of actual spatial-three LEFT caps.
The original prefix guard selects the high pad and its actual carry.
The physical clock and the three-cell reset ports are unchanged. -/
namespace PeriodicCapReturn.SpatialThreeLeftCharge

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N228SpatialThreeBulk Agent2Exterior PaperMod11

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Reference the existing private certificate; do not rerun its76 cases. -/
private theorem actual_left_fields (t : Nat) :
    LeftFields (tableFrame (t%76)) := by
  have hf : ∀ i : Fin 76, LeftFields (tableFrame i.val) := by
    run_tac
      let n := Lean.mkPrivateNameCore `P196.Boundaries.UniformCaps.UniformCapAccounting.LeftPhase
        `N76UniformCapAccounting.table_left_fields
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))
  exact hf ⟨t%76,Nat.mod_lt _ (by decide)⟩

/-- Full-word offset with independent reset carries and boundary digits. -/
def frameOffset (f : CapFrame) (cL cR lowB highB v : Nat) (sign : Int) : Int :=
  paritySign f.targetLeft.length *
    ((f.lowIn:Int)+leftBoundaryCharge f-sign*(cL:Int)-
      paritySign f.highLeft0.length*sign*(cR:Int)+sign*(lowB:Int)+
      paritySign f.highLeft0.length*sign*
        alternatingSum (List.replicate f.highRight0.length highB)-
      alternatingSum f.targetLeft)-
    sign*alternatingSum (List.replicate f.targetRight.length v)

private theorem full_left_charge (f : CapFrame) (X Y : List Nat)
    (cL cR lowB highB v : Nat) (hf : Shape f) (hF : LeftFields f)
    (hc : cR≤1) (hLow : exitCarry X f.lowIn=cL)
    (hlen : X.length=Y.length)
    (h : Accept (PeriodicCapGluing.leftFrame f cR lowB highB v) X Y) :
    alternatingSum Y%11 =
      (chargeCoefficient f*alternatingSum X+
        frameOffset f cL cR lowB highB v (paritySign X.length))%11 := by
  let H := if exitCarry X.reverse cR=0 then f.highLeft0 else f.highLeft1
  have he : exitCarry X.reverse cR≤1 :=
    exit_bound X.reverse cR hc
      (by simpa only [bounded,List.mem_reverse] using h.1)
  have hguard := h.2.1
  change (if exitCarry X.reverse cR=0 then f.prefix0 else f.prefix1)=true at hguard
  have hboundary := hF ⟨exitCarry X.reverse cR,by omega⟩ hguard
  change paritySign f.highLeft0.length*(exitCarry X.reverse cR:Int)+
    alternatingSum H=leftBoundaryCharge f at hboundary
  have hH : H.length=f.highLeft0.length := by
    dsimp only [H]
    split <;> simp only [hf.highLeft]
  have hwin := h.2.2.1
  change window X f.lowIn cR
    (if exitCarry X f.lowIn=0 then [lowB] else [lowB]) H
    (if exitCarry X f.lowIn=0 then List.replicate f.highRight0.length highB
      else List.replicate f.highRight0.length highB) =
      f.targetLeft++Y++List.replicate f.targetRight.length v at hwin
  simp only [ite_self] at hwin
  have hw := window_charge X [lowB] H (List.replicate f.highRight0.length highB)
    f.lowIn cR (by simpa only [List.length_cons,List.length_nil,
      List.length_replicate,hH] using hf.highSum.symm)
  rw [hwin,hLow,hH] at hw
  simp only [alternatingSum_append,alternatingSum,List.length_append,
    List.length_cons,List.length_nil,List.length_replicate,paritySign_add,
    Int.ofNat_add,Int.sub_zero,Int.zero_add,Int.add_zero] at hw
  rw [← hlen] at hw
  unfold chargeCoefficient frameOffset
  rcases paritySign_cases X.length with hs | hs <;>
    rcases paritySign_cases f.highLeft0.length with ha | ha <;>
    rcases paritySign_cases f.targetLeft.length with hb | hb <;>
    simp only [hs,ha,hb,Int.one_mul,Int.mul_one,Int.neg_mul,Int.mul_neg,
      Int.neg_neg,Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero]
        at hw hboundary ⊢ <;> omega

def leftOffset (t s : Nat) (sign : Int) : Int :=
  let f := tableFrame (t%76)
  chargeCoefficient f*(sign*alternatingSum (word t s))+
    frameOffset f (lowIn t s) (highIn t s) (lowDigit t s) (highDigit t s)
      (cell (t+1) s) (-sign)-
    sign*alternatingSum (word (t+1) s)

/-- The exact actual edge supplies both reset ports and its prefix guard.
The source and target free widths are equal by the existing width theorem. -/
theorem left_charge_step (t s : Nat) (P Z : List Nat)
    (h : Accept (leftFrameAt t s) (P++word t s) (Z++word (t+1) s)) :
    alternatingSum Z%11 =
      (chargeCoefficient (tableFrame (t%76))*alternatingSum P+
        leftOffset t s (paritySign P.length))%11 := by
  let f := tableFrame (t%76)
  have hf := table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hP : bounded P := by
    intro x hx
    exact h.1 x (List.mem_append_left (word t s) hx)
  have hl : exitCarry (P++word t s) f.lowIn=lowIn t s :=
    (tile t s).left_exit P _ hP hf.lowIn
  have hc : highIn t s≤1 := (actual_bulk_facts t s).2.2.2.1
  have hw := accepted_shape_width _ _ _
    (PeriodicCapReturn.Dynamics.left_shape (fun u=>tile u s) t) h
  have he := full_left_charge f (P++word t s) (Z++word (t+1) s)
    (lowIn t s) (highIn t s) (lowDigit t s) (highDigit t s) (cell (t+1) s)
    hf (actual_left_fields t) hc hl hw
    (by simpa only [left_frame_formula] using h)
  have hW : (word t s).length=3 := rfl
  have hV : (word (t+1) s).length=3 := rfl
  have hlen : P.length=Z.length := by
    have hh := hw
    simp only [List.length_append,hW,hV] at hh
    omega
  simp only [alternatingSum_append,List.length_append,hW,hV,paritySign_add,
    show paritySign 3=(-1:Int) from rfl,Int.mul_neg,Int.mul_one,
    Int.mul_add] at he
  rw [← hlen] at he
  dsimp only [f,leftOffset] at he ⊢
  omega

theorem returning_left_charge_step684 (s : Nat) (P : Nat → List Nat)
    (h : PeriodicCapReturn.LeftCaps 684 (fun t=>tile t s) P)
    (t : Nat) (ht : t<684) :
    alternatingSum (P ((t+1)%684))%11 =
      (chargeCoefficient (tableFrame (t%76))*alternatingSum (P t)+
        leftOffset t s (paritySign (P t).length))%11 :=
  left_charge_step t s (P t) (P ((t+1)%684)) (h t ht)

def rootResidue (width s : Nat) : Int :=
  (if width%2=0 then [1,8,10] else [3,7,5]).getD (s%3) 0

private theorem coefficient682 :
    chargeCoefficient (tableFrame (682%76))=0 := rfl

private theorem coefficient683 :
    chargeCoefficient (tableFrame (683%76))=(-2:Int) := rfl

private theorem offset_mod_cut (t s : Nat) (sign : Int) :
    leftOffset t (s%3) sign=leftOffset t s sign := by
  simp only [leftOffset,frameOffset,word,lowIn,highIn,lowDigit,highDigit,cell,
    Nat.add_mod,Nat.mod_mod]

private theorem closing_table : ∀ s : Fin 3, ∀ p : Fin 2,
    ((-2)*leftOffset 682 s.val (if p.val=0 then 1 else -1)+
      leftOffset 683 s.val (if p.val=0 then 1 else -1))%11 =
        rootResidue p.val s.val := by
  decide +kernel

/-- Necessary root charge for the complete original684 LEFT return.
All spatial cuts and all free widths are covered, with no supplied carry
trace, independent prefix choice or shorter-period row identification. -/
theorem returning_left_root_charge684 (s : Nat) (P : Nat → List Nat)
    (h : PeriodicCapReturn.LeftCaps 684 (fun t=>tile t s) P) :
    alternatingSum (P 0)%11=rootResidue (P 0).length s := by
  have hW := PeriodicCapReturn.Dynamics.left_caps_constant_width 684
    (fun t=>tile t s) (by intro t; rfl) P h
  have hA := returning_left_charge_step684 s P h 682 (by decide)
  have hB := returning_left_charge_step684 s P h 683 (by decide)
  have hA' : alternatingSum (P 683)%11 =
      leftOffset 682 s (paritySign (P 0).length)%11 := by
    simpa only [show (682+1)%684=683 from rfl,coefficient682,
      Int.zero_mul,Int.zero_add,hW 682 (by decide)] using hA
  have hB' : alternatingSum (P 0)%11 =
      ((-2)*alternatingSum (P 683)+
        leftOffset 683 s (paritySign (P 0).length))%11 := by
    simpa only [show (683+1)%684=0 from rfl,coefficient683,
      hW 683 (by decide)] using hB
  have he : alternatingSum (P 0)%11 =
      ((-2)*leftOffset 682 s (paritySign (P 0).length)+
        leftOffset 683 s (paritySign (P 0).length))%11 := by omega
  rw [← offset_mod_cut 682 s,← offset_mod_cut 683 s] at he
  simp only [paritySign_mod] at he
  have ht := closing_table ⟨s%3,Nat.mod_lt _ (by decide)⟩
    ⟨(P 0).length%2,Nat.mod_lt _ (by decide)⟩
  have hr : alternatingSum (P 0)%11 =
      rootResidue ((P 0).length%2) (s%3) := he.trans ht
  simpa only [rootResidue,Nat.mod_mod] using hr

theorem checked_left_root_charge684 (s : Nat) (left right : List (List Nat))
    (h : PeriodicCapReturn.capsB 684 (fun t=>tile t s) left right=true) :
    alternatingSum (left.getD 0 [])%11 =
      rootResidue (left.getD 0 []).length s :=
  returning_left_root_charge684 s (fun t=>left.getD t [])
    (PeriodicCapReturn.capsB_sound 684 (fun t=>tile t s) left right h).1

#print axioms left_charge_step
#print axioms returning_left_charge_step684
#print axioms returning_left_root_charge684
#print axioms checked_left_root_charge684
end PeriodicCapReturn.SpatialThreeLeftCharge
