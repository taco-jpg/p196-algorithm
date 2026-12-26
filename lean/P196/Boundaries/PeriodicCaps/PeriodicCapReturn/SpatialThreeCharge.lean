import P196.Boundaries.Seam228.SpatialThreeBulk.Mass
import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.Width

/-! Alternating charge of the actual spatial-three RIGHT caps.
The generic raw-window charge and existing physical-field certificates are
reused. The final result uses the real 682-to-683-to-zero edges of a
684-row return. No shorter-period cap identification is assumed. -/
namespace PeriodicCapReturn.SpatialThreeCharge

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N228SpatialThreeBulk Agent2Exterior PaperMod11

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Offset before removing the nonconstant three-cell collar.
The sign is the parity of the complete source word, not the free cap. -/
def frameOffset (f : CapFrame) (cL cR d v : Nat) (sign : Int) : Int :=
  paritySign f.targetLeft.length *
    ((cL:Int)+paritySign f.highLeft0.length*(cR:Int)+
      sign*((f.lowHead0.headD 0:Int)+paritySign f.highLeft0.length*
        (alternatingSum f.highRight0-(f.highIn:Int)))+
      alternatingSum (List.replicate f.highLeft0.length d)-
      alternatingSum (List.replicate f.targetLeft.length v))-
    sign*alternatingSum f.targetRight

private theorem full_right_charge (f : CapFrame) (X Y : List Nat)
    (cL cR d v : Nat) (hf : Shape f) (hF : RightFields f)
    (hc : cL≤1) (hHigh : exitCarry X.reverse f.highIn=cR)
    (hlen : X.length=Y.length)
    (h : Accept (PeriodicCapGluing.rightFrame f cL d v) X Y) :
    alternatingSum Y%11 =
      (chargeCoefficient f*alternatingSum X+
        frameOffset f cL cR d v (paritySign X.length))%11 := by
  have he : exitCarry X cL≤1 := exit_bound X cL hc h.1
  have hpad : (if exitCarry X cL=0 then f.lowHead0 else f.lowHead1)=
      [f.lowHead0.headD 0+exitCarry X cL] := by
    have hb : exitCarry X cL=0 ∨ exitCarry X cL=1 := by omega
    rcases hb with hb | hb
    · simpa only [hb,ite_true,Nat.add_zero] using hF.1
    · simpa only [hb,Nat.one_ne_zero,ite_false] using hF.2.1
  have hwin := h.2.2.1
  change window X cL f.highIn
    (if exitCarry X cL=0 then f.lowHead0 else f.lowHead1)
    (if exitCarry X.reverse f.highIn=0 then List.replicate f.highLeft0.length d
      else List.replicate f.highLeft0.length d)
    (if exitCarry X cL=0 then f.highRight0 else f.highRight1) =
      List.replicate f.targetLeft.length v++Y++f.targetRight at hwin
  simp only [ite_self,hpad,hF.2.2] at hwin
  have hw := window_charge X [f.lowHead0.headD 0+exitCarry X cL]
    (List.replicate f.highLeft0.length d) f.highRight0 cL f.highIn
    (by simpa only [List.length_cons,List.length_nil,List.length_replicate]
      using hf.highSum.symm)
  rw [hwin,hHigh] at hw
  simp only [alternatingSum_append,alternatingSum,List.length_append,
    List.length_cons,List.length_nil,List.length_replicate,paritySign_add,
    Int.ofNat_add,Int.sub_zero,Int.zero_add,Int.add_zero] at hw
  rw [← hlen] at hw
  unfold chargeCoefficient frameOffset
  rcases paritySign_cases X.length with hs | hs <;>
    rcases paritySign_cases f.highLeft0.length with ha | ha <;>
    rcases paritySign_cases f.targetLeft.length with hb | hb <;>
    simp only [hs,ha,hb,Int.one_mul,Int.mul_one,Int.neg_mul,Int.mul_neg,
      Int.neg_neg,Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at hw ⊢ <;>
    omega

/-- Removing the odd-length collar reverses the free-cap charge.
The two reset ports need not be equal. -/
def rightOffset (t s : Nat) (sign : Int) : Int :=
  let f := tableFrame (t%76)
  alternatingSum (word (t+1) s)-
    chargeCoefficient f*alternatingSum (word t s)-
    frameOffset f (lowIn t s) (highIn t s) (highDigit t (s+2))
      (cell (t+1) (s+2)) (-sign)

/-- Every actual physical edge gives the charge law at arbitrary free width.
Width equality is obtained from the existing literal-width theorem. -/
theorem right_charge_step (t s : Nat) (R Z : List Nat)
    (h : Accept (rightFrameAt t s) (word t s++R) (word (t+1) s++Z)) :
    alternatingSum Z%11 =
      (chargeCoefficient (tableFrame (t%76))*alternatingSum R+
        rightOffset t s (paritySign R.length))%11 := by
  let f := tableFrame (t%76)
  have hf := table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hR : bounded R := by
    intro x hx
    exact h.1 x (List.mem_append_right (word t s) hx)
  have hh : exitCarry (word t s++R).reverse f.highIn=highIn t s :=
    (tile t s).right_exit R _ hR hf.highIn
  have hc : lowIn t s≤1 := (actual_bulk_facts t s).2.2.1
  have hw := accepted_shape_width _ _ _
    (PeriodicCapReturn.Dynamics.right_shape (fun u=>tile u s) t) h
  have he := full_right_charge f (word t s++R) (word (t+1) s++Z)
    (lowIn t s) (highIn t s) (highDigit t (s+2)) (cell (t+1) (s+2))
    hf (actual_right_fields t) hc hh hw
    (by simpa only [right_frame_formula] using h)
  have hW : (word t s).length=3 := rfl
  have hV : (word (t+1) s).length=3 := rfl
  simp only [alternatingSum_append,List.length_append,hW,hV,paritySign_add,
    show paritySign 3=(-1:Int) from rfl,Int.neg_mul,Int.one_mul,
    Int.mul_add,Int.mul_neg] at he
  dsimp only [f,rightOffset] at he ⊢
  omega

/-- The physical clock has period228, while the cap rows remain independent
through all684 actual edges, including the final closing edge. -/
theorem returning_right_charge_step684 (s : Nat) (R : Nat → List Nat)
    (h : PeriodicCapReturn.RightCaps 684 (fun t=>tile t s) R)
    (t : Nat) (ht : t<684) :
    alternatingSum (R ((t+1)%684))%11 =
      (chargeCoefficient (tableFrame (t%76))*alternatingSum (R t)+
        rightOffset t s (paritySign (R t).length))%11 :=
  right_charge_step t s (R t) (R ((t+1)%684)) (h t ht)

def rootResidue (width s : Nat) : Int :=
  (if width%2=0 then [10,3,1] else [3,7,5]).getD (s%3) 0

private theorem coefficient682 :
    chargeCoefficient (tableFrame (682%76))=0 := rfl

private theorem coefficient683 :
    chargeCoefficient (tableFrame (683%76))=(-2:Int) := rfl

private theorem offset_mod_cut (t s : Nat) (sign : Int) :
    rightOffset t (s%3) sign=rightOffset t s sign := by
  simp only [rightOffset,frameOffset,word,lowIn,highIn,highDigit,cell,
    Nat.add_mod,Nat.mod_mod]

/-- Six new scalar residue checks, not a repeated physical-frame census. -/
private theorem closing_table : ∀ s : Fin 3, ∀ p : Fin 2,
    ((-2)*rightOffset 682 s.val (if p.val=0 then 1 else -1)+
      rightOffset 683 s.val (if p.val=0 then 1 else -1))%11 =
        rootResidue p.val s.val := by
  decide +kernel

/-- Necessary constructor filter for every spatial cut and every cap width.
The complete original return supplies both closing edges and automatic
constant width. There is no extra carry, alignment or row-period premise. -/
theorem returning_right_root_charge684 (s : Nat) (R : Nat → List Nat)
    (h : PeriodicCapReturn.RightCaps 684 (fun t=>tile t s) R) :
    alternatingSum (R 0)%11=rootResidue (R 0).length s := by
  have hW := PeriodicCapReturn.Dynamics.right_caps_constant_width 684
    (fun t=>tile t s) (by intro t; rfl) R h
  have hA := returning_right_charge_step684 s R h 682 (by decide)
  have hB := returning_right_charge_step684 s R h 683 (by decide)
  have hA' : alternatingSum (R 683)%11 =
      rightOffset 682 s (paritySign (R 0).length)%11 := by
    simpa only [show (682+1)%684=683 from rfl,coefficient682,
      Int.zero_mul,Int.zero_add,hW 682 (by decide)] using hA
  have hB' : alternatingSum (R 0)%11 =
      ((-2)*alternatingSum (R 683)+
        rightOffset 683 s (paritySign (R 0).length))%11 := by
    simpa only [show (683+1)%684=0 from rfl,coefficient683,
      hW 683 (by decide)] using hB
  have he : alternatingSum (R 0)%11 =
      ((-2)*rightOffset 682 s (paritySign (R 0).length)+
        rightOffset 683 s (paritySign (R 0).length))%11 := by omega
  rw [← offset_mod_cut 682 s,← offset_mod_cut 683 s] at he
  simp only [paritySign_mod] at he
  have ht := closing_table ⟨s%3,Nat.mod_lt _ (by decide)⟩
    ⟨(R 0).length%2,Nat.mod_lt _ (by decide)⟩
  have hr : alternatingSum (R 0)%11 =
      rootResidue ((R 0).length%2) (s%3) := he.trans ht
  simpa only [rootResidue,Nat.mod_mod] using hr

theorem checked_right_root_charge684 (s : Nat) (left right : List (List Nat))
    (h : PeriodicCapReturn.capsB 684 (fun t=>tile t s) left right=true) :
    alternatingSum (right.getD 0 [])%11 =
      rootResidue (right.getD 0 []).length s :=
  returning_right_root_charge684 s (fun t=>right.getD t [])
    (PeriodicCapReturn.capsB_sound 684 (fun t=>tile t s) left right h).2

#print axioms right_charge_step
#print axioms returning_right_charge_step684
#print axioms returning_right_root_charge684
#print axioms checked_right_root_charge684
end PeriodicCapReturn.SpatialThreeCharge
