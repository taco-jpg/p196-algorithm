import P196.NeutralNineCap.EightBulkCuts
import P196.N76LiteralBridge.AlternatingTransport
import P196.N152CarrySeparation.RenewalPrefixBarrier
import Lean.PrivateName

/-! A root charge for the actual eight-cell physical right cap. The two
closing edges use the existing generic frame charge, accepted-length law,
and checked high-exit reset. No normalization table or temporal reset proof
is reproduced. The cap rows remain independent throughout304*k steps.
-/
namespace NeutralNineCap.EightBulkRootCharge

open Agent2Exterior PaperMod11
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.AlternatingCharge
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingEightChargeFrameCongr" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkCuts
    `NeutralNineCap.EightBulkCuts.base_frame_congr))

macro "existingEightChargeWordCongr" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkCuts
    `NeutralNineCap.EightBulkCuts.base_word_congr))

/- These two records are definitionally the actual302 and303 frames.
They expose their selected pads to the generic accounting theorem. -/
private def preclosingFrame : PeriodicCapGluing.CapFrame :=
  ⟨1,1,0,[0],[4],[],true,true,[1],[4],[],true,true,[],[2]⟩

private def closingFrame : PeriodicCapGluing.CapFrame :=
  ⟨0,0,1,[2],[],[2],true,true,[3],[],[2],true,true,[9],[]⟩

private theorem frame302 : rightFrameAt 302=preclosingFrame := rfl
private theorem frame303 : rightFrameAt 303=closingFrame := rfl

private theorem preclosing_geometry (l h : Nat) :
    Geometry preclosingFrame l h := by
  by_cases hl : l=0 <;> by_cases hh : h=0 <;>
    simp [Geometry,lowPad,highPad,rightPad,preclosingFrame,hl,hh]

private theorem closing_geometry (l h : Nat) :
    Geometry closingFrame l h := by
  by_cases hl : l=0 <;> by_cases hh : h=0 <;>
    simp [Geometry,lowPad,highPad,rightPad,closingFrame,hl,hh]

private theorem preclosing_width (R Z : List Nat)
    (h : Accept (rightFrameAt 302) (word 302++R) (word 303++Z)) :
    Z.length=R.length := by
  rw [frame302] at h
  have hl := RenewalPrefixBarrier.accepted_length preclosingFrame
    (word 302++R) (word 303++Z) (by decide) h
  have hs : (word 302).length=8 := rfl
  have ht : (word 303).length=8 := rfl
  simp only [List.length_append,hs,ht] at hl
  omega

private theorem closing_width (R Z : List Nat)
    (h : Accept (rightFrameAt 303) (word 303++R) (word 0++Z)) :
    Z.length=R.length := by
  rw [frame303] at h
  have hl := RenewalPrefixBarrier.accepted_length closingFrame
    (word 303++R) (word 0++Z) (by decide) h
  have hs : (word 303).length=8 := rfl
  have ht : (word 0).length=8 := rfl
  simp only [List.length_append,hs,ht] at hl
  omega

/-- The actual even closing phase resets the free-cap alternating charge.
The source and target tails may have arbitrary finite length. -/
theorem right302_charge (R Z : List Nat)
    (h : Accept (rightFrameAt 302) (word 302++R) (word 303++Z)) :
    alternatingSum Z%11=(5-paritySign Z.length)%11 := by
  have hl := preclosing_width R Z h
  have hb : bounded R := by
    intro x hx
    exact h.1 x (List.mem_append_right _ hx)
  have hh := right_collar_high_exit 302 R 1 hb (by decide)
  change exitCarry (word 302++R).reverse 1=0 at hh
  have hhr : exitCarry (R.reverse++(word 302).reverse) 1=0 := by
    simpa only [List.reverse_append] using hh
  have he := exit_bound (word 302++R) 1 (by decide) h.1
  have hc : exitCarry (word 302++R) 1=0 ∨
      exitCarry (word 302++R) 1=1 := by omega
  have hws : alternatingSum (word 302)=22 := rfl
  have hwt : alternatingSum (word 303)= -11 := rfl
  have hls : (word 302).length=8 := rfl
  have hlt : (word 303).length=8 := rfl
  rw [frame302] at h
  have ha := frame_charge preclosingFrame (word 302++R) (word 303++Z) h
    (preclosing_geometry _ _)
  rw [hl]
  rcases hc with hc|hc
  all_goals
    rcases paritySign_cases R.length with hp|hp
    all_goals
      simp [slope,offset,lowPad,highPad,rightPad,preclosingFrame,hh,hhr,hc,
        alternatingSum_append,hws,hwt,hls,hlt,paritySign_add,paritySign,hp,
        alternatingSum] at ha ⊢
      omega

/-- The actual final physical crop and both exterior pads are retained. -/
theorem right303_charge (R Z : List Nat)
    (h : Accept (rightFrameAt 303) (word 303++R) (word 0++Z)) :
    alternatingSum Z%11=
      (-2*alternatingSum R+9-4*paritySign Z.length)%11 := by
  have hl := closing_width R Z h
  have hb : bounded R := by
    intro x hx
    exact h.1 x (List.mem_append_right _ hx)
  have hh := right_collar_high_exit 303 R 0 hb (by decide)
  change exitCarry (word 303++R).reverse 0=0 at hh
  have hhr : exitCarry (R.reverse++(word 303).reverse) 0=0 := by
    simpa only [List.reverse_append] using hh
  have he := exit_bound (word 303++R) 0 (by decide) h.1
  have hc : exitCarry (word 303++R) 0=0 ∨
      exitCarry (word 303++R) 0=1 := by omega
  have hws : alternatingSum (word 303)= -11 := rfl
  have hwt : alternatingSum (word 0)= -22 := rfl
  have hls : (word 303).length=8 := rfl
  have hlt : (word 0).length=8 := rfl
  rw [frame303] at h
  have ha := frame_charge closingFrame (word 303++R) (word 0++Z) h
    (closing_geometry _ _)
  rw [hl]
  rcases hc with hc|hc
  all_goals
    rcases paritySign_cases R.length with hp|hp
    all_goals
      simp [slope,offset,lowPad,highPad,rightPad,closingFrame,hh,hhr,hc,
        alternatingSum_append,hws,hwt,hls,hlt,paritySign_add,paritySign,hp,
        alternatingSum] at ha ⊢
      omega

/-- Only the last two actual edges are needed for the root charge.
No temporal equality between the three supplied cap words is assumed. -/
theorem root_charge_of_last_two (A B C : List Nat)
    (h0 : Accept (rightFrameAt 302) (word 302++A) (word 303++B))
    (h1 : Accept (rightFrameAt 303) (word 303++B) (word 0++C)) :
    alternatingSum C%11=(-1-2*paritySign C.length)%11 := by
  have hlen := closing_width B C h1
  have ha := right302_charge A B h0
  have hb := right303_charge B C h1
  rw [← hlen] at ha
  rcases paritySign_cases C.length with hp|hp <;>
    rw [hp] at ha hb ⊢ <;> omega

/-- Every positive whole-clock return uses its genuine last two rows and
the actual final-to-zero edge. Width and all intermediate cap words remain
unrestricted; the known clock is the only quantity reduced modulo304. -/
theorem returning_right_cap_root_charge (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    alternatingSum (R 0)%11=(-1-2*paritySign (R 0).length)%11 := by
  let u := 304*k-2
  let v := 304*k-1
  have hu : u<304*k := by dsimp only [u]; omega
  have hv : v<304*k := by dsimp only [v]; omega
  have hum : u%304=302 := by dsimp only [u]; omega
  have hvm : v%304=303 := by dsimp only [v]; omega
  have hun : EightBulkRotation.next u=303 := by
    unfold EightBulkRotation.next
    dsimp only [u]
    omega
  have hvn : EightBulkRotation.next v=0 := by
    unfold EightBulkRotation.next
    dsimp only [v]
    omega
  have hur : (u+1)%(304*k)=v := by
    have huv : u+1=v := by dsimp only [u,v]; omega
    rw [huv,Nat.mod_eq_of_lt hv]
  have hvr : (v+1)%(304*k)=0 := by
    have hvp : v+1=304*k := by dsimp only [v]; omega
    rw [hvp,Nat.mod_self]
  have huf := existingEightChargeFrameCongr u 302 (by omega)
  have hvf := existingEightChargeFrameCongr v 303 (by omega)
  have huw := existingEightChargeWordCongr u 302 (by omega)
  have hvw := existingEightChargeWordCongr v 303 (by omega)
  have ha := h u hu
  have hb := h v hv
  rw [huf,huw,hun,hur] at ha
  rw [hvf,hvw,hvn,hvr] at hb
  exact root_charge_of_last_two (R u) (R v) (R 0) ha hb

/-- In particular every even free width has root residue eight. -/
theorem returning_right_cap_root_charge_even (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (he : (R 0).length%2=0) : alternatingSum (R 0)%11=8 := by
  have hc := returning_right_cap_root_charge k R hk h
  simp only [paritySign_mod,he,ite_true] at hc
  omega

#print axioms right302_charge
#print axioms right303_charge
#print axioms root_charge_of_last_two
#print axioms returning_right_cap_root_charge
#print axioms returning_right_cap_root_charge_even

end NeutralNineCap.EightBulkRootCharge
