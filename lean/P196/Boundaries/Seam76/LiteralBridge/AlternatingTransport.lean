import P196.Boundaries.Seam76.LiteralBridge.PeriodicAdapter
import P196.DigitCarry.Charges.FoldedWordsMod11.Words

/-! Alternating-charge transport from the actual literal normalizations.
The existing alternatingSum and paritySign are reused. -/
namespace N76LiteralBridge.AlternatingCharge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open Agent2Exterior PaperMod11
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev LiteralFrame := N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame

theorem normalize_eq (Q : List Nat) (c : Nat) :
    Agent2Exterior.normalize Q c = (N152CarrySeparation.digits Q c, exitCarry Q c) := by
  induction Q generalizing c with
  | nil => rfl
  | cons a Q ih => simp only [Agent2Exterior.normalize, N152CarrySeparation.digits, exitCarry, ih]

theorem normalization_charge (Q : List Nat) (c : Nat) :
    (alternatingSum (N152CarrySeparation.digits Q c) +
      paritySign Q.length * (exitCarry Q c : Int)) % 11 =
      (alternatingSum Q + (c : Int)) % 11 := by
  simpa only [normalize_eq] using normalize_alternating_mod11 Q c

def lowPad (f : LiteralFrame) (l : Nat) : List Nat :=
  if l=0 then f.lowHead0 else f.lowHead1
def highPad (f : LiteralFrame) (h : Nat) : List Nat :=
  if h=0 then f.highLeft0 else f.highLeft1
def rightPad (f : LiteralFrame) (l : Nat) : List Nat :=
  if l=0 then f.highRight0 else f.highRight1
def lowGuard (f : LiteralFrame) (l : Nat) : Bool :=
  if l=0 then f.suffix0 else f.suffix1
def highGuard (f : LiteralFrame) (h : Nat) : Bool :=
  if h=0 then f.prefix0 else f.prefix1

def Geometry (f : LiteralFrame) (l h : Nat) : Prop :=
  (lowPad f l).length=(highPad f h).length+(rightPad f l).length ∧
  (lowPad f l).length=f.targetLeft.length+f.targetRight.length

def slope (f : LiteralFrame) (h : Nat) : Int :=
  paritySign f.targetLeft.length * (1+paritySign (highPad f h).length)

def offset (f : LiteralFrame) (p l h : Nat) : Int :=
  let e := paritySign p
  let a := paritySign (highPad f h).length
  let b := paritySign f.targetLeft.length
  b * ((f.lowIn:Int)-e*(l:Int)+e*alternatingSum (lowPad f l)+
    alternatingSum (highPad f h)+a*((h:Int)-e*(f.highIn:Int)+
    e*alternatingSum (rightPad f l))-alternatingSum f.targetLeft)-
    e*alternatingSum f.targetRight

theorem frame_charge (f : LiteralFrame) (Q Z : List Nat)
    (h : Accept f Q Z)
    (hg : Geometry f (exitCarry Q f.lowIn) (exitCarry Q.reverse f.highIn)) :
    alternatingSum Z % 11 =
      (slope f (exitCarry Q.reverse f.highIn) * alternatingSum Q +
       offset f Q.length (exitCarry Q f.lowIn) (exitCarry Q.reverse f.highIn)) % 11 := by
  let l := exitCarry Q f.lowIn
  let r := exitCarry Q.reverse f.highIn
  have hlen : (N152CarrySeparation.digits Q f.lowIn++lowPad f l).length =
      (highPad f r++((N152CarrySeparation.digits Q.reverse f.highIn).reverse++rightPad f l)).length := by
    simp only [List.length_append,List.length_reverse,digits_length]
    have ht := hg.1
    change (lowPad f l).length=(highPad f r).length+(rightPad f l).length at ht
    omega
  have hw := h.2.2.1
  change List.zipWith (·+·) (N152CarrySeparation.digits Q f.lowIn++lowPad f l)
    (highPad f r++((N152CarrySeparation.digits Q.reverse f.highIn).reverse++rightPad f l)) =
    f.targetLeft++Z++f.targetRight at hw
  have hz := congrArg List.length hw
  rw [List.length_zipWith, ← hlen, Nat.min_self] at hz
  simp only [List.length_append,digits_length] at hz
  have ht := hg.2
  change (lowPad f l).length=f.targetLeft.length+f.targetRight.length at ht
  have hQZ : Q.length=Z.length := by omega
  have hs := congrArg alternatingSum hw
  rw [alternatingSum_zip_add _ _ hlen] at hs
  simp only [alternatingSum_append,alternatingSum_reverse,List.length_append,
    List.length_reverse,digits_length,paritySign_add,← hQZ] at hs
  have hl := normalization_charge Q f.lowIn
  have hr := normalization_charge Q.reverse f.highIn
  simp only [List.length_reverse,alternatingSum_reverse] at hr
  change (alternatingSum (N152CarrySeparation.digits Q f.lowIn)+paritySign Q.length*(l:Int))%11 =
    (alternatingSum Q+(f.lowIn:Int))%11 at hl
  change (alternatingSum (N152CarrySeparation.digits Q.reverse f.highIn)+paritySign Q.length*(r:Int))%11 =
    (-paritySign Q.length*alternatingSum Q+(f.highIn:Int))%11 at hr
  change alternatingSum Z%11=(slope f r*alternatingSum Q+offset f Q.length l r)%11
  unfold slope offset
  rcases paritySign_cases Q.length with he|he <;>
    rcases paritySign_cases (highPad f r).length with ha|ha <;>
    rcases paritySign_cases f.targetLeft.length with hb|hb <;>
    simp only [he,ha,hb,Int.one_mul,Int.neg_mul,Int.mul_neg,Int.neg_neg,
      Int.mul_one,Int.mul_add,Int.mul_sub] at hs hl hr ⊢ <;> omega


end N76LiteralBridge.AlternatingCharge
