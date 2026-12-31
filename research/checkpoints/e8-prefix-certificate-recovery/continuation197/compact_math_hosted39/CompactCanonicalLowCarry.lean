import CompactSpatialIncomingTransfer
import Lean.PrivateName

/-! Exact one-layer normalization of even low carries.
This preserves the target and incoming coefficient column. It does not
preserve every predecessor profile and is not a greedy spatial-path rule. -/
namespace Rec0Rotation.CompactCanonicalLowCarry
open W20Spatial
open Rec0Rotation.CompactSpatialIncomingTransfer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "canonicalLowOriginalQuotient" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingTransfer
    `Rec0Rotation.CompactSpatialIncomingTransfer.quotient_away_nine))

macro "canonicalLowOriginalLink" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingTransfer
    `Rec0Rotation.CompactSpatialIncomingTransfer.link_of_compatible))

def canonicalBit (g : Bool) (x y a : Nat) : Fin 2 :=
  if x=9 then (if a=1 then 1 else 0)
  else if g=true ∧ y=x%10+10 then 1 else 0

private theorem scalar_choice (g : Bool) (x y a l : Nat)
    (hx : x≤18) (hl : l≤1) (hc : (x+l)/10=a)
    (hg : g=true → (x+l)%10≤y ∧ y≤(x+l)%10+9) :
    (x+(canonicalBit g x y a).val)/10=a ∧
    (g=true → (x+(canonicalBit g x y a).val)%10≤y ∧
      y≤(x+(canonicalBit g x y a).val)%10+9) := by
  by_cases h9 : x=9
  · by_cases ha : a=1
    · have hl1 : l=1 := by omega
      refine ⟨?_,?_⟩
      · simp [canonicalBit,h9,ha]
      · intro ht
        simpa [canonicalBit,h9,ha,hl1] using hg ht
    · have ha0 : a=0 := by omega
      have hl0 : l=0 := by omega
      refine ⟨?_,?_⟩
      · simp [canonicalBit,h9,ha,ha0]
      · intro ht
        simpa [canonicalBit,h9,ha,hl0] using hg ht
  · have hq0 : (x+0)/10=a :=
      (canonicalLowOriginalQuotient x l 0 hx hl (by omega) h9).symm.trans hc
    have hq1 : (x+1)/10=a :=
      (canonicalLowOriginalQuotient x l 1 hx hl (by omega) h9).symm.trans hc
    have hr : (x+l)%10=x%10+l := by omega
    by_cases hp : g=true ∧ y=x%10+10
    · refine ⟨?_,?_⟩
      · simpa [canonicalBit,h9,hp] using hq1
      · intro ht
        have hb : (x+1)%10≤y ∧ y≤(x+1)%10+9 := by omega
        simpa [canonicalBit,h9,hp] using hb
    · refine ⟨?_,?_⟩
      · simpa [canonicalBit,h9,hp] using hq0
      · intro ht
        have hy:=hg ht
        have hn : y≠x%10+10 := by
          intro he
          exact hp ⟨ht,he⟩
        have hb : x%10≤y ∧ y≤x%10+9 := by omega
        simpa [canonicalBit,h9,hp] using hb

def canonicalBits (q : Profile) (O : Time → Fin 2) : Time → Fin 2 :=
  fun i =>
    if i.val%2=0 then
      canonicalBit (decide (i.val%4≠0))
        (predecessorColumn q O i) (predecessorColumn q O (tick i)) (q i).lo
    else 0

/-- The SAME target and odd choices retain their exact arithmetic certificate. -/
theorem canonical_carry_compatible (q : Profile) (O M : Time → Fin 2)
    (h : CarryCompatible q O M) :
    CarryCompatible q O (canonicalBits q O) := by
  intro i
  have hi:=h i
  let x:=predecessorColumn q O i
  let y:=predecessorColumn q O (tick i)
  by_cases he : i.val%2=0
  · have hl : (M i).val≤1 := by
      have ht:=(M i).isLt
      omega
    by_cases hz : i.val%4=0
    · have hs : x≤18 ∧ (x+(M i).val)/10=(q i).lo ∧
          (q i).delay≤y ∧ y≤(q i).delay+9 := by
        simpa only [predecessorLow,he,ite_true,hz] using hi
      have hc:=scalar_choice false x y (q i).lo (M i).val
        hs.1 hl hs.2.1 (by intro hf; cases hf)
      have hn : x≤18 ∧ (x+(canonicalBit false x y (q i).lo).val)/10=(q i).lo ∧
          (q i).delay≤y ∧ y≤(q i).delay+9 :=
        ⟨hs.1,hc.1,hs.2.2⟩
      simpa [predecessorLow,canonicalBits,he,hz,x,y] using hn
    · have hs : x≤18 ∧ (x+(M i).val)/10=(q i).lo ∧
          (q i).delay≤9 ∧ (x+(M i).val)%10≤y ∧ y≤(x+(M i).val)%10+9 := by
        simpa only [predecessorLow,he,ite_true,hz,ite_false] using hi
      have hc:=scalar_choice true x y (q i).lo (M i).val
        hs.1 hl hs.2.1 (fun _ => hs.2.2.2)
      have hn : x≤18 ∧ (x+(canonicalBit true x y (q i).lo).val)/10=(q i).lo ∧
          (q i).delay≤9 ∧
          (x+(canonicalBit true x y (q i).lo).val)%10≤y ∧
          y≤(x+(canonicalBit true x y (q i).lo).val)%10+9 :=
        ⟨hs.1,hc.1,hs.2.2.1,hc.2 rfl⟩
      simpa [predecessorLow,canonicalBits,he,hz,x,y] using hn
  · simpa only [predecessorLow,he,ite_false] using hi

/-- Eliminates the low-carry existential for one layer only. -/
theorem canonical_carry_iff (q : Profile) (O : Time → Fin 2) :
    (∃ M : Time → Fin 2, CarryCompatible q O M) ↔
      CarryCompatible q O (canonicalBits q O) := by
  constructor
  · rintro ⟨M,h⟩
    exact canonical_carry_compatible q O M h
  · intro h
    exact ⟨canonicalBits q O,h⟩

/-- Produces an actual original Link, with the SAME incoming column and target.
The new source profile is explicit; equality to a prescribed donor is not claimed. -/
theorem canonical_incoming_link (q : Profile) (O M : Time → Fin 2)
    (hhi : ∀ i, (q i).hi≤1) (h : CarryCompatible q O M) :
    Link (predecessorProfile q O (canonicalBits q O))
      (predecessorColumn q O) q := by
  exact canonicalLowOriginalLink q O (canonicalBits q O) hhi
    (canonical_carry_compatible q O M h)

#print axioms canonical_carry_compatible
#print axioms canonical_carry_iff
#print axioms canonical_incoming_link
end Rec0Rotation.CompactCanonicalLowCarry
