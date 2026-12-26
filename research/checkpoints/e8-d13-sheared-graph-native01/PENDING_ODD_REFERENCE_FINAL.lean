import P196.UniformSixRelaxationProbe.StationaryClockComplement

/-!
SOURCE ONLY, UNCOMPILED.

At an odd one-cell crop, the original fixed-column Edge and the proposed
shifted Edge cannot both hold at a nonreference source if the fourth
target coefficient is the required uniform-tail value. The proof uses
the actual quotient coupling already present in ValidNode and Edge.

The second endpoint identifies the actual odd displacement increments.
The pending E8 CoordinateTransport theorem identifies these increments
with rightFrameAt.targetLeft.length. That theorem is not imported here:
this source stays entirely within an original accepted D13 context.
The displayed shifted vertex is definitionally the existing
ShearedGraph.shiftedTarget; no second edge relation is introduced.

No mwedgeOK, Fields.Laws, same-row uniform-tail supplier, retained index,
or full ReturningRightCaps implication is constructed in this file.
-/
namespace NeutralNineCap.EightBulkD13OddCropReference

open UniformSixRelaxationProbe.StationaryTripleCycle (Phase uniform)
open UniformSixRelaxationProbe.StationaryTripleProjection
open UniformSixRelaxationProbe.StationaryClockComplement
open N76AssemblyMod11 (displacement)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingOddCropUniformNext" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformSixRelaxationProbe.StationaryTripleTailBridge
    `UniformSixRelaxationProbe.StationaryTripleTailBridge.uniform_next))

macro "existingOddCropParity" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformSixRelaxationProbe.StationaryClockComplement
    `UniformSixRelaxationProbe.StationaryClockComplement.parity_after_offset))

private theorem binary_digit_injective (a i j : Nat)
    (hi : i<=1) (hj : j<=1)
    (h : (a+i)%10=(a+j)%10) : i=j := by
  omega

/-- A coefficient and its incoming bit are recovered jointly from its
outgoing quotient and its odd uniform output. No bit is selected afresh. -/
private theorem odd_cell_from_exit (a l U : Nat)
    (ha : a<=18) (hl : l<=1) (hU : U<=18)
    (hexit : (a+l)/10=U/10)
    (hout : (a+l)%10+(a+U/10)%10=
      (U+U/10)%10+(U+U/10)%10) :
    a=U ∧ l=U/10 := by
  by_cases hu : U<10
  · have hq : U/10=0 := by omega
    rw [hq] at hexit hout
    simp only [Nat.add_zero] at hout
    have hal : a+l<10 := by omega
    have haless : a<10 := by omega
    rw [Nat.mod_eq_of_lt hal,Nat.mod_eq_of_lt haless,
      Nat.mod_eq_of_lt hu] at hout
    constructor <;> omega
  · have hq : U/10=1 := by omega
    rw [hq] at hexit hout
    have hUmod : (U+1)%10=U-9 := by omega
    rw [hUmod] at hout
    by_cases ha9 : a=9
    · have hl1 : l=1 := by omega
      rw [ha9,hl1] at hout
      omega
    · have ha10 : 10<=a := by omega
      have hamod : (a+l)%10=a+l-10 := by omega
      have hapmod : (a+1)%10=a-9 := by omega
      rw [hamod,hapmod] at hout
      constructor <;> omega

private theorem odd_uniform_preimage (p : Phase) (s t : Vertex)
    (hodd : p.val%2=1) (hU : uniform p.val<=18)
    (h : Edge p s t)
    (htw : t.w=uniform (p.val+1))
    (htz : t.z=uniform (p.val+1))
    (htx : t.x=uniform (p.val+1)) :
    s.w=uniform p.val ∧ s.z=uniform p.val ∧
      s.x=uniform p.val ∧ s.b=uniform p.val/10 := by
  have hp : ¬ p.val%2=0 := by omega
  have hw := h.1.1
  have hz := h.1.2.1
  have hx := h.1.2.2.1
  have hb := h.1.2.2.2.1
  have hlz : lowZ s<=1 := by unfold lowZ; omega
  have hlx : lowX s<=1 := by unfold lowX; omega
  have hlast : (s.x+lowX s)/10<=1 := by omega
  have hq : uniform p.val/10<=1 := by omega
  have hnext := existingOddCropUniformNext p
  have hboundary := h.1.2.2.2.2
  simp only [if_neg hp] at hboundary
  rw [hnext] at hboundary
  have hdigit :
      (uniform p.val+(s.x+lowX s)/10)%10=
        (uniform p.val+uniform p.val/10)%10 :=
    Nat.add_right_cancel hboundary
  have hexit : (s.x+lowX s)/10=uniform p.val/10 :=
    binary_digit_injective _ _ _ hlast hq hdigit
  have hxout : (s.x+lowX s)%10+(s.x+uniform p.val/10)%10=
      (uniform p.val+uniform p.val/10)%10+
        (uniform p.val+uniform p.val/10)%10 := by
    have hh := h.2.2.2.1.symm.trans htx
    simpa only [nextX,if_neg hp,hnext] using hh
  have hxpair := odd_cell_from_exit s.x (lowX s) (uniform p.val)
    hx hlx hU hexit hxout
  have hcarry : (uniform p.val+uniform p.val/10)/10=
      uniform p.val/10 := by omega
  have hhx : highX p s=uniform p.val/10 := by
    unfold highX
    rw [hxpair.1]
    exact hcarry
  have hzout : (s.z+lowZ s)%10+(s.z+uniform p.val/10)%10=
      (uniform p.val+uniform p.val/10)%10+
        (uniform p.val+uniform p.val/10)%10 := by
    have hh := h.2.2.1.symm.trans htz
    simpa only [nextZ,if_neg hp,hhx,hnext] using hh
  have hzexit : (s.z+lowZ s)/10=uniform p.val/10 := hxpair.2
  have hzpair := odd_cell_from_exit s.z (lowZ s) (uniform p.val)
    hz hlz hU hzexit hzout
  have hhz : highZ p s=uniform p.val/10 := by
    unfold highZ
    rw [hzpair.1,hhx]
    exact hcarry
  have hwout : (s.w+s.b)%10+(s.w+uniform p.val/10)%10=
      (uniform p.val+uniform p.val/10)%10+
        (uniform p.val+uniform p.val/10)%10 := by
    have hh : t.w=oddW p s := by
      simpa only [if_neg hp] using h.2.2.2.2
    have he := hh.symm.trans htw
    simpa only [oddW,hhz,hnext] using he
  have hwexit : (s.w+s.b)/10=uniform p.val/10 := hzpair.2
  have hwpair := odd_cell_from_exit s.w s.b (uniform p.val)
    hw hb hU hwexit hwout
  exact ⟨hwpair.1,hzpair.1,hxpair.1,hwpair.2⟩

/-- Exact odd-step sharpening of the one-cell shear criterion.
The fourth target sample is the SAME uniform-tail value required by the
accepted fixed-column edge theorem. The shifted inlet is still the
determined forward quotient of the actual old first target coefficient.

The reference bound is explicit; in a physical application it is supplied
by the bounded uniform coefficient, without a new finite table. -/
theorem odd_shear_iff_reference_source (p : Phase) (s t : Vertex)
    (hodd : p.val%2=1) (hU : uniform p.val<=18)
    (h : Edge p s t)
    (hshift : ValidNode (UniformSixRelaxationProbe.StationaryTripleCycle.next p)
      ⟨t.z,t.x,uniform (p.val+1),(t.w+t.b)/10⟩) :
    Edge p s ⟨t.z,t.x,uniform (p.val+1),(t.w+t.b)/10⟩ ↔
      s.w=uniform p.val ∧ s.z=uniform p.val ∧
        s.x=uniform p.val ∧ s.b=uniform p.val/10 := by
  have hp : ¬ p.val%2=0 := by omega
  have hnext := existingOddCropUniformNext p
  constructor
  · intro hs
    have hzx : t.x=nextZ p s := hs.2.2.1
    have hxu : uniform (p.val+1)=nextX p s := hs.2.2.2.1
    have hmw : t.z=oddW p s := by
      simpa only [if_neg hp] using hs.2.2.2.2
    have how : t.w=oddW p s := by
      simpa only [if_neg hp] using h.2.2.2.2
    have htx := h.2.2.2.1.trans hxu.symm
    have htz := (h.2.2.1.trans hzx.symm).trans htx
    have htw := (how.trans hmw.symm).trans htz
    exact odd_uniform_preimage p s t hodd hU h htw htz htx
  · rintro ⟨hw,hz,hx,hb⟩
    have hc : (uniform p.val+uniform p.val/10)/10=
        uniform p.val/10 := by omega
    have hlz : lowZ s=uniform p.val/10 := by
      unfold lowZ
      rw [hw,hb]
      exact hc
    have hlx : lowX s=uniform p.val/10 := by
      unfold lowX
      rw [hz,hlz]
      exact hc
    have hhx : highX p s=uniform p.val/10 := by
      unfold highX
      rw [hx]
      exact hc
    have hhz : highZ p s=uniform p.val/10 := by
      unfold highZ
      rw [hz,hhx]
      exact hc
    have htx : t.x=uniform (p.val+1) := by
      have he := h.2.2.2.1
      simpa only [nextX,if_neg hp,hx,hlx,hnext] using he
    have htz : t.z=uniform (p.val+1) := by
      have he := h.2.2.1
      simpa only [nextZ,if_neg hp,hz,hlz,hhx,hnext] using he
    have htw : t.w=uniform (p.val+1) := by
      have he : t.w=oddW p s := by
        simpa only [if_neg hp] using h.2.2.2.2
      simpa only [oddW,hw,hb,hhz,hnext] using he
    refine ⟨h.1,hshift,?_,?_,?_⟩
    · change t.x=nextZ p s
      exact htx.trans (htz.symm.trans h.2.2.1)
    · change uniform (p.val+1)=nextX p s
      exact htx.symm.trans h.2.2.2.1
    · have how : t.w=oddW p s := by
        simpa only [if_neg hp] using h.2.2.2.2
      have hm : t.z=oddW p s := htz.trans (htw.symm.trans how)
      simpa only [if_neg hp] using hm

/-- Exactly the odd one-cell displacement increments of the original
76-step frame clock. Normalized phase parity is reused from the accepted
clock theorem. No frame, graph, or cap enumeration is performed.

CoordinateTransport.right_crop_displacement supplies the separate exact
identification with the physical E8 right-frame crop. -/
theorem odd_crop_phases (rotation u : Nat) :
    ((normalizedPhase rotation u).val%2=1 ∧
      displacement (u+1)=displacement u+1) ↔
    (u%76=7 ∨ u%76=15 ∨ u%76=37 ∨
      u%76=45 ∨ u%76=53 ∨ u%76=75) := by
  have hpar := existingOddCropParity rotation u
  have hp : (normalizedPhase rotation u).val%2=u%2 := by
    change ((u+clockOffset rotation)%6)%2=u%2
    omega
  rw [hp]
  have h0 : displacement u=displacement (u%76)+10*(u/76) := by
    unfold displacement
    omega
  have h1 : displacement (u+1)=displacement (u%76+1)+10*(u/76) := by
    unfold displacement
    omega
  rw [h0,h1]
  have hm : u%76<76 := Nat.mod_lt _ (by omega)
  have he : (u%76)%2=u%2 := by omega
  unfold displacement
  constructor <;> intro hh <;> omega

#print axioms odd_shear_iff_reference_source
#print axioms odd_crop_phases

end NeutralNineCap.EightBulkD13OddCropReference
