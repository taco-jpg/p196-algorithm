import P196.UniformTwoCap.Geometry
import P196.N76PhysicalBridge.Transitions

/-! Actual normalizer equations in a fixed physical coordinate. The local
junction origin changes at real full-copy trims; every such shift is retained. -/
namespace N76UniformTwoCap
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76PhysicalBridge

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def physicalP (Q : Nat → List Nat) (t c : Nat) : Int :=
  coeff (edge228 Q t) (c-origin t)
def physicalA (Q : Nat → List Nat) (t c : Nat) : Int :=
  lowCarry (edge228 Q t) (c-origin t)
def physicalB (Q : Nat → List Nat) (t c : Nat) : Int :=
  highCarry (edge228 Q t) (c-origin t)

def WidthAtLeast (Q : Nat → List Nat) (M : Nat) : Prop :=
  ∀ t, M≤(Q (t%228)).length

theorem physical_index (Q : Nat → List Nat) (M t c : Nat)
    (hw : WidthAtLeast Q M) (hc : c<M) :
    c-origin t < (edge228 Q t).J.length := by
  have h := hw t
  change c-origin t < ((pieces t).left++Q (t%228)++(pieces t).right).length
  simp only [List.length_append]
  omega

private theorem checked_nextJ_shifted {E : MWEdge} (h : mwedgeOK 10 E=true)
    (hu : E.U.length=20) (hu' : E.U2.length=20)
    (i j : Nat) (hi : i<E.J.length) (hj : j<E.J2.length)
    (hg : mwGam 10 E.B E.U E.J E.V E.C≤i)
    (halign : 20+i=20*E.pJL+j) :
    E.J2.getD j 0 = lowDigit E i+
      highDigit E (i-mwGam 10 E.B E.U E.J E.V E.C) := by
  have hgam := (mwedgeOK_sound h).1.gam_le
  have hr := nextJ_digit E i hi hg (by omega)
  rw [hu] at hr
  have he := (mwedgeOK_sound h).2.2.2.2.2.1
  rw [he] at hr
  have hl : (rp E.U2 E.pJL).length=20*E.pJL := by
    rw [length_rp,hu']
  rw [List.getElem?_append_right (by omega),hl,
    show 20+i-20*E.pJL=j by omega] at hr
  rw [List.getElem?_append_left hj] at hr
  exact congrArg (fun z => z.getD 0) hr

private theorem low_value (E : MWEdge) (i : Nat) (hi : i<E.J.length) :
    (lowDigit E i : Int)=(coeff E i : Int)+lowCarry E i-10*lowCarry E (i+1) := by
  have hs := lowCarry_step E i hi
  have hd := Nat.mod_add_div (coeff E i+lowCarry E i) 10
  unfold lowDigit
  omega

private theorem high_value (E : MWEdge) (i : Nat) (hi : i<E.J.length) :
    (highDigit E i : Int)=(coeff E i : Int)+highCarry E (i+1)-10*highCarry E i := by
  have hs := highCarry_step E i hi
  have hd := Nat.mod_add_div (coeff E i+highCarry E (i+1)) 10
  unfold highDigit
  omega

/-- Full original acceptance gives the historical-column recurrence for
all times, all seam widths, including copy-trim jumps. -/
theorem physical_transition (Q : Nat → List Nat) (h : First228 Q)
    (M t c : Nat) (hw : WidthAtLeast Q M) (hc : c<M)
    (hlo : origin t+1≤c) (hnext : origin (t+1)≤c) :
    physicalP Q (t+1) c =
      physicalP Q t c+physicalA Q t c-10*physicalA Q t (c+1)+
      physicalP Q t (c-growth t)+physicalB Q t (c-growth t+1)-
        10*physicalB Q t (c-growth t) := by
  have he := all_time_original Q h t
  have hi := physical_index Q M t c hw hc
  have hj := physical_index Q M (t+1) c hw hc
  have hg : mwGam 10 (edge228 Q t).B (edge228 Q t).U (edge228 Q t).J
      (edge228 Q t).V (edge228 Q t).C=growth t :=
    N76CycleLift.actual_growth t (Q (t%228)) (mwedgeOK_sound he).1.boundJ
  have hg1 : growth t≤1 := by unfold growth; omega
  have horg := origin_step t
  have hh := checked_nextJ_shifted he (outer_length t) (outer_length (t+1))
    (c-origin t) (c-origin (t+1)) hi hj (by rw [hg]; omega) (by
      change 20+(c-origin t)=20*(trims t).pJL+(c-origin (t+1))
      omega)
  rw [hg] at hh
  have hk : c-origin t-growth t < (edge228 Q t).J.length := by omega
  have hhi := congrArg Int.ofNat hh
  change ((edge228 Q t).J2.getD (c-origin (t+1)) 0 : Int) =
    (lowDigit (edge228 Q t) (c-origin t) : Int)+
      (highDigit (edge228 Q t) (c-origin t-growth t) : Int) at hhi
  rw [low_value _ _ hi,high_value _ _ hk] at hhi
  have h1 : c+1-origin t=c-origin t+1 := by omega
  have h2 : c-growth t-origin t=c-origin t-growth t := by omega
  have h3 : c-growth t+1-origin t=c-origin t-growth t+1 := by omega
  simp only [physicalP,physicalA,physicalB,h1,h2,h3]
  change ((edge228 Q t).J2.getD (c-origin (t+1)) 0 : Int)=_
  omega

theorem physical_low_interval (Q : Nat → List Nat) (M t c : Nat)
    (hw : WidthAtLeast Q M) (hc : c<M) (hlo : origin t≤c) :
    0≤physicalP Q t c+physicalA Q t c-10*physicalA Q t (c+1) ∧
    physicalP Q t c+physicalA Q t c-10*physicalA Q t (c+1)≤9 := by
  have hi := physical_index Q M t c hw hc
  have hc1 : c+1-origin t=c-origin t+1 := by omega
  simpa only [physicalP,physicalA,hc1] using low_digit_interval (edge228 Q t) _ hi

theorem physical_high_interval (Q : Nat → List Nat) (M t c : Nat)
    (hw : WidthAtLeast Q M) (hc : c<M) (hlo : origin t≤c) :
    0≤physicalP Q t c+physicalB Q t (c+1)-10*physicalB Q t c ∧
    physicalP Q t c+physicalB Q t (c+1)-10*physicalB Q t c≤9 := by
  have hi := physical_index Q M t c hw hc
  have hc1 : c+1-origin t=c-origin t+1 := by omega
  simpa only [physicalP,physicalB,hc1] using high_digit_interval (edge228 Q t) _ hi

/-- Complementing local coefficients and carry bits is used only as an
algebraic transformation. No complemented physical acceptance is asserted. -/
def twistedP (Q : Nat → List Nat) (flip : Bool) (t c : Nat) : Int :=
  if flip then 18-physicalP Q t c else physicalP Q t c
def twistedA (Q : Nat → List Nat) (flip : Bool) (t c : Nat) : Int :=
  if flip then 1-physicalA Q t c else physicalA Q t c
def twistedB (Q : Nat → List Nat) (flip : Bool) (t c : Nat) : Int :=
  if flip then 1-physicalB Q t c else physicalB Q t c

theorem twisted_low_bit (Q : Nat → List Nat) (h : First228 Q)
    (flip : Bool) (t c : Nat) :
    0≤twistedA Q flip t c ∧ twistedA Q flip t c≤1 := by
  have hb := lowCarry_le (all_time_original Q h t) (c-origin t)
  cases flip <;> simp only [twistedA,Bool.false_eq_true,if_false,if_true,physicalA] <;> omega

theorem twisted_high_bit (Q : Nat → List Nat) (h : First228 Q)
    (flip : Bool) (t c : Nat) :
    0≤twistedB Q flip t c ∧ twistedB Q flip t c≤1 := by
  have hb := highCarry_le (all_time_original Q h t) (c-origin t)
  cases flip <;> simp only [twistedB,Bool.false_eq_true,if_false,if_true,physicalB] <;> omega

theorem twisted_low_interval (Q : Nat → List Nat) (flip : Bool) (M t c : Nat)
    (hw : WidthAtLeast Q M) (hc : c<M) (hlo : origin t≤c) :
    0≤twistedP Q flip t c+twistedA Q flip t c-10*twistedA Q flip t (c+1) ∧
    twistedP Q flip t c+twistedA Q flip t c-10*twistedA Q flip t (c+1)≤9 := by
  have hi := physical_low_interval Q M t c hw hc hlo
  cases flip <;> simp only [twistedP,twistedA,Bool.false_eq_true,if_false,if_true] <;> omega

theorem twisted_high_interval (Q : Nat → List Nat) (flip : Bool) (M t c : Nat)
    (hw : WidthAtLeast Q M) (hc : c<M) (hlo : origin t≤c) :
    0≤twistedP Q flip t c+twistedB Q flip t (c+1)-10*twistedB Q flip t c ∧
    twistedP Q flip t c+twistedB Q flip t (c+1)-10*twistedB Q flip t c≤9 := by
  have hi := physical_high_interval Q M t c hw hc hlo
  cases flip <;> simp only [twistedP,twistedB,Bool.false_eq_true,if_false,if_true] <;> omega

theorem twisted_transition (Q : Nat → List Nat) (h : First228 Q)
    (flip : Bool) (M t c : Nat) (hw : WidthAtLeast Q M) (hc : c<M)
    (hlo : origin t+1≤c) (hnext : origin (t+1)≤c) :
    twistedP Q flip (t+1) c =
      twistedP Q flip t c+twistedA Q flip t c-10*twistedA Q flip t (c+1)+
      twistedP Q flip t (c-growth t)+twistedB Q flip t (c-growth t+1)-
        10*twistedB Q flip t (c-growth t) := by
  have he := physical_transition Q h M t c hw hc hlo hnext
  cases flip <;> simp only [twistedP,twistedA,twistedB,Bool.false_eq_true,if_false,if_true] <;> omega

#print axioms physical_transition
#print axioms twisted_transition
end N76UniformTwoCap
