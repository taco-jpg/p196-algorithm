import P196.Boundaries.UniformCaps.NeutralNineRightFiniteSearch.Core
import P196.Boundaries.UniformCaps.NeutralNineCap.AutomaticWidth
import P196.Boundaries.UniformCaps.NeutralNineCap.CompatiblePair17413

/-!
A constructive exact-root interface for the original neutral RIGHT return.
The physical transition and complete Boolean edge check are unchanged Core
definitions. A standard finite fold represents their indexed trajectory.
All228 edges, endpoint equality, and every prescribed actual inlet remain.
Neither Closed nor Data40 is imported; advance/closedCheck are not copied.
No root, width bound, numerical orbit or successful certificate is supplied.
-/
namespace NeutralNineRightFiniteSearch.Converse
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76UniformCapAccounting
open NeutralNineCap
open NeutralNineRightWidthFour (frameAt inlet)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- A standard fold of the existing indexed physical transition. -/
def rows (A : List Nat) (n : Nat) : List Nat :=
  (List.range n).foldl (fun Q t => nextCap A.length t Q) A

private theorem rows_zero (A : List Nat) : rows A 0=A := rfl

private theorem rows_step (A : List Nat) (t : Nat) :
    rows A (t+1)=nextCap A.length t (rows A t) := by
  simp only [rows,List.range_succ,List.foldl_append,List.foldl]

private theorem follows_iff_edges (width : Nat) (Q : Nat → List Nat)
    (hstep : ∀ t, Q (t+1)=nextCap width t (Q t)) (n t : Nat) :
    follows width n t (Q t)=true ↔
      ∀ i, i<n → checkEdge width (t+i) (Q (t+i))=true := by
  induction n generalizing t with
  | zero =>
    constructor
    · intro _ i hi
      omega
    · intro _
      rfl
  | succ n ih =>
    rw [follows,Bool.and_eq_true,←hstep t,ih (t+1)]
    constructor
    · rintro ⟨hfirst,hrest⟩ i hi
      cases i with
      | zero =>
        simpa only [Nat.add_zero] using hfirst
      | succ i =>
        have hh := hrest i (by omega)
        have hs : t+1+i=t+(i+1) := by omega
        simpa only [hs] using hh
    · intro hall
      constructor
      · simpa only [Nat.add_zero] using hall 0 (by omega)
      · intro i hi
        have hh := hall (i+1) (by omega)
        have hs : t+(i+1)=t+1+i := by omega
        simpa only [hs] using hh

/-- A finite proposition with all prescribed inlets, indexed by Fin228. -/
def RootCertificate (C : Nat → Nat) (A : List Nat) : Prop :=
  follows A.length 228 0 A=true ∧
  rows A 228=A ∧
  ∀ t : Fin 228, inlet (rows A t.val) t.val=C t.val

private theorem actual_edge (C : Nat → Nat) (Q : Nat → List Nat)
    (hR : ReturningNeutralRightCap C Q) (t : Nat) (ht : t<228) :
    inlet (Q t) t=C t ∧
    nextCap (Q 0).length t (Q t)=Q ((t+1)%228) ∧
    checkEdge (Q 0).length t (Q t)=true := by
  have hn : (t+1)%228<228 := Nat.mod_lt _ (by decide)
  have hW := returning_neutral_constant_width C Q hR
  have hne := returning_neutral_rows_nonempty C Q hR
  have he := hR t ht
  have hc := NeutralNineRightWidthFour.inlet_of_accept t (C t)
    (Q t) (Q ((t+1)%228)) he.1 (hne t ht) (hne _ hn) he.2
  have ha : Accept (frameAt t (inlet (Q t) t))
      ([9,9]++Q t) ([9,9]++Q ((t+1)%228)) := by
    rw [hc]
    exact he.2
  have hs := nextCap_of_accept (Q 0).length t (Q t)
    (Q ((t+1)%228)) (hW _ hn) ha
  have hb : checkEdge (Q 0).length t (Q t)=true := by
    letI : Decidable (Accept (frameAt t (inlet (Q t) t))
        ([9,9]++Q t) ([9,9]++nextCap (Q 0).length t (Q t))) := by
      unfold Accept bounded
      infer_instance
    unfold checkEdge
    apply decide_eq_true
    rw [hs]
    exact ha
  exact ⟨hc,hs,hb⟩

/-- Reconstruct the original rows, including Q(228%228), without
identifying roots separated by76 or assuming any Q228 value. -/
theorem rows_eq_of_returning (C : Nat → Nat) (Q : Nat → List Nat)
    (hR : ReturningNeutralRightCap C Q) (t : Nat) (ht : t≤228) :
    rows (Q 0) t=Q (t%228) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht0 : t<228 := by omega
    have hr : rows (Q 0) t=Q t := by
      simpa only [Nat.mod_eq_of_lt ht0] using ih (by omega)
    have hs := (actual_edge C Q hR t ht0).2.1
    rw [rows_step,hr,hs]

/-- The actual return gives the certificate under its SAME carry stream. -/
theorem certificate_of_returning (C : Nat → Nat) (Q : Nat → List Nat)
    (hR : ReturningNeutralRightCap C Q) :
    RootCertificate C (Q 0) := by
  have hf : follows (Q 0).length 228 0 (rows (Q 0) 0)=true := by
    apply (follows_iff_edges (Q 0).length (rows (Q 0))
      (rows_step (Q 0)) 228 0).mpr
    intro i hi
    have hr : rows (Q 0) i=Q i := by
      simpa only [Nat.mod_eq_of_lt hi] using
        rows_eq_of_returning C Q hR i (by omega)
    simpa only [Nat.zero_add,hr] using (actual_edge C Q hR i hi).2.2
  refine ⟨?_,?_,?_⟩
  · simpa only [rows_zero] using hf
  · simpa only [Nat.mod_self] using
      rows_eq_of_returning C Q hR 228 (by omega)
  · intro t
    have hr : rows (Q 0) t.val=Q t.val := by
      simpa only [Nat.mod_eq_of_lt t.isLt] using
        rows_eq_of_returning C Q hR t.val (by omega)
    rw [hr]
    exact (actual_edge C Q hR t.val t.isLt).1

/-- Construct every actual RIGHT edge from a single finite root.
Positivity, width and boundedness are not additional premises. -/
theorem returning_of_certificate (C : Nat → Nat) (A : List Nat)
    (h : RootCertificate C A) :
    ReturningNeutralRightCap C (rows A) := by
  obtain ⟨hf,hclose,hports⟩ := h
  have hf0 : follows A.length 228 0 (rows A 0)=true := by
    simpa only [rows_zero] using hf
  have hall := (follows_iff_edges A.length (rows A) (rows_step A) 228 0).mp hf0
  intro t ht
  have hb : checkEdge A.length t (rows A t)=true := by
    simpa only [Nat.zero_add] using hall t ht
  have ha : Accept (frameAt t (inlet (rows A t) t))
      ([9,9]++rows A t) ([9,9]++nextCap A.length t (rows A t)) := by
    simpa only [checkEdge,decide_eq_true_eq] using hb
  have hc := hports ⟨t,ht⟩
  have htarget : nextCap A.length t (rows A t)=rows A ((t+1)%228) := by
    have he : rows A (t+1)=rows A ((t+1)%228) := by
      by_cases hlast : t+1=228
      · simp only [hlast,Nat.mod_self,hclose,rows_zero]
      · have hlt : t+1<228 := by omega
        rw [Nat.mod_eq_of_lt hlt]
    exact (rows_step A t).symm.trans he
  have hbinary : C t≤1 := by
    rw [←hc]
    unfold inlet
    omega
  refine ⟨hbinary,?_⟩
  rw [hc,htarget] at ha
  exact ha

/-- Exact description of this root's deterministic original return. -/
theorem certificate_iff_returning (C : Nat → Nat) (A : List Nat) :
    RootCertificate C A ↔ ReturningNeutralRightCap C (rows A) := by
  constructor
  · exact returning_of_certificate C A
  · intro h
    simpa only [rows_zero] using certificate_of_returning C (rows A) h

/-- Eliminate the independently supplied RIGHT function. The root has
arbitrary finite width; no finite all-width decision bound is asserted. -/
theorem exists_returning_iff_exists_certificate (C : Nat → Nat) :
    (∃ Q : Nat → List Nat, ReturningNeutralRightCap C Q) ↔
      ∃ A : List Nat, RootCertificate C A := by
  constructor
  · rintro ⟨Q,hQ⟩
    exact ⟨Q 0,certificate_of_returning C Q hQ⟩
  · rintro ⟨A,hA⟩
    exact ⟨rows A,returning_of_certificate C A hA⟩

/-- Feed the original First228 bridge with a single certified RIGHT root.
The certificate matches the actual LEFT carry at every original edge. -/
theorem first228_of_compatible_certificate (P : Nat → List Nat)
    (A : List Nat) (hL : NeutralNineLeftCharge.LeftCaps228 P)
    (h : RootCertificate (fun t => NeutralNineLeftCharge.leftCarry (P t) t) A) :
    N228Construction.First228 (NeutralNineCompatiblePair.joined P (rows A)) := by
  have hR := returning_of_certificate
    (fun t => NeutralNineLeftCharge.leftCarry (P t) t) A h
  exact NeutralNineCompatiblePair.first228_of_compatible_caps
    P (rows A) hL hR
    (returning_neutral_rows_nonempty _ _ hR)

#print axioms rows_eq_of_returning
#print axioms certificate_of_returning
#print axioms returning_of_certificate
#print axioms certificate_iff_returning
#print axioms exists_returning_iff_exists_certificate
#print axioms first228_of_compatible_certificate
end NeutralNineRightFiniteSearch.Converse
