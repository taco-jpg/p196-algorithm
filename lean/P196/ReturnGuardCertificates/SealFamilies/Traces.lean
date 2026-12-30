import P196.ReturnGuardCertificates.SealFamilies.Data
import P196.NeutralRepresentation.ActualCentreItineraries.CenterItinerary

namespace PaperSealFamilies

open Agent120.Neutral

structure CarryTable where
  a : Nat
  b : Nat
  g : Nat
  low : List Nat
  middle : List Nat
  high : List Nat

def TableMatches (base : Nat) (s : Phase) (t : CarryTable) : Prop :=
  alpha base s=t.a ∧ beta base s=t.b ∧ gamma base s=t.g ∧
  Paper213.carries base (lowCoeff s) 0=t.low ∧
  Paper213.carries base (pairs s.C) (alpha base s)=t.middle ∧
  Paper213.carries base (highCoeff s) (beta base s)=t.high

instance (b : Nat) (s : Phase) (t : CarryTable) : Decidable (TableMatches b s t) := by
  unfold TableMatches; infer_instance

theorem table_columns (b : Nat) (s : Phase) (t : CarryTable)
    (h : Legal b s) (ht : TableMatches b s t) :
    Paper213.Columns b (lowCoeff s) (norm b (lowCoeff s) 0).1 t.low ∧
    Paper213.Columns b (pairs s.C) (norm b (pairs s.C) (alpha b s)).1 t.middle ∧
    Paper213.Columns b (highCoeff s) (norm b (highCoeff s) (beta b s)).1 t.high := by
  obtain ⟨_,_,_,hL,hC,hR⟩:=ht
  rw [←hL,←hC,←hR]
  have hb : 0<b:=by have hh:=h.1; omega
  exact ⟨Paper213.actual_columns b hb _ _,Paper213.actual_columns b hb _ _,
    Paper213.actual_columns b hb _ _⟩

end PaperSealFamilies
