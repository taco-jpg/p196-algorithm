import P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
import P196.NeutralNineCap.EightBulkLeftBoundaryCropClock

/-!
SOURCE ONLY, UNCOMPILED.
A necessary first-two-cell cover for one SAME positive 304*k return with
actual phase-eight third and fourth cap cells equal to eighteen.
The early projection uses the actual phase-six and phase-seven scans.
The later projection follows the same rows through phase fifteen.
Width four permits current indices through eleven and successor scans
through twelve, including the terminal scan when the width is four.
The finite tests are ordinary decidable propositions over bounded inputs.
No right anchor, interval occurrence, or realizable local path is asserted.
-/
namespace NeutralNineCap.EightBulkSuppliedEighteenPairCover

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
open NeutralNineCap.EightBulkPhaseSevenLeftCropSeam
open NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
open NeutralNineCap.EightBulkLeftBoundaryCropClock

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private abbrev Row := Nat × Nat × Nat × Nat
private abbrev Triple := Nat × Nat × Nat
private def high3 (q : Row) (t : Nat) : Nat := (q.2.2.2+t)/10
private def high2 (q : Row) (t : Nat) : Nat := (q.2.2.1+high3 q t)/10
private def high1 (q : Row) (t : Nat) : Nat := (q.2.1+high2 q t)/10
private def high0 (q : Row) (t : Nat) : Nat := (q.1+high1 q t)/10
private def low1 (q : Row) (s : Nat) : Nat := (q.1+s)/10
private def low2 (q : Row) (s : Nat) : Nat := (q.2.1+low1 q s)/10
private def low3 (q : Row) (s : Nat) : Nat := (q.2.2.1+low2 q s)/10

private def rowStep (parity bulk inlet : Nat) (q : Row) (tail : Nat) : Row :=
  if parity=0 then
    ((q.1+inlet)%10+(bulk+high0 q tail)%10,
     (q.2.1+low1 q inlet)%10+(q.1+high1 q tail)%10,
     (q.2.2.1+low2 q inlet)%10+(q.2.1+high2 q tail)%10,
     (q.2.2.2+low3 q inlet)%10+(q.2.2.1+high3 q tail)%10)
  else
    ((q.1+inlet)%10+(q.1+high1 q tail)%10,
     (q.2.1+low1 q inlet)%10+(q.2.1+high2 q tail)%10,
     (q.2.2.1+low2 q inlet)%10+(q.2.2.1+high3 q tail)%10,
     (q.2.2.2+low3 q inlet)%10+(q.2.2.2+tail)%10)

private def cropThree (q : Row) (tail : Nat) : Triple :=
  ((q.2.1+low1 q 0)%10+(q.2.1+high2 q tail)%10,
   (q.2.2.1+low2 q 0)%10+(q.2.2.1+high3 q tail)%10,
   (q.2.2.2+low3 q 0)%10+(q.2.2.2+tail)%10)

private def earlyRow (v u x tail : Nat) : Row :=
  rowStep 0 9 1 (0,v,u,x) tail
private def earlyTriple (v u x tail6 tail7 : Nat) : Triple :=
  cropThree (earlyRow v u x tail6) tail7
private def earlyOK (v u x tail6 tail7 : Nat) : Bool :=
  decide ((earlyRow v u x tail6).1=10 ∧
    high1 (earlyRow v u x tail6) tail7=0 ∧
    (earlyTriple v u x tail6 tail7).2.2=18)

private def clockOK (u : Nat) (q : Row) (tail : Nat) : Bool :=
  match u with
  | 8 => decide (q.1≤7 ∨ (10≤q.1 ∧ q.1≤16))
  | 9 => decide ((q.1≤3 ∧ high1 q tail=0) ∨
      (4≤q.1 ∧ q.1≤7 ∧ high1 q tail=1))
  | 11 => decide ((q.1=1 ∧ high1 q tail=0) ∨
      (q.1=3 ∧ high1 q tail=0) ∨
      (q.1=5 ∧ high1 q tail=1) ∨
      (q.1=7 ∧ high1 q tail=1))
  | 13 => decide ((q.1=3 ∧ high1 q tail=0) ∨
      (q.1=7 ∧ high1 q tail=1))
  | 15 => decide (q.1=7 ∧ high1 q tail=1)
  | _ => true

private def survives : Nat → Nat → Row → Bool
  | 0, u, q => clockOK u q 0 || clockOK u q 1
  | fuel+1, u, q =>
      (clockOK u q 0 && survives fuel (u+1) (rowStep (u%2) 0 (u%2) q 0)) ||
      (clockOK u q 1 && survives fuel (u+1) (rowStep (u%2) 0 (u%2) q 1))

private def clockPair (a b : Nat) : Bool :=
  decide (
    (a=0 ∧ (b=0 ∨ b=2 ∨ b=6 ∨ b=7 ∨ b=11 ∨ b=15 ∨ b=16)) ∨
    (a=1 ∧ (b=0 ∨ b=5 ∨ b=6 ∨ b=14 ∨ b=15)) ∨
    (a=2 ∧ (b=0 ∨ b=1 ∨ b=2 ∨ b=4 ∨ b=10 ∨ b=11 ∨ b=13)) ∨
    (a=4 ∧ (b=6 ∨ b=8 ∨ b=15 ∨ b=17)) ∨
    (a=5 ∧ (b=4 ∨ b=5 ∨ b=9 ∨ b=13 ∨ b=14)) ∨
    (a=6 ∧ (b=6 ∨ b=7 ∨ b=15 ∨ b=16)) ∨
    (a=7 ∧ (b=5 ∨ b=9 ∨ b=14)) ∨
    (a=10 ∧ (b=0 ∨ b=5 ∨ b=6 ∨ b=9 ∨ b=14 ∨ b=15)) ∨
    (a=11 ∧ (b=0 ∨ b=1 ∨ b=2 ∨ b=4 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=13)) ∨
    (a=13 ∧ (b=6 ∨ b=8 ∨ b=15 ∨ b=17)) ∨
    (a=14 ∧ (b=4 ∨ b=5 ∨ b=13 ∨ b=14)) ∨
    (a=15 ∧ (b=6 ∨ b=7 ∨ b=15 ∨ b=16)) ∨
    (a=16 ∧ (b=5 ∨ b=14)))

private def tenPair (a b : Nat) : Bool :=
  decide (
    (a=5 ∧ b=4) ∨
    (a=5 ∧ b=14) ∨
    (a=7 ∧ b=14) ∨
    (a=10 ∧ b=0) ∨
    (a=10 ∧ b=5) ∨
    (a=10 ∧ b=6) ∨
    (a=11 ∧ b=10) ∨
    (a=14 ∧ b=4) ∨
    (a=15 ∧ b=16) ∨
    (a=16 ∧ b=14))

private theorem clock_cover_0 :
    ∀ b : Fin 19, survives 7 8 (0,b.val,18,18)=true →
      clockPair 0 b.val=true := by decide

private theorem clock_cover_1 :
    ∀ b : Fin 19, survives 7 8 (1,b.val,18,18)=true →
      clockPair 1 b.val=true := by decide

private theorem clock_cover_2 :
    ∀ b : Fin 19, survives 7 8 (2,b.val,18,18)=true →
      clockPair 2 b.val=true := by decide

private theorem clock_cover_3 :
    ∀ b : Fin 19, survives 7 8 (3,b.val,18,18)=true →
      clockPair 3 b.val=true := by decide

private theorem clock_cover_4 :
    ∀ b : Fin 19, survives 7 8 (4,b.val,18,18)=true →
      clockPair 4 b.val=true := by decide

private theorem clock_cover_5 :
    ∀ b : Fin 19, survives 7 8 (5,b.val,18,18)=true →
      clockPair 5 b.val=true := by decide

private theorem clock_cover_6 :
    ∀ b : Fin 19, survives 7 8 (6,b.val,18,18)=true →
      clockPair 6 b.val=true := by decide

private theorem clock_cover_7 :
    ∀ b : Fin 19, survives 7 8 (7,b.val,18,18)=true →
      clockPair 7 b.val=true := by decide

private theorem clock_cover_8 :
    ∀ b : Fin 19, survives 7 8 (8,b.val,18,18)=true →
      clockPair 8 b.val=true := by decide

private theorem clock_cover_9 :
    ∀ b : Fin 19, survives 7 8 (9,b.val,18,18)=true →
      clockPair 9 b.val=true := by decide

private theorem clock_cover_10 :
    ∀ b : Fin 19, survives 7 8 (10,b.val,18,18)=true →
      clockPair 10 b.val=true := by decide

private theorem clock_cover_11 :
    ∀ b : Fin 19, survives 7 8 (11,b.val,18,18)=true →
      clockPair 11 b.val=true := by decide

private theorem clock_cover_12 :
    ∀ b : Fin 19, survives 7 8 (12,b.val,18,18)=true →
      clockPair 12 b.val=true := by decide

private theorem clock_cover_13 :
    ∀ b : Fin 19, survives 7 8 (13,b.val,18,18)=true →
      clockPair 13 b.val=true := by decide

private theorem clock_cover_14 :
    ∀ b : Fin 19, survives 7 8 (14,b.val,18,18)=true →
      clockPair 14 b.val=true := by decide

private theorem clock_cover_15 :
    ∀ b : Fin 19, survives 7 8 (15,b.val,18,18)=true →
      clockPair 15 b.val=true := by decide

private theorem clock_cover_16 :
    ∀ b : Fin 19, survives 7 8 (16,b.val,18,18)=true →
      clockPair 16 b.val=true := by decide

private theorem clock_cover_17 :
    ∀ b : Fin 19, survives 7 8 (17,b.val,18,18)=true →
      clockPair 17 b.val=true := by decide

private theorem clock_cover_18 :
    ∀ b : Fin 19, survives 7 8 (18,b.val,18,18)=true →
      clockPair 18 b.val=true := by decide

private theorem clock_cover (a b : Nat) (ha : a≤18) (hb : b≤18)
    (hs : survives 7 8 (a,b,18,18)=true) : clockPair a b=true := by
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact clock_cover_0 ⟨b,by omega⟩ hs
  · exact clock_cover_1 ⟨b,by omega⟩ hs
  · exact clock_cover_2 ⟨b,by omega⟩ hs
  · exact clock_cover_3 ⟨b,by omega⟩ hs
  · exact clock_cover_4 ⟨b,by omega⟩ hs
  · exact clock_cover_5 ⟨b,by omega⟩ hs
  · exact clock_cover_6 ⟨b,by omega⟩ hs
  · exact clock_cover_7 ⟨b,by omega⟩ hs
  · exact clock_cover_8 ⟨b,by omega⟩ hs
  · exact clock_cover_9 ⟨b,by omega⟩ hs
  · exact clock_cover_10 ⟨b,by omega⟩ hs
  · exact clock_cover_11 ⟨b,by omega⟩ hs
  · exact clock_cover_12 ⟨b,by omega⟩ hs
  · exact clock_cover_13 ⟨b,by omega⟩ hs
  · exact clock_cover_14 ⟨b,by omega⟩ hs
  · exact clock_cover_15 ⟨b,by omega⟩ hs
  · exact clock_cover_16 ⟨b,by omega⟩ hs
  · exact clock_cover_17 ⟨b,by omega⟩ hs
  · exact clock_cover_18 ⟨b,by omega⟩ hs

private theorem early_cover_3 :
    ∀ u x : Fin 19, ∀ tail6 tail7 : Fin 2,
      earlyOK 3 u.val x.val tail6.val tail7.val=true →
      clockPair (earlyTriple 3 u.val x.val tail6.val tail7.val).1
        (earlyTriple 3 u.val x.val tail6.val tail7.val).2.1=true →
      tenPair (earlyTriple 3 u.val x.val tail6.val tail7.val).1
        (earlyTriple 3 u.val x.val tail6.val tail7.val).2.1=true := by decide

private theorem early_cover_4 :
    ∀ u x : Fin 19, ∀ tail6 tail7 : Fin 2,
      earlyOK 4 u.val x.val tail6.val tail7.val=true →
      clockPair (earlyTriple 4 u.val x.val tail6.val tail7.val).1
        (earlyTriple 4 u.val x.val tail6.val tail7.val).2.1=true →
      tenPair (earlyTriple 4 u.val x.val tail6.val tail7.val).1
        (earlyTriple 4 u.val x.val tail6.val tail7.val).2.1=true := by decide

private theorem early_cover_5 :
    ∀ u x : Fin 19, ∀ tail6 tail7 : Fin 2,
      earlyOK 5 u.val x.val tail6.val tail7.val=true →
      clockPair (earlyTriple 5 u.val x.val tail6.val tail7.val).1
        (earlyTriple 5 u.val x.val tail6.val tail7.val).2.1=true →
      tenPair (earlyTriple 5 u.val x.val tail6.val tail7.val).1
        (earlyTriple 5 u.val x.val tail6.val tail7.val).2.1=true := by decide

private theorem early_cover_6 :
    ∀ u x : Fin 19, ∀ tail6 tail7 : Fin 2,
      earlyOK 6 u.val x.val tail6.val tail7.val=true →
      clockPair (earlyTriple 6 u.val x.val tail6.val tail7.val).1
        (earlyTriple 6 u.val x.val tail6.val tail7.val).2.1=true →
      tenPair (earlyTriple 6 u.val x.val tail6.val tail7.val).1
        (earlyTriple 6 u.val x.val tail6.val tail7.val).2.1=true := by decide

private theorem early_cover_7 :
    ∀ u x : Fin 19, ∀ tail6 tail7 : Fin 2,
      earlyOK 7 u.val x.val tail6.val tail7.val=true →
      clockPair (earlyTriple 7 u.val x.val tail6.val tail7.val).1
        (earlyTriple 7 u.val x.val tail6.val tail7.val).2.1=true →
      tenPair (earlyTriple 7 u.val x.val tail6.val tail7.val).1
        (earlyTriple 7 u.val x.val tail6.val tail7.val).2.1=true := by decide

private theorem early_cover_8 :
    ∀ u x : Fin 19, ∀ tail6 tail7 : Fin 2,
      earlyOK 8 u.val x.val tail6.val tail7.val=true →
      clockPair (earlyTriple 8 u.val x.val tail6.val tail7.val).1
        (earlyTriple 8 u.val x.val tail6.val tail7.val).2.1=true →
      tenPair (earlyTriple 8 u.val x.val tail6.val tail7.val).1
        (earlyTriple 8 u.val x.val tail6.val tail7.val).2.1=true := by decide

private theorem early_cover_9 :
    ∀ u x : Fin 19, ∀ tail6 tail7 : Fin 2,
      earlyOK 9 u.val x.val tail6.val tail7.val=true →
      clockPair (earlyTriple 9 u.val x.val tail6.val tail7.val).1
        (earlyTriple 9 u.val x.val tail6.val tail7.val).2.1=true →
      tenPair (earlyTriple 9 u.val x.val tail6.val tail7.val).1
        (earlyTriple 9 u.val x.val tail6.val tail7.val).2.1=true := by decide

private theorem early_cover_10 :
    ∀ u x : Fin 19, ∀ tail6 tail7 : Fin 2,
      earlyOK 10 u.val x.val tail6.val tail7.val=true →
      clockPair (earlyTriple 10 u.val x.val tail6.val tail7.val).1
        (earlyTriple 10 u.val x.val tail6.val tail7.val).2.1=true →
      tenPair (earlyTriple 10 u.val x.val tail6.val tail7.val).1
        (earlyTriple 10 u.val x.val tail6.val tail7.val).2.1=true := by decide

private theorem early_cover_11 :
    ∀ u x : Fin 19, ∀ tail6 tail7 : Fin 2,
      earlyOK 11 u.val x.val tail6.val tail7.val=true →
      clockPair (earlyTriple 11 u.val x.val tail6.val tail7.val).1
        (earlyTriple 11 u.val x.val tail6.val tail7.val).2.1=true →
      tenPair (earlyTriple 11 u.val x.val tail6.val tail7.val).1
        (earlyTriple 11 u.val x.val tail6.val tail7.val).2.1=true := by decide

private theorem early_cover_12 :
    ∀ u x : Fin 19, ∀ tail6 tail7 : Fin 2,
      earlyOK 12 u.val x.val tail6.val tail7.val=true →
      clockPair (earlyTriple 12 u.val x.val tail6.val tail7.val).1
        (earlyTriple 12 u.val x.val tail6.val tail7.val).2.1=true →
      tenPair (earlyTriple 12 u.val x.val tail6.val tail7.val).1
        (earlyTriple 12 u.val x.val tail6.val tail7.val).2.1=true := by decide

private theorem early_cover_13 :
    ∀ u x : Fin 19, ∀ tail6 tail7 : Fin 2,
      earlyOK 13 u.val x.val tail6.val tail7.val=true →
      clockPair (earlyTriple 13 u.val x.val tail6.val tail7.val).1
        (earlyTriple 13 u.val x.val tail6.val tail7.val).2.1=true →
      tenPair (earlyTriple 13 u.val x.val tail6.val tail7.val).1
        (earlyTriple 13 u.val x.val tail6.val tail7.val).2.1=true := by decide

private theorem early_cover_14 :
    ∀ u x : Fin 19, ∀ tail6 tail7 : Fin 2,
      earlyOK 14 u.val x.val tail6.val tail7.val=true →
      clockPair (earlyTriple 14 u.val x.val tail6.val tail7.val).1
        (earlyTriple 14 u.val x.val tail6.val tail7.val).2.1=true →
      tenPair (earlyTriple 14 u.val x.val tail6.val tail7.val).1
        (earlyTriple 14 u.val x.val tail6.val tail7.val).2.1=true := by decide

private theorem early_cover_15 :
    ∀ u x : Fin 19, ∀ tail6 tail7 : Fin 2,
      earlyOK 15 u.val x.val tail6.val tail7.val=true →
      clockPair (earlyTriple 15 u.val x.val tail6.val tail7.val).1
        (earlyTriple 15 u.val x.val tail6.val tail7.val).2.1=true →
      tenPair (earlyTriple 15 u.val x.val tail6.val tail7.val).1
        (earlyTriple 15 u.val x.val tail6.val tail7.val).2.1=true := by decide

private theorem early_cover_16 :
    ∀ u x : Fin 19, ∀ tail6 tail7 : Fin 2,
      earlyOK 16 u.val x.val tail6.val tail7.val=true →
      clockPair (earlyTriple 16 u.val x.val tail6.val tail7.val).1
        (earlyTriple 16 u.val x.val tail6.val tail7.val).2.1=true →
      tenPair (earlyTriple 16 u.val x.val tail6.val tail7.val).1
        (earlyTriple 16 u.val x.val tail6.val tail7.val).2.1=true := by decide

private theorem early_cover_17 :
    ∀ u x : Fin 19, ∀ tail6 tail7 : Fin 2,
      earlyOK 17 u.val x.val tail6.val tail7.val=true →
      clockPair (earlyTriple 17 u.val x.val tail6.val tail7.val).1
        (earlyTriple 17 u.val x.val tail6.val tail7.val).2.1=true →
      tenPair (earlyTriple 17 u.val x.val tail6.val tail7.val).1
        (earlyTriple 17 u.val x.val tail6.val tail7.val).2.1=true := by decide

private theorem early_cover_18 :
    ∀ u x : Fin 19, ∀ tail6 tail7 : Fin 2,
      earlyOK 18 u.val x.val tail6.val tail7.val=true →
      clockPair (earlyTriple 18 u.val x.val tail6.val tail7.val).1
        (earlyTriple 18 u.val x.val tail6.val tail7.val).2.1=true →
      tenPair (earlyTriple 18 u.val x.val tail6.val tail7.val).1
        (earlyTriple 18 u.val x.val tail6.val tail7.val).2.1=true := by decide

private theorem early_cover (v u x tail6 tail7 : Nat)
    (hv0 : 3≤v) (hv1 : v≤18) (hu : u≤18) (hx : x≤18)
    (ht6 : tail6≤1) (ht7 : tail7≤1)
    (he : earlyOK v u x tail6 tail7=true)
    (hc : clockPair (earlyTriple v u x tail6 tail7).1
      (earlyTriple v u x tail6 tail7).2.1=true) :
    tenPair (earlyTriple v u x tail6 tail7).1
      (earlyTriple v u x tail6 tail7).2.1=true := by
  have cases : v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 ∨ v=16 ∨ v=17 ∨ v=18 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact early_cover_3 ⟨u,by omega⟩ ⟨x,by omega⟩
      ⟨tail6,by omega⟩ ⟨tail7,by omega⟩ he hc
  · exact early_cover_4 ⟨u,by omega⟩ ⟨x,by omega⟩
      ⟨tail6,by omega⟩ ⟨tail7,by omega⟩ he hc
  · exact early_cover_5 ⟨u,by omega⟩ ⟨x,by omega⟩
      ⟨tail6,by omega⟩ ⟨tail7,by omega⟩ he hc
  · exact early_cover_6 ⟨u,by omega⟩ ⟨x,by omega⟩
      ⟨tail6,by omega⟩ ⟨tail7,by omega⟩ he hc
  · exact early_cover_7 ⟨u,by omega⟩ ⟨x,by omega⟩
      ⟨tail6,by omega⟩ ⟨tail7,by omega⟩ he hc
  · exact early_cover_8 ⟨u,by omega⟩ ⟨x,by omega⟩
      ⟨tail6,by omega⟩ ⟨tail7,by omega⟩ he hc
  · exact early_cover_9 ⟨u,by omega⟩ ⟨x,by omega⟩
      ⟨tail6,by omega⟩ ⟨tail7,by omega⟩ he hc
  · exact early_cover_10 ⟨u,by omega⟩ ⟨x,by omega⟩
      ⟨tail6,by omega⟩ ⟨tail7,by omega⟩ he hc
  · exact early_cover_11 ⟨u,by omega⟩ ⟨x,by omega⟩
      ⟨tail6,by omega⟩ ⟨tail7,by omega⟩ he hc
  · exact early_cover_12 ⟨u,by omega⟩ ⟨x,by omega⟩
      ⟨tail6,by omega⟩ ⟨tail7,by omega⟩ he hc
  · exact early_cover_13 ⟨u,by omega⟩ ⟨x,by omega⟩
      ⟨tail6,by omega⟩ ⟨tail7,by omega⟩ he hc
  · exact early_cover_14 ⟨u,by omega⟩ ⟨x,by omega⟩
      ⟨tail6,by omega⟩ ⟨tail7,by omega⟩ he hc
  · exact early_cover_15 ⟨u,by omega⟩ ⟨x,by omega⟩
      ⟨tail6,by omega⟩ ⟨tail7,by omega⟩ he hc
  · exact early_cover_16 ⟨u,by omega⟩ ⟨x,by omega⟩
      ⟨tail6,by omega⟩ ⟨tail7,by omega⟩ he hc
  · exact early_cover_17 ⟨u,by omega⟩ ⟨x,by omega⟩
      ⟨tail6,by omega⟩ ⟨tail7,by omega⟩ he hc
  · exact early_cover_18 ⟨u,by omega⟩ ⟨x,by omega⟩
      ⟨tail6,by omega⟩ ⟨tail7,by omega⟩ he hc

private def rowOf (A : Nat → Nat → Nat) (u : Nat) : Row :=
  (A u 8,A u 9,A u 10,A u 11)

private theorem high_chain (A H : Nat → Nat → Nat) (u : Nat)
    (hs : ∀ j, 8≤j → j≤11 → H u j=(A u j+H u (j+1))/10) :
    H u 8=high0 (rowOf A u) (H u 12) ∧
    H u 9=high1 (rowOf A u) (H u 12) ∧
    H u 10=high2 (rowOf A u) (H u 12) ∧
    H u 11=high3 (rowOf A u) (H u 12) := by
  have h11 : H u 11=high3 (rowOf A u) (H u 12) := by
    exact hs 11 (by decide) (by decide)
  have h10 : H u 10=high2 (rowOf A u) (H u 12) := by
    have e := hs 10 (by decide) (by decide)
    change H u 10=(A u 10+H u 11)/10 at e
    rw [h11] at e
    exact e
  have h9 : H u 9=high1 (rowOf A u) (H u 12) := by
    have e := hs 9 (by decide) (by decide)
    change H u 9=(A u 9+H u 10)/10 at e
    rw [h10] at e
    exact e
  have h8 : H u 8=high0 (rowOf A u) (H u 12) := by
    have e := hs 8 (by decide) (by decide)
    change H u 8=(A u 8+H u 9)/10 at e
    rw [h9] at e
    exact e
  exact ⟨h8,h9,h10,h11⟩

private theorem low_chain (A L : Nat → Nat → Nat) (u inlet : Nat)
    (hs : ∀ j, 8≤j → j≤11 → L u (j+1)=(A u j+L u j)/10)
    (hleft : L u 8=inlet) :
    L u 9=low1 (rowOf A u) inlet ∧
    L u 10=low2 (rowOf A u) inlet ∧
    L u 11=low3 (rowOf A u) inlet := by
  have h9 : L u 9=low1 (rowOf A u) inlet := by
    have e := hs 8 (by decide) (by decide)
    rw [hleft] at e
    exact e
  have h10 : L u 10=low2 (rowOf A u) inlet := by
    have e := hs 9 (by decide) (by decide)
    change L u 10=(A u 9+L u 9)/10 at e
    rw [h9] at e
    exact e
  have h11 : L u 11=low3 (rowOf A u) inlet := by
    have e := hs 10 (by decide) (by decide)
    change L u 11=(A u 10+L u 10)/10 at e
    rw [h10] at e
    exact e
  exact ⟨h9,h10,h11⟩

private theorem row_step_transport
    (A L H : Nat → Nat → Nat) (u parity inlet : Nat)
    (hlow : ∀ j, 8≤j → j≤11 → L u (j+1)=(A u j+L u j)/10)
    (hhigh : ∀ j, 8≤j → j≤11 → H u j=(A u j+H u (j+1))/10)
    (hleft : L u 8=inlet)
    (hs : ∀ j, 8≤j → j≤11 →
      A (u+1) j=if parity=0 then
        (A u j+L u j)%10+(A u (j-1)+H u j)%10
      else (A u j+L u j)%10+(A u j+H u (j+1))%10) :
    rowOf A (u+1)=rowStep parity (A u 7) inlet (rowOf A u) (H u 12) := by
  rcases high_chain A H u hhigh with ⟨h8,h9,h10,h11⟩
  rcases low_chain A L u inlet hlow hleft with ⟨l9,l10,l11⟩
  have s8 := hs 8 (by decide) (by decide)
  have s9 := hs 9 (by decide) (by decide)
  have s10 := hs 10 (by decide) (by decide)
  have s11 := hs 11 (by decide) (by decide)
  by_cases hp : parity=0
  · simp only [rowStep,hp,ite_true,rowOf]
    exact Prod.ext
      (by simpa only [hp,ite_true,hleft,h8,rowOf] using s8)
      (Prod.ext
        (by simpa only [hp,ite_true,l9,h9,rowOf] using s9)
        (Prod.ext
          (by simpa only [hp,ite_true,l10,h10,rowOf] using s10)
          (by simpa only [hp,ite_true,l11,h11,rowOf] using s11)))
  · simp only [rowStep,hp,ite_false,rowOf]
    exact Prod.ext
      (by simpa only [hp,ite_false,hleft,h9,rowOf] using s8)
      (Prod.ext
        (by simpa only [hp,ite_false,l9,h10,rowOf] using s9)
        (Prod.ext
          (by simpa only [hp,ite_false,l10,h11,rowOf] using s10)
          (by simpa only [hp,ite_false,l11,rowOf] using s11)))

private theorem crop_transport
    (A L H : Nat → Nat → Nat) (u : Nat)
    (hlow : ∀ j, 8≤j → j≤11 → L u (j+1)=(A u j+L u j)/10)
    (hhigh : ∀ j, 8≤j → j≤11 → H u j=(A u j+H u (j+1))/10)
    (hleft : L u 8=0)
    (hs : ∀ j, 9≤j → j≤11 →
      A (u+1) (j-1)=(A u j+L u j)%10+(A u j+H u (j+1))%10) :
    (A (u+1) 8,A (u+1) 9,A (u+1) 10)=
      cropThree (rowOf A u) (H u 12) := by
  rcases high_chain A H u hhigh with ⟨_h8,_h9,h10,h11⟩
  rcases low_chain A L u 0 hlow hleft with ⟨l9,l10,l11⟩
  have s9 := hs 9 (by decide) (by decide)
  have s10 := hs 10 (by decide) (by decide)
  have s11 := hs 11 (by decide) (by decide)
  simp only [cropThree,rowOf]
  exact Prod.ext
    (by simpa only [l9,h10,rowOf] using s9)
    (Prod.ext
      (by simpa only [l10,h11,rowOf] using s10)
      (by simpa only [l11,rowOf] using s11))

private def coefficient (k : Nat) (R : Nat → List Nat) (u j : Nat) : Nat :=
  cell (fullRow k R u) j
private def lowScan (k : Nat) (R : Nat → List Nat) (u j : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn j
private def highScan (k : Nat) (R : Nat → List Nat) (u j : Nat) : Nat :=
  highAt (fullRow k R u) (rightFrameAt u).highIn j

private theorem actual_coefficient_bound
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (u j : Nat) :
    coefficient k R u j≤18 :=
  existingSeamHeadCellBound (fullRow k R u) (existingSeamHeadEdge k R hk h u).1 j

private theorem actual_high_bit
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (u j : Nat) :
    highScan k R u j≤1 :=
  existingSeamHeadHighBound (fullRow k R u) (existingSeamHeadEdge k R hk h u).1
    (rightFrameAt u).highIn j (existingSeamHeadFrameHigh u)

private theorem actual_low_recurrence
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u j : Nat) (_hj0 : 8≤j) (hj1 : j≤11) :
    lowScan k R u (j+1)=(coefficient k R u j+lowScan k R u j)/10 :=
  existingSeamHeadLowSucc (fullRow k R u) (rightFrameAt u).lowIn j
    (by rw [existingSeamHeadLength k R hk h]; omega)

private theorem actual_high_recurrence
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u j : Nat) (_hj0 : 8≤j) (hj1 : j≤11) :
    highScan k R u j=(coefficient k R u j+highScan k R u (j+1))/10 :=
  existingSeamHeadHighSucc (fullRow k R u) (rightFrameAt u).highIn j
    (by rw [existingSeamHeadLength k R hk h]; omega)

private theorem actual_uncropped_step
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u : Nat)
    (hu : u=6 ∨ (8≤u ∧ u≤14)) (j : Nat) (hj0 : 8≤j) (hj1 : j≤11) :
    coefficient k R (u+1) j=if u%2=0 then
      (coefficient k R u j+lowScan k R u j)%10+
        (coefficient k R u (j-1)+highScan k R u j)%10
    else (coefficient k R u j+lowScan k R u j)%10+
        (coefficient k R u j+highScan k R u (j+1))%10 := by
  have crop : (rightFrameAt u).targetLeft.length=0 := by
    have cases : u=6 ∨ u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have e := right_cap_interior_step u j
    (fullRow k R u) (fullRow k R (u+1)) (existingSeamHeadEdge k R hk h u)
    (by omega) (by rw [existingSeamHeadLength k R hk h]; omega)
    (by rw [crop]; omega)
    (by rw [crop,Nat.sub_zero,existingSeamHeadLength k R hk h]; omega)
  simpa only [coefficient,lowScan,highScan,cell,crop,Nat.sub_zero] using e

private theorem actual_seven_crop_step
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (j : Nat) (hj0 : 9≤j) (hj1 : j≤11) :
    coefficient k R 8 (j-1)=
      (coefficient k R 7 j+lowScan k R 7 j)%10+
      (coefficient k R 7 j+highScan k R 7 (j+1))%10 := by
  have crop : (rightFrameAt 7).targetLeft.length=1 := rfl
  have parity : ¬7%2=0 := by decide
  have e := right_cap_interior_step 7 j
    (fullRow k R 7) (fullRow k R 8) (existingSeamHeadEdge k R hk h 7)
    (by omega) (by rw [existingSeamHeadLength k R hk h]; omega)
    (by rw [crop]; omega)
    (by rw [crop,existingSeamHeadLength k R hk h]; omega)
  simpa only [coefficient,lowScan,highScan,cell,crop,parity,ite_false] using e

private theorem actual_later_row_step
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u : Nat) (hu0 : 8≤u) (hu1 : u≤14) :
    rowOf (coefficient k R) (u+1)=
      rowStep (u%2) 0 (u%2) (rowOf (coefficient k R) u) (highScan k R u 12) := by
  have inlet : lowScan k R u 8=u%2 := by
    have cases : u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have e := row_step_transport (coefficient k R) (lowScan k R) (highScan k R)
    u (u%2) (u%2)
    (actual_low_recurrence k R hk h hw u)
    (actual_high_recurrence k R hk h hw u) inlet
    (actual_uncropped_step k R hk h hw u (Or.inr ⟨hu0,hu1⟩))
  by_cases parity : u%2=0
  · have bulk : coefficient k R u 7=0 := by
      have cases : u=8 ∨ u=10 ∨ u=12 ∨ u=14 := by omega
      rcases cases with rfl | rfl | rfl | rfl <;> rfl
    rw [bulk] at e
    exact e
  · simpa only [rowStep,parity,ite_false] using e

private theorem actual_clock_guard
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u : Nat) (hu0 : 8≤u) (hu1 : u≤15) :
    clockOK u (rowOf (coefficient k R) u) (highScan k R u 12)=true := by
  have hs (v : Nat) :
      highScan k R v 9=high1 (rowOf (coefficient k R) v) (highScan k R v 12) :=
    (high_chain (coefficient k R) (highScan k R) v
      (actual_high_recurrence k R hk h hw v)).2.1
  have range := returning_phase_eight_first_cap_range k R hk h (by omega)
  have profile := returning_first_cap_before_crop_profile k R hk h (by omega)
  have cases : u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=15 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change decide (coefficient k R 8 8≤7 ∨
        (10≤coefficient k R 8 8 ∧ coefficient k R 8 8≤16))=true
    simpa only [decide_eq_true_eq,coefficient] using range.1
  · change decide ((coefficient k R 9 8≤3 ∧
        high1 (rowOf (coefficient k R) 9) (highScan k R 9 12)=0) ∨
        (4≤coefficient k R 9 8 ∧ coefficient k R 9 8≤7 ∧
        high1 (rowOf (coefficient k R) 9) (highScan k R 9 12)=1))=true
    rw [←hs 9]
    simpa only [decide_eq_true_eq,coefficient,highScan] using range.2
  · rfl
  · change decide ((coefficient k R 11 8=1 ∧
        high1 (rowOf (coefficient k R) 11) (highScan k R 11 12)=0) ∨
        (coefficient k R 11 8=3 ∧
        high1 (rowOf (coefficient k R) 11) (highScan k R 11 12)=0) ∨
        (coefficient k R 11 8=5 ∧
        high1 (rowOf (coefficient k R) 11) (highScan k R 11 12)=1) ∨
        (coefficient k R 11 8=7 ∧
        high1 (rowOf (coefficient k R) 11) (highScan k R 11 12)=1))=true
    rw [←hs 11]
    simpa only [decide_eq_true_eq,coefficient,highScan] using profile.2.2.2.2.2
  · rfl
  · change decide ((coefficient k R 13 8=3 ∧
        high1 (rowOf (coefficient k R) 13) (highScan k R 13 12)=0) ∨
        (coefficient k R 13 8=7 ∧
        high1 (rowOf (coefficient k R) 13) (highScan k R 13 12)=1))=true
    rw [←hs 13]
    simpa only [decide_eq_true_eq,coefficient,highScan] using profile.2.2.2.1
  · rfl
  · change decide (coefficient k R 15 8=7 ∧
        high1 (rowOf (coefficient k R) 15) (highScan k R 15 12)=1)=true
    rw [←hs 15]
    simpa only [decide_eq_true_eq,coefficient,highScan] using
      And.intro profile.1 profile.2.1

private theorem actual_survives
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (fuel u : Nat)
    (hu : 8≤u) (hend : u+fuel=15) :
    survives fuel u (rowOf (coefficient k R) u)=true := by
  induction fuel generalizing u with
  | zero =>
    have hu15 : u≤15 := by omega
    have guard := actual_clock_guard k R hk h hw u hu hu15
    have bit := actual_high_bit k R hk h u 12
    have cases : highScan k R u 12=0 ∨ highScan k R u 12=1 := by omega
    rcases cases with hz | ho
    · rw [hz] at guard
      simp only [survives,Bool.or_eq_true]
      exact Or.inl guard
    · rw [ho] at guard
      simp only [survives,Bool.or_eq_true]
      exact Or.inr guard
  | succ fuel ih =>
    have hu14 : u≤14 := by omega
    have guard := actual_clock_guard k R hk h hw u hu (by omega)
    have edge := actual_later_row_step k R hk h hw u hu hu14
    have rest := ih (u+1) (by omega) (by omega)
    rw [edge] at rest
    have bit := actual_high_bit k R hk h u 12
    have cases : highScan k R u 12=0 ∨ highScan k R u 12=1 := by omega
    rcases cases with hz | ho
    · rw [hz] at guard rest
      simp only [survives,Bool.or_eq_true,Bool.and_eq_true]
      exact Or.inl ⟨guard,rest⟩
    · rw [ho] at guard rest
      simp only [survives,Bool.or_eq_true,Bool.and_eq_true]
      exact Or.inr ⟨guard,rest⟩

private theorem actual_early_projection
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hc : coefficient k R 8 10=18) :
    earlyOK (coefficient k R 6 9) (coefficient k R 6 10)
      (coefficient k R 6 11) (highScan k R 6 12) (highScan k R 7 12)=true ∧
    coefficient k R 8 8=
      (earlyTriple (coefficient k R 6 9) (coefficient k R 6 10)
        (coefficient k R 6 11) (highScan k R 6 12) (highScan k R 7 12)).1 ∧
    coefficient k R 8 9=
      (earlyTriple (coefficient k R 6 9) (coefficient k R 6 10)
        (coefficient k R 6 11) (highScan k R 6 12) (highScan k R 7 12)).2.1 := by
  have clamp := returning_phase_six_zero_first_cap k R hk h (by omega)
  change coefficient k R 6 8=0 ∧ coefficient k R 7 8=10 ∧
    highScan k R 7 9=0 at clamp
  have inlet : lowScan k R 6 8=1 :=
    (returning_phase_two_six_left_ports k R hk h 6 (by decide) (by decide)).1
  have bulk : coefficient k R 6 7=9 := rfl
  have row6 : rowOf (coefficient k R) 6=
      (0,coefficient k R 6 9,coefficient k R 6 10,coefficient k R 6 11) := by
    simp only [rowOf,clamp.1]
  have row7 : rowOf (coefficient k R) 7=
      earlyRow (coefficient k R 6 9) (coefficient k R 6 10)
        (coefficient k R 6 11) (highScan k R 6 12) := by
    have e := row_step_transport (coefficient k R) (lowScan k R) (highScan k R)
      6 (6%2) 1 (actual_low_recurrence k R hk h hw 6)
      (actual_high_recurrence k R hk h hw 6) inlet
      (actual_uncropped_step k R hk h hw 6 (Or.inl rfl))
    rw [bulk,row6] at e
    exact e
  have crop := crop_transport (coefficient k R) (lowScan k R) (highScan k R)
    7 (actual_low_recurrence k R hk h hw 7)
    (actual_high_recurrence k R hk h hw 7) (by rfl)
    (actual_seven_crop_step k R hk h hw)
  rw [row7] at crop
  change (coefficient k R 8 8,coefficient k R 8 9,coefficient k R 8 10)=
    earlyTriple (coefficient k R 6 9) (coefficient k R 6 10)
      (coefficient k R 6 11) (highScan k R 6 12) (highScan k R 7 12) at crop
  have first := congrArg (fun q : Triple => q.1) crop
  have second := congrArg (fun q : Triple => q.2.1) crop
  refine ⟨?_,first,second⟩
  simp only [earlyOK,decide_eq_true_eq]
  refine ⟨?_,?_,?_⟩
  · have e := congrArg (fun q : Row => q.1) row7
    exact e.symm.trans clamp.2.1
  · have e := (high_chain (coefficient k R) (highScan k R) 7
      (actual_high_recurrence k R hk h hw 7)).2.1
    rw [row7] at e
    exact e.symm.trans clamp.2.2
  · have e := congrArg (fun q : Triple => q.2.2) crop
    exact e.symm.trans hc

theorem returning_phase_eight_supplied_eighteen_pair_cover
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hc : cell (fullRow k R 8) 10=18)
    (hd : cell (fullRow k R 8) 11=18) :
    (cell (fullRow k R 8) 8=5 ∧ cell (fullRow k R 8) 9=4) ∨
    (cell (fullRow k R 8) 8=5 ∧ cell (fullRow k R 8) 9=14) ∨
    (cell (fullRow k R 8) 8=7 ∧ cell (fullRow k R 8) 9=14) ∨
    (cell (fullRow k R 8) 8=10 ∧ cell (fullRow k R 8) 9=0) ∨
    (cell (fullRow k R 8) 8=10 ∧ cell (fullRow k R 8) 9=5) ∨
    (cell (fullRow k R 8) 8=10 ∧ cell (fullRow k R 8) 9=6) ∨
    (cell (fullRow k R 8) 8=11 ∧ cell (fullRow k R 8) 9=10) ∨
    (cell (fullRow k R 8) 8=14 ∧ cell (fullRow k R 8) 9=4) ∨
    (cell (fullRow k R 8) 8=15 ∧ cell (fullRow k R 8) 9=16) ∨
    (cell (fullRow k R 8) 8=16 ∧ cell (fullRow k R 8) 9=14) := by
  have later := actual_survives k R hk h hw 7 8 (by decide) (by decide)
  have row8 : rowOf (coefficient k R) 8=
      (coefficient k R 8 8,coefficient k R 8 9,18,18) := by
    change (coefficient k R 8 8,coefficient k R 8 9,
      coefficient k R 8 10,coefficient k R 8 11)=_
    rw [show coefficient k R 8 10=18 from hc,
      show coefficient k R 8 11=18 from hd]
  rw [row8] at later
  have clock := clock_cover (coefficient k R 8 8) (coefficient k R 8 9)
    (actual_coefficient_bound k R hk h 8 8)
    (actual_coefficient_bound k R hk h 8 9) later
  have early := actual_early_projection k R hk h hw hc
  rw [early.2.1,early.2.2] at clock
  have ten := early_cover
    (coefficient k R 6 9) (coefficient k R 6 10) (coefficient k R 6 11)
    (highScan k R 6 12) (highScan k R 7 12)
    (returning_phase_six_second_cap_lower_bound k R hk h (by omega))
    (actual_coefficient_bound k R hk h 6 9)
    (actual_coefficient_bound k R hk h 6 10)
    (actual_coefficient_bound k R hk h 6 11)
    (actual_high_bit k R hk h 6 12) (actual_high_bit k R hk h 7 12)
    early.1 clock
  rw [←early.2.1,←early.2.2] at ten
  simpa only [tenPair,decide_eq_true_eq,coefficient] using ten

theorem returning_phase_eight_supplied_eighteen_pair_not_three_or_twelve
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hleading : cell (fullRow k R 8) 8=3 ∨ cell (fullRow k R 8) 8=12)
    (hc : cell (fullRow k R 8) 10=18)
    (hd : cell (fullRow k R 8) 11=18) : False := by
  have cover := returning_phase_eight_supplied_eighteen_pair_cover k R hk h hw hc hd
  omega

end NeutralNineCap.EightBulkSuppliedEighteenPairCover

#print axioms NeutralNineCap.EightBulkSuppliedEighteenPairCover.returning_phase_eight_supplied_eighteen_pair_cover
#print axioms NeutralNineCap.EightBulkSuppliedEighteenPairCover.returning_phase_eight_supplied_eighteen_pair_not_three_or_twelve
