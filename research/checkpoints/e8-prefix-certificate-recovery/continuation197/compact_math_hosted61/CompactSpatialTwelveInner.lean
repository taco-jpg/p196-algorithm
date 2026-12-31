import CompactCheck
import OddEndsSpec
import CompactSpatialTwelveRing

/-! A finite physical center for the SAME twelve-time, four-column ring.
The terminal widths are 2/1, opposite to the historical free-odd 1/0 shape.
Three/seven outer columns start at ring cut1 and terminate at cut0.
No donor, exterior cap, original compactCheck, or decimal seed is supplied. -/
namespace Rec0Rotation.CompactSpatialTwelveInner
open Agent120.Neutral W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def phase12 (t : Nat) : Phase12 := ⟨t % 12, by omega⟩
def terminalWidth (t : Nat) : Nat :=
  if t % 4 = 0 ∨ t % 4 = 3 then 2 else 1
def terminalRow (t : Nat) : List Nat :=
  List.replicate (terminalWidth t) (ringRow (phase12 t) 0)
def terminalPort (t : Nat) : Port := ringPort (phase12 t) 0
def outerPort (t : Nat) : Port := ringPort (phase12 t) 1
def halfRow (n t : Nat) : List Nat :=
  (List.range n).map fun j => ringRow (phase12 t) ⟨(j+1)%4, by omega⟩
def innerRow (n t : Nat) : List Nat :=
  halfRow n t ++ terminalRow t ++ (halfRow n t).reverse
def ringSlice (w t : Nat) : List Nat :=
  (List.range w).map fun j => ringRow (phase12 t) ⟨(j+1)%4, by omega⟩

private theorem finite_terminal :
    ∀ i : Phase12,
      Valid i.val (terminalPort i.val) ∧
      compactOK i.val (terminalPort i.val) (terminalRow i.val) = true ∧
      compactStep i.val (terminalPort i.val) (terminalRow i.val) =
        terminalRow (i.val+1) ∧
      (norm 10 (terminalRow i.val) (terminalPort i.val).lo).2 =
        (terminalPort i.val).hi ∧
      (norm 10 (terminalRow i.val) (terminalPort i.val).lo).1 ++
          OddReturn.push i.val (terminalPort i.val).delay =
        OddReturn.pull i.val (terminalPort i.val).delay ++
          OddReturn.payload i.val (terminalPort i.val) (terminalRow i.val) ∧
      pairs (OddReturn.payload i.val (terminalPort i.val) (terminalRow i.val)) =
        terminalRow (i.val+1) ∧
      (terminalRow i.val).reverse = terminalRow i.val ∧
      (terminalRow i.val).length = terminalWidth i.val ∧
      (terminalRow i.val).all (fun x => decide (x ≤ 18)) = true := by
  unfold Valid Legal
  decide +kernel

/-- Explicit terminal data and its exact original Time240 ring-cut identity. -/
theorem terminal_data :
    (List.finRange 12).map (fun i => terminalRow i.val) =
      [[4,4],[8],[16],[12,12],[5,5],[10],[2],[10,10],[2,2],[4],[10],[2,2]] ∧
    (List.finRange 12).map (fun i => terminalPort i.val) =
      [⟨1,0,5⟩,⟨0,0,0⟩,⟨1,1,5⟩,⟨0,1,0⟩,
       ⟨1,0,6⟩,⟨1,1,0⟩,⟨0,0,8⟩,⟨1,1,0⟩,
       ⟨0,0,2⟩,⟨1,0,0⟩,⟨0,1,2⟩,⟨0,0,0⟩] ∧
    (fun i : Time => terminalPort i.val) = ringProfile 0 := by
  refine ⟨?_,?_,rfl⟩ <;> decide +kernel

/-- All original local normalization, carry exit, delay and successor checks. -/
theorem terminal_physical (t : Nat) :
    Valid t (terminalPort t) ∧
    compactOK t (terminalPort t) (terminalRow t) = true ∧
    compactStep t (terminalPort t) (terminalRow t) = terminalRow (t+1) ∧
    (norm 10 (terminalRow t) (terminalPort t).lo).2 = (terminalPort t).hi ∧
    (norm 10 (terminalRow t) (terminalPort t).lo).1 ++
        OddReturn.push t (terminalPort t).delay =
      OddReturn.pull t (terminalPort t).delay ++
        OddReturn.payload t (terminalPort t) (terminalRow t) ∧
    pairs (OddReturn.payload t (terminalPort t) (terminalRow t)) =
      terminalRow (t+1) ∧
    (terminalRow t).reverse = terminalRow t ∧
    (terminalRow t).length = terminalWidth t ∧
    (terminalRow t).all (fun x => decide (x ≤ 18)) = true := by
  have h := finite_terminal ⟨t%12, by omega⟩
  have hfour : (t%12)%4=t%4 := by omega
  have htwo : (t%12)%2=t%2 := by omega
  have hnext : (t%12+1)%12=(t+1)%12 := by omega
  have hnext4 : (t%12+1)%4=(t+1)%4 := by omega
  simpa only [Valid,Legal,W20ScalarT240.clock,compactOK,compactStep,
    OddReturn.payload,OddReturn.pull,OddReturn.push,
    terminalPort,terminalRow,terminalWidth,phase12,
    Nat.mod_mod,hfour,htwo,hnext,hnext4] using h

private theorem finite_rows :
    ∀ b : Bool, ∀ i : Phase12,
      let n := if b then 7 else 3
      compactOK i.val (outerPort i.val) (innerRow n i.val) = true ∧
      compactStep i.val (outerPort i.val) (innerRow n i.val) =
        innerRow n (i.val+1) ∧
      (innerRow n i.val).reverse = innerRow n i.val ∧
      (innerRow n i.val).length = 2*n+terminalWidth i.val ∧
      (innerRow n i.val).head? = some (ringRow (phase12 i.val) 1) ∧
      (innerRow n i.val).all (fun x => decide (x ≤ 18)) = true ∧
      innerRow n i.val = ringSlice (2*n+terminalWidth i.val) i.val := by
  decide +kernel

/-- Actual widths8/7 or16/15, with the same ring cut1 as the outer port. -/
theorem three_seven_physical (n : Nat) (hn : n=3 ∨ n=7) (t : Nat) :
    compactOK t (outerPort t) (innerRow n t) = true ∧
    compactStep t (outerPort t) (innerRow n t) = innerRow n (t+1) ∧
    (innerRow n t).reverse = innerRow n t ∧
    (innerRow n t).length = 2*n+terminalWidth t ∧
    (innerRow n t).head? = some (ringRow (phase12 t) 1) ∧
    (innerRow n t).all (fun x => decide (x ≤ 18)) = true ∧
    innerRow n t = ringSlice (2*n+terminalWidth t) t := by
  have hfour : (t%12)%4=t%4 := by omega
  have htwo : (t%12)%2=t%2 := by omega
  have hnext : (t%12+1)%12=(t+1)%12 := by omega
  have hnext4 : (t%12+1)%4=(t+1)%4 := by omega
  rcases hn with rfl | rfl
  · have h := finite_rows false ⟨t%12, by omega⟩
    try dsimp only at h
    simpa only [compactOK,compactStep,innerRow,halfRow,ringSlice,
      outerPort,terminalRow,terminalWidth,phase12,
      Nat.mod_mod,hfour,htwo,hnext,hnext4] using h
  · have h := finite_rows true ⟨t%12, by omega⟩
    try dsimp only at h
    simpa only [compactOK,compactStep,innerRow,halfRow,ringSlice,
      outerPort,terminalRow,terminalWidth,phase12,
      Nat.mod_mod,hfour,htwo,hnext,hnext4] using h

/-- Twelve-time return is for the same rows and supplied port profiles. -/
theorem inner_period (n t : Nat) :
    terminalRow (t+12)=terminalRow t ∧
    terminalPort (t+12)=terminalPort t ∧
    innerRow n (t+12)=innerRow n t ∧
    outerPort (t+12)=outerPort t := by
  have hfour : (t+12)%4=t%4 := by omega
  have hp : phase12 (t+12)=phase12 t := by
    apply Fin.ext
    dsimp only [phase12]
    omega
  have hw : terminalWidth (t+12)=terminalWidth t := by
    simp only [terminalWidth,hfour]
  have ht : terminalRow (t+12)=terminalRow t := by
    simp only [terminalRow,hw,hp]
  have hh : halfRow n (t+12)=halfRow n t := by
    simp only [halfRow,hp]
  exact ⟨ht,by simp only [terminalPort,hp],
    by simp only [innerRow,hh,ht],by simp only [outerPort,hp]⟩

private theorem finite_no_short_return :
    ∀ i : Phase12, i.val≠0 → terminalRow i.val≠terminalRow 0 := by
  decide +kernel

/-- The terminal trace does not return at any positive time below12. -/
theorem terminal_no_short_return (p : Nat) (hp : 0<p) (hbound : p<12) :
    terminalRow p≠terminalRow 0 :=
  finite_no_short_return ⟨p,hbound⟩ (by change p≠0; omega)

private theorem phase_four_no_odd_end
    (j : Site4) (X Y : List Nat) :
    ¬ OddReturn.EndAt 4 (ringPort 4 j) X Y := by
  intro h
  have hlen : X.length=1 := by
    simpa using h.2.1
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hlen
  have heven : x%2=0 := (h.2.2.1 x (by simp)).2
  have hcarry := h.2.2.2.1
  change (x+(ringPort 4 j).lo)/10=(ringPort 4 j).hi at hcarry
  have hd := congrArg (fun z : List Nat => z.head?) h.2.2.2.2.1
  change some ((x+(ringPort 4 j).lo)%10)=some ((ringPort 4 j).delay) at hd
  have hhead : (x+(ringPort 4 j).lo)%10=(ringPort 4 j).delay :=
    Option.some.inj hd
  have hx : x≤18 := (h.2.2.1 x (by simp)).1
  have hfinite :
      ∀ j : Site4, ∀ z : Fin 19, z.val%2=0 →
        (z.val+(ringPort 4 j).lo)/10=(ringPort 4 j).hi →
        (z.val+(ringPort 4 j).lo)%10=(ringPort 4 j).delay → False := by
    decide +kernel
  exact hfinite j ⟨x,by omega⟩ heven hcarry hhead

/-- No fixed or moving choice of a ring cut gives the original free-odd terminal.
At time4 its required singleton is5 or17, violating the original parity check. -/
theorem no_free_odd_terminal (site : Time → Site4) :
    ¬ ∃ C : Time → List Nat,
      OddReturn.Closes
        (fun i => ringPort (phase12 i.val) (site i)) C := by
  rintro ⟨C,h⟩
  have hs := h (4 : Time)
  change OddReturn.EndAt 4 (ringPort 4 (site (4 : Time)))
    (C (4 : Time)) (C (tick (4 : Time))) at hs
  exact phase_four_no_odd_end (site (4 : Time)) _ _ hs

#print axioms terminal_data
#print axioms terminal_physical
#print axioms three_seven_physical
#print axioms inner_period
#print axioms terminal_no_short_return
#print axioms no_free_odd_terminal
end Rec0Rotation.CompactSpatialTwelveInner
