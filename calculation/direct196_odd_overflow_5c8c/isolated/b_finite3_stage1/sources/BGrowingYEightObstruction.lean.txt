import P196.Direct196Overflow.BFiveMinimalGapParity

/-!
SOURCE_ONLY_UNCOMPILED. Eight rows are ordered E,F,G,U,V,W,Z,Y.
Their growths are 0,0,0,1,1,0,0,1. Ten prefix columns exclude
m >= 8; four exact short-centre checks handle 4 <= m < 8.
The resulting universal exclusion retains the same original productStep,
Terminal and five-row centre predicate. Canonical attachment is separate.
-/
namespace Direct196Overflow.BGrowingYEightObstruction

open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.AZeroProductChoiceCompleteness
open Direct196Overflow.BFiveMinimalGapParity

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def eightInitial : List State :=
  [initial 0,initial 0,initial 0,initial 1,
   initial 1,initial 0,initial 0,initial 1]

def runOutputs : List Nat → List (List State) → List (List State)
  | [],ss => ss
  | y::ys,ss => runOutputs ys (advance y ss)

def eightPrefix (m : Nat) : List (List State) :=
  runOutputs ([11,11] ++ List.replicate m 0) [eightInitial]

/-- Y has even width. V,W,Z have their odd centres in the same column;
U has an even meeting and the remaining G/F/E centre cascade ends at0. -/
def growingYCentre (ss : List State) : Bool :=
  let y := ss.getD 7 (initial 1)
  let w := ss.getD 5 (initial 0)
  let z := ss.getD 6 (initial 0)
  ss.length == 8 && decide (Terminal y none) &&
    (productStep (ss.take 7) 11).any (fun a =>
      a.1.getD 6 0 == 2*y.delay.toNat &&
      oddCentreEntry (ss.take 5) (a.1.take 5,a.2.take 5) &&
      decide (Terminal w (some (a.1.getD 5 0))) &&
      (a.2.getD 5 (initial 0)).high == w.low &&
      decide (Terminal z (some (a.1.getD 6 0))) &&
      (a.2.getD 6 (initial 0)).high == z.low)

def shortCentreCheck : Bool :=
  [4,5,6,7].all fun m =>
    (eightPrefix m).all fun s =>
      (productStep s 11).all fun z =>
        decide (growingYCentre z.2=false)

theorem ten_column_prefix_empty : eightPrefix 8=[] := by decide

theorem short_minimal_centres_rejected : shortCentreCheck=true := by decide

/-- Preserve an arbitrary literal product path through every output column.
This is a general membership theorem, not a new search-completeness axiom. -/
theorem literal_product_prefix_member
    (p : Nat → List State) (xs : Nat → List Nat)
    (word : List Nat) (j : Nat) (ss : List (List State))
    (hstep : ∀ i, i<word.length →
      (xs (j+i),p (j+i+1))∈productStep (p (j+i)) (word.getD i 0))
    (hp : p j∈ss) :
    p (j+word.length)∈runOutputs word ss := by
  induction word generalizing j ss with
  | nil => simpa only [List.length_nil,Nat.add_zero,runOutputs] using hp
  | cons y ys ih =>
      have first : (xs j,p (j+1))∈productStep (p j) y := by
        simpa only [Nat.add_zero,List.getD_cons_zero] using hstep 0 (by simp)
      have next : p (j+1)∈advance y ss := by
        apply List.mem_flatMap.mpr
        refine ⟨p j,hp,?_⟩
        exact List.mem_map.mpr ⟨(xs j,p (j+1)),first,rfl⟩
      have tailStep : ∀ i, i<ys.length →
          (xs (j+1+i),p (j+1+i+1))∈
            productStep (p (j+1+i)) (ys.getD i 0) := by
        intro i hi
        have old := hstep (i+1) (by simpa using Nat.succ_lt_succ hi)
        have index : j+1+i=j+(i+1) := by omega
        simpa only [index,List.getD_cons_succ] using old
      have tail := ih (j := j+1) (ss := advance y ss) tailStep next
      have index : j+(ys.length+1)=(j+1)+ys.length := by omega
      simpa only [List.length_cons,runOutputs,index] using tail

private theorem runOutputs_append
    (a b : List Nat) (ss : List (List State)) :
    runOutputs (a++b) ss=runOutputs b (runOutputs a ss) := by
  induction a generalizing ss with
  | nil => rfl
  | cons y ys ih =>
      simpa only [List.cons_append,runOutputs] using ih (advance y ss)

private theorem runOutputs_empty (word : List Nat) :
    runOutputs word []=[] := by
  induction word with
  | nil => rfl
  | cons y ys ih => simpa [runOutputs,advance] using ih

/-- No growing-Y path reaches eight or more zero outputs, at any width. -/
theorem long_zero_prefix_empty (m : Nat) (hm : 8≤m) :
    eightPrefix m=[] := by
  obtain ⟨n,rfl⟩ : ∃ n, m=8+n := ⟨m-8,by omega⟩
  have split : [11,11] ++ List.replicate (8+n) 0 =
      ([11,11] ++ List.replicate 8 0) ++ List.replicate n 0 := by
    rw [Nat.add_comm 8 n]
    rfl
  unfold eightPrefix
  rw [split,runOutputs_append]
  change runOutputs (List.replicate n 0) (eightPrefix 8)=[]
  rw [ten_column_prefix_empty,runOutputs_empty]

/-- Every minimal-gap growing-Y attachment is excluded for unbounded m. -/
theorem minimal_gap_growing_y_impossible
    (m : Nat) (s : List State) (z : List Nat × List State)
    (hm : 4≤m) (hr : s∈eightPrefix m)
    (hz : z∈productStep s 11) (hc : growingYCentre z.2=true) :
    False := by
  by_cases hlarge : 8≤m
  · have empty := long_zero_prefix_empty m hlarge
    rw [empty] at hr
    simp at hr
  · have small : m∈[4,5,6,7] := by
      simp only [List.mem_cons,List.mem_singleton]
      omega
    have checked : ∀ k, k∈[4,5,6,7] →
        ∀ a, a∈eightPrefix k →
        ∀ b, b∈productStep a 11 → growingYCentre b.2=false := by
      simpa only [shortCentreCheck,List.all_eq_true,decide_eq_true_eq] using
        short_minimal_centres_rejected
    have rejected := checked m small s hr z hz
    rw [rejected] at hc
    contradiction

#print axioms ten_column_prefix_empty
#print axioms short_minimal_centres_rejected
#print axioms literal_product_prefix_member
#print axioms long_zero_prefix_empty
#print axioms minimal_gap_growing_y_impossible

end Direct196Overflow.BGrowingYEightObstruction
