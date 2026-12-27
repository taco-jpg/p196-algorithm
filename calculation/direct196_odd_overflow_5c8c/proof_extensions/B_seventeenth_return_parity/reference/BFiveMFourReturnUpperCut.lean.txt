import P196.Direct196Overflow.AZeroProductChoiceCompleteness

/-!
SOURCE_ONLY_UNCOMPILED.
An exact five-row m=4 full-return continuation certificate.
After [11,11,0,0,0,0,11,11], five further binary columns force the
fourth row's upper cut carry to zero. No centre assumption is used.
-/
namespace Direct196Overflow.BFiveMFourReturnUpperCut
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def returnWord : List Nat := [11,11,0,0,0,0,11,11]
def fiveGrowth : List Nat := [0,0,0,1,1]
def fiveInitial : List State := fiveGrowth.map initial

private def cachedState (g code : Nat) : State :=
  { overflow:=g,low:=(code%4)/2,high:=code%2,
    delay:=Int.ofNat (code/4)-1,started:=true }

private def cachedRow (codes : List Nat) : List State :=
  List.zipWith cachedState fiveGrowth codes

def prefixFrontier : Nat → List (List State)
  | 0 => [fiveInitial]
  | 1 => ([[1,1,0,6,5],
      [1,1,0,11,5]]).map cachedRow
  | 2 => ([[3,3,1,32,34],
      [3,3,1,32,39],
      [3,3,1,37,34],
      [3,3,1,37,39]]).map cachedRow
  | 3 => ([[3,2,2,5,8],
      [3,2,2,5,13],
      [3,2,2,5,6],
      [3,2,2,5,11]]).map cachedRow
  | 4 => ([[3,2,2,5,36],
      [3,2,2,5,41],
      [3,0,1,10,5],
      [3,0,1,15,5],
      [3,2,2,5,34],
      [3,2,2,5,39]]).map cachedRow
  | 5 => ([[3,0,1,10,16],
      [3,0,1,10,21],
      [3,0,1,15,16],
      [3,0,1,15,21],
      [3,2,0,22,28],
      [3,2,0,22,33],
      [3,2,0,27,28],
      [3,2,0,27,33],
      [3,2,2,5,8],
      [3,2,2,5,13],
      [3,0,1,10,14],
      [3,0,1,10,19],
      [3,0,1,15,14],
      [3,0,1,15,19],
      [3,2,0,22,26],
      [3,2,0,22,31],
      [3,2,0,27,26],
      [3,2,0,27,31],
      [3,2,2,5,6],
      [3,2,2,5,11]]).map cachedRow
  | 6 => ([[3,2,1,42,16],
      [3,2,1,42,21],
      [3,2,1,42,14],
      [3,2,1,42,19],
      [3,2,2,5,36],
      [3,2,2,5,41],
      [3,0,1,10,5],
      [3,0,1,15,5],
      [3,2,2,5,34],
      [3,2,2,5,39]]).map cachedRow
  | 7 => ([[2,0,3,16,4],
      [2,0,3,16,9],
      [2,0,3,21,4],
      [2,0,3,21,9],
      [2,0,3,16,7],
      [2,0,3,21,7],
      [2,0,0,18,24],
      [2,0,0,18,29],
      [2,0,0,23,24],
      [2,0,0,23,29],
      [2,0,0,18,22],
      [2,0,0,18,27],
      [2,0,0,23,22],
      [2,0,0,23,27]]).map cachedRow
  | 8 => ([[0,1,3,32,32],
      [0,1,3,32,37],
      [0,1,3,37,32],
      [0,1,3,37,37],
      [0,1,3,32,30],
      [0,1,3,32,35],
      [0,1,3,37,30],
      [0,1,3,37,35]]).map cachedRow
  | _ => []

def badFrontier : Nat → List (List State)
  | 0 => ([[0,1,3,37,32],
      [0,1,3,37,37],
      [0,1,3,37,30],
      [0,1,3,37,35]]).map cachedRow
  | 1 => ([[0,2,3,30,40],
      [0,2,3,35,40],
      [0,2,3,30,38],
      [0,2,3,30,43],
      [0,2,3,35,38],
      [0,2,3,35,43],
      [1,3,3,34,5],
      [1,3,3,39,5]]).map cachedRow
  | 2 => ([[1,0,3,14,16],
      [1,0,3,14,21],
      [1,0,3,19,16],
      [1,0,3,19,21],
      [1,0,3,14,14],
      [1,0,3,14,19],
      [1,0,3,19,14],
      [1,0,3,19,19],
      [2,3,3,36,38],
      [2,3,3,36,43],
      [2,3,3,41,38],
      [2,3,3,41,43]]).map cachedRow
  | 3 => ([[0,2,3,30,32],
      [0,2,3,30,37],
      [0,2,3,35,32],
      [0,2,3,35,37],
      [0,2,3,30,30],
      [0,2,3,30,35],
      [0,2,3,35,30],
      [0,2,3,35,35]]).map cachedRow
  | 4 => ([[1,0,3,14,24],
      [1,0,3,14,29],
      [1,0,3,19,24],
      [1,0,3,19,29],
      [1,0,3,14,22],
      [1,0,3,14,27],
      [1,0,3,19,22],
      [1,0,3,19,27]]).map cachedRow
  | _ => []

def coverCheck (y : Nat) (left right : List (List State)) : Bool :=
  left.all fun s =>
    (productStep s y).all fun z => decide (z.2∈right)

def prefixCheck : Bool :=
  (List.range 8).all fun i =>
    coverCheck (returnWord.getD i 0) (prefixFrontier i) (prefixFrontier (i+1))

def badTailCheck : Bool :=
  (List.range 5).all fun i =>
    [0,11].all fun y => coverCheck y (badFrontier i) (badFrontier (i+1))

def returnPartitionCheck : Bool :=
  (prefixFrontier 8).all fun s =>
    decide ((s.getD 3 (initial 0)).high=0 ∨ s∈badFrontier 0)

/-- Bounded original productStep checks; no substitute transition rule. -/
theorem finite_certificates :
    prefixCheck=true ∧ badTailCheck=true ∧ returnPartitionCheck=true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem coverStep
    (y : Nat) (left right : List (List State))
    (hc : coverCheck y left right=true)
    (s : List State) (hs : s∈left)
    (x : List Nat) (t : List State) (ht : (x,t)∈productStep s y) :
    t∈right := by
  have h := (List.all_eq_true.mp hc) s hs
  exact of_decide_eq_true ((List.all_eq_true.mp h) (x,t) ht)

private theorem bad_path_impossible
    (p : Nat → List State) (xs : Nat → List Nat) (y : Nat → Nat)
    (hstart : p 0∈badFrontier 0)
    (hbinary : ∀ i, i<5 → y i=0 ∨ y i=11)
    (hstep : ∀ i, i<5 → (xs i,p (i+1))∈productStep (p i) (y i)) :
    False := by
  have hm : ∀ i, i≤5 → p i∈badFrontier i := by
    intro i
    induction i with
    | zero => intro _; exact hstart
    | succ i ih =>
        intro hi
        have hlt : i<5 := by omega
        have hp := ih (by omega)
        have checks := (List.all_eq_true.mp finite_certificates.2.1)
          i (List.mem_range.mpr hlt)
        have hy : y i∈([0,11] : List Nat) := by
          rcases hbinary i hlt with h | h <;> simp [h]
        have checked := (List.all_eq_true.mp checks) (y i) hy
        exact coverStep (y i) (badFrontier i) (badFrontier (i+1))
          checked (p i) hp (xs i) (p (i+1)) (hstep i hlt)
  have h := hm 5 (by decide)
  change p 5∈([] : List (List State)) at h
  cases h

/-- The SAME supplied five-row path carries the complete return and
five additional binary columns. Its fourth-row upper port is forced. -/
theorem literal_m4_return_upper_cut_zero
    (p : Nat → List State) (xs : Nat → List Nat) (y : Nat → Nat)
    (hstart : p 0=fiveInitial)
    (hprefix : ∀ i, i<8 → y i=returnWord.getD i 0)
    (hbinary : ∀ i, 8≤i → i<13 → y i=0 ∨ y i=11)
    (hstep : ∀ i, i<13 → (xs i,p (i+1))∈productStep (p i) (y i)) :
    ((p 8).getD 3 (initial 0)).high=0 := by
  have hm : ∀ i, i≤8 → p i∈prefixFrontier i := by
    intro i
    induction i with
    | zero => intro _; simp only [hstart,prefixFrontier,List.mem_singleton]
    | succ i ih =>
        intro hi
        have hlt : i<8 := by omega
        have hp := ih (by omega)
        have checked := (List.all_eq_true.mp finite_certificates.1)
          i (List.mem_range.mpr hlt)
        have step := hstep i (by omega)
        rw [hprefix i hlt] at step
        exact coverStep (returnWord.getD i 0) (prefixFrontier i)
          (prefixFrontier (i+1)) checked (p i) hp (xs i) (p (i+1)) step
  have hmember := hm 8 (by decide)
  have partition :
      ((p 8).getD 3 (initial 0)).high=0 ∨ p 8∈badFrontier 0 :=
    of_decide_eq_true ((List.all_eq_true.mp finite_certificates.2.2) (p 8) hmember)
  rcases partition with h | h
  · exact h
  · exfalso
    apply bad_path_impossible (fun i => p (8+i)) (fun i => xs (8+i))
      (fun i => y (8+i))
    · simpa only [Nat.add_zero] using h
    · intro i hi
      exact hbinary (8+i) (by omega) (by omega)
    · intro i hi
      have step := hstep (8+i) (by omega)
      simpa only [Nat.add_assoc] using step

#print axioms finite_certificates
#print axioms literal_m4_return_upper_cut_zero
end Direct196Overflow.BFiveMFourReturnUpperCut
