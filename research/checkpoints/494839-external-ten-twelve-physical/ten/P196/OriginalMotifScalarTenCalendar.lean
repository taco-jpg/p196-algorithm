import P196.OriginalMotifScalarTenGraph
import P196.OriginalMotifScalarBoundaryReturnBudget
import P196.OriginalMotifScalarEightCalendar

/-! SOURCE_ONLY_UNCOMPILED. Ten-clock rotation and homogeneous
port encodings, with 3 or 4 growth clocks by the existing width budget.
Reuses the earlier local homogeneous carry theorem. -/
namespace P196.OriginalMotifScalarTenCalendar
open P196.OriginalMotifScalarTenGraph
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarBoundaryReturnBudget
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def mask10 (g : Nat → Nat) : Nat :=
  g 0+2*g 1+4*g 2+8*g 3+16*g 4+32*g 5+64*g 6+128*g 7+256*g 8+512*g 9

def bit10 (m t : Nat) : Nat := m/2^t%2

def count10 (m : Nat) : Nat :=
  bit10 m 0+bit10 m 1+bit10 m 2+bit10 m 3+
  bit10 m 4+bit10 m 5+bit10 m 6+bit10 m 7+bit10 m 8+bit10 m 9

def rotate10 (m j : Nat) : Nat :=
  mask10 (fun t => bit10 m ((t+j)%10))

def representatives : List Nat := tenCases.map TenCase.mask

private theorem mask_bound (g : Nat → Nat) (h : ∀ t, t<10 → g t≤1) :
    mask10 g<1024 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have h9 := h 9 (by decide)
  unfold mask10
  omega

theorem bit10_mask10 (g : Nat → Nat) (h : ∀ t, t<10 → g t≤1)
    (t : Nat) (ht : t<10) : bit10 (mask10 g) t=g t := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have h9 := h 9 (by decide)
  have ht' : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 := by omega
  rcases ht' with r|r|r|r|r|r|r|r|r|r <;> subst t <;>
    simp only [bit10,mask10] <;> omega

theorem count10_mask10 (g : Nat → Nat) (h : ∀ t, t<10 → g t≤1) :
    count10 (mask10 g)=g 0+g 1+g 2+g 3+g 4+g 5+g 6+g 7+g 8+g 9 := by
  unfold count10
  rw [bit10_mask10 g h 0 (by decide),bit10_mask10 g h 1 (by decide),
    bit10_mask10 g h 2 (by decide),bit10_mask10 g h 3 (by decide),
    bit10_mask10 g h 4 (by decide),bit10_mask10 g h 5 (by decide),
    bit10_mask10 g h 6 (by decide),bit10_mask10 g h 7 (by decide),
    bit10_mask10 g h 8 (by decide),bit10_mask10 g h 9 (by decide)]

private theorem rotate_mask (g : Nat → Nat) (h : ∀ t, t<10 → g t≤1) (j : Nat) :
    rotate10 (mask10 g) j=mask10 (fun t => g ((t+j)%10)) := by
  have e : ∀ t, bit10 (mask10 g) ((t+j)%10)=g ((t+j)%10) :=
    fun t => bit10_mask10 g h _ (Nat.mod_lt _ (by decide))
  unfold rotate10
  rw [show (fun t => bit10 (mask10 g) ((t+j)%10)) =
    (fun t => g ((t+j)%10)) from funext e]

private theorem finite_rotation :
    ∀ m : Fin 1024, 3≤count10 m.val → count10 m.val≤4 →
      ∃ j : Fin 10, rotate10 m.val j.val∈representatives := by decide

/-- Every binary ten-clock calendar with three or four growths
has a cyclic rotation among the exact graph cases.
The classification does not require a bound on physical cap width. -/
theorem ten_rotation_coverage (g : Nat → Nat)
    (hb : ∀ t, t<10 → g t≤1)
    (hl : 3≤g 0+g 1+g 2+g 3+g 4+g 5+g 6+g 7+g 8+g 9)
    (hu : g 0+g 1+g 2+g 3+g 4+g 5+g 6+g 7+g 8+g 9≤4) :
    ∃ j : Fin 10, mask10 (fun t => g ((t+j.val)%10))∈representatives := by
  let m : Fin 1024 := ⟨mask10 g,mask_bound g hb⟩
  have hc := count10_mask10 g hb
  have h1 : 3≤count10 m.val := by change 3≤count10 (mask10 g); omega
  have h2 : count10 m.val≤4 := by change count10 (mask10 g)≤4; omega
  obtain ⟨j,hj⟩ := finite_rotation m h1 h2
  refine ⟨j,?_⟩
  change rotate10 (mask10 g) j.val∈representatives at hj
  rw [rotate_mask g hb] at hj
  exact hj

/-- Rotation retains all exact cap equations, including the seam. -/
theorem ten_rotate_legal
    (S j : Nat) (x y d g : Nat → Nat)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x 10=x 0) (hy : y 10=y 0) (hd : d 10=d 0) :
    ∀ t, LegalScalarBoundary S (x ((t+j)%10)) (y ((t+j)%10))
      (d ((t+j)%10)) (x (((t+1)+j)%10)) (y (((t+1)+j)%10))
      (d (((t+1)+j)%10)) (g ((t+j)%10)) := by
  intro t
  have ha := h ((t+j)%10)
  by_cases ht : (t+j)%10=9
  · have hb : ((t+1)+j)%10=0 := by omega
    rw [ht,hb]
    rw [ht] at ha
    simpa only [show (9:Nat)+1=10 by decide,hx,hy,hd] using ha
  · have hb : ((t+1)+j)%10=(t+j)%10+1 := by omega
    rw [hb]
    exact ha

/-- Number of delay digits through the first t temporal edges. -/
def slots (m : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => slots m t+bit10 m t

/-- Delay digits are in temporal growth order, least significant first. -/
def delayCode (m : Nat) (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => delayCode m a t+
      (if bit10 m t=1 then a t*10^(slots m t) else 0)

def port10 (m : Nat) (l h a : Nat → Nat) : Nat :=
  (mask10 l*1024+mask10 h)*10^(slots m 10)+delayCode m a 10

def phaseDigit (d t : Nat) : Nat := if t%2=0 then d else 9-d
def phaseCarry (d t : Nat) : Nat := if phaseDigit d t=6 then 1 else 0

def initialPort10 (m : Nat) : Nat :=
  port10 m (fun _ => 0) (bit10 m) (fun _ => 1)

def terminalPort10 (m d : Nat) : Nat :=
  port10 m (phaseCarry d) (phaseCarry d) (fun t => 9-phaseDigit d t)

/-- Exact endpoint codes agree with the already published graph data.
No graph cone is recomputed in this arithmetic comparison. -/
theorem ten_graph_endpoint_codes :
    ∀ c∈tenCases, initialPort10 c.mask=c.initial ∧
      terminalPort10 c.mask 3=c.terminalThree ∧
      terminalPort10 c.mask 6=c.terminalSix := by decide

private theorem delay_congr (m : Nat) (a b : Nat → Nat) (n : Nat)
    (h : ∀ t, t<n → a t=b t) :
    delayCode m a n=delayCode m b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [delayCode]
    rw [ih (fun t ht => h t (by omega)),h n (by omega)]

private theorem mask_congr (a b : Nat → Nat) (h : ∀ t, t<10 → a t=b t) :
    mask10 a=mask10 b := by
  unfold mask10
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide)]

/-- Terminal encoding from exact adjacent-column equations at a
single common spatial cut. Here u,v are the incoming binary carries
of those columns. l,h are the actual cut carries; a is the stored
raw upper output from the preceding spatial column. No physical
graph membership is assumed or concluded by this arithmetic lemma. -/
theorem ten_middle_terminal_of_cells (m d : Nat)
    (u v l h a : Nat → Nat) (hd : d=3 ∨ d=6)
    (hu : ∀ t, t<10 → u t≤1) (hv : ∀ t, t<10 → v t≤1)
    (hl : ∀ t, t<10 → l t=(2*phaseDigit d t+u t)/10)
    (hh : ∀ t, t<10 → h t=(2*phaseDigit d t+v t)/10)
    (ha : ∀ t, t<10 → a t=(2*phaseDigit d t+h t)%10) :
    port10 m l h a=terminalPort10 m d := by
  have hcell : ∀ t, t<10 →
      l t=phaseCarry d t ∧ h t=phaseCarry d t ∧ a t=9-phaseDigit d t := by
    intro t ht
    have hz : phaseDigit d t=3 ∨ phaseDigit d t=6 := by
      rcases hd with h3|h6
      · rw [h3]; unfold phaseDigit; split <;> decide
      · rw [h6]; unfold phaseDigit; split <;> decide
    have he := P196.OriginalMotifScalarEightCalendar.homogeneous_middle_port_cell (phaseDigit d t) (u t) (v t) hz
      (hu t ht) (hv t ht)
    change (2*phaseDigit d t+u t)/10=phaseCarry d t ∧
      (2*phaseDigit d t+v t)/10=phaseCarry d t ∧
      (2*phaseDigit d t+phaseCarry d t)%10=9-phaseDigit d t at he
    have hlt := (hl t ht).trans he.1
    have hht := (hh t ht).trans he.2.1
    refine ⟨hlt,hht,?_⟩
    rw [ha t ht,hht]
    exact he.2.2
  unfold terminalPort10 port10
  rw [mask_congr l (phaseCarry d) (fun t ht => (hcell t ht).1),
    mask_congr h (phaseCarry d) (fun t ht => (hcell t ht).2.1),
    delay_congr m a (fun t => 9-phaseDigit d t) 10
      (fun t ht => (hcell t ht).2.2)]

#print axioms bit10_mask10
#print axioms count10_mask10
#print axioms ten_rotation_coverage
#print axioms ten_rotate_legal
#print axioms ten_graph_endpoint_codes
#print axioms ten_middle_terminal_of_cells

/-- Width budget plus exact rotation, specialized to a closed legal
calendar rather than a free binary sequence. -/
theorem ten_legal_return_representative
    (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x 10=x 0) (hy : y 10=y 0) (hd : d 10=d 0) :
    ∃ j : Fin 10, mask10 (fun t => g ((t+j.val)%10))∈representatives ∧
      ∀ t, LegalScalarBoundary S (x ((t+j.val)%10)) (y ((t+j.val)%10))
        (d ((t+j.val)%10)) (x (((t+1)+j.val)%10)) (y (((t+1)+j.val)%10))
        (d (((t+1)+j.val)%10)) (g ((t+j.val)%10)) := by
  have hb : ∀ t, t<10 → g t≤1 := by
    intro t _
    obtain ⟨_,_,_,_,_,_,_,_,hg,_,_,_⟩ := h t
    exact hg
  have hw := scalar_legal_return_width_budget S 10 x y d g hS h hx hy hd
  dsimp only at hw
  simp only [grownMiddle] at hw
  have hns : ¬ (10:Nat)=2*(grownMiddle g 3 10-3) := by
    intro hs
    have hbad := (scalar_legal_return_width_budget S 10 x y d g hS h hx hy hd).2.2 hs
    omega
  simp only [grownMiddle] at hns
  obtain ⟨j,hj⟩ := ten_rotation_coverage g hb (by omega) (by omega)
  exact ⟨j,hj,ten_rotate_legal S j.val x y d g h hx hy hd⟩

theorem ten_phase_digits
    (S : Nat) (x y d g : Nat → Nat)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t)) :
    (d 0=3 ∨ d 0=6) ∧ ∀ t, t<10 → d t=phaseDigit (d 0) t := by
  have hvalid : ∀ t, d t=3 ∨ d t=6 := by
    intro t
    obtain ⟨_,_,_,_,_,_,hd,_,_,_,_,_⟩ := h t
    exact hd
  have hf : ∀ t, d (t+1)=9-d t := by
    intro t
    obtain ⟨_,_,_,_,_,_,_,hd,_,_,_,_⟩ := h t
    exact hd
  refine ⟨hvalid 0,?_⟩
  intro t ht
  have h0 := hf 0
  have h1 := hf 1
  have h2 := hf 2
  have h3 := hf 3
  have h4 := hf 4
  have h5 := hf 5
  have h6 := hf 6
  have h7 := hf 7
  have h8 := hf 8
  have hbase := hvalid 0
  have ht' : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 := by omega
  rcases ht' with r|r|r|r|r|r|r|r|r|r <;> subst t <;>
    simp [phaseDigit] <;> omega

/-- Initial physical carry/delay data determine the exact source
port; the preceding-column delay is the actual overflow lead 1. -/
theorem ten_initial_of_cells (g l h a : Nat → Nat)
    (hb : ∀ t, t<10 → g t≤1)
    (hl : ∀ t, t<10 → l t=0)
    (hh : ∀ t, t<10 → h t=g t)
    (ha : ∀ t, t<10 → a t=1) :
    port10 (mask10 g) l h a=initialPort10 (mask10 g) := by
  unfold initialPort10 port10
  rw [mask_congr l (fun _ => 0) hl,
    mask_congr h (bit10 (mask10 g)) (fun t ht =>
      (hh t ht).trans (bit10_mask10 g hb t ht).symm),
    delay_congr (mask10 g) a (fun _ => 1) 10 ha]

#print axioms ten_legal_return_representative
#print axioms ten_phase_digits
#print axioms ten_initial_of_cells
end P196.OriginalMotifScalarTenCalendar
