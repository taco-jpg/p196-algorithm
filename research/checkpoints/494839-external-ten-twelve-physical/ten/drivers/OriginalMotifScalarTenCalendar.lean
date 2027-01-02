import P196.OriginalMotifScalarTenCalendar
open P196.OriginalMotifScalarTenCalendar
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarTenGraph
open P196.OriginalMotifScalarTenCalendar
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
set_option autoImplicit false
example : (Nat → Nat) → Nat := mask10
example : Nat → Nat → Nat := bit10
example : Nat → Nat := count10
example : Nat → Nat → Nat := rotate10
example : List Nat := representatives
example : Nat → Nat → Nat := slots
example : Nat → (Nat → Nat) → Nat → Nat := delayCode
example : Nat → (Nat → Nat) → (Nat → Nat) → (Nat → Nat) → Nat := port10
example : Nat → Nat → Nat := phaseDigit
example : Nat → Nat → Nat := phaseCarry
example : Nat → Nat := initialPort10
example : Nat → Nat → Nat := terminalPort10

example : ∀ (g : Nat → Nat) (h : ∀ t, t<10 → g t≤1)
    (t : Nat) (ht : t<10),
    bit10 (mask10 g) t=g t :=
  bit10_mask10

example : ∀ (g : Nat → Nat) (h : ∀ t, t<10 → g t≤1),
    count10 (mask10 g)=g 0+g 1+g 2+g 3+g 4+g 5+g 6+g 7+g 8+g 9 :=
  count10_mask10

example : ∀ (g : Nat → Nat)
    (hb : ∀ t, t<10 → g t≤1)
    (hl : 3≤g 0+g 1+g 2+g 3+g 4+g 5+g 6+g 7+g 8+g 9)
    (hu : g 0+g 1+g 2+g 3+g 4+g 5+g 6+g 7+g 8+g 9≤4),
    ∃ j : Fin 10, mask10 (fun t => g ((t+j.val)%10))∈representatives :=
  ten_rotation_coverage

example : ∀ (S j : Nat) (x y d g : Nat → Nat)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x 10=x 0) (hy : y 10=y 0) (hd : d 10=d 0),
    ∀ t, LegalScalarBoundary S (x ((t+j)%10)) (y ((t+j)%10))
      (d ((t+j)%10)) (x (((t+1)+j)%10)) (y (((t+1)+j)%10))
      (d (((t+1)+j)%10)) (g ((t+j)%10)) :=
  ten_rotate_legal

example : ∀ c∈tenCases, initialPort10 c.mask=c.initial ∧
      terminalPort10 c.mask 3=c.terminalThree ∧
      terminalPort10 c.mask 6=c.terminalSix :=
  ten_graph_endpoint_codes

example : ∀ (m d : Nat)
    (u v l h a : Nat → Nat) (hd : d=3 ∨ d=6)
    (hu : ∀ t, t<10 → u t≤1) (hv : ∀ t, t<10 → v t≤1)
    (hl : ∀ t, t<10 → l t=(2*phaseDigit d t+u t)/10)
    (hh : ∀ t, t<10 → h t=(2*phaseDigit d t+v t)/10)
    (ha : ∀ t, t<10 → a t=(2*phaseDigit d t+h t)%10),
    port10 m l h a=terminalPort10 m d :=
  ten_middle_terminal_of_cells

example : ∀ (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x 10=x 0) (hy : y 10=y 0) (hd : d 10=d 0),
    ∃ j : Fin 10, mask10 (fun t => g ((t+j.val)%10))∈representatives ∧
      ∀ t, LegalScalarBoundary S (x ((t+j.val)%10)) (y ((t+j.val)%10))
        (d ((t+j.val)%10)) (x (((t+1)+j.val)%10)) (y (((t+1)+j.val)%10))
        (d (((t+1)+j.val)%10)) (g ((t+j.val)%10)) :=
  ten_legal_return_representative

example : ∀ (S : Nat) (x y d g : Nat → Nat)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t)),
    (d 0=3 ∨ d 0=6) ∧ ∀ t, t<10 → d t=phaseDigit (d 0) t :=
  ten_phase_digits

example : ∀ (g l h a : Nat → Nat)
    (hb : ∀ t, t<10 → g t≤1)
    (hl : ∀ t, t<10 → l t=0)
    (hh : ∀ t, t<10 → h t=g t)
    (ha : ∀ t, t<10 → a t=1),
    port10 (mask10 g) l h a=initialPort10 (mask10 g) :=
  ten_initial_of_cells
#print axioms bit10_mask10
#print axioms count10_mask10
#print axioms ten_rotation_coverage
#print axioms ten_rotate_legal
#print axioms ten_graph_endpoint_codes
#print axioms ten_middle_terminal_of_cells
#print axioms ten_legal_return_representative
#print axioms ten_phase_digits
#print axioms ten_initial_of_cells
