import P196.W20ScalarT240.Terminal61EightHighFifthAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def future58 (e : Fin 2) : List Nat :=
  (step 57 [8,9,7,8,14,12] e.val).take 6
def future59 (e f : Fin 2) : List Nat :=
  (step 58 (future58 e) f.val).take 6
def future60 (e f g : Fin 2) : List Nat :=
  (step 59 (future59 e f) g.val).take 6
def future61 (e f g h : Fin 2) : List Nat :=
  (step 60 (future60 e f g) h.val).take 5

/-- New literal propagation of the fixed sixth57 value12.
All four actual cut6 inlets remain separate. -/
theorem twelve_rows : ∀ e f g h : Fin 2,
    future58 e=[16,18,14,17,9,5+e.val] ∧
    future59 e f=[15,16,14,13,7,15+e.val] ∧
    future60 e f g=[11,14,10,7,16,10+2*e.val+g.val] ∧
    future61 e f g h=[7,6,8,14,8+2*e.val+g.val] := by
  decide +kernel

theorem fourteen_cut_zero (H r : Nat)
    (selected : Terminal61EightHighFifth.Selection 14 H r) : H=0 := by
  simp only [Terminal61EightHighFifth.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at selected
  omega

theorem twelve_first_zero (e g a : Nat)
    (cut : (8+2*e+g+a)/10=0) : e=0 := by omega

theorem sixty_cut_one (e g h : Fin 2) :
    (10+2*e.val+g.val+h.val)/10=1 := by omega

/-- New fixed fourth14/fifth9 identities; no accepted classifier is rerun. -/
theorem nine_rows : ∀ b c d : Fin 2,
    Terminal61EightHighFifth.row62 14 9 0=[15,12,17,8,9] ∧
    Terminal61EightHighFifth.row63 14 9 0 b=[7,9,11,16,17+b.val] ∧
    Terminal61EightHighFifth.row64 14 9 0 b c=[15,9,3,14,15+2*b.val+c.val] ∧
    Terminal61EightHighFifth.row65 14 9 0 b c d=[5,13,8,11+2*b.val+c.val] := by
  decide +kernel

theorem nine_ports (b c k : Nat) (hb : b≤1) (hc : c≤1)
    (port : Terminal65ThirteenFourthPorts.Port 8 (11+2*b+c) k) :
    b=1 ∧ c=1 := by
  simp only [Terminal65ThirteenFourthPorts.Port,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at port
  omega

/-- New fixed fourth14/fifth8 identities keep the independent62 and64 inlets. -/
theorem eight_rows : ∀ a b c d : Fin 2,
    Terminal61EightHighFifth.row62 14 8 a=[15,12,17,8,17+a.val] ∧
    Terminal61EightHighFifth.row63 14 8 a b=[7,9,11,16,16+a.val] ∧
    Terminal61EightHighFifth.row64 14 8 a b c=[15,9,3,14,13+2*a.val+c.val] ∧
    Terminal61EightHighFifth.row65 14 8 a b c d=[5,13,8,9+2*a.val+c.val] := by
  decide +kernel

theorem eight_ports (a c k : Nat) (ha : a≤1) (hc : c≤1)
    (port : Terminal65ThirteenFourthPorts.Port 8 (9+2*a+c) k) :
    a=0 ∧ ((c=0 ∧ k=1) ∨ (c=1 ∧ k=0)) := by
  simp only [Terminal65ThirteenFourthPorts.Port,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at port
  omega

#print axioms twelve_rows
#print axioms fourteen_cut_zero
#print axioms twelve_first_zero
#print axioms sixty_cut_one
#print axioms nine_rows
#print axioms nine_ports
#print axioms eight_rows
#print axioms eight_ports
end W20ScalarT240.Terminal56SixSixteenSixteenTwoFuture
