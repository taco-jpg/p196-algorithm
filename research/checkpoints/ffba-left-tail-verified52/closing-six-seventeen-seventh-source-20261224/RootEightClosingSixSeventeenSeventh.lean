import P196.UniformCapLeftTailDynamics.RootEightClosingSixGeneralPrefix
import P196.UniformCapLeftTailDynamics.RootEightPhase226FifthPrefix
import P196.UniformCapLeftTailDynamics.RootEightClosingSeventeenWord
import P196.UniformCapLeftTailDynamics.RootEightClosingOneEdges

/-! The same actual closing pair of rows restricts the seventh coefficient
when the original root ends [17,6,0,8,6,2]. Both predecessor fifth values
and their genuine forward/reverse inlets remain coupled. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem seventeen_predecessor_ports
    (n v a c q : Nat) (hn : n≤18) (hv : v=3 ∨ v=12)
    (ha : a≤1) (hc : c≤1) (hq : q≤9)
    (hf : 12=(v+(n+a)/10)%10+(n+(v+c)/10)%10)
    (hs : 18=(n+a)%10+q) :
    (n+a)%10=9 ∧
      ((n=9 ∧ a=0 ∧ (n+(v+c)/10)/10=0) ∨
       (n=18 ∧ a=1 ∧ (n+(v+c)/10)/10=1)) := by
  have hr : (n+a)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hm : (n+a)%10=9 := by omega
  have hsum : n+a=9 ∨ n+a=19 := by omega
  refine ⟨hm,?_⟩
  have hab : a=0 ∨ a=1 := by omega
  rcases hab with ha0|ha1
  · have hn9 : n=9 := by omega
    subst n
    subst a
    rcases hv with rfl|rfl
    · have hdiv : (3+c)/10=0 := Nat.div_eq_of_lt (by omega)
      left
      refine ⟨rfl,rfl,?_⟩
      rw [hdiv]
    · have hdiv : (12+c)/10=1 := by omega
      rw [hdiv] at hf
      change 12=2 at hf
      omega
  · have hnc : n=8 ∨ n=18 := by omega
    subst a
    rcases hnc with rfl|rfl
    · rcases hv with rfl|rfl
      · have hdiv : (3+c)/10=0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv] at hf
        change 12=11 at hf
        omega
      · have hdiv : (12+c)/10=1 := by omega
        rw [hdiv] at hf
        change 12=11 at hf
        omega
    · have hvb : v≤18 := by rcases hv with rfl|rfl <;> decide
      have hdiv : (v+c)/10≤1 := by omega
      exact Or.inr ⟨rfl,rfl,by omega⟩

/-- A root with sixth coefficient seventeen has seventh coefficient nine
or eighteen. The two actual closing rows and the original return are retained. -/
theorem returning_left_root_eight_fifth_six_seventeen_seventh
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[17,6,0,8,6,2]) :
    P0≠[] ∧ (P0.getLastD 0=9 ∨ P0.getLastD 0=18) := by
  have hroot8 : Q 0=(P0++[17,6,0])++[8,6,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨S,hrow227,hS,hSzero,_,hP0,_,_,_⟩ :=
    returning_left_root_eight_fifth_six_closing_prefix Q h P0 17 hroot
  change Q 227=(6::S)++[18,12,9,13,12] at hrow227
  change exitCarry S 0=0 at hSzero
  have hwidth : 6≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hw226 : 5≤(Q 226).length := by
    rw [returning_left_constant_width 0 Q h 226 (by decide)]
    omega
  let P := prefix5 (Q 226)
  let n := tail4 (Q 226)
  let v := tail3 (Q 226)
  let w := tail2 (Q 226)
  let z := tail1 (Q 226)
  let x := tail0 (Q 226)
  let a := exitCarry P 0
  let c := exitCarry [w,z,x].reverse 1
  let p := if exitCarry (P++[n,v,w,z,x,14,14]).reverse 1=0 then 5 else 6
  have hrow226 := split_five (Q 226) hw226
  change Q 226=P++[n,v,w,z,x] at hrow226
  have h226 := h 226 (by decide)
  change Accept (leftFrame (tableFrame 74) 1 5 10)
    (Q 226++[14,14]) (Q 227++[10,10]) at h226
  rw [hrow226,hrow227] at h226
  have hcap : Accept (leftFrame (tableFrame 74) 1 5 10)
      (P++[n,v,w,z,x,14,14]) ((6::S)++[18,12,9,13,12,10,10]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h226
  have hP : bounded P := by
    intro y hy
    exact hcap.1 y (List.mem_append_left _ hy)
  have hw : w≤18 := hcap.1 w (by simp)
  have hz : z≤18 := hcap.1 z (by simp)
  have hx : x≤18 := hcap.1 x (by simp)
  have hsmall : bounded [w,z,x] := by
    intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact hw
    · exact hz
    · exact hx
  have hc : c≤1 := exit_bound [w,z,x].reverse 1 (by decide)
    (by simpa [bounded] using hsmall)
  have hp : p≤8 := by
    dsimp only [p]
    split <;> decide
  have hpre := returning_left_root_eight_preclosing_data
    Q h (P0++[17,6,0]) hroot8
  have hv : v=3 ∨ v=12 := hpre.2.2.2.1
  have hv227 : tail3 (Q 227)=12 := by
    rw [hrow227]
    simp only [tail3,prefix3,List.dropLast_append_cons,
      List.dropLast_cons₂,List.dropLast_single,List.append_nil,List.getLastD_concat]
  have hf := returning_four_tail 0 Q h (by omega) 226 (by decide)
  change FourTailStep true false 14 n v w z x a
    (tail3 (Q 227)) (tail2 (Q 227)) (tail1 (Q 227)) (tail0 (Q 227)) at hf
  have hn : n≤18 := hf.1
  have ha : a≤1 := hf.2.1
  have hfour : 12=(v+(n+a)/10)%10+(n+(v+c)/10)%10 := by
    have he := hf.2.2.2.2
    rw [hv227] at he
    exact he
  obtain ⟨q,hq,houtput⟩ := phase226_fifth_operand P (6::S) n v w z x 18 12 hcap
  change 18=(n+a)%10+q at houtput
  have hports := seventeen_predecessor_ports n v a c q hn hv ha hc hq hfour houtput
  have hraw := phase226_fifth_prefix_identity P (6::S) n v w z x 18 12 hcap
  change ClosingSixSeventeen.word P ((n+a)%10) ((n+(v+c)/10)/10) p=
    (6::S)++[18] at hraw
  rw [hports.1] at hraw
  have hwordports :
      (exitCarry P 0=0 ∧ ClosingSixSeventeen.word P 9 0 p=(6::S)++[18]) ∨
      (exitCarry P 0=1 ∧ ClosingSixSeventeen.word P 9 1 p=(6::S)++[18]) := by
    rcases hports.2 with ⟨_,ha0,hd0⟩|⟨_,ha1,hd1⟩
    · rw [hd0] at hraw
      exact Or.inl ⟨ha0,hraw⟩
    · rw [hd1] at hraw
      exact Or.inr ⟨ha1,hraw⟩
  have hterminal := ClosingSixSeventeen.closing_seventeen_prefix_terminal
    P S p hP hS hp hSzero hwordports
  have hlast : P0.getLastD 0=9 ∨ P0.getLastD 0=18 := by
    rw [hP0]
    exact hterminal.2
  have hne : P0≠[] := by
    intro hnil
    rw [hnil] at hlast
    change (0=9) ∨ (0=18) at hlast
    omega
  exact ⟨hne,hlast⟩

theorem checked_left_root_eight_fifth_six_seventeen_seventh
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[17,6,0,8,6,2]) :
    P0≠[] ∧ (P0.getLastD 0=9 ∨ P0.getLastD 0=18) :=
  returning_left_root_eight_fifth_six_seventeen_seventh
    (rowFn rows) (returning_left_of_checked 0 rows h) P0 hroot

#print axioms returning_left_root_eight_fifth_six_seventeen_seventh
#print axioms checked_left_root_eight_fifth_six_seventeen_seventh
end UniformCapLeftTailDynamics
