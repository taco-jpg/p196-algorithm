import P196.Boundaries.V3Junctions.RefillSupply.LateCore

/-! The actual six-coefficient phase-zero source after the first post-refill
interval. Every named inlet/exit below is a quotient of the original decimal
normalization. No free port, source recurrence, or longer trace is assumed. -/
namespace V3PostRefillContinuation.Core
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre V3RefillSources
open V3RefillCompatibility.PostRefill
open V3RefillSupply.LateCore
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def prefix3 (a : Nat) : List Nat := (second a).take 3
def high4 (a : Nat) := norm 10 (prefix3 a).reverse 0
def inlet4 (a : Nat) : Nat := 1-(high4 a).2
def low4 (a : Nat) := norm 10 (prefix3 a) (inlet4 a)
def middle4 (a : Nat) : List Nat :=
 [((low4 a).1).getD 0 0+9*inlet4 a,
  ((low4 a).1).getD 1 0+((high4 a).1.reverse).getD 0 0,
  ((low4 a).1).getD 2 0+((high4 a).1.reverse).getD 1 0,
  4+u a+(low4 a).2+((high4 a).1.reverse).getD 2 0]
def high5 (a : Nat) := norm 10 (middle4 a).reverse (u a)
def inlet5 (a : Nat) : Nat := 1-(high5 a).2
def low5 (a : Nat) := norm 10 (middle4 a) (inlet5 a)
def tailCarry (a : Nat) : Nat := (9+u a+(low5 a).2)/10
def front (a : Nat) : List Nat := List.zipWith (·+·) (low5 a).1 (high5 a).1.reverse
def penultimate (a : Nat) : Nat := (9+u a+(low5 a).2)%10+(9+u a)%10
def nextCore (a : Nat) : List Nat := front a++[penultimate a,12+tailCarry a]

theorem phase4_core_formula (t a : Nat) (ht : t%6=4) (ha : a≤7) :
    third t a=middle4 a++[9+u a,6] := by
  have heven : t%2=0 := by omega
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  have hu : u a≤1 := by dsimp [u]; omega
  have hP : ∀ w ∈ prefix3 a, w≤18 := by
    intro w hw
    exact (core_data t a ht ha).1 w (List.mem_of_mem_take hw)
  have he : inlet4 a≤1 := by unfold inlet4; omega
  have hc : (low4 a).2≤1 := norm_carry_le_one 10 (by decide) _ _ hP he
  have q : (4+u a+(low4 a).2)/10=0 := by omega
  have rl : (4+u a+(low4 a).2)%10=4+u a+(low4 a).2 := by omega
  have qh : (4+u a)/10=0 := by omega
  have rh : (4+u a)%10=4+u a := by omega
  have hh : highCarry t (second a)=(high4 a).2 := by
    simp [highCarry,high4,prefix3,second,norm_cons,hd,qh]
  have hi : capIn t (second a)=inlet4 a := by simp only [capIn,hh,inlet4]
  simp only [low4,prefix3,second,List.take_succ_cons,List.take_zero,norm_cons,norm_nil] at q rl
  unfold third
  rw [even_cap_whole t _ heven,hi,hh]
  simp [middle4,low4,high4,prefix3,second,norm_cons,hd,q,rl,qh,rh]
  constructor
  · rfl
  · omega

private theorem middle_bounded (a : Nat) (ha : a≤7) : ∀ w ∈ middle4 a, w≤18 := by
  have hb := (core_data 4 a (by decide) ha).2.1
  rw [phase4_core_formula 4 a (by decide) ha] at hb
  intro w hw
  exact hb w (List.mem_append_left _ hw)

theorem phase5_core_formula (t a : Nat) (ht : t%6=4) (ha : a≤7) :
    fourth t a=nextCore a ∧
    highCarry (t+1) (third t a)=(high5 a).2 ∧
    capIn (t+1) (third t a)=inlet5 a ∧ tailCarry a≤1 ∧
    (u a=1 → tailCarry a=1) := by
  have ht1 : (t+1)%6=5 := by omega
  have ho : (t+1)%2=1 := by omega
  have hd : rightCarry (t+1)=0 := by simp [rightCarry,ht1]
  have hu : u a≤1 := by dsimp [u]; omega
  have hiBound : inlet5 a≤1 := by unfold inlet5; omega
  have hc : (low5 a).2≤1 := norm_carry_le_one 10 (by decide) _ _ (middle_bounded a ha) hiBound
  have hw : tailCarry a≤1 := by unfold tailCarry; omega
  have hqu : (9+u a)/10=u a := by omega
  have hq6 : (6+tailCarry a)/10=0 := by omega
  have hr6 : (6+tailCarry a)%10=6+tailCarry a := by omega
  have hs := phase4_core_formula t a ht ha
  have hh : highCarry (t+1) (third t a)=(high5 a).2 := by
    simp [hs,highCarry,List.reverse_append,norm_append,norm_cons,hd,hqu,high5]
  have hi : capIn (t+1) (third t a)=inlet5 a := by simp only [capIn,hh,inlet5]
  have hL : norm 10 (third t a) (inlet5 a)=
      ((low5 a).1++[(9+u a+(low5 a).2)%10,6+tailCarry a],0) := by
    rw [hs,norm_append]
    simp only [norm_cons,norm_nil]
    change ((low5 a).1++[(9+u a+(low5 a).2)%10,(6+tailCarry a)%10],
      (6+tailCarry a)/10)=_
    rw [hq6,hr6]
  have hH : (norm 10 (third t a).reverse (rightCarry (t+1))).1.reverse=
      (high5 a).1.reverse++[(9+u a)%10,6] := by
    simp [hs,List.reverse_append,norm_append,norm_cons,hd,hqu,high5]
  refine ⟨?_,hh,hi,hw,?_⟩
  · unfold fourth
    simp only [capNext,if_pos ho,capOdd,hi]
    rw [hL,hH,List.zipWith_append (by simp [low5,high5,norm_length])]
    simp only [nextCore,front,penultimate,List.zipWith_cons_cons,List.zipWith_nil_left]
    rw [show 6+tailCarry a+6=12+tailCarry a by omega]
  · intro hu1
    unfold tailCarry
    omega

def prefix0 (a : Nat) : List Nat := front a++[penultimate a]
def high0 (a : Nat) := norm 10 (prefix0 a).reverse 1
def inlet0 (a : Nat) : Nat := 1-(high0 a).2
def low0 (a : Nat) := norm 10 (prefix0 a) (inlet0 a)
def forward0 (a : Nat) : List Nat :=
  List.zipWith (·+·) ((low0 a).1++[2+tailCarry a+(low0 a).2])
    (9*inlet0 a::(high0 a).1.reverse)


theorem next_core_data (a : Nat) (ha : a≤7) :
    (∀ w ∈ nextCore a, w≤18) ∧ (nextCore a).length=6 ∧
    (nextCore a).getLast?=some (12+tailCarry a) ∧ tailCarry a≤1 := by
  have hf := phase5_core_formula 4 a (by decide) ha
  refine ⟨?_,?_,?_,hf.2.2.2.1⟩
  · rw [←hf.1]
    change ∀ w ∈ List.zipWith (·+·)
      (norm 10 (third 4 a) (capIn 5 (third 4 a))).1
      (norm 10 (third 4 a).reverse (rightCarry 5)).1.reverse, w≤18
    apply Agent2Exterior.zip_digit_bound
    · intro w hw
      have h := norm_digit_lt 10 (by decide) (third 4 a) (capIn 5 (third 4 a)) w hw
      omega
    · intro w hw
      have h := norm_digit_lt 10 (by decide) (third 4 a).reverse (rightCarry 5) w
        (List.mem_reverse.mp hw)
      omega
  · rw [←hf.1]
    exact (core_data 4 a (by decide) ha).2.2.2.2
  · simp [nextCore]

/-- The next phase-zero map and port are literal actual outputs. The
port is [4+w,2,5]; acceptance as V1 therefore depends on the computed w. -/
theorem phase0_forward (t a : Nat) (ht : t%6=0) (ha : a≤7) :
    highCarry t (nextCore a)=(high0 a).2 ∧
    capIn t (nextCore a)=inlet0 a ∧
    capNext t (nextCore a)=forward0 a ∧
    capPort t (nextCore a)=[4+tailCarry a,2,5] := by
  have ho : ¬t%2=1 := by omega
  have hd : rightCarry t=1 := by simp [rightCarry,ht]
  have hb := next_core_data a ha
  have hw : tailCarry a≤1 := hb.2.2.2
  have hf : nextCore a=prefix0 a++[12+tailCarry a] := by
    simp [nextCore,prefix0,List.append_assoc]
  have hP : ∀ w ∈ prefix0 a, w≤18 := by
    intro w hw
    exact hb.1 w (by rw [hf]; exact List.mem_append_left _ hw)
  have he : inlet0 a≤1 := by unfold inlet0; omega
  have hc : (low0 a).2≤1 := norm_carry_le_one 10 (by decide) _ _ hP he
  have qH : (12+tailCarry a+1)/10=1 := by omega
  have rH : (12+tailCarry a+1)%10=3+tailCarry a := by omega
  have qL : (12+tailCarry a+(low0 a).2)/10=1 := by omega
  have rL : (12+tailCarry a+(low0 a).2)%10=2+tailCarry a+(low0 a).2 := by omega
  have hh : highCarry t (nextCore a)=(high0 a).2 := by
    simp [hf,highCarry,List.reverse_append,norm_append,norm_cons,hd,qH,high0]
  have hi : capIn t (nextCore a)=inlet0 a := by simp only [capIn,hh,inlet0]
  have hh' : highCarry t (prefix0 a++[12+tailCarry a])=(high0 a).2 := by rw [←hf]; exact hh
  have hi' : capIn t (prefix0 a++[12+tailCarry a])=inlet0 a := by rw [←hf]; exact hi
  refine ⟨hh,hi,?_,?_⟩
  · rw [hf]
    simp only [capNext,if_neg ho,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.reverse_reverse,capEven,hi',hh',hd,qH]
    rw [norm_append]
    change List.zipWith (·+·) ((low0 a).1++[(12+tailCarry a+(low0 a).2)%10])
      (9*(1-(high0 a).2)::(high0 a).1.reverse)=forward0 a
    rw [rL]
    rfl
  · have hp : capPort t (nextCore a)=evenRightPort t (12+tailCarry a) (low0 a).2 := by
      simp [capPort,ho,hf,List.reverse_append,hi',low0]
    rw [hp]
    simp [evenRightPort,V,ht,N76AssemblyMod11.innerBands,norm_cons,hd,qL,rH]
    omega

#print axioms phase4_core_formula
#print axioms phase5_core_formula
#print axioms next_core_data
#print axioms phase0_forward
end V3PostRefillContinuation.Core
