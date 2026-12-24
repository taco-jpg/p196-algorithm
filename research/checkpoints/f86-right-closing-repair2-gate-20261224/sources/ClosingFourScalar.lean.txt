import P196.PeriodicCapReturn.RightRootDomain

/-! Exact coupling across the real final-to-first edge.
The displayed root triple and predecessor prefix share one physical edge.
This source is a draft; no compiler acceptance or constructor activation is claimed. -/
namespace PeriodicCapReturn.RightClosingFour
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228SpatialThreeBulk
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Columns are root0 first3, predecessor683 first4, and the genuine
reverse carry after dropping those four predecessor coefficients. -/
def jointRows : List (List Nat) :=
  [[4,3,2,12,11,11,0,1],
   [4,3,11,12,11,11,5,0],
   [4,12,2,12,11,15,10,1],
   [4,12,11,12,11,15,15,0],
   [8,4,6,12,13,11,12,1],
   [8,4,15,12,13,11,17,0],
   [8,13,6,12,13,16,2,1],
   [8,13,15,12,13,16,7,0],
   [13,3,2,12,16,1,1,0],
   [13,3,11,12,16,1,5,1],
   [13,12,2,12,16,5,11,0],
   [13,12,11,12,16,5,15,1],
   [17,4,6,12,18,1,13,0],
   [17,4,15,12,18,1,17,1],
   [17,13,6,12,18,6,3,0],
   [17,13,15,12,18,6,7,1]]

private theorem prefix_formula (a b c u : Nat) :
    (prefixFrame (rightFrameAt 227 1)
      (word 227 1++[12,a,b,c]) u).drop 4 =
    [(a+1)%10+(a+(b+(c+u)/10)/10)%10,
     (b+(a+1)/10)%10+(b+(c+u)/10)%10,
     (c+(b+(a+1)/10)/10)%10+(c+u)%10] := by
  have hw : word 227 1=[12,13,11] := rfl
  have hl : (rightFrameAt 227 1).lowIn=1 := rfl
  have h0 : (rightFrameAt 227 1).highLeft0=[] := rfl
  have h1 : (rightFrameAt 227 1).highLeft1=[] := rfl
  unfold prefixFrame
  rw [hw,hl,h0,h1]
  simp only [ite_self,List.nil_append]
  rfl

private theorem reverse_carry_three (a b c : Nat) (T : List Nat) (u : Nat) :
    exitCarry (a::b::c::T).reverse u =
      (a+(b+(c+exitCarry T.reverse u)/10)/10)/10 := by
  simp only [List.reverse_cons,exit_append,exitCarry]

/-- Symbolic inversion of the three observed closing coefficients.
The inequalities and the same nested carries remain in the premise. -/
theorem scalar_joint (x y z a b c u : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hu : u≤1)
    (hcarry : (a+(b+(c+u)/10)/10)/10=1)
    (hx : x=(a+1)%10+(a+(b+(c+u)/10)/10)%10)
    (hy : y=(b+(a+1)/10)%10+(b+(c+u)/10)%10)
    (hz : z=(c+(b+(a+1)/10)/10)%10+(c+u)%10)
    (hroot :
      ((x=4 ∨ x=13) ∧ (y=3 ∨ y=12) ∧ (z=2 ∨ z=11)) ∨
      ((x=8 ∨ x=17) ∧ (y=4 ∨ y=13) ∧ (z=6 ∨ z=15))) :
    [x,y,z,12,a,b,c,u]∈jointRows := by
  have hcu : (c+u)/10≤1 := by omega
  have hbc : (b+(c+u)/10)/10≤1 := by omega
  have ha1 : (a+1)/10≤1 := by omega
  have hba : (b+(a+1)/10)/10≤1 := by omega
  have hca : (c+(b+(a+1)/10)/10)/10≤1 := by omega
  have haCases : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hbCases : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
  have hcCases : (c+(b+(a+1)/10)/10)/10=0 ∨
      (c+(b+(a+1)/10)/10)/10=1 := by omega
  have hxa := Nat.mod_add_div (a+1) 10
  have hxb := Nat.mod_add_div (a+(b+(c+u)/10)/10) 10
  have hya := Nat.mod_add_div (b+(a+1)/10) 10
  have hyb := Nat.mod_add_div (b+(c+u)/10) 10
  have hza := Nat.mod_add_div (c+(b+(a+1)/10)/10) 10
  have hzb := Nat.mod_add_div (c+u) 10
  have hxLinear : x+10*((a+1)/10)+10 =
      2*a+1+(b+(c+u)/10)/10 := by omega
  have hyLinear : y+10*((b+(a+1)/10)/10)+10*((b+(c+u)/10)/10) =
      2*b+(a+1)/10+(c+u)/10 := by omega
  have hzLinear : z+10*((c+(b+(a+1)/10)/10)/10)+10*((c+u)/10) =
      2*c+(b+(a+1)/10)/10+u := by omega
  rcases hroot with ⟨hxroot,hyroot,hzroot⟩|⟨hxroot,hyroot,hzroot⟩
  all_goals
    rcases hxroot with rfl|rfl <;>
      rcases hyroot with rfl|rfl <;>
      rcases hzroot with rfl|rfl
  · have hv : a=11 ∧ b=11 ∧ c=0 ∧ u=1 := by
      rcases haCases with haCases|haCases <;>
        rcases hbCases with hbCases|hbCases <;>
        rcases hcCases with hcCases|hcCases
      all_goals
        rw [hcCases] at hzLinear
        rw [hbCases] at hyLinear hzLinear
        rw [haCases] at hxLinear hyLinear
        omega
    rcases hv with ⟨rfl,rfl,rfl,rfl⟩
    simp [jointRows]
  · have hv : a=11 ∧ b=11 ∧ c=5 ∧ u=0 := by
      rcases haCases with haCases|haCases <;>
        rcases hbCases with hbCases|hbCases <;>
        rcases hcCases with hcCases|hcCases
      all_goals
        rw [hcCases] at hzLinear
        rw [hbCases] at hyLinear hzLinear
        rw [haCases] at hxLinear hyLinear
        omega
    rcases hv with ⟨rfl,rfl,rfl,rfl⟩
    simp [jointRows]
  · have hv : a=11 ∧ b=15 ∧ c=10 ∧ u=1 := by
      rcases haCases with haCases|haCases <;>
        rcases hbCases with hbCases|hbCases <;>
        rcases hcCases with hcCases|hcCases
      all_goals
        rw [hcCases] at hzLinear
        rw [hbCases] at hyLinear hzLinear
        rw [haCases] at hxLinear hyLinear
        omega
    rcases hv with ⟨rfl,rfl,rfl,rfl⟩
    simp [jointRows]
  · have hv : a=11 ∧ b=15 ∧ c=15 ∧ u=0 := by
      rcases haCases with haCases|haCases <;>
        rcases hbCases with hbCases|hbCases <;>
        rcases hcCases with hcCases|hcCases
      all_goals
        rw [hcCases] at hzLinear
        rw [hbCases] at hyLinear hzLinear
        rw [haCases] at hxLinear hyLinear
        omega
    rcases hv with ⟨rfl,rfl,rfl,rfl⟩
    simp [jointRows]
  · have hv : a=16 ∧ b=1 ∧ c=1 ∧ u=0 := by
      rcases haCases with haCases|haCases <;>
        rcases hbCases with hbCases|hbCases <;>
        rcases hcCases with hcCases|hcCases
      all_goals
        rw [hcCases] at hzLinear
        rw [hbCases] at hyLinear hzLinear
        rw [haCases] at hxLinear hyLinear
        omega
    rcases hv with ⟨rfl,rfl,rfl,rfl⟩
    simp [jointRows]
  · have hv : a=16 ∧ b=1 ∧ c=5 ∧ u=1 := by
      rcases haCases with haCases|haCases <;>
        rcases hbCases with hbCases|hbCases <;>
        rcases hcCases with hcCases|hcCases
      all_goals
        rw [hcCases] at hzLinear
        rw [hbCases] at hyLinear hzLinear
        rw [haCases] at hxLinear hyLinear
        omega
    rcases hv with ⟨rfl,rfl,rfl,rfl⟩
    simp [jointRows]
  · have hv : a=16 ∧ b=5 ∧ c=11 ∧ u=0 := by
      rcases haCases with haCases|haCases <;>
        rcases hbCases with hbCases|hbCases <;>
        rcases hcCases with hcCases|hcCases
      all_goals
        rw [hcCases] at hzLinear
        rw [hbCases] at hyLinear hzLinear
        rw [haCases] at hxLinear hyLinear
        omega
    rcases hv with ⟨rfl,rfl,rfl,rfl⟩
    simp [jointRows]
  · have hv : a=16 ∧ b=5 ∧ c=15 ∧ u=1 := by
      rcases haCases with haCases|haCases <;>
        rcases hbCases with hbCases|hbCases <;>
        rcases hcCases with hcCases|hcCases
      all_goals
        rw [hcCases] at hzLinear
        rw [hbCases] at hyLinear hzLinear
        rw [haCases] at hxLinear hyLinear
        omega
    rcases hv with ⟨rfl,rfl,rfl,rfl⟩
    simp [jointRows]
  · have hv : a=13 ∧ b=11 ∧ c=12 ∧ u=1 := by
      rcases haCases with haCases|haCases <;>
        rcases hbCases with hbCases|hbCases <;>
        rcases hcCases with hcCases|hcCases
      all_goals
        rw [hcCases] at hzLinear
        rw [hbCases] at hyLinear hzLinear
        rw [haCases] at hxLinear hyLinear
        omega
    rcases hv with ⟨rfl,rfl,rfl,rfl⟩
    simp [jointRows]
  · have hv : a=13 ∧ b=11 ∧ c=17 ∧ u=0 := by
      rcases haCases with haCases|haCases <;>
        rcases hbCases with hbCases|hbCases <;>
        rcases hcCases with hcCases|hcCases
      all_goals
        rw [hcCases] at hzLinear
        rw [hbCases] at hyLinear hzLinear
        rw [haCases] at hxLinear hyLinear
        omega
    rcases hv with ⟨rfl,rfl,rfl,rfl⟩
    simp [jointRows]
  · have hv : a=13 ∧ b=16 ∧ c=2 ∧ u=1 := by
      rcases haCases with haCases|haCases <;>
        rcases hbCases with hbCases|hbCases <;>
        rcases hcCases with hcCases|hcCases
      all_goals
        rw [hcCases] at hzLinear
        rw [hbCases] at hyLinear hzLinear
        rw [haCases] at hxLinear hyLinear
        omega
    rcases hv with ⟨rfl,rfl,rfl,rfl⟩
    simp [jointRows]
  · have hv : a=13 ∧ b=16 ∧ c=7 ∧ u=0 := by
      rcases haCases with haCases|haCases <;>
        rcases hbCases with hbCases|hbCases <;>
        rcases hcCases with hcCases|hcCases
      all_goals
        rw [hcCases] at hzLinear
        rw [hbCases] at hyLinear hzLinear
        rw [haCases] at hxLinear hyLinear
        omega
    rcases hv with ⟨rfl,rfl,rfl,rfl⟩
    simp [jointRows]
  · have hv : a=18 ∧ b=1 ∧ c=13 ∧ u=0 := by
      rcases haCases with haCases|haCases <;>
        rcases hbCases with hbCases|hbCases <;>
        rcases hcCases with hcCases|hcCases
      all_goals
        rw [hcCases] at hzLinear
        rw [hbCases] at hyLinear hzLinear
        rw [haCases] at hxLinear hyLinear
        omega
    rcases hv with ⟨rfl,rfl,rfl,rfl⟩
    simp [jointRows]
  · have hv : a=18 ∧ b=1 ∧ c=17 ∧ u=1 := by
      rcases haCases with haCases|haCases <;>
        rcases hbCases with hbCases|hbCases <;>
        rcases hcCases with hcCases|hcCases
      all_goals
        rw [hcCases] at hzLinear
        rw [hbCases] at hyLinear hzLinear
        rw [haCases] at hxLinear hyLinear
        omega
    rcases hv with ⟨rfl,rfl,rfl,rfl⟩
    simp [jointRows]
  · have hv : a=18 ∧ b=6 ∧ c=3 ∧ u=0 := by
      rcases haCases with haCases|haCases <;>
        rcases hbCases with hbCases|hbCases <;>
        rcases hcCases with hcCases|hcCases
      all_goals
        rw [hcCases] at hzLinear
        rw [hbCases] at hyLinear hzLinear
        rw [haCases] at hxLinear hyLinear
        omega
    rcases hv with ⟨rfl,rfl,rfl,rfl⟩
    simp [jointRows]
  · have hv : a=18 ∧ b=6 ∧ c=7 ∧ u=1 := by
      rcases haCases with haCases|haCases <;>
        rcases hbCases with hbCases|hbCases <;>
        rcases hcCases with hcCases|hcCases
      all_goals
        rw [hcCases] at hzLinear
        rw [hbCases] at hyLinear hzLinear
        rw [haCases] at hxLinear hyLinear
        omega
    rcases hv with ⟨rfl,rfl,rfl,rfl⟩
    simp [jointRows]

/-- One actual phase227-shaped closing edge supplies every scalar premise.
No arbitrary carry is substituted for the omitted predecessor suffix. -/
theorem actual_closing_joint (x y z a b c : Nat) (T U : List Nat)
    (h : Accept (rightFrameAt 227 1)
      (word 227 1++(12::a::b::c::T)) (word 0 1++(x::y::z::U)))
    (hroot :
      ((x=4 ∨ x=13) ∧ (y=3 ∨ y=12) ∧ (z=2 ∨ z=11)) ∨
      ((x=8 ∨ x=17) ∧ (y=4 ∨ y=13) ∧ (z=6 ∨ z=15))) :
    [x,y,z,12,a,b,c,exitCarry T.reverse 0]∈jointRows := by
  have hb : bounded (12::a::b::c::T) := by
    intro v hv
    exact h.1 v (List.mem_append_right _ hv)
  have ha : a≤18 := hb a (by simp)
  have hbb : b≤18 := hb b (by simp)
  have hcc : c≤18 := hb c (by simp)
  have hT : bounded T := by
    intro v hv
    exact hb v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))))
  have hu : exitCarry T.reverse 0≤1 :=
    exit_bound T.reverse 0 (by decide)
      (fun v hv=>hT v (List.mem_reverse.mp hv))
  have hh := RightRootDomain.closing_source_head (1 : Fin 3) 12
    (a::b::c::T) (x::y::z::U) h
  have hcarry : (a+(b+(c+exitCarry T.reverse 0)/10)/10)/10=1 := by
    have he := hh.2
    change exitCarry (a::b::c::T).reverse 0=1 at he
    simpa only [reverse_carry_three] using he
  have hs : (word 227 1++[12,a,b,c])++T =
      word 227 1++(12::a::b::c::T) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have hp := take_window_prefix (rightFrameAt 227 1)
    (word 227 1++[12,a,b,c]) T
  rw [hs,h.2.2.1] at hp
  have hl : (word 227 1++[12,a,b,c]).length=7 := rfl
  rw [hl] at hp
  have ht : (((rightFrameAt 227 1).targetLeft++
      (word 0 1++(x::y::z::U))++(rightFrameAt 227 1).targetRight).take 7) =
      [6,8,4,6,x,y,z] := by rfl
  rw [ht] at hp
  have hd := congrArg (List.drop 4) hp
  change [x,y,z]=(prefixFrame (rightFrameAt 227 1)
    (word 227 1++[12,a,b,c]) (exitCarry T.reverse 0)).drop 4 at hd
  rw [prefix_formula] at hd
  have he :
      x=(a+1)%10+(a+(b+(c+exitCarry T.reverse 0)/10)/10)%10 ∧
      y=(b+(a+1)/10)%10+(b+(c+exitCarry T.reverse 0)/10)%10 ∧
      z=(c+(b+(a+1)/10)/10)%10+(c+exitCarry T.reverse 0)%10 := by
    simpa only [List.cons.injEq,and_true] using hd
  exact scalar_joint x y z a b c (exitCarry T.reverse 0)
    ha hbb hcc hu hcarry he.1 he.2.1 he.2.2 hroot

#print axioms prefix_formula
#print axioms reverse_carry_three
#print axioms scalar_joint
#print axioms actual_closing_joint
end PeriodicCapReturn.RightClosingFour
