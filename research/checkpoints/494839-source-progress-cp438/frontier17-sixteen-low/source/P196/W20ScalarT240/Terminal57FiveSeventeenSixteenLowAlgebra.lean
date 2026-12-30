import P196.W20ScalarT240.Terminal55SevenSeventhAlgebra
import P196.W20ScalarT240.Terminal57FiveHighMiddleAlgebra
import P196.W20ScalarT240.Terminal61EightTwelveTenAlgebra

namespace W20ScalarT240.Terminal57FiveSeventeenSixteenLow
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def sourceS (r alpha : Nat) : Nat :=
  Terminal55SevenSeventh.seventh56 8 r alpha

def sourceK (r alpha beta : Nat) : Nat :=
  Terminal55SevenSeventh.sixth57 18 (sourceS r alpha) beta

private def SourceLowGate (r : Fin 14) (alpha beta gamma : Fin 2) : Prop :=
  9≤r.val →
  (r.val+alpha.val)/10=1 →
  (sourceK r.val alpha.val beta.val+gamma.val)/10=0 →
  (sourceK r.val alpha.val beta.val=8 ∨ sourceK r.val alpha.val beta.val=9) ∧
  (sourceK r.val alpha.val beta.val=8 →
    r.val=9 ∧ alpha.val=1 ∧ beta.val=0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (r : Fin 14) (alpha beta gamma : Fin 2) :
    Decidable (SourceLowGate r alpha beta gamma) := by
  unfold SourceLowGate
  infer_instance

private theorem checked_source : ∀ r : Fin 14, ∀ alpha beta gamma : Fin 2,
    SourceLowGate r alpha beta gamma := by
  decide +kernel

theorem source_low (r : Fin 14) (alpha beta gamma : Fin 2)
    (lower : 9≤r.val) (source : (r.val+alpha.val)/10=1)
    (target : (sourceK r.val alpha.val beta.val+gamma.val)/10=0) :
    (sourceK r.val alpha.val beta.val=8 ∨ sourceK r.val alpha.val beta.val=9) ∧
    (sourceK r.val alpha.val beta.val=8 →
      r.val=9 ∧ alpha.val=1 ∧ beta.val=0) :=
  checked_source r alpha beta gamma lower source target

def row58 (k : Nat) (a : Fin 2) : List Nat :=
  (step 57 [8,9,5,17,16,k] a.val).take 6
def row59 (k : Nat) (a b : Fin 2) : List Nat :=
  (step 58 (row58 k a) b.val).take 6
def row60 (k : Nat) (a b c : Fin 2) : List Nat :=
  (step 59 (row59 k a b) c.val).take 6
def row61 (k : Nat) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 k a b c) d.val).take 5

theorem high_fifth_zero : ∀ b : Fin 2,
    Terminal57FiveHighFifth.row59 17 (16:Fin 19) (0:Fin 2) b=
      [15,16,11,8,10] := by
  decide +kernel

theorem high_fifth_one : ∀ b : Fin 2,
    Terminal57FiveHighFifth.row58 17 (16:Fin 19) (1:Fin 2)=
      [16,18,11,15,14] ∧
    Terminal57FiveHighFifth.row59 17 (16:Fin 19) (1:Fin 2) b=
      [15,16,11,8,11] := by
  decide +kernel

private theorem checked_nine : ∀ b c : Fin 2,
    ((row59 9 0 b).getD 5 0+c.val)/10=0 := by
  decide +kernel

theorem eight_forced (k : Nat) (a b c : Fin 2)
    (hcases : k=8 ∨ k=9) (zero : (k+a.val)/10=0)
    (one : ((row59 k a b).getD 5 0+c.val)/10=1) : k=8 := by
  rcases hcases with rfl | rfl
  · rfl
  · have av : a.val=0 := by
      have bound := a.isLt
      omega
    have a0 : a=(0:Fin 2) := Fin.ext av
    have low := checked_nine b c
    rw [a0] at one
    omega

theorem middle_ports (c z r : Nat)
    (selected : Terminal57FiveHighMiddle.Selection 10 c z r) :
    c=1 ∧ z=12 ∧ r=10 := by
  simp only [Terminal57FiveHighMiddle.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at selected
  omega

theorem middle_row : ∀ d : Fin 2,
    Terminal57FiveHighMiddle.row61 (10:Fin 19) (1:Fin 2) d=[7,8,12,10] := by
  decide +kernel

theorem middle_eleven_ports (c z r : Nat)
    (selected : Terminal57FiveHighMiddle.Selection 11 c z r) :
    c=0 ∧ z=12 ∧ r=11 := by
  simp only [Terminal57FiveHighMiddle.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at selected
  omega

theorem middle_eleven_row : ∀ d : Fin 2,
    Terminal57FiveHighMiddle.row61 (11:Fin 19) (0:Fin 2) d=[7,8,12,11] := by
  decide +kernel

theorem eight_one_rows : ∀ b c d : Fin 2,
    row58 8 1=[16,18,11,15,13,18] ∧
    row59 8 1 b=[15,16,11,8,10,13] ∧
    row60 8 1 b c=[11,14,3,18,1,7+c.val] ∧
    row61 8 1 b c d=[7,8,12,10,8+c.val] := by
  decide +kernel

theorem ten_eight_ports (x a c g : Nat)
    (gb : g≤1) (value : x=8+g)
    (selected : Terminal61EightTwelveTen.Cases x a c) :
    x=8 ∧ g=0 ∧ a=0 ∧ c=0 := by
  simp only [Terminal61EightTwelveTen.Cases,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at selected
  omega

def tail59 (r a : Nat) : Nat :=
  (r+1)%10+(18+(r+a)/10)%10
def tail60 (s b : Nat) : Nat :=
  (s+1)%10+(s+b)%10
def tail61 (t d : Nat) : Nat :=
  t%10+(7+(t+d)/10)%10

theorem tail58_image (r a : Nat) :
    ((step 58 [16,18,11,15,13,18,r] a).take 7).getD 6 0=tail59 r a := by
  rfl

theorem tail59_image (s b : Nat) :
    ((step 59 [15,16,11,8,10,13,s] b).take 7).getD 6 0=tail60 s b := by
  rfl

theorem tail60_image (t d : Nat) :
    ((step 60 [11,14,3,18,1,7,t] d).take 6).getD 5 0=tail61 t d := by
  rfl

theorem tail_lower (r a s b t d : Nat)
    (rb : r≤18) (ab : a≤1) (bb : b≤1) (db : d≤1)
    (first : s=tail59 r a)
    (zero : (s+b)/10=0)
    (second : t=tail60 s b) : 15≤tail61 t d := by
  have qcases : (r+a)/10=0 ∨ (r+a)/10=1 := by omega
  have slower : 8≤s := by
    unfold tail59 at first
    rcases qcases with q0 | q1
    · rw [q0] at first
      change s=(r+1)%10+8 at first
      omega
    · rw [q1] at first
      change s=(r+1)%10+9 at first
      omega
  have scases : s=8 ∨ s=9 := by omega
  have tcases : t=17 ∨ t=18 ∨ t=9 := by
    rcases scases with s8 | s9
    · have bcases : b=0 ∨ b=1 := by omega
      rcases bcases with b0 | b1
      · exact Or.inl (by simpa only [tail60,s8,b0] using second)
      · exact Or.inr (Or.inl (by simpa only [tail60,s8,b1] using second))
    · have b0 : b=0 := by omega
      exact Or.inr (Or.inr (by simpa only [tail60,s9,b0] using second))
  rcases tcases with t17 | t18 | t9
  · have q : (17+d)/10=1 := by omega
    simpa only [tail61,t17,q] using (by decide : 15≤15)
  · have q : (18+d)/10=1 := by omega
    simpa only [tail61,t18,q] using (by decide : 15≤16)
  · have q : (9+d)/10=0 ∨ (9+d)/10=1 := by omega
    rcases q with q0 | q1
    · simpa only [tail61,t9,q0] using (by decide : 15≤16)
    · simpa only [tail61,t9,q1] using (by decide : 15≤17)

#print axioms source_low
#print axioms high_fifth_zero
#print axioms high_fifth_one
#print axioms eight_forced
#print axioms middle_ports
#print axioms middle_row
#print axioms middle_eleven_ports
#print axioms middle_eleven_row
#print axioms eight_one_rows
#print axioms ten_eight_ports
#print axioms tail58_image
#print axioms tail59_image
#print axioms tail60_image
#print axioms tail_lower
end W20ScalarT240.Terminal57FiveSeventeenSixteenLow
