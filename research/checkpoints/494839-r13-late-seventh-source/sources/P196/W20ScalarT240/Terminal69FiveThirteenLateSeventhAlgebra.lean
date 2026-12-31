import P196.W20ScalarT240.Terminal69FiveThirteenLateOneAlgebra

/-! A SAME-trace continuation of the R13 late-one columns. Every deeper carry
is independent until its actual recurrence is attached in the Actual module.
The bounded diagnostic is not imported or used as a proof premise. -/
namespace W20ScalarT240.Terminal69FiveThirteenLateSeventh
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def seventh78 (r d : Nat) : Nat := (r+0)%10+(r+d)%10
def seventh79 (s e : Nat) : Nat := (s+0)%10+(8+(s+e)/10)%10
def nextSeventh (t f : Nat) : Nat := (t+1)%10+(t+f)%10
def firstSixth (n g : Nat) : Nat := (n+0)%10+(1+(n+g)/10)%10
def secondSixth (p h : Nat) : Nat := (p+0)%10+(p+h)%10

theorem image77_seventh (r d : Nat) :
    (step 77 [3,2,4,5,11,3,r] d).getD 6 0=seventh78 r d := by
  rfl

theorem image78_seventh (s e : Nat) :
    (step 78 [7,4,8,11,2,8,s] e).getD 6 0=seventh79 s e := by
  rfl

theorem image79_seventh (t f : Nat) :
    (step 79 [8,11,12,10,4,10,t] f).getD 6 0=nextSeventh t f := by
  rfl

theorem image0_sixth (n g : Nat) :
    (step 0 [17,3,6,1,10,1,n] g).getD 5 0=firstSixth n g := by
  rfl

theorem image1_sixth (p h : Nat) :
    (step 1 [11,9,7,2,2,p] h).getD 5 0=secondSixth p h := by
  rfl

/-- These three correlated ports use only the already-retained OneColumnProfile. -/
theorem one_column_ports (w s r b c d : Nat)
    (wb : w≤13) (sb : s≤9) (bb : b≤1) (cb : c≤1) (db : d≤1)
    (gate75 : (w+b)/10=1)
    (image75 : s=Terminal69FiveThirteenLateOne.eighth76 w b)
    (gate76 : (s+c)/10=0)
    (image76 : r=Terminal69FiveThirteenLateOne.seventh77 s c)
    (gate77 : (r+d)/10=1) :
    (w=12 ∧ b=1 ∧ s=5 ∧ r=9 ∧ d=1) ∨
    (w=13 ∧ b=0 ∧ s=6 ∧ r=10) ∨
    (w=13 ∧ b=1 ∧ s=7 ∧ r=11) := by
  change r=(s+1)%10+(13+(s+c)/10)%10 at image76
  rw [gate76] at image76
  change r=(s+1)%10+3 at image76
  have s8 : s≤8 := by
    by_cases nine : s=9
    · have rr : r=3 := by simpa [nine] using image76
      omega
    · omega
  have small : (s+1)%10=s+1 := Nat.mod_eq_of_lt (by omega)
  rw [small] at image76
  have large : 10≤w := by
    by_cases nine : w=9
    · have bone : b=1 := by omega
      have ss : s=9 := by
        simpa [Terminal69FiveThirteenLateOne.eighth76,nine,bone] using image75
      omega
    · omega
  have wm : w%10=w-10 := by omega
  have wbm : (w+b)%10=w+b-10 := by omega
  change s=w%10+(w+b)%10 at image75
  rw [wm,wbm] at image75
  omega

/-- d/e/f/g/h are actual cuts77/78/79/next0 at7 and next1 at6.
The unused g remains free in each selected arm. -/
def OutgoingPort (r d s e t f n p h x : Nat) : Prop :=
  (r=9 ∧ d=1 ∧ s=9 ∧ e=0 ∧ t=17 ∧ n=15+f ∧
    p=7+f ∧ x=14+2*f+h ∧ 1≤2*f+h) ∨
  (r=11 ∧ d=0 ∧ s=2 ∧ t=10 ∧ f=1 ∧ n=2 ∧ p=3 ∧ x=6+h) ∨
  (r=11 ∧ d=1 ∧ s=3 ∧ t=11 ∧ f=0 ∧ n=3 ∧ p=4 ∧ h=0 ∧ x=8)

/-- The SAME phase2 sixth cover removes the middle r=10 arm. The proof
splits only five Boolean carries and three already-derived source values. -/
theorem outgoing_ports (r d s e t f n g p h x : Nat)
    (db : d≤1) (eb : e≤1) (fb : f≤1) (gb : g≤1) (hb : h≤1)
    (rvalues : r=9 ∨ r=10 ∨ r=11)
    (gate77 : (r+d)/10=1) (gate79 : (t+f)/10=1)
    (gate1 : (p+h)/10=0)
    (image77 : s=seventh78 r d) (image78 : t=seventh79 s e)
    (image79 : n=nextSeventh t f) (image0 : p=firstSixth n g)
    (image1 : x=secondSixth p h)
    (source2 : x=6 ∨ x=7 ∨ x=8 ∨ x=15 ∨ x=16 ∨ x=17) :
    OutgoingPort r d s e t f n p h x := by
  have dd : d=0 ∨ d=1 := by omega
  have ee : e=0 ∨ e=1 := by omega
  have ff : f=0 ∨ f=1 := by omega
  have gg : g=0 ∨ g=1 := by omega
  have hh : h=0 ∨ h=1 := by omega
  rcases rvalues with rfl | rfl | rfl <;>
    rcases dd with rfl | rfl <;>
    rcases ee with rfl | rfl <;>
    rcases ff with rfl | rfl <;>
    rcases gg with rfl | rfl <;>
    rcases hh with rfl | rfl <;>
    simp_all [seventh78,seventh79,nextSeventh,firstSixth,secondSixth,OutgoingPort] <;>
    omega

theorem outgoing_values (r d s e t f n p h x : Nat)
    (eb : e≤1) (fb : f≤1)
    (port : OutgoingPort r d s e t f n p h x) :
    (r=9 ∨ r=11) ∧ (s+e)/10=0 ∧
      (n=2 ∨ n=3 ∨ n=15 ∨ n=16) ∧
      (p=3 ∨ p=4 ∨ p=7 ∨ p=8) := by
  rcases port with first | second | third
  · rcases first with ⟨r9,_d1,s9,e0,_t17,nf,pf,_xf,_positive⟩
    have gate : (s+e)/10=0 := by rw [s9,e0]
    exact ⟨Or.inl r9,gate,by omega,by omega⟩
  · rcases second with ⟨r11,_d0,s2,_t10,_f1,n2,p3,_xh⟩
    have gate : (s+e)/10=0 := Nat.div_eq_of_lt (by omega)
    exact ⟨Or.inr r11,gate,by omega,by omega⟩
  · rcases third with ⟨r11,_d1,s3,_t11,_f0,n3,p4,_h0,_x8⟩
    have gate : (s+e)/10=0 := Nat.div_eq_of_lt (by omega)
    exact ⟨Or.inr r11,gate,by omega,by omega⟩

#print axioms image77_seventh
#print axioms image78_seventh
#print axioms image79_seventh
#print axioms image0_sixth
#print axioms image1_sixth
#print axioms one_column_ports
#print axioms outgoing_ports
#print axioms outgoing_values
end W20ScalarT240.Terminal69FiveThirteenLateSeventh
