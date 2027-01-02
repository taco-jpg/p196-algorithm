import NoPadContactRepick

namespace Fusion196.BinaryTernaryRelay
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.BoundaryContactArithmetic
open Fusion196.DerivativeAmplitudeReset
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A single separated inner block surrounded by independent zero gaps. -/
def bed (g h c C b : Nat) : List Block :=
  gap g ++ (runWord c C b ++ gap h)

theorem bed_width (g h c C b : Nat) (hb:c≤b) :
    width (bed g h c C b)=g+(b+c)+h := by
  simp [bed,width_append,run_width _ _ _ hb,gap,width,Nat.add_assoc]

theorem bed_bound (g h c C b : Nat) (hc:0<C) (hh:C≤pow c) :
    Bounded (bed g h c C b) :=
  bound_append _ _ (gap_same g).leftBound
    (bound_append _ _ (run_bound _ _ _ hc hh) (gap_same h).leftBound)

theorem bed_num (g h c C b : Nat) (hc:0<C) (hh:C≤pow c) (hb:c≤b) :
    num (bed g h c C b)=pow g*C*(pow b-1) := by
  unfold bed
  rw [num_append,num_append,run_num _ _ _ hc hh hb]
  simp [gap,num,scale,pow,Nat.mul_assoc]

theorem bed_rev (g h c C b : Nat) (hc:0<C) (hh:C≤pow c) (hb:c≤b) :
    backwards (bed g h c C b)=pow h*phi c C*(pow b-1) := by
  unfold bed
  rw [back_append,back_append,run_back _ _ _ hc hh hb]
  simp [gap,backwards,scale,pow,reverse_zero,Nat.mul_assoc]

def wrap (d l t g h c C b : Nat) : List Block :=
  shell d l t (bed g h c C b)

theorem wrap_width (d l t g h c C b : Nat) (hb:c≤b) :
    width (wrap d l t g h c C b)=d+g+b+c+h+d := by
  rw [wrap,shell_width,bed_width _ _ _ _ _ hb]
  omega

theorem wrap_bound (d l t g h c C b : Nat) (hc:0<C) (hh:C≤pow c)
    (hl:l<pow d) (ht:t<pow d) :
    Bounded (wrap d l t g h c C b) :=
  shell_bound _ _ _ _ hl ht (bed_bound _ _ _ _ _ hc hh)

theorem wrap_full (d l t g h c C b : Nat) (hc:0<C) (hh:C≤pow c)
    (hl:l<pow d) (ht:t<pow d) (hd:0<d) (lead:10^(d-1)≤t) :
    Full (wrap d l t g h c C b) := by
  unfold wrap shell
  exact full_cons _ _ _ hl
    (full_append _ _ (bed_bound _ _ _ _ _ hc hh) (full_single _ _ hd lead ht))

theorem wrap_num (d l t g h c C b : Nat) (hc:0<C) (hh:C≤pow c) (hb:c≤b) :
    num (wrap d l t g h c C b)=l+pow (d+g)*C*(pow b-1)+pow (d+g+b+c+h)*t := by
  rw [wrap,shell_num,bed_num _ _ _ _ _ hc hh hb,bed_width _ _ _ _ _ hb]
  rw [show d+(g+(b+c)+h)=d+g+b+c+h by omega,pow_add d g]
  simp only [pow]
  ac_rfl

theorem wrap_rev (d l t g h c C b : Nat) (hc:0<C) (hh:C≤pow c) (hb:c≤b) :
    backwards (wrap d l t g h c C b)=paddedReverse d t+
      pow (d+h)*phi c C*(pow b-1)+pow (d+g+b+c+h)*paddedReverse d l := by
  rw [wrap,shell_back,bed_rev _ _ _ _ _ hc hh hb,bed_width _ _ _ _ _ hb]
  rw [show d+(g+(b+c)+h)=d+g+b+c+h by omega,pow_add d h]
  simp only [pow]
  ac_rfl

theorem wrap_safe (d l t g h c C b : Nat)
    (hb:Bounded (wrap d l t g h c C b)) (hf:Full (wrap d l t g h c C b))
    (hl:l<pow d) (hne:l≠paddedReverse d t) :
    ¬Palindrome (num (wrap d l t g h c C b)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ hb hf] at hp
  unfold wrap at hp
  have he := congrArg (fun z:Nat=>z%10^d) hp
  dsimp only at he
  change l<10^d at hl
  rw [Fusion196.BoundaryGGRelay.shell_num_mod,Fusion196.BoundaryGGRelay.shell_back_mod,
    Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt (X07GuardBridge.paddedReverse_lt _ _)] at he
  exact hne (by omega)

/-- a=r+6, b=s+6; m=2a+b. All gaps and separated inner blocks are literal. -/
def w0 (r s : Nat) := wrap 2 0 99 (r+3) (r+4) 2 11 (s+6)
def w1 (r s : Nat) := wrap 2 99 99 (r+3) (r+2) 4 1001 (s+6)
def w2 (r s : Nat) := wrap 3 198 198 (r+1) (r+2) 5 20009 (s+6)
def wp (r s : Nat) := wrap 3 198 198 (r+2) (r+1) 5 12001 (s+6)
def w3 (r s : Nat) := wrap 4 1089 1089 r (r+1) 6 219989 (s+6)

def stockVal (r s : Nat) := pow (r+4)*(pow (s+6)-1)
def outer (r s : Nat) := pow (2*r+s+17)

private theorem ph0 : phi 2 11=99 := by decide +kernel
private theorem ph1 : phi 4 1001=9999 := by decide +kernel
private theorem ph2 : phi 5 20009=19998 := by decide +kernel
private theorem php : phi 5 12001=99979 := by decide +kernel
private theorem rev99 : paddedReverse 2 99=99 := by decide +kernel
private theorem rev0 : paddedReverse 2 0=0 := by decide +kernel
private theorem rev198 : paddedReverse 3 198=891 := by decide +kernel
private theorem rev1089 : paddedReverse 4 1089=9801 := by decide +kernel

theorem bounded_all (r s : Nat) :
    Bounded (w0 r s) ∧ Bounded (w1 r s) ∧ Bounded (w2 r s) ∧
      Bounded (wp r s) ∧ Bounded (w3 r s) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    simp only [w0,w1,w2,wp,w3]
    apply wrap_bound <;> decide

theorem full_all (r s : Nat) :
    Full (w0 r s) ∧ Full (w1 r s) ∧ Full (w2 r s) ∧ Full (wp r s) ∧ Full (w3 r s) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    simp only [w0,w1,w2,wp,w3]
    apply wrap_full <;> decide

theorem actual_widths (r s : Nat) :
    width (w0 r s)=2*r+s+19 ∧ width (w1 r s)=2*r+s+19 ∧
    width (w2 r s)=2*r+s+20 ∧ width (wp r s)=2*r+s+20 ∧
    width (w3 r s)=2*r+s+21 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    simp only [w0,w1,w2,wp,w3]
    rw [wrap_width _ _ _ _ _ _ _ _ (by omega)]
    omega

private theorem x1 (r : Nat) : pow (r+5)=10*pow (r+4) := by
  exact pow_succ (r+4)
private theorem x2 (r : Nat) : pow (r+6)=100*pow (r+4) := by
  rw [show r+6=(r+5)+1 by omega,pow_succ,x1,show (100:Nat)=10*10 by decide]
  ac_rfl

theorem num0 (r s : Nat) : num (w0 r s)=99*outer r s+110*stockVal r s := by
  rw [w0,wrap_num _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 2+(r+3)=r+5 by omega,
    show r+5+(s+6)+2+(r+4)=2*r+s+17 by omega,x1]
  unfold outer stockVal
  simp only [Nat.zero_add,show (110:Nat)=10*11 by decide]
  ac_rfl

theorem back0 (r s : Nat) : backwards (w0 r s)=99+9900*stockVal r s := by
  rw [w0,wrap_rev _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 2+(r+4)=r+6 by omega,x2,ph0,rev99,rev0]
  unfold stockVal
  simp only [Nat.mul_zero,Nat.add_zero,show (9900:Nat)=100*99 by decide]
  ac_rfl

theorem num1 (r s : Nat) : num (w1 r s)=99*(outer r s+1)+10010*stockVal r s := by
  rw [w1,wrap_num _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 2+(r+3)=r+5 by omega,
    show r+5+(s+6)+4+(r+2)=2*r+s+17 by omega,x1]
  unfold outer stockVal
  simp only [Nat.mul_add,Nat.mul_one,show (10010:Nat)=10*1001 by decide]
  ac_rfl

theorem back1 (r s : Nat) : backwards (w1 r s)=99*(outer r s+1)+9999*stockVal r s := by
  rw [w1,wrap_rev _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 2+(r+2)=r+4 by omega,
    show 2+(r+3)+(s+6)+4+(r+2)=2*r+s+17 by omega,ph1,rev99]
  unfold outer stockVal
  simp only [Nat.mul_add,Nat.mul_one]
  ac_rfl

theorem num2 (r s : Nat) : num (w2 r s)=198*(outer r s+1)+20009*stockVal r s := by
  rw [w2,wrap_num _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 3+(r+1)=r+4 by omega,
    show r+4+(s+6)+5+(r+2)=2*r+s+17 by omega]
  unfold outer stockVal
  simp only [Nat.mul_add,Nat.mul_one]
  ac_rfl

theorem back2 (r s : Nat) : backwards (w2 r s)=891*(outer r s+1)+199980*stockVal r s := by
  rw [w2,wrap_rev _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 3+(r+2)=r+5 by omega,
    show 3+(r+1)+(s+6)+5+(r+2)=2*r+s+17 by omega,x1,ph2,rev198]
  unfold outer stockVal
  simp only [Nat.mul_add,Nat.mul_one,show (199980:Nat)=10*19998 by decide]
  ac_rfl

theorem nump (r s : Nat) : num (wp r s)=198*(outer r s+1)+120010*stockVal r s := by
  rw [wp,wrap_num _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 3+(r+2)=r+5 by omega,
    show r+5+(s+6)+5+(r+1)=2*r+s+17 by omega,x1]
  unfold outer stockVal
  simp only [Nat.mul_add,Nat.mul_one,show (120010:Nat)=10*12001 by decide]
  ac_rfl

theorem backp (r s : Nat) : backwards (wp r s)=891*(outer r s+1)+99979*stockVal r s := by
  rw [wp,wrap_rev _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 3+(r+1)=r+4 by omega,
    show 3+(r+2)+(s+6)+5+(r+1)=2*r+s+17 by omega,php,rev198]
  unfold outer stockVal
  simp only [Nat.mul_add,Nat.mul_one]
  ac_rfl

theorem num3 (r s : Nat) : num (w3 r s)=1089*(outer r s+1)+219989*stockVal r s := by
  rw [w3,wrap_num _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 4+r=r+4 by omega,
    show r+4+(s+6)+6+(r+1)=2*r+s+17 by omega]
  unfold outer stockVal
  simp only [Nat.mul_add,Nat.mul_one]
  ac_rfl

theorem safe_all (r s : Nat) :
    ¬Palindrome (num (w0 r s)) ∧ ¬Palindrome (num (w1 r s)) := by
  -- w1 has equal outer caps, so use its unequal inner reversal instead.
  obtain ⟨hb0,hb1,_,_,_⟩:=bounded_all r s
  obtain ⟨hf0,hf1,_,_,_⟩:=full_all r s
  refine ⟨?_,?_⟩
  · exact wrap_safe _ _ _ _ _ _ _ _ hb0 hf0 (by decide) (by decide +kernel)
  · intro hp
    unfold Palindrome at hp
    rw [actual_reverse _ hb1 hf1,num1,back1] at hp
    have hy : 0<stockVal r s := by
      unfold stockVal
      apply Nat.mul_pos (pow_pos _)
      have h:=pow_pos (s+5)
      rw [show s+6=s+5+1 by omega,pow_succ]
      omega
    omega

theorem safe_last (r s : Nat) :
    ¬Palindrome (num (w2 r s)) ∧ ¬Palindrome (num (wp r s)) ∧ ¬Palindrome (num (w3 r s)) := by
  obtain ⟨_,_,hb2,hbp,hb3⟩:=bounded_all r s
  obtain ⟨_,_,hf2,hfp,hf3⟩:=full_all r s
  exact ⟨wrap_safe _ _ _ _ _ _ _ _ hb2 hf2 (by decide) (by decide +kernel),
    wrap_safe _ _ _ _ _ _ _ _ hbp hfp (by decide) (by decide +kernel),
    wrap_safe _ _ _ _ _ _ _ _ hb3 hf3 (by decide) (by decide +kernel)⟩

/-- Genuine F,G original clocks and a wider same-next ternary quotient source.
This is a finite width-gain safe-component edge, not an infinite recurrence. -/
theorem relay (r s : Nat) :
    step (num (w0 r s))=num (w1 r s) ∧
    step (num (w1 r s))=num (w2 r s) ∧
    step (num (w2 r s))=num (w3 r s) ∧
    step (num (wp r s))=num (w3 r s) := by
  obtain ⟨hb0,hb1,hb2,hbp,_⟩:=bounded_all r s
  obtain ⟨hf0,hf1,hf2,hfp,_⟩:=full_all r s
  refine ⟨?_,?_,?_,?_⟩
  · rw [step,actual_reverse _ hb0 hf0,num0,back0,num1]
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  · rw [step,actual_reverse _ hb1 hf1,num1,back1,num2]
    omega
  · rw [step,actual_reverse _ hb2 hf2,num2,back2,num3]
    omega
  · rw [step,actual_reverse _ hbp hfp,nump,backp,num3]
    omega

/-- The literal ternary quotient, written by its separated base-ten blocks:
2 0^(a−3) 121 2^(b−3) 101 0^(a−2) 2. -/
def ternary (r s : Nat) :=
    2*(outer r s+1)+pow (r+5)*(101+1000*Fusion196.BoundaryGGRelay.rd 2 (s+3)+121*pow (s+6))

theorem ternary_value (r s : Nat) : 99*ternary r s=num (wp r s) := by
  rw [nump]
  unfold ternary stockVal
  rw [x1]
  have h:=Fusion196.BoundaryGGRelay.rd_balance 2 (s+3)
  have he : pow (s+6)=1000*pow (s+3) := by
    rw [show s+6=(s+3)+3 by omega,pow_add]
    change pow (s+3)*1000=1000*pow (s+3)
    ac_rfl
  have h' : 99*(101+1000*Fusion196.BoundaryGGRelay.rd 2 (s+3)+121*pow (s+6))=
      12001*(pow (s+6)-1) := by
    have hp:=pow_pos (s+3)
    rw [he]
    change 9*Fusion196.BoundaryGGRelay.rd 2 (s+3)+2=2*pow (s+3) at h
    omega
  have hmain : 99*(2*(outer r s+1)+(10*pow (r+4))*
      (101+1000*Fusion196.BoundaryGGRelay.rd 2 (s+3)+121*pow (s+6))) =
      198*(outer r s+1)+10*pow (r+4)*
      (99*(101+1000*Fusion196.BoundaryGGRelay.rd 2 (s+3)+121*pow (s+6))) := by
    rw [Nat.mul_add,show (198:Nat)=99*2 by decide]
    ac_rfl
  rw [hmain,h']
  rw [show (120010:Nat)=10*12001 by decide]
  ac_rfl

#print axioms relay
#print axioms actual_widths
#print axioms safe_all
#print axioms safe_last
#print axioms ternary_value
end Fusion196.BinaryTernaryRelay
