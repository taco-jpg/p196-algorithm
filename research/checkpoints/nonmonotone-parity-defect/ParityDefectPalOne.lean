import CompressedRankBridge
import P196.Foundations.SafeComponent

namespace Fusion196.ParityDefectPalOne
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def u (a:Nat):=a+4
def i (a b:Nat):=a+b+9
def m (a b c:Nat):=2*a+2*b+2*c+26
def j (a b c:Nat):=m a b c-1-i a b
def v (a b c:Nat):=m a b c+1-u a
def ni (a:Nat):=10^a-1
def nW (a b c:Nat):List Block :=
  [(4,8680),(a,ni a),(3,32),(b+2,0),(5,92113),(2*c+2,ni (2*c+2)),
   (5,16895),(b+2,0),(3,813),(a,ni a),(4,1176)]
def rW (a b c:Nat):List Block :=
  [(4,6711),(a,ni a),(3,318),(b+2,0),(5,59861),(2*c+2,ni (2*c+2)),
   (5,31129),(b+2,0),(3,230),(a,ni a),(4,868)]
def sW (a b c:Nat):List Block :=
  [(4,5391),(a,ni a),(3,351),(b+2,0),(5,51974),(2*c+2,ni (2*c+2)),
   (5,48025),(b+2,0),(3,43),(a,ni a),(4,2045)]
def pW (a b c:Nat):List Block :=
  [(3,581),(a+1,ni (a+1)),(2,31),(b+3,0),(4,5634),(2*c+3,ni (2*c+3)),
   (4,4365),(b+3,0),(2,13),(a+1,ni (a+1)),(3,185)]
def pPad (a b c:Nat):List Block :=
  [(3,581),(a+1,ni (a+1)),(2,31),(b+3,0),(4,5634),(2*c+3,ni (2*c+3)),
   (4,4365),(b+3,0),(2,13),(a+1,ni (a+1)),(4,185)]
def tW (a b c:Nat):List Block := (1,0)::pW a b c
def N (a b c:Nat):Nat:=num (nW a b c)
def P (a b c:Nat):Nat:=num (pW a b c)
def Y (a b c:Nat):Nat:=num (sW a b c)

theorem num_append (xs ys:List Block):num (xs++ys)=num xs+scale xs*num ys:=by
  induction xs with
  | nil=>simp [num,scale]
  | cons x xs ih=>rcases x with ⟨l,z⟩;simp only [List.cons_append,num,scale,ih,Nat.mul_add];ac_rfl
theorem width_append (xs ys:List Block):width (xs++ys)=width xs+width ys:=by
  induction xs with
  | nil=>simp [width]
  | cons x xs ih=>rcases x with ⟨l,z⟩;simp [width,ih,Nat.add_assoc]
def revTape : List Block→List Block
  | []=>[]
  | (l,z)::xs=>revTape xs++[(l,paddedReverse l z)]
theorem revTape_width (xs:List Block):width (revTape xs)=width xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>rcases x with ⟨l,z⟩;simp [revTape,width_append,width,ih,Nat.add_comm]
theorem revTape_num (xs:List Block):num (revTape xs)=backwards xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rcases x with ⟨l,z⟩
    simp [revTape,num_append,num,backwards,ih,scale_eq,revTape_width]
theorem ni_lt (a:Nat):ni a<10^a:=by
  unfold ni
  have h:0<10^a:=Nat.pow_pos (by decide)
  omega
theorem ni_rev (a:Nat):paddedReverse a (ni a)=ni a:=by exact reverse_nines _
theorem n_bounded (a b c:Nat):Bounded (nW a b c):=by
  simp [nW,Bounded,ni_lt,Nat.pow_pos]
theorem p_bounded (a b c:Nat):Bounded (pW a b c):=by
  simp [pW,Bounded,ni_lt,Nat.pow_pos]
theorem s_bounded (a b c:Nat):Bounded (sW a b c):=by
  simp [sW,Bounded,ni_lt,Nat.pow_pos]
theorem full_of_last (xs:List Block)(l z:Nat)
    (hb:Bounded (xs++[(l,z)]))(h:Full [(l,z)]):Full (xs++[(l,z)]):=by
  induction xs with
  | nil=>exact h
  | cons x xs ih=>
    rcases x with ⟨w,d⟩
    exact full_cons w d _ hb.1 (ih hb.2)
theorem n_full (a b c:Nat):Full (nW a b c):=by
  apply full_of_last [(4,8680),(a,ni a),(3,32),(b+2,0),(5,92113),(2*c+2,ni (2*c+2)),
   (5,16895),(b+2,0),(3,813),(a,ni a)] 4 1176
  · exact n_bounded a b c
  · exact full_single 4 1176 (by decide) (by decide) (by decide)
theorem p_full (a b c:Nat):Full (pW a b c):=by
  apply full_of_last [(3,581),(a+1,ni (a+1)),(2,31),(b+3,0),(4,5634),(2*c+3,ni (2*c+3)),
   (4,4365),(b+3,0),(2,13),(a+1,ni (a+1))] 3 185
  · exact p_bounded a b c
  · exact full_single 3 185 (by decide) (by decide) (by decide)
theorem s_full (a b c:Nat):Full (sW a b c):=by
  apply full_of_last [(4,5391),(a,ni a),(3,351),(b+2,0),(5,51974),(2*c+2,ni (2*c+2)),
   (5,48025),(b+2,0),(3,43),(a,ni a)] 4 2045
  · exact s_bounded a b c
  · exact full_single 4 2045 (by decide) (by decide) (by decide)
theorem t_bounded (a b c:Nat):Bounded (tW a b c):=by
  exact ⟨by decide,p_bounded a b c⟩
theorem t_full (a b c:Nat):Full (tW a b c):=
  full_cons 1 0 _ (by decide) (p_full a b c)
theorem rev_n (a b c:Nat):revTape (nW a b c)=rW a b c:=by
  simp only [nW,rW,revTape,List.nil_append,List.cons_append,List.append_nil,ni_rev,reverse_zero,
    show paddedReverse 4 8680=868 by decide +kernel,
    show paddedReverse 3 32=230 by decide +kernel,
    show paddedReverse 5 92113=31129 by decide +kernel,
    show paddedReverse 5 16895=59861 by decide +kernel,
    show paddedReverse 3 813=318 by decide +kernel,
    show paddedReverse 4 1176=6711 by decide +kernel]
theorem rev_p (a b c:Nat):revTape (pW a b c)=pW a b c:=by
  simp only [pW,revTape,List.nil_append,List.cons_append,List.append_nil,ni_rev,reverse_zero,
    show paddedReverse 3 581=185 by decide +kernel,
    show paddedReverse 2 31=13 by decide +kernel,
    show paddedReverse 4 5634=4365 by decide +kernel,
    show paddedReverse 4 4365=5634 by decide +kernel,
    show paddedReverse 2 13=31 by decide +kernel,
    show paddedReverse 3 185=581 by decide +kernel]

inductive Tape (p q:Nat):Nat→List Block→List Block→List Block→Nat→Prop
  | nil (e:Nat):Tape p q e [] [] [] e
  | cell {e w x y z e' out:Nat}{xs ys zs:List Block}
      (h:p*x+q*y+e=z+10^w*e') (tail:Tape p q e' xs ys zs out):
      Tape p q e ((w,x)::xs) ((w,y)::ys) ((w,z)::zs) out
theorem tape_value {p q e out:Nat}{xs ys zs:List Block}
    (h:Tape p q e xs ys zs out):p*num xs+q*num ys+e=num zs+scale zs*out:=by
  induction h with
  | nil e=>simp [num,scale]
  | @cell e w x y z e' out xs ys zs h tail ih=>
    have hh:=congrArg (fun n=>10^w*n) ih
    simp only [Nat.mul_add] at hh
    simp only [num,scale,Nat.mul_add] 
    rw [show p*(10^w*num xs)=10^w*(p*num xs) by ac_rfl,
      show q*(10^w*num ys)=10^w*(q*num ys) by ac_rfl,
      Nat.mul_assoc]
    omega
theorem ni_add (a:Nat):ni a+1=10^a:=by
  unfold ni
  have h:0<10^a:=Nat.pow_pos (by decide)
  omega
theorem tapeN (a b c:Nat):Tape 1 1 0 (nW a b c) (rW a b c) (sW a b c) 0:=by
  unfold nW rW sW
  refine .cell (e':=1) (by decide) (.cell (e':=1) ?_ ?_)
  · have h:=ni_add a;omega
  refine .cell (e':=0) (by decide) (.cell (e':=0) (by simp) (.cell (e':=1) (by decide) (.cell (e':=1) ?_ ?_)))
  · have h:=ni_add (2*c+2);omega
  refine .cell (e':=0) (by decide) (.cell (e':=0) (by simp) (.cell (e':=1) (by decide) (.cell (e':=1) ?_ ?_)))
  · have h:=ni_add a;omega
  exact .cell (e':=0) (by decide) (.nil 0)

def mulW (a b c:Nat):List Block :=
  [(3,391),(a+1,10^(a+1)-5),(2,51),(b+3,3),(4,1974),(2*c+3,10^(2*c+3)-5),
   (4,8025),(b+3,4),(2,43),(a+1,10^(a+1)-10),(4,2045)]
theorem pPad_num (a b c:Nat):num (pPad a b c)=P a b c:=by
  simp [pPad,P,pW,num]
theorem tapeP (a b c:Nat):Tape 11 0 0 (pPad a b c) (pPad a b c) (mulW a b c) 0:=by
  unfold pPad mulW
  refine .cell (e':=6) (by decide) (.cell (e':=10) ?_ ?_)
  · have h:=ni_add (a+1)
    have hB:10≤10^(a+1):=by rw [Nat.pow_succ];have h:0<10^a:=Nat.pow_pos (by decide);omega
    omega
  refine .cell (e':=3) (by decide) (.cell (e':=0) (by simp) (.cell (e':=6) (by decide) (.cell (e':=10) ?_ ?_)))
  · have h:=ni_add (2*c+3)
    have hB:10≤10^(2*c+3):=Nat.pow_le_pow_right (show 0<(10:Nat) from by decide) (show 1≤2*c+3 by omega)
    omega
  refine .cell (e':=4) (by decide) (.cell (e':=0) (by simp) (.cell (e':=1) (by decide) (.cell (e':=10) ?_ ?_)))
  · have h:=ni_add (a+1)
    have hB:10≤10^(a+1):=by rw [Nat.pow_succ];have h:0<10^a:=Nat.pow_pos (by decide);omega
    omega
  exact .cell (e':=0) (by decide) (.nil 0)

theorem pair_repack (xs ys tail:List Block)(hW:width xs=width ys)(hN:num xs=num ys):
    num (xs++tail)=num (ys++tail):=by
  simp only [num_append,scale_eq,hW,hN]
def EquivBlocks (xs ys:List Block):Prop:=width xs=width ys ∧ num xs=num ys
theorem equiv_append {xs ys us vs:List Block}
    (h:EquivBlocks xs ys)(g:EquivBlocks us vs):
    EquivBlocks (xs++us) (ys++vs):=by
  rcases h with ⟨hW,hN⟩;rcases g with ⟨gW,gN⟩
  constructor
  · simp only [width_append,hW,gW]
  · simp only [num_append,scale_eq,hW,hN,gN]
theorem regroupA (a:Nat):
    EquivBlocks [(3,391),(a+1,10^(a+1)-5)] [(4,5391),(a,ni a)]:=by
  unfold EquivBlocks
  constructor
  · simp [width];omega
  · have h:=ni_add a
    have hB:0<10^a:=Nat.pow_pos (by decide)
    simp only [num,Nat.mul_zero,Nat.add_zero,Nat.pow_succ]
    omega
theorem regroupB (b:Nat):
    EquivBlocks [(2,51),(b+3,3)] [(3,351),(b+2,0)]:=by
  constructor
  · simp [width];omega
  · simp [num]
theorem regroupC (c:Nat):
    EquivBlocks [(4,1974),(2*c+3,10^(2*c+3)-5)] [(5,51974),(2*c+2,ni (2*c+2))]:=by
  constructor
  · simp [width];omega
  · have h:=ni_add (2*c+2)
    have hB:0<10^(2*c+2):=Nat.pow_pos (by decide)
    have hpow:10^(2*c+3)=10^(2*c+2)*10:=by
      rw [show 2*c+3=(2*c+2)+1 by omega,Nat.pow_succ]
    simp only [num,Nat.mul_zero,Nat.add_zero,hpow]
    omega
theorem regroupD (b:Nat):
    EquivBlocks [(4,8025),(b+3,4)] [(5,48025),(b+2,0)]:=by
  constructor
  · simp [width];omega
  · change 8025+10^4*4=48025
    decide +kernel
theorem regroupE (a:Nat):
    EquivBlocks [(2,43),(a+1,10^(a+1)-10)] [(3,43),(a,ni a)]:=by
  constructor
  · simp [width];omega
  · have h:=ni_add a
    have hB:0<10^a:=Nat.pow_pos (by decide)
    simp only [num,Nat.mul_zero,Nat.add_zero,Nat.pow_succ]
    omega
theorem repack2 (a b c:Nat):num (mulW a b c)=Y a b c:=by
  exact (equiv_append (regroupA a) (equiv_append (regroupB b)
    (equiv_append (regroupC c) (equiv_append (regroupD b)
      (equiv_append (regroupE a) (show EquivBlocks [(4,2045)] [(4,2045)] from ⟨rfl,rfl⟩)))))).2

theorem N_step (a b c:Nat):step (N a b c)=Y a b c:=by
  unfold N Y Lychrel196.step
  rw [actual_reverse _ (n_bounded a b c) (n_full a b c),←revTape_num,rev_n]
  simpa using tape_value (tapeN a b c)
theorem Y_eq (a b c:Nat):Y a b c=11*P a b c:=by
  have h:=tape_value (tapeP a b c)
  rw [pPad_num,repack2] at h
  simpa using h.symm
theorem P_pal (a b c:Nat):reverse10 (P a b c)=P a b c:=by
  unfold P
  rw [actual_reverse _ (p_bounded a b c) (p_full a b c),←revTape_num,rev_p]
theorem t_num (a b c:Nat):num (tW a b c)=10*P a b c:=by
  simp only [tW,num,P,Nat.pow_one,Nat.zero_add]
theorem t_reverse (a b c:Nat):reverse10 (10*P a b c)=P a b c:=by
  rw [←t_num,actual_reverse _ (t_bounded a b c) (t_full a b c)]
  change backwards (pW a b c)+scale (pW a b c)*paddedReverse 1 0=P a b c
  rw [reverse_zero,Nat.mul_zero,Nat.add_zero,←revTape_num,rev_p]
  rfl
theorem alias (a b c:Nat):step (10*P a b c)=step (N a b c):=by
  rw [Lychrel196.step,t_reverse,N_step,Y_eq]
  omega
theorem widths (a b c:Nat):
    width (nW a b c)=m a b c+4 ∧ width (tW a b c)=m a b c+4 ∧
    width (sW a b c)=m a b c+4:=by
  simp [nW,tW,pW,sW,width,m] <;> omega
theorem head_mod (w z:Nat)(xs:List Block)(hw:0<w):
    num ((w,z)::xs)%10=z%10:=by
  cases w with
  | zero=>omega
  | succ w=>simp [num,Nat.pow_succ,Nat.add_mod,Nat.mul_mod]
theorem rev_s (a b c:Nat):revTape (sW a b c)=
    [(4,5402),(a,ni a),(3,340),(b+2,0),(5,52084),(2*c+2,ni (2*c+2)),
     (5,47915),(b+2,0),(3,153),(a,ni a),(4,1935)]:=by
  simp only [sW,revTape,List.nil_append,List.cons_append,List.append_nil,ni_rev,reverse_zero,
    show paddedReverse 4 5391=1935 by decide +kernel,
    show paddedReverse 3 351=153 by decide +kernel,
    show paddedReverse 5 51974=47915 by decide +kernel,
    show paddedReverse 5 48025=52084 by decide +kernel,
    show paddedReverse 3 43=340 by decide +kernel,
    show paddedReverse 4 2045=5402 by decide +kernel]
theorem safeN (a b c:Nat):¬Palindrome (N a b c):=by
  intro h
  unfold Palindrome N at h
  have e:=congrArg (fun n=>n%10) h
  rw [actual_reverse _ (n_bounded a b c) (n_full a b c),←revTape_num,rev_n] at e
  simp [nW,rW,head_mod] at e
theorem safeY (a b c:Nat):¬Palindrome (Y a b c):=by
  intro h
  unfold Palindrome Y at h
  have e:=congrArg (fun n=>n%10) h
  rw [actual_reverse _ (s_bounded a b c) (s_full a b c),←revTape_num,rev_s] at e
  simp [sW,head_mod] at e
theorem safeAlias (a b c:Nat):¬Palindrome (10*P a b c):=by
  intro h
  unfold Palindrome at h
  rw [t_reverse] at h
  have e:=congrArg (fun n=>n%10) h
  rw [←t_num] at e
  simp [P,pW,tW,head_mod] at e

def loW (a:Nat):List Block:=[(4,8680),(a,ni a),(2,32)]
def innerW (c:Nat):List Block:=[(4,2113),(2*c+3,ni (2*c+3)),(5,16895)]
def hiW (a:Nat):List Block:=[(3,813),(a,ni a),(4,1176)]
def joined (a b c:Nat):List Block :=
  (loW a++[(b+3,0)])++(innerW c++[(b+2,0)])++hiW a

theorem sourceRegroupB (b:Nat):
    EquivBlocks [(3,32),(b+2,0)] [(2,32),(b+3,0)]:=by
  constructor
  · simp [width];omega
  · simp [num]
theorem sourceRegroupC (c:Nat):
    EquivBlocks [(5,92113),(2*c+2,ni (2*c+2))] [(4,2113),(2*c+3,ni (2*c+3))]:=by
  constructor
  · simp [width];omega
  · have h:=ni_add (2*c+2)
    have h':=ni_add (2*c+3)
    have hpow:10^(2*c+3)=10^(2*c+2)*10:=by
      rw [show 2*c+3=(2*c+2)+1 by omega,Nat.pow_succ]
    simp only [num,Nat.mul_zero,Nat.add_zero]
    omega
theorem N_joined (a b c:Nat):N a b c=num (joined a b c):=by
  have h:=equiv_append (show EquivBlocks [(4,8680),(a,ni a)] [(4,8680),(a,ni a)] from ⟨rfl,rfl⟩)
      (equiv_append (sourceRegroupB b) (equiv_append (sourceRegroupC c)
      (show EquivBlocks [(5,16895),(b+2,0),(3,813),(a,ni a),(4,1176)]
        [(5,16895),(b+2,0),(3,813),(a,ni a),(4,1176)] from ⟨rfl,rfl⟩)))
  exact h.2
theorem lo_balance (a:Nat):num (loW a)+1320=33*10^(u a):=by
  have h:=ni_add a
  simp only [loW,u,num,Nat.mul_zero,Nat.add_zero,Nat.pow_add]
  -- Normalize powers and constant coefficients without evaluating the stock.
  rw [show 10^a*32=32*10^a by ac_rfl,show 10^a*10^4=10^4*10^a by ac_rfl]
  omega
theorem inner_balance (c:Nat):num (innerW c)+7887=16896*10^(2*c+7):=by
  have h:=ni_add (2*c+3)
  have hp:10^(2*c+7)=10^(2*c+3)*10^4:=by rw [show 2*c+7=2*c+3+4 by omega,Nat.pow_add]
  simp only [innerW,num,Nat.mul_zero,Nat.add_zero,hp]
  rw [show 10^(2*c+3)*16895=16895*10^(2*c+3) by ac_rfl]
  rw [show 10^(2*c+3)*10^4=10^4*10^(2*c+3) by ac_rfl]
  omega
theorem hi_balance (a:Nat):num (hiW a)+187=1177*10^(a+3):=by
  have h:=ni_add a
  simp only [hiW,num,Nat.mul_zero,Nat.add_zero,Nat.pow_add]
  rw [show 10^a*1176=1176*10^a by ac_rfl,show 10^a*10^3=10^3*10^a by ac_rfl]
  omega
theorem lo_gap_width (a b:Nat):width (loW a++[(b+3,0)])=i a b:=by
  simp [width_append,loW,width,i];omega
theorem inner_gap_width (b c:Nat):width (innerW c++[(b+2,0)])=b+2*c+14:=by
  simp [width_append,innerW,width];omega
theorem joined_value (a b c:Nat):num (joined a b c)=
    num (loW a)+10^(i a b)*num (innerW c)+10^(v a b c)*num (hiW a):=by
  unfold joined
  simp only [num_append,scale_eq,width_append,lo_gap_width,inner_gap_width]
  simp only [num,Nat.mul_zero,Nat.add_zero]
  rw [←width_append,lo_gap_width,←width_append,inner_gap_width]
  rw [show i a b+(b+2*c+14)=v a b c by unfold i v m u;omega]
theorem source_balance (a b c:Nat):
    N a b c+187*10^(v a b c)+1320+7887*10^(i a b)=
    1177*10^(m a b c)+33*10^(u a)+16896*10^(j a b c):=by
  rw [N_joined,joined_value]
  have hlo:=lo_balance a
  have hmid:=congrArg (fun n=>10^(i a b)*n) (inner_balance c)
  have hhi:=congrArg (fun n=>10^(v a b c)*n) (hi_balance a)
  simp only [Nat.mul_add] at hmid hhi
  rw [show 10^(i a b)*7887=7887*10^(i a b) by ac_rfl,
      show 10^(i a b)*(16896*10^(2*c+7))=16896*(10^(i a b)*10^(2*c+7)) by ac_rfl,
      ←Nat.pow_add,show i a b+(2*c+7)=j a b c by unfold j m i;omega] at hmid
  rw [show 10^(v a b c)*187=187*10^(v a b c) by ac_rfl,
      show 10^(v a b c)*(1177*10^(a+3))=1177*(10^(v a b c)*10^(a+3)) by ac_rfl,
      ←Nat.pow_add,show v a b c+(a+3)=m a b c by unfold v m u;omega] at hhi
  omega
theorem component (a b c:Nat):SafeComponent.Connected step Palindrome (N a b c) (10*P a b c):=by
  have h:=alias a b c
  have hroot:SafeComponent.Connected step Palindrome (N a b c) (N a b c):=
    .refl
  have hnext:SafeComponent.Connected step Palindrome (N a b c) (step (N a b c)):=
    .forward hroot (safeN a b c)
  rw [←h] at hnext
  exact .backward hnext (safeAlias a b c)

theorem full_geometry (a b c:Nat):
    10^(m a b c+3)≤N a b c ∧ N a b c<10^(m a b c+4) ∧
    10^(m a b c+3)≤10*P a b c ∧ 10*P a b c<10^(m a b c+4) ∧
    10^(m a b c+3)≤Y a b c ∧ Y a b c<10^(m a b c+4):=by
  obtain ⟨hn,ht,hy⟩:=widths a b c
  have hN:=n_full a b c
  have hT:=t_full a b c
  have hY:=s_full a b c
  unfold Full at hN hT hY
  rw [hn] at hN
  rw [ht,t_num] at hT
  rw [hy] at hY
  exact ⟨hN.2.1,hN.2.2,hT.2.1,hT.2.2,hY.2.1,hY.2.2⟩

theorem samefold (a b c:Nat)(d e:Nat→Nat)
    (hn:DecimalDigits.Canonical (N a b c) d (m a b c+4))
    (hp:DecimalDigits.Canonical (10*P a b c) e (m a b c+4)):
    ∀ i,i<m a b c+4→DecimalDigits.columnSum d (m a b c+4) i=
      DecimalDigits.columnSum e (m a b c+4) i:=
  (ReverseAddInverse.same_width_step_eq_iff_pair_sums _ _ _ _ _ hn hp).mp (alias a b c).symm

#print axioms samefold
#print axioms full_geometry
#print axioms source_balance
#print axioms widths
#print axioms P_pal
#print axioms N_step
#print axioms Y_eq
#print axioms alias
#print axioms safeN
#print axioms safeY
#print axioms safeAlias
#print axioms component

end Fusion196.ParityDefectPalOne
