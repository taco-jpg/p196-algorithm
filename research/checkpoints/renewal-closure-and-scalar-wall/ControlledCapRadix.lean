import NeutralSwitchPhysicalBridge
namespace Fusion196.ControlledCapRadix
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
set_option autoImplicit false
set_option warningAsError true

def loVal : List Nat→Nat
  |[]=>0
  |x::xs=>x+10*loVal xs
def hiVal : List Nat→Nat
  |[]=>0
  |x::xs=>x*10^xs.length+hiVal xs

def lowDigit (s:State) (x:Nat):Nat:=(x+s.low)%10
def highDigit (t:State) (x:Nat):Nat:=(x+t.high)%10

/-- Same original physical transitions, recording both emitted digit
streams before the original growth delay. -/
inductive Trace : State→State→List Nat→List Nat→List Nat→List Nat→Prop
  |nil (s:State):Trace s s [] [] [] []
  |cons {s t u:State} {x:Nat} {xs as bs ys:List Nat}:
    Transition s x t→Trace t u xs as bs ys→
    Trace s u (x::xs) (lowDigit s x::as) (highDigit t x::bs) (emit s x t.high::ys)

theorem trace_of_walk {s t:State} {xs ys:List Nat} (h:Walk s t xs ys):
    ∃as bs,Trace s t xs as bs ys:=by
  induction h with
  |nil s=>exact ⟨[],[],Trace.nil s⟩
  |cons hT hW ih=>
    obtain ⟨as,bs,h⟩:=ih
    exact ⟨_,_,Trace.cons hT h⟩

theorem lens {s t:State} {xs as bs ys:List Nat} (h:Trace s t xs as bs ys):
    as.length=xs.length∧bs.length=xs.length∧ys.length=xs.length:=by
  induction h with
  |nil=>simp
  |cons hT hW ih=>simp [ih]

theorem low_carry {s t:State} {x:Nat} (h:Transition s x t):
    x+s.low=lowDigit s x+10*t.low:=by
  have he:t.low=(x+s.low)/10:=by rw [h.2.2.2.2];rfl
  unfold lowDigit
  omega
theorem high_carry {s t:State} {x:Nat} (h:Transition s x t):
    x+t.high=highDigit t x+10*s.high:=by
  unfold highDigit
  have he:=h.2.2.2.1
  omega

theorem radix_low {s t:State} {xs as bs ys:List Nat} (h:Trace s t xs as bs ys):
    loVal xs+s.low=loVal as+10^xs.length*t.low:=by
  induction h with
  |nil=>simp [loVal]
  |@cons s t u x xs as bs ys hT hW ih=>
    have he:=low_carry hT
    simp only [loVal,List.length_cons,Nat.pow_succ]
    rw [show 10^xs.length*10*u.low=10*(10^xs.length*u.low) by ac_rfl]
    omega

theorem radix_high {s t:State} {xs as bs ys:List Nat} (h:Trace s t xs as bs ys):
    hiVal xs+t.high=hiVal bs+10^xs.length*s.high:=by
  induction h with
  |nil=>simp [hiVal]
  |@cons s t u x xs as bs ys hT hW ih=>
    have he:=congrArg (fun n=>n*10^xs.length) (high_carry hT)
    have hl:bs.length=xs.length:=(lens hW).2.1
    simp only [Nat.add_mul] at he
    rw [Nat.mul_comm t.high (10^xs.length)] at he
    simp only [hiVal,List.length_cons,hl,Nat.pow_succ]
    rw [show 10^xs.length*10*s.high=(10*s.high)*10^xs.length by ac_rfl]
    omega

theorem overflow_eq {s t:State} {x:Nat} (h:Transition s x t):t.overflow=s.overflow:=by
  rw [h.2.2.2.2];rfl

theorem flat_ledger {s t:State} {xs as bs ys:List Nat} (h:Trace s t xs as bs ys) (hf:s.overflow=0):
    loVal ys=loVal as+loVal bs∧hiVal ys=hiVal as+hiVal bs:=by
  induction h with
  |nil=>simp [loVal,hiVal]
  |@cons s t u x xs as bs ys hT hW ih=>
    have hN: t.overflow=0:=(overflow_eq hT).trans hf
    obtain ⟨hL,hH⟩:=ih hN
    obtain ⟨hla,hlb,hly⟩:=lens hW
    have hE:emit s x t.high=lowDigit s x+highDigit t x:=by simp [emit,hf,lowDigit,highDigit]
    simp only [loVal,hiVal,hE,hla,hlb,hly,Nat.add_mul]
    omega

theorem growth_delay {s t:State} {x:Nat} (h:Transition s x t) (hg:s.overflow=1):
    t.delay.toNat=highDigit t x:=by
  have he:t.delay=Int.ofNat ((x+t.high)%10):=by
    rw [h.2.2.2.2]
    simp only [nextState,hg,show ¬(1:Nat)=0 by decide,if_false]
  rw [he]
  rfl

theorem growth_ledger {s t:State} {xs as bs ys:List Nat} (h:Trace s t xs as bs ys) (hg:s.overflow=1):
    loVal ys+10^xs.length*t.delay.toNat=loVal as+10*loVal bs+s.delay.toNat ∧
    10*hiVal ys+t.delay.toNat=10*hiVal as+hiVal bs+10^xs.length*s.delay.toNat:=by
  induction h with
  |nil=>simp [loVal,hiVal]
  |@cons s t u x xs as bs ys hT hW ih=>
    have hN:t.overflow=1:=(overflow_eq hT).trans hg
    obtain ⟨hL,hH⟩:=ih hN
    obtain ⟨hla,hlb,hly⟩:=lens hW
    have hD:=growth_delay hT hg
    have hE:emit s x t.high=lowDigit s x+s.delay.toNat:=by simp [emit,hg,lowDigit]
    constructor
    · simp only [loVal,hE,List.length_cons,Nat.pow_succ]
      rw [show 10^xs.length*10*u.delay.toNat=10*(10^xs.length*u.delay.toNat) by ac_rfl]
      omega
    · simp only [hiVal,hE,hla,hlb,hly,Nat.add_mul,List.length_cons,Nat.pow_succ,Nat.mul_add]
      rw [←hD,Nat.mul_comm t.delay.toNat (10^xs.length)]
      rw [show 10^xs.length*10*s.delay.toNat=10*(s.delay.toNat*10^xs.length) by ac_rfl]
      omega

def signed (xs:List Nat):Int := Int.ofNat (loVal xs)-Int.ofNat (10^xs.length)
def highSigned (bs:List Nat) (L:Nat):Int:=Int.ofNat (loVal bs)-Int.ofNat (10^bs.length*L)
def mirror (xs:List Nat):Nat:=hiVal xs+1
def lowMirror (as:List Nat) (L:Nat):Nat:=hiVal as+(1-L)

theorem flat_values {s t:State} {xs as bs ys:List Nat} (h:Trace s t xs as bs ys)
    (hF:s.overflow=0) (hS:s.low=0) (hH:s.high=0) (hT:t.low+t.high=1):
    signed ys=signed xs+highSigned bs t.low ∧ mirror ys=lowMirror as t.low+mirror xs:=by
  have hL:=radix_low h
  have hR:=radix_high h
  obtain ⟨hA,hB⟩:=flat_ledger h hF
  obtain ⟨hla,hlb,hly⟩:=lens h
  rw [hS] at hL
  rw [hH,Nat.mul_zero] at hR
  constructor
  · unfold signed highSigned
    rw [hly,hlb,hA]
    simp only [Int.ofNat_eq_coe,Int.ofNat_add,Int.ofNat_mul]
    omega
  · unfold mirror lowMirror
    rw [hB]
    omega

theorem retreat_values {s t:State} {xs as bs ys:List Nat} (h:Trace s t xs as bs ys)
    (hF:s.overflow=0) (hS:s.low=0) (hH:s.high=1) (hT:t.low+t.high=1):
    signed (1::ys)=10*(signed xs+highSigned bs t.low)+1 ∧
    mirror (1::ys)=lowMirror as t.low+mirror xs:=by
  have hL:=radix_low h
  have hR:=radix_high h
  obtain ⟨hA,hB⟩:=flat_ledger h hF
  obtain ⟨hla,hlb,hly⟩:=lens h
  rw [hS] at hL
  rw [hH,Nat.mul_one] at hR
  constructor
  · unfold signed highSigned
    simp only [loVal,List.length_cons,hly,hlb,hA,Nat.pow_succ,Int.ofNat_eq_coe,Int.ofNat_add,Int.ofNat_mul]
    omega
  · unfold mirror lowMirror
    simp only [hiVal,Nat.one_mul,hly,hB]
    omega

theorem growth_values {s t:State} {xs as bs ys:List Nat} (h:Trace s t xs as bs ys)
    (hG:s.overflow=1) (hS:s.low=0) (hD:s.delay.toNat=s.high)
    (hT:t.low+t.high=1) (hTail:t.delay.toNat=9*t.low):
    signed ys=signed xs+10*highSigned bs t.low+Int.ofNat s.high ∧
    10*mirror ys=10*lowMirror as t.low+mirror xs:=by
  have hL:=radix_low h
  have hR:=radix_high h
  obtain ⟨hA,hB⟩:=growth_ledger h hG
  obtain ⟨hla,hlb,hly⟩:=lens h
  rw [hS] at hL
  rw [hD,hTail,show 10^xs.length*(9*t.low)=9*(10^xs.length*t.low) by ac_rfl] at hA
  rw [hD,hTail] at hB
  constructor
  · unfold signed highSigned
    rw [hly,hlb]
    simp only [Int.ofNat_eq_coe,Int.ofNat_add,Int.ofNat_mul]
    omega
  · unfold mirror lowMirror
    omega

#print axioms flat_values
#print axioms retreat_values
#print axioms growth_values
#print axioms radix_low
#print axioms radix_high
#print axioms flat_ledger
#print axioms growth_ledger
end Fusion196.ControlledCapRadix
