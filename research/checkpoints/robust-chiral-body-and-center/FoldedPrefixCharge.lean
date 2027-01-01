import RunCoverCertificate
namespace Fusion196.FoldedPrefixCharge
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
set_option autoImplicit false
set_option warningAsError true

def L (s:State):Int:=s.low
def H (s:State):Int:=s.high
def B (s:State):Int:=L s+H s
def C (s:State):Int:=L s-H s+s.delay
def U (s:State):Int:=L s-H s+s.delay
def Fmass (s:State):Int:=L s-H s

def mass : List Nat→Int
  | []=>0
  | x::xs=>Int.ofNat x+mass xs
def alt : List Nat→Int
  | []=>0
  | x::xs=>Int.ofNat x-alt xs
def flip (xs:List Nat)(x:Int):Int:=if xs.length%2=0 then x else -x

theorem flip_cons (q:Nat)(xs:List Nat)(x:Int):
  flip (q::xs) x = -flip xs x:=by
  unfold flip
  simp only [List.length_cons]
  split <;> split <;> omega

theorem state_low {s t:State}{q:Nat}(h:Transition s q t):
    t.low=(q+s.low)/10:=by
  have z:=congrArg State.low h.2.2.2.2
  simpa [nextState] using z

theorem state_overflow {s t:State}{q:Nat}(h:Transition s q t):
    t.overflow=s.overflow:=by
  have z:=congrArg State.overflow h.2.2.2.2
  simpa [nextState] using z

theorem state_delay {s t:State}{q:Nat}(h:Transition s q t):
    t.delay=(if s.overflow=0 then -1 else Int.ofNat ((q+t.high)%10)):=by
  have z:=congrArg State.delay h.2.2.2.2
  simpa [nextState] using z

theorem f_edge {s t:State}{q:Nat}(h:Transition s q t)(hg:s.overflow=0):
    (Int.ofNat (emit s q t.high)-2*Int.ofNat q-Fmass s+Fmass t)%3=0 ∧
    (Int.ofNat (emit s q t.high)-2*Int.ofNat q-B s-B t)%11=0:=by
  have hl:=state_low h
  have hh:=h.2.2.2.1
  simp only [emit,hg,if_true,Fmass,B,L,H]
  simp only [Int.ofNat_eq_coe,Int.natCast_add] at *
  constructor <;> omega

theorem g_edge {s t:State}{q:Nat}(h:Transition s q t)(hg:s.overflow=1)(hd:0≤s.delay):
    (Int.ofNat (emit s q t.high)-2*Int.ofNat q-U s+U t)%3=0 ∧
    (Int.ofNat (emit s q t.high)-C s-C t)%11=0:=by
  have hl:=state_low h
  have hh:=h.2.2.2.1
  have hD:=state_delay h
  simp only [hg,Nat.one_ne_zero,ite_false] at hD
  have hD':Int.ofNat s.delay.toNat=s.delay:=Int.toNat_of_nonneg hd
  simp only [emit,hg,Nat.one_ne_zero,ite_false,U,C,L,H]
  simp only [Int.ofNat_eq_coe,Int.natCast_add] at *
  constructor <;> omega

theorem f_walk {s t:State}{xs ys:List Nat}(h:Walk s t xs ys)(hg:s.overflow=0):
    (mass ys-2*mass xs-Fmass s+Fmass t)%3=0 ∧
    (alt ys-2*alt xs-B s+flip xs (B t))%11=0:=by
  induction h with
  |nil s=>simp [mass,alt,flip] <;> omega
  |cons he hw ih=>
    have he0:=f_edge he hg
    obtain ⟨hm,ha⟩:=ih (by rw [state_overflow he,hg])
    rw [flip_cons]
    simp only [mass,alt]
    simp only [Int.ofNat_eq_coe,Int.natCast_add] at *
    constructor <;> omega

theorem g_walk {s t:State}{xs ys:List Nat}(h:Walk s t xs ys)(hg:s.overflow=1)(hd:0≤s.delay):
    (mass ys-2*mass xs-U s+U t)%3=0 ∧
    (alt ys-C s+flip xs (C t))%11=0:=by
  induction h with
  |nil s=>simp [mass,alt,flip] <;> omega
  | @cons s t u x xs ys he hw ih=>
    have he0:=g_edge he hg hd
    have hd':0≤t.delay:=by
      rw [state_delay he,hg]
      simp <;> omega
    obtain ⟨hm,ha⟩:=ih (by rw [state_overflow he,hg]) hd'
    rw [flip_cons]
    simp only [mass,alt]
    simp only [Int.ofNat_eq_coe,Int.natCast_add] at *
    constructor <;> omega

theorem flat_prefix {t:State}{xs ys:List Nat}(h:Walk (initial 0) t xs ys):
    (mass ys-2*mass xs+Fmass t)%3=0 ∧
    (alt ys-2*alt xs+flip xs (B t))%11=0:=by
  have hh:=f_walk h (by decide)
  simpa [Fmass,B,L,H,initial] using hh

theorem growth_prefix {t:State}{xs ys:List Nat}(h:Walk (initial 1) t xs ys):
    (mass ys-2*mass xs+U t)%3=0 ∧
    (alt ys+flip xs (C t))%11=0:=by
  have hh:=g_walk h (by decide) (by decide)
  simpa [U,C,L,H,initial] using hh

#print axioms flat_prefix
#print axioms growth_prefix
end Fusion196.FoldedPrefixCharge
