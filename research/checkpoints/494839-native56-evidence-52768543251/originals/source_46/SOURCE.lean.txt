import P196.W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenIncomingAlgebra

namespace W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenElevenClosed
open Terminal76Boundary Terminal57FiveFourteenNineClosed
open Terminal57FiveSeventeenSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def P55 (w d : Nat) : Nat := w%10+(w+d)%10
def Q56 (u e : Nat) : Nat := (u+1)%10+(17+(u+e)/10)%10
def R57 (q a : Nat) : Nat := q%10+(q+a)%10
def S58 (r b : Nat) : Nat := (r+1)%10+(15+(r+b)/10)%10
def T59 (s c : Nat) : Nat := (s+1)%10+(s+c)%10
def X60 (t d : Nat) : Nat := t%10+(6+(t+d)/10)%10
def U61 (y e : Nat) : Nat := (y+1)%10+(y+e)%10
def V62 (u f : Nat) : Nat := u%10+(3+(u+f)/10)%10

theorem image55 (w d : Nat) :
    (step 55 [7,6,7,14,13,9,8,w] d).getD 7 0=P55 w d := by
  rfl

theorem image56 (u e : Nat) :
    ((step 56 [14,12,15,9,7,9,17,u] e).take 7).getD 6 0=Q56 u e := by
  rfl

theorem image57 (q a : Nat) :
    (step 57 [8,9,5,17,17,7,q] a).getD 6 0=R57 q a := by
  rfl

theorem image58 (r b : Nat) :
    (step 58 [16,18,11,15,15,15,r] b).getD 6 0=S58 r b := by
  rfl

theorem image59 (s c : Nat) :
    (step 59 [15,16,11,8,12,12,s] c).getD 6 0=T59 s c := by
  rfl

theorem image60 (t d : Nat) :
    ((step 60 [11,14,3,18,5,6,t] d).take 6).getD 5 0=X60 t d := by
  rfl

theorem image61 (y e : Nat) :
    (step 61 [7,8,12,14,11,y] e).getD 5 0=U61 y e := by
  rfl

theorem image62 (u f : Nat) :
    (step 62 [15,17,5,10,3,u] f).getD 5 0=V62 u f := by
  rfl

theorem selected_eleven (x a c r : Nat)
    (old : Terminal61EightTwelveFourteenFifth.Selected x a c r)
    (hx : x=11) : a=0 ∧ c=0 := by
  simp only [Terminal61EightTwelveFourteenFifth.Selected,List.mem_cons,
    Prod.mk.injEq,List.not_mem_nil,or_false] at old
  omega

theorem row62_eleven (x : Fin 16) (a : Fin 2)
    (hx : x.val=11) (ha : a.val=0) :
    Terminal61EightTwelveFourteenFifth.row62 x a=[15,17,5,10,3] := by
  have xx : x=⟨11,by decide⟩ := Fin.ext hx
  have aa : a=(0 : Fin 2) := Fin.ext ha
  subst x
  subst a
  rfl

theorem tail_v_twelve (f : Nat) (hf : f≤1) :
    Terminal57FiveSeventeenFifthSeventeenTail.V 15 f=12 := by
  have quotient : (15+f)/10=1 := by omega
  unfold Terminal57FiveSeventeenFifthSeventeenTail.V
  rw [quotient]

theorem sixth61_upper (y e f g : Nat)
    (he : e≤1) (hf : f≤1) (hg : g≤1)
    (source : (y+e)/10=0)
    (target : (V62 (U61 y e) f+g)/10=0) : y≤7 := by
  have ysmall : y≤9 := by omega
  by_cases upper : y≤7
  · exact upper
  · have values : y=8 ∨ y=9 := by omega
    rcases values with rfl | rfl
    · have addSmall : 8+e<10 := by omega
      have sourceImage : U61 8 e=17+e := by
        unfold U61
        rw [Nat.mod_eq_of_lt addSmall]; omega
      have q : (17+e+f)/10=1 := by omega
      have rem : (17+e)%10=7+e := by omega
      have targetImage : V62 (U61 8 e) f=11+e := by
        rw [sourceImage]
        unfold V62
        rw [q,rem]; omega
      rw [targetImage] at target
      omega
    · have ez : e=0 := by omega
      subst e
      have sourceImage : U61 9 0=9 := by rfl
      have q : (9+f)/10≤1 := by omega
      have small : 3+(9+f)/10<10 := by omega
      have targetImage : V62 (U61 9 0) f=12+(9+f)/10 := by
        rw [sourceImage]
        unfold V62
        rw [Nat.mod_eq_of_lt small]; omega
      rw [targetImage] at target
      omega

theorem seven_forced (q a b c d : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (lower : 7≤q) (source : (q+a)/10=0)
    (upper : X60 (T59 (S58 (R57 q a) b) c) d≤7) :
    q=8 ∧ a=1 ∧ c=1 ∧ T59 (S58 (R57 q a) b) c=10 := by
  have qsmall : q<10 := by omega
  have qasmall : q+a<10 := by omega
  let r := R57 q a
  let s := S58 r b
  let t := T59 s c
  have req : r=2*q+a := by
    dsimp [r,R57]
    rw [Nat.mod_eq_of_lt qsmall,Nat.mod_eq_of_lt qasmall]
    omega
  have rbounds : 14≤r ∧ r≤18 := by omega
  have quotient : (r+b)/10=1 := by omega
  have remainder : (r+1)%10=r-9 := by omega
  have seq : s=r-3 := by
    dsimp [s,S58]
    rw [quotient,remainder]
    omega
  have sbounds : 11≤s ∧ s≤15 := by omega
  have first : (s+1)%10=s-9 := by omega
  have second : (s+c)%10=s+c-10 := by omega
  have teq : t=2*s+c-19 := by
    dsimp [t,T59]
    rw [first,second]
    omega
  have tbounds : 3≤t ∧ t≤12 := by omega
  have tq : (t+d)/10≤1 := by omega
  have small : 6+(t+d)/10<10 := by omega
  have xeq : X60 t d=t%10+6+(t+d)/10 := by
    unfold X60
    rw [Nat.mod_eq_of_lt small]
    omega
  change X60 t d≤7 at upper
  have tlower : 10≤t := by
    by_cases low : t<10
    · have rem : t%10=t := Nat.mod_eq_of_lt low
      rw [xeq,rem] at upper
      omega
    · omega
  have tqone : (t+d)/10=1 := by omega
  have trem : t%10=t-10 := by omega
  rw [xeq,tqone,trem] at upper
  have tten : t=10 := by omega
  exact ⟨by omega,by omega,by omega,tten⟩

theorem earlier_eight (j : Fin 3) (x p y K R eta : Nat)
    (hx : x≤18) (hp : p≤18) (hy : y≤18)
    (hK : K≤1) (hR : R≤18) (heta : eta≤1)
    (offset : (y+(y+K)/10)%10+5=9)
    (same : (R+eta)/10=K)
    (image : 8=(R+low6 j x p y)%10+(y+K)%10) :
    R=4 ∨ R=13 := by
  have L : low3 j≤1 := by
    have values := low3_bound j
    omega
  have yvalues : y=4 ∨ y=13 := by
    have qcases : (y+K)/10=0 ∨ (y+K)/10=1 := by omega
    rcases qcases with zero | one
    · have bound : y<10 := by omega
      have rem : y%10=y := Nat.mod_eq_of_lt bound
      simp only [zero,Nat.add_zero,rem] at offset
      exact Or.inl (by omega)
    · have rem : (y+1)%10=y-9 := by omega
      rw [one,rem] at offset
      exact Or.inr (by omega)
  have Kvalues : K=0 ∨ K=1 := by omega
  have c4 : (x+low3 j)/10≤1 := by omega
  have c5 : (p+(x+low3 j)/10)/10≤1 := by omega
  rcases yvalues with rfl | rfl
  · have low : low6 j x p 4=0 := by unfold low6; omega
    rcases Kvalues with rfl | rfl <;>
      simp only [low,Nat.add_zero] at image <;> omega
  · have low : low6 j x p 13=1 := by unfold low6; omega
    rcases Kvalues with rfl | rfl <;>
      simp only [low,Nat.add_zero] at image <;> omega

theorem eighth_lower (j : Fin 3) (x p y R S eta : Nat)
    (hR : R=4 ∨ R=13) (heta : eta≤1) :
    3≤(S+(R+low6 j x p y)/10)%10+(R+eta)%10 := by
  have highDigit : 3≤(R+eta)%10 := by
    rcases hR with rfl | rfl <;> omega
  omega

theorem incoming_lower (w d e : Nat) (he : e≤1) :
    7≤Q56 (P55 w d) e := by
  have first := Nat.mod_lt w (by decide : 0<10)
  have second := Nat.mod_lt (w+d) (by decide : 0<10)
  have ub : P55 w d≤18 := by unfold P55; omega
  have quotient : (P55 w d+e)/10≤1 := by omega
  have delayed : 7≤(17+(P55 w d+e)/10)%10 := by omega
  unfold Q56
  omega

theorem incoming_eight (w d e : Nat)
    (lower : 3≤w) (hd : d≤1) (he : e≤1)
    (source : (w+d)/10=0) (eight : Q56 (P55 w d) e=8) :
    w=4 ∧ d=1 ∧ P55 w d=9 ∧ e=1 := by
  have wsmall : w<10 := by omega
  have wdsmall : w+d<10 := by omega
  let u := P55 w d
  have ueq : u=2*w+d := by
    dsimp [u,P55]
    rw [Nat.mod_eq_of_lt wsmall,Nat.mod_eq_of_lt wdsmall]
    omega
  have ub : 6≤u ∧ u≤18 := by omega
  have quotient : (u+e)/10≤1 := by omega
  have highDigit : (17+(u+e)/10)%10=7+(u+e)/10 := by omega
  change Q56 u e=8 at eight
  unfold Q56 at eight
  rw [highDigit] at eight
  have unine : u=9 := by
    by_cases low : u≤8
    · have qz : (u+e)/10=0 := by omega
      have rem : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
      rw [qz,rem] at eight
      omega
    · by_cases high : 10≤u
      · have qo : (u+e)/10=1 := by omega
        have rem : (u+1)%10=u-9 := by omega
        rw [qo,rem] at eight
        omega
      · omega
  have eone : e=1 := by
    rw [unine] at eight
    omega
  exact ⟨by omega,by omega,unine,eone⟩

#print axioms image55
#print axioms image56
#print axioms image57
#print axioms image58
#print axioms image59
#print axioms image60
#print axioms image61
#print axioms image62
#print axioms selected_eleven
#print axioms row62_eleven
#print axioms tail_v_twelve
#print axioms sixth61_upper
#print axioms seven_forced
#print axioms earlier_eight
#print axioms eighth_lower
#print axioms incoming_lower
#print axioms incoming_eight
end W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenElevenClosed
