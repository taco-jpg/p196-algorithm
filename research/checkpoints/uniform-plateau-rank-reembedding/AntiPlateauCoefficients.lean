import AntiPlateauQuotient
import AlignedPulseFiveClocks
namespace Fusion196.AntiPlateauCoefficients
open Lychrel196 DecimalDigits
open Fusion196.AntiPlateauLayout (N t L start mirror Slot slots)
open Fusion196.AntiPlateauQuotient
open Fusion196.AlignedPulseStock (flat)
open Fusion196.SmallSignedBlock (V V_add V_congr)
open Fusion196.AlignedPulseFiveClocks (V_zero V_mul)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def indicator (a b i : Nat) : Int := if a≤i ∧ i<b then 1 else 0

theorem V_indicator (T a b m : Nat) (hab:a≤b) (hbm:b≤m+1) :
    V T (indicator a b) m=intervalValue T a b := by
  induction m generalizing a b with
  | zero =>
    have hb:b=0 ∨ b=1:=by omega
    rcases hb with hb|hb
    · have ha:a=0:=by omega
      subst a;subst b
      simp [V,indicator,intervalValue,series,Int.pow_zero]
    · subst b
      rcases (show a=0 ∨ a=1 by omega) with ha|ha
      · subst a; simp [V,indicator,intervalValue,series,Int.pow_zero]
      · subst a;simp [V,indicator,intervalValue,series]
  | succ m ih =>
    by_cases he:a=b
    · subst a
      have hz:indicator b b=fun _=>0:=by funext i;unfold indicator;rw [if_neg (by omega)]
      rw [hz,V_zero]
      simp [intervalValue,series]
    · have hlt:a<b:=by omega
      cases a with
      | zero =>
        have hb:0<b:=by omega
        have htail:Fusion196.SmallSignedBlock.tail (indicator 0 b)=indicator 0 (b-1):=by
          funext i
          simp only [Fusion196.SmallSignedBlock.tail,indicator,Nat.zero_le,true_and]
          have hiff:i+1<b ↔ i<b-1:=by omega
          simp only [hiff]
        simp only [V,indicator,Nat.zero_le,true_and,if_pos hb] at ⊢
        -- Re-express tail before reducing the indicator.
        change 1+(T:Int)*V T (Fusion196.SmallSignedBlock.tail (indicator 0 b)) m=_
        rw [htail,ih 0 (b-1) (by omega) (by omega)]
        unfold intervalValue
        simp only [Nat.sub_zero,Int.pow_zero,Int.one_mul]
        calc 1+(T:Int)*series T (b-1)=series T ((b-1)+1):=rfl
             _=series T b:=congrArg (series T) (by omega)
      | succ a =>
        have htail:Fusion196.SmallSignedBlock.tail (indicator (a+1) b)=indicator a (b-1):=by
          funext i
          simp only [Fusion196.SmallSignedBlock.tail,indicator,show a+1≤i+1 ↔ a≤i by omega,
            show i+1<b ↔ i<b-1 by omega]
        simp only [V]
        rw [show indicator (a+1) b 0=0 by unfold indicator;rw [if_neg (by omega)],
          Int.zero_add,htail,ih a (b-1) (by omega) (by omega)]
        unfold intervalValue
        rw [show b-1-a=b-(a+1) by omega,Int.pow_succ]
        ac_rfl

structure Term where
  a : Nat
  b : Nat
  c : Int

def termVal (T : Nat) (x : Term) := x.c*intervalValue T x.a x.b
def termCoef (x : Term) (i : Nat) := x.c*indicator x.a x.b i
def termsVal (T : Nat) : List Term→Int
  | []=>0
  | x::xs=>termVal T x+termsVal T xs
def termsCoef : List Term→Nat→Int
  | [],_=>0
  | x::xs,i=>termCoef x i+termsCoef xs i

theorem terms_append_val (T : Nat) (a b : List Term) :
    termsVal T (a++b)=termsVal T a+termsVal T b := by
  induction a with
  | nil=>simp [termsVal]
  | cons x xs ih =>simp only [List.cons_append,termsVal,ih];omega

theorem terms_append_coef (a b : List Term) (i : Nat) :
    termsCoef (a++b) i=termsCoef a i+termsCoef b i := by
  induction a with
  | nil=>simp [termsCoef]
  | cons x xs ih =>simp only [List.cons_append,termsCoef,ih];omega

theorem V_terms (T : Nat) (xs : List Term) (m : Nat)
    (h:∀ x,x∈xs→x.a≤x.b ∧ x.b≤m+1) :
    V T (termsCoef xs) m=termsVal T xs := by
  induction xs with
  | nil => exact V_zero T m
  | cons x xs ih =>
    have hx:=h x (by simp)
    change V T (fun i=>termCoef x i+termsCoef xs i) m=termVal T x+termsVal T xs
    rw [V_add,ih (fun y hy=>h y (by simp [hy]))]
    unfold termCoef termVal
    rw [V_mul,V_indicator T x.a x.b m hx.1 hx.2]

def oneTerm (i : Nat) (c : Int) : Term := ⟨i,i+1,c⟩
def shellTerms (r : Nat) (x y : Slot) : List Term :=
  [⟨start r x,mirror r y,-9⟩,⟨start r y,mirror r x,9⟩,
    oneTerm (start r x) 54,oneTerm (mirror r y) (-54),
    oneTerm (start r y) 46,oneTerm (mirror r x) (-46)]
def allShellTerms (r : Nat) (xs : List (Slot×Slot)) : List Term :=
  xs.flatMap (fun z=>shellTerms r z.1 z.2)

theorem one_value (T i : Nat) (c : Int) :
    termVal T (oneTerm i c)=c*(T:Int)^i := by
  unfold termVal oneTerm intervalValue
  rw [show i+1-i=1 by omega]
  simp [series]

theorem shell_terms_val (r : Nat) (x y : Slot) :
    termsVal (T r) (shellTerms r x y)=shellValue r x y := by
  simp only [shellTerms,termsVal,shellValue,termVal,one_value]
  -- Single-spike valuation follows directly from interval length one.
  simp only [oneTerm,intervalValue,show ∀ i:Nat,i+1-i=1 by omega,series,Int.mul_zero,Int.add_zero,Int.mul_one,
    Int.mul_sub,Int.neg_mul]
  omega

theorem all_shell_terms_val (r : Nat) (xs : List (Slot×Slot)) :
    termsVal (T r) (allShellTerms r xs)=shellSum r xs := by
  induction xs with
  | nil=>rfl
  | cons z zs ih =>
    rcases z with ⟨x,y⟩
    unfold allShellTerms
    simp only [List.flatMap_cons,terms_append_val,shell_terms_val,shellSum]
    exact congrArg (shellValue r x y + ·) ih

def markerTerms (r l : Nat) : List Term :=
  [⟨0,l*r,if l%2=0 then 20 else -2⟩,
    ⟨0,l*r-1,if l%2=0 then 210 else -210⟩]
def markerPairs (r : Nat) : Nat→List Term
  | 0=>[]
  | n+1=>markerPairs r n++(markerTerms r (2*n+1)++markerTerms r (2*n+2))
def oldTerms (r : Nat) := [⟨0,N r,12⟩]++(markerPairs r 11++markerTerms r 23)
def allTerms (r : Nat) := oldTerms r++allShellTerms r shellPairs
def quotientTape (r i : Nat) := termsCoef (allTerms r) i

def X (r : Nat) := (T r)^r
def U (r : Nat) := (T r)^(r-1)

theorem marker_balance (r l : Nat) :
    ((T r:Int)-1)*termsVal (T r) (markerTerms r l)=
      (if l%2=0 then 20 else -2)*((T r:Int)^(l*r)-1)+
      (if l%2=0 then 210 else -210)*((T r:Int)^(l*r-1)-1) := by
  simp only [markerTerms,termsVal,termVal,Int.add_zero,Int.mul_add]
  rw [show ((T r:Int)-1)*((if l%2=0 then 20 else -2)*intervalValue (T r) 0 (l*r))=
    (if l%2=0 then 20 else -2)*(((T r:Int)-1)*intervalValue (T r) 0 (l*r)) by ac_rfl,
    show ((T r:Int)-1)*((if l%2=0 then 210 else -210)*intervalValue (T r) 0 (l*r-1))=
    (if l%2=0 then 210 else -210)*(((T r:Int)-1)*intervalValue (T r) 0 (l*r-1)) by ac_rfl,
    interval_balance _ _ _ (by omega),interval_balance _ _ _ (by omega)]
  simp [Int.pow_zero]

theorem marker_powers (r n : Nat) (hr:0<r) :
    (T r:Int)^((n+1)*r-1)=(U r:Nat)*(X r:Nat)^n ∧
    (T r:Int)^((n+1)*r)=(T r:Int)*(U r:Nat)*(X r:Nat)^n := by
  have he:(n+1)*r-1=(r-1)+r*n:=by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm n r];omega
  have hp:T r^((n+1)*r-1)=U r*(X r)^n:=by
    rw [he,Nat.pow_add,Nat.pow_mul]
    rfl
  have hp1:(T r:Int)^((n+1)*r-1)=(U r:Nat)*(X r:Nat)^n:=by exact_mod_cast hp
  refine ⟨hp1,?_⟩
  have hh:0<(n+1)*r:=Nat.mul_pos (by omega) hr
  calc
    _=(T r:Int)^(((n+1)*r-1)+1):=congrArg (fun z:Nat=>(T r:Int)^z) (by omega)
    _=(T r:Int)^((n+1)*r-1)*(T r:Int):=Int.pow_succ _ _
    _=_:=by rw [hp1];ac_rfl

theorem odd_balance (r n : Nat) (hr:0<r) :
    ((T r:Int)-1)*termsVal (T r) (markerTerms r (2*n+1))=
      -(2*(T r:Int)+210)*(U r:Nat)*(X r:Nat)^(2*n)+212 := by
  rw [marker_balance,if_neg (by omega:¬(2*n+1)%2=0),if_neg (by omega:¬(2*n+1)%2=0),
    (marker_powers r (2*n) hr).1,(marker_powers r (2*n) hr).2]
  simp only [Int.neg_mul,Int.mul_sub,Int.mul_one,Int.neg_add,Int.add_mul,Int.mul_assoc]
  omega

theorem even_balance (r n : Nat) (hr:0<r) :
    ((T r:Int)-1)*termsVal (T r) (markerTerms r (2*n+2))=
      (20*(T r:Int)+210)*(U r:Nat)*(X r:Nat)^(2*n+1)-230 := by
  rw [marker_balance,if_pos (by omega:(2*n+2)%2=0),if_pos (by omega:(2*n+2)%2=0),
    show 2*n+2=(2*n+1)+1 by omega,
    (marker_powers r (2*n+1) hr).1,(marker_powers r (2*n+1) hr).2]
  simp only [Int.mul_sub,Int.mul_one,Int.add_mul,Int.mul_assoc]
  omega

def G (r : Nat) : Int :=
  ((20*(T r:Int)+210)*(X r:Int)-(2*(T r:Int)+210))*(U r:Int)

theorem marker_pairs_balance (r n : Nat) (hr:0<r) :
    ((T r:Int)-1)*termsVal (T r) (markerPairs r n)=
      G r*(AlignedPulseRank.geo (X r) n:Nat)-18*(n:Nat) := by
  induction n with
  | zero=>simp [markerPairs,termsVal,AlignedPulseRank.geo]
  | succ n ih =>
    rw [markerPairs,terms_append_val,terms_append_val,Int.mul_add,Int.mul_add,
      ih,odd_balance r n hr,even_balance r n hr,AlignedPulseRank.geo_snoc]
    simp only [Int.natCast_add,Int.natCast_pow,Int.mul_add,Int.pow_succ]
    have hh:-(2*(T r:Int)+210)*(U r:Nat)*(X r:Nat)^(2*n)+
      (20*(T r:Int)+210)*(U r:Nat)*((X r:Int)^(2*n)*(X r:Int))=
      G r*(X r:Int)^(2*n):=by
      unfold G
      simp only [Int.sub_mul,Int.neg_mul]
      rw [show (20*(T r:Int)+210)*(U r:Int)*((X r:Int)^(2*n)*(X r:Int))=
        (20*(T r:Int)+210)*(X r:Int)*(U r:Int)*(X r:Int)^(2*n) by ac_rfl]
      omega
    omega

theorem old_balance_generic (r n : Nat) (hr:44≤r) :
    ((T r:Int)-1)*termsVal (T r)
      ([⟨0,(2*n+2)*r,12⟩]++(markerPairs r n++markerTerms r (2*n+1)))=
      12*(X r:Int)^(2*n+2)+(200-18*(n:Nat))+
      (20*(T r:Int)+210)*(U r:Nat)*(X r:Nat)*(AlignedPulseRank.geo (X r) n:Nat)-
      (2*(T r:Int)+210)*(U r:Nat)*(AlignedPulseRank.geo (X r) (n+1):Nat) := by
  rw [terms_append_val,terms_append_val,Int.mul_add,Int.mul_add,
    marker_pairs_balance r n (by omega),odd_balance r n (by omega)]
  simp only [termsVal,termVal,Int.add_zero]
  rw [show ((T r:Int)-1)*(12*intervalValue (T r) 0 ((2*n+2)*r))=
    12*(((T r:Int)-1)*intervalValue (T r) 0 ((2*n+2)*r)) by ac_rfl,
    interval_balance _ _ _ (by omega)]
  have hpow:T r^((2*n+2)*r)=(X r)^(2*n+2):=by unfold X;rw [Nat.mul_comm (2*n+2) r,Nat.pow_mul]
  have hpowI:(T r:Int)^((2*n+2)*r)=(X r:Int)^(2*n+2):=by exact_mod_cast hpow
  rw [hpowI,Int.pow_zero]
  have hg:((AlignedPulseRank.geo (X r) (n+1)):Int)=
      (AlignedPulseRank.geo (X r) n:Nat)+(X r:Int)^(2*n):=by
    exact_mod_cast (AlignedPulseRank.geo_snoc (X r) n)
  rw [hg]
  unfold G
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.neg_mul,Int.mul_one]
  rw [show 20*(T r:Int)*(X r:Int)*(U r:Int)*(AlignedPulseRank.geo (X r) n:Nat)=
    20*(T r:Int)*(U r:Int)*(X r:Int)*(AlignedPulseRank.geo (X r) n:Nat) by ac_rfl,
    show 210*(X r:Int)*(U r:Int)*(AlignedPulseRank.geo (X r) n:Nat)=
    210*(U r:Int)*(X r:Int)*(AlignedPulseRank.geo (X r) n:Nat) by ac_rfl]
  omega

theorem old_balance_closed (r : Nat) (hr:44≤r) :
    ((T r:Int)-1)*termsVal (T r) (oldTerms r)=
      12*(X r:Int)^24+2+
      (20*(T r:Int)+210)*(U r:Nat)*(X r:Nat)*(AlignedPulseRank.geo (X r) 11:Nat)-
      (2*(T r:Int)+210)*(U r:Nat)*(AlignedPulseRank.geo (X r) 12:Nat) :=
  old_balance_generic r 11 hr

private theorem old_linear (y a b z : Int) (h:y+11*a=132*z+22+11*b) :
    y=11*(12*z+2+b-a) := by omega

theorem old_exact (r : Nat) (hr:44≤r) :
    (AlignedPulseRank.Yalias r:Int)=
      11*((T r:Int)-1)*termsVal (T r) (oldTerms r) := by
  have h:=old_balance_closed r hr
  have hX:AlignedPulseRank.X r=X r:=by rw [AlignedPulseRank.X_new,←T_eq];rfl
  have hZ:AlignedPulseRank.Z r=10*U r:=by rw [AlignedPulseRank.Z_new r (by omega),←T_eq];rfl
  obtain ⟨⟨ha,haH⟩,⟨hb,hbH⟩⟩:=AlignedPulseRank.a_bounds r (by omega)
  have hbal:=AlignedPulseRank.num_balance r _ _ (by omega)
    (Nat.lt_of_lt_of_le haH (AlignedPulseRank.H_le_X r (by omega))) hb
  change AlignedPulseRank.Yalias r+AlignedPulseRank.aneg r*AlignedPulseRank.O r=
      132*AlignedPulseRank.Tbig r+22+AlignedPulseRank.apos r*AlignedPulseRank.E r at hbal
  have haR:AlignedPulseRank.aneg r*AlignedPulseRank.Z r=11*((2*T r+210)*U r):=by
    rw [hZ,T_eq]
    unfold AlignedPulseRank.aneg AlignedPulseRank.Rp
    simp only [Nat.mul_add,Nat.add_mul]
    rw [show 22*AlignedPulseRank.R r*(10*U r)=11*(2*(10*AlignedPulseRank.R r)*U r) by ac_rfl,
      show 231*(10*U r)=11*(210*U r) by
        rw [←Nat.mul_assoc,show 231*10=11*210 by decide,Nat.mul_assoc]]
    try simp [Nat.mul_add,Nat.mul_assoc]
  have hbR:AlignedPulseRank.apos r*AlignedPulseRank.Z r=11*((20*T r+210)*U r):=by
    rw [hZ,T_eq]
    unfold AlignedPulseRank.apos AlignedPulseRank.Rp
    simp only [Nat.mul_add,Nat.add_mul]
    rw [show 220*AlignedPulseRank.R r*(10*U r)=11*(20*(10*AlignedPulseRank.R r)*U r) by ac_rfl,
      show 231*(10*U r)=11*(210*U r) by
        rw [←Nat.mul_assoc,show 231*10=11*210 by decide,Nat.mul_assoc]]
    try simp [Nat.mul_add,Nat.mul_assoc]
  have hA:AlignedPulseRank.aneg r*AlignedPulseRank.O r=
      11*((2*T r+210)*U r*AlignedPulseRank.geo (X r) 12):=by
    unfold AlignedPulseRank.O
    rw [←Nat.mul_assoc,haR,hX,Nat.mul_assoc]
  have hB:AlignedPulseRank.apos r*AlignedPulseRank.E r=
      11*((20*T r+210)*U r*X r*AlignedPulseRank.geo (X r) 11):=by
    unfold AlignedPulseRank.E
    rw [←Nat.mul_assoc,←Nat.mul_assoc,hbR,hX]
    simp only [Nat.mul_assoc]
  rw [hA,hB,show AlignedPulseRank.Tbig r=X r^24 by unfold AlignedPulseRank.Tbig;rw [hX]] at hbal
  have hi:=congrArg (fun z:Nat=>(z:Int)) hbal
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at hi
  have hv:=old_linear _ _ _ _ hi
  calc
    (AlignedPulseRank.Yalias r:Int)=11*(12*(X r:Int)^24+2+
      (20*(T r:Int)+210)*(U r:Nat)*(X r:Nat)*(AlignedPulseRank.geo (X r) 11:Nat)-
      (2*(T r:Int)+210)*(U r:Nat)*(AlignedPulseRank.geo (X r) 12:Nat)):=hv
    _=11*(((T r:Int)-1)*termsVal (T r) (oldTerms r)):=congrArg (fun z:Int=>11*z) h.symm
    _=_:=by rw [Int.mul_assoc]

theorem marker_terms_bounds (r l : Nat) (hl:l≤24) :
    ∀ x,x∈markerTerms r l→x.a≤x.b ∧ x.b≤N r := by
  intro x hx
  have h:=Nat.mul_le_mul_right r hl
  unfold markerTerms at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl <;> unfold N <;> simp <;> omega

theorem marker_pairs_bounds (r n : Nat) (hn:2*n≤24) :
    ∀ x,x∈markerPairs r n→x.a≤x.b ∧ x.b≤N r := by
  induction n with
  | zero=>intro x hx;simp [markerPairs] at hx
  | succ n ih =>
    intro x hx
    simp only [markerPairs,List.mem_append] at hx
    rcases hx with hx|hx|hx
    · exact ih (by omega) x hx
    · exact marker_terms_bounds r (2*n+1) (by omega) x hx
    · exact marker_terms_bounds r (2*n+2) (by omega) x hx

theorem old_terms_bounds (r : Nat) :
    ∀ x,x∈oldTerms r→x.a≤x.b ∧ x.b≤N r := by
  intro x hx
  simp only [oldTerms,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|hx|hx
  · simp
  · exact marker_pairs_bounds r 11 (by decide) x hx
  · exact marker_terms_bounds r 23 (by decide) x hx

theorem shell_terms_bounds (r : Nat) (x y : Slot) (hr:44≤r) (hm:(x,y)∈shellPairs) :
    ∀ z,z∈shellTerms r x y→z.a≤z.b ∧ z.b≤N r := by
  have hxy:=pair_members x y hm
  have ho:=pair_order r x y hr hm
  have h1:=Fusion196.AntiPlateauLayout.start_lt r x hr hxy.1
  have h2:=Fusion196.AntiPlateauLayout.start_lt r y hr hxy.2
  have hm1:mirror r x<N r:=by unfold mirror;omega
  have hm2:mirror r y<N r:=by unfold mirror;omega
  intro z hz
  unfold shellTerms at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [oneTerm] <;> omega

theorem all_terms_bounds (r : Nat) (hr:44≤r) :
    ∀ x,x∈allTerms r→x.a≤x.b ∧ x.b≤N r := by
  intro x hx
  simp only [allTerms,List.mem_append] at hx
  rcases hx with hx|hx
  · exact old_terms_bounds r x hx
  · unfold allShellTerms at hx
    obtain ⟨z,hz,hx⟩:=List.mem_flatMap.mp hx
    exact shell_terms_bounds r z.1 z.2 hr hz x hx

theorem signed_flat (r : Nat) (hr:44≤r) :
    (flat r:Int)=11*((T r:Int)-1)*V (T r) (quotientTape r) (N r-1) := by
  have hN:0<N r:=by unfold N;omega
  have hv:=V_terms (T r) (allTerms r) (N r-1)
    (fun x hx=>by have h:=all_terms_bounds r hr x hx;omega)
  unfold quotientTape
  rw [hv,allTerms,terms_append_val,all_shell_terms_val]
  have hf:=flat_diff r hr
  rw [old_exact r hr] at hf
  rw [hf,Int.mul_add]

def gapMarker (l g : Nat) : Int :=
  if g<l then (if l%2=0 then 230 else -212) else 0
def gapPairs (g : Nat) : Nat→Int
  | 0=>0
  | n+1=>gapPairs g n+gapMarker (2*n+1) g+gapMarker (2*n+2) g
def oldGap (g : Nat) : Int :=12+gapPairs g 11+gapMarker 23 g

def Interior (r g i : Nat) : Prop := g*r+42≤i ∧ i+42≤(g+1)*r

theorem marker_interior (r l g i : Nat) (hi:Interior r g i) :
    termsCoef (markerTerms r l) i=gapMarker l g := by
  unfold Interior at hi
  by_cases h:g<l
  · have hm:=Nat.mul_le_mul_right r (show g+1≤l by omega)
    have h1:i<l*r:=by omega
    have h2:i<l*r-1:=by omega
    simp [markerTerms,termsCoef,termCoef,indicator,gapMarker,h,h1,h2]
    split <;> decide
  · have hm:=Nat.mul_le_mul_right r (show l≤g by omega)
    have h1:¬i<l*r:=by omega
    have h2:¬i<l*r-1:=by omega
    simp [markerTerms,termsCoef,termCoef,indicator,gapMarker,h,h1,h2]

theorem marker_pairs_interior (r n g i : Nat) (hi:Interior r g i) :
    termsCoef (markerPairs r n) i=gapPairs g n := by
  induction n with
  | zero=>rfl
  | succ n ih =>
    rw [markerPairs,terms_append_coef,terms_append_coef,ih,
      marker_interior r _ g i hi,marker_interior r _ g i hi,gapPairs]
    omega

theorem old_interior (r g i : Nat) (hi:Interior r g i) (hg:g<24) :
    termsCoef (oldTerms r) i=oldGap g := by
  have hm:=Nat.mul_le_mul_right r (show g+1≤24 by omega)
  have hlt:i<N r:=by unfold Interior at hi;unfold N;omega
  rw [oldTerms,terms_append_coef,terms_append_coef,marker_pairs_interior r 11 g i hi,
    marker_interior r 23 g i hi]
  simp [termsCoef,termCoef,indicator,hlt,oldGap,Int.add_assoc]

def gapShell (x y : Slot) (g : Nat) : Int :=
  (if 2*x.gap≤g ∧ g≤23-2*y.gap then -9 else 0)+
  (if 2*y.gap≤g ∧ g≤23-2*x.gap then 9 else 0)
def gapShells (g : Nat) : List (Slot×Slot)→Int
  | []=>0
  | (x,y)::xs=>gapShell x y g+gapShells g xs

theorem start_interior (r g i : Nat) (x : Slot) (_hr:44≤r) (hi:Interior r g i)
    (hx:x∈slots) : (start r x≤i ↔ 2*x.gap≤g) ∧ i≠start r x := by
  have hxb:=Fusion196.AntiPlateauLayout.slots_bound x hx
  unfold Interior at hi
  unfold start
  by_cases h:2*x.gap≤g
  · have hm:=Nat.mul_le_mul_right r h
    exact ⟨⟨fun _=>h,fun _=>by omega⟩,by omega⟩
  · have hm:=Nat.mul_le_mul_right r (show g+1≤2*x.gap by omega)
    exact ⟨⟨fun h1=>by omega,fun h2=>by omega⟩,by omega⟩

theorem mirror_interior (r g i : Nat) (x : Slot) (hr:44≤r) (hi:Interior r g i)
    (hx:x∈slots) : (i<mirror r x ↔ g≤23-2*x.gap) ∧ i≠mirror r x := by
  have hxb:=Fusion196.AntiPlateauLayout.slots_bound x hx
  have hst:=Fusion196.AntiPlateauLayout.start_lt r x hr hx
  have hg24:(24-2*x.gap)*r=24*r-2*x.gap*r:=by rw [Nat.sub_mul]
  have hm1:=Nat.mul_le_mul_right r (show 2*x.gap≤24 by omega)
  unfold Interior at hi
  unfold start N at hst
  unfold mirror N start
  by_cases h:g≤23-2*x.gap
  · have hm:=Nat.mul_le_mul_right r (show g+1≤24-2*x.gap by omega)
    rw [hg24] at hm
    exact ⟨⟨fun _=>h,fun _=>by omega⟩,by omega⟩
  · have hm:=Nat.mul_le_mul_right r (show 24-2*x.gap≤g by omega)
    rw [hg24] at hm
    exact ⟨⟨fun h1=>by omega,fun h2=>by omega⟩,by omega⟩

theorem shell_interior (r g i : Nat) (x y : Slot) (hr:44≤r)
    (hi:Interior r g i) (hm:(x,y)∈shellPairs) :
    termsCoef (shellTerms r x y) i=gapShell x y g := by
  have hmem:=pair_members x y hm
  have h1:=start_interior r g i x hr hi hmem.1
  have h2:=start_interior r g i y hr hi hmem.2
  have h3:=mirror_interior r g i x hr hi hmem.1
  have h4:=mirror_interior r g i y hr hi hmem.2
  have he (a : Nat) (hn:i≠a) : indicator a (a+1) i=0:=by
    unfold indicator
    rw [if_neg (by omega)]
  simp only [shellTerms,termsCoef,termCoef,oneTerm,
    he _ h1.2,he _ h2.2,he _ h3.2,he _ h4.2,Int.mul_zero,Int.add_zero]
  unfold indicator gapShell
  simp only [h1.1,h2.1,h3.1,h4.1]
  split <;> split <;> simp_all

theorem shells_interior_aux (r g i : Nat) (xs : List (Slot×Slot)) (hr:44≤r)
    (hi:Interior r g i) (hm:∀ z,z∈xs→z∈shellPairs) :
    termsCoef (allShellTerms r xs) i=gapShells g xs := by
  induction xs with
  | nil=>rfl
  | cons z zs ih =>
    rcases z with ⟨x,y⟩
    change termsCoef (shellTerms r x y++allShellTerms r zs) i=_
    rw [terms_append_coef,shell_interior r g i x y hr hi (hm (x,y) (by simp)),
      ih (fun z hz=>hm z (by simp [hz]))]
    rfl

theorem gap_table : ∀ g:Fin 24, oldGap g+gapShells g shellPairs=
    if g.val%2=0 then -101 else 111 := by decide

theorem uniform_plateau (r g i : Nat) (hr:44≤r) (hg:g<24)
    (hi:Interior r g i) : quotientTape r i=if g%2=0 then -101 else 111 := by
  unfold quotientTape allTerms
  rw [terms_append_coef,old_interior r g i hi hg,
    shells_interior_aux r g i shellPairs hr hi (fun _ h=>h)]
  exact gap_table ⟨g,hg⟩

def weight : List Term→Nat
  | []=>0
  | x::xs=>x.c.natAbs+weight xs

theorem weight_append (a b : List Term) : weight (a++b)=weight a+weight b := by
  induction a with
  | nil=>simp [weight]
  | cons x xs ih=>simp only [List.cons_append,weight,ih];omega

theorem coef_abs_bound (xs : List Term) (i : Nat) :
    (termsCoef xs i).natAbs≤weight xs := by
  induction xs with
  | nil=>simp [termsCoef,weight]
  | cons x xs ih =>
    have h:=Int.natAbs_add_le (termCoef x i) (termsCoef xs i)
    have he:(termCoef x i).natAbs≤x.c.natAbs:=by
      unfold termCoef indicator
      split <;> simp [Int.natAbs_mul]
    simp only [termsCoef,weight]
    omega

theorem marker_weight_odd (r l : Nat) (h:l%2≠0) : weight (markerTerms r l)=212 := by
  simp [markerTerms,h,weight]

theorem marker_weight_even (r l : Nat) (h:l%2=0) : weight (markerTerms r l)=230 := by
  simp [markerTerms,h,weight]

theorem marker_pairs_weight (r n : Nat) : weight (markerPairs r n)=442*n := by
  induction n with
  | zero=>rfl
  | succ n ih =>
    rw [markerPairs,weight_append,weight_append,ih,
      marker_weight_odd r _ (by omega),marker_weight_even r _ (by omega)]
    omega

theorem old_weight (r : Nat) : weight (oldTerms r)=5086 := by
  rw [oldTerms,weight_append,weight_append,marker_pairs_weight,
    marker_weight_odd r 23 (by decide)]
  rfl

theorem shell_weight (r : Nat) (x y : Slot) : weight (shellTerms r x y)=218 := by rfl

theorem all_shell_weight (r : Nat) (xs : List (Slot×Slot)) :
    weight (allShellTerms r xs)=218*xs.length := by
  induction xs with
  | nil=>rfl
  | cons z zs ih =>
    rcases z with ⟨x,y⟩
    change weight (shellTerms r x y++allShellTerms r zs)=218*(zs.length+1)
    rw [weight_append,shell_weight,ih]
    omega

theorem uniform_bound (r i : Nat) : (quotientTape r i).natAbs≤12934 := by
  have h:=coef_abs_bound (allTerms r) i
  unfold allTerms at h
  rw [weight_append,old_weight,all_shell_weight] at h
  have hlen:shellPairs.length=36:=by decide
  rw [hlen] at h
  exact h

theorem nonempty_plateau (r g : Nat) (hr:84≤r) (hg:g<24) :
    quotientTape r (g*r+42)=if g%2=0 then -101 else 111 := by
  apply uniform_plateau r g (g*r+42) (by omega) hg
  unfold Interior
  rw [Nat.add_mul,Nat.one_mul]
  omega

#print axioms uniform_bound
#print axioms nonempty_plateau
#print axioms signed_flat
#print axioms uniform_plateau
#print axioms gap_table
#print axioms old_exact
#print axioms V_terms
#print axioms all_shell_terms_val
end Fusion196.AntiPlateauCoefficients
