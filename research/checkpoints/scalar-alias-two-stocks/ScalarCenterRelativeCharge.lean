import SingletonRelay
namespace Fusion196.ScalarCenterRelativeCharge
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
set_option autoImplicit false
set_option warningAsError true
def mass : List Nat → Int
  | [] => 0
  | x::xs => Int.ofNat x+mass xs
def debt (s:State):Int:=Int.ofNat s.low-Int.ofNat s.high
def gDebt (s:State):Int:=debt s+Int.ofNat s.delay.toNat
def centerMass (c:Option Nat):Int:=Int.ofNat (c.getD 0)
def rawMass (xs:List Nat) (c:Option Nat):Int:=2*mass xs+centerMass c
def rawWidth (xs:List Nat) (c:Option Nat):Int:=2*Int.ofNat xs.length+(if c.isSome then 1 else 0)
def relMass (r:Int) (xs:List Nat) (c:Option Nat):Int:=rawMass xs c-r*rawWidth xs c
theorem clock_same (s t:State) (q:Nat) (ht:Transition s q t):t.overflow=s.overflow:=by
  have h:=congrArg State.overflow ht.2.2.2.2
  exact h
theorem flat_local (s t:State) (q:Nat) (ht:Transition s q t) (hs:s.overflow=0):
  Int.ofNat (emit s q t.high)=2*Int.ofNat q+debt s-debt t-9*(Int.ofNat t.low+Int.ofNat s.high):=by
  have hl : t.low=(q+s.low)/10:=congrArg State.low ht.2.2.2.2
  have hh : (q+t.high)/10=s.high:=ht.2.2.2.1
  have hL:(q+s.low)%10+10*t.low=q+s.low:=by rw [hl];exact Nat.mod_add_div _ _
  have hH:(q+t.high)%10+10*s.high=q+t.high:=by rw [←hh];exact Nat.mod_add_div _ _
  simp only [Int.ofNat_eq_coe,emit,hs,if_pos rfl,if_true,Int.natCast_add,debt]
  omega
theorem grow_local (s t:State) (q:Nat) (ht:Transition s q t) (hs:s.overflow=1):
  Int.ofNat (emit s q t.high)=2*Int.ofNat q+gDebt s-gDebt t-9*(Int.ofNat t.low+Int.ofNat s.high):=by
  have hl : t.low=(q+s.low)/10:=congrArg State.low ht.2.2.2.2
  have hh : (q+t.high)/10=s.high:=ht.2.2.2.1
  have hL:(q+s.low)%10+10*t.low=q+s.low:=by rw [hl];exact Nat.mod_add_div _ _
  have hH:(q+t.high)%10+10*s.high=q+t.high:=by rw [←hh];exact Nat.mod_add_div _ _
  have hd:=congrArg State.delay ht.2.2.2.2
  have hd0:t.delay=Int.ofNat ((q+t.high)%10):=by simpa [nextState,hs] using hd
  have hd1:t.delay.toNat=(q+t.high)%10:=by rw [hd0,Int.ofNat_eq_coe,Int.toNat_ofNat]
  simp only [Int.ofNat_eq_coe,emit,hs,Nat.one_ne_zero,if_false,Int.natCast_add,gDebt,debt,hd1]
  omega
theorem flat_sum {s t:State} {xs ys:List Nat} (hw:Walk s t xs ys) (hs:s.overflow=0):
  ∃k:Int,mass ys=2*mass xs+debt s-debt t+9*k:=by
  induction hw with
  | nil s=>exact ⟨0,by simp [mass]⟩
  | @cons s t u x xs ys ht hw ih=>
    have h:=flat_local s t x ht hs
    obtain ⟨k,hk⟩:=ih ((clock_same s t x ht).trans hs)
    refine ⟨k-Int.ofNat t.low-Int.ofNat s.high,?_⟩
    simp only [mass]
    omega
theorem grow_sum {s t:State} {xs ys:List Nat} (hw:Walk s t xs ys) (hs:s.overflow=1):
  ∃k:Int,mass ys=2*mass xs+gDebt s-gDebt t+9*k:=by
  induction hw with
  | nil s=>exact ⟨0,by simp [mass]⟩
  | @cons s t u x xs ys ht hw ih=>
    have h:=grow_local s t x ht hs
    obtain ⟨k,hk⟩:=ih ((clock_same s t x ht).trans hs)
    refine ⟨k-Int.ofNat t.low-Int.ofNat s.high,?_⟩
    simp only [mass]
    omega
theorem walk_clock {s t:State} {xs ys:List Nat} (hw:Walk s t xs ys):t.overflow=s.overflow:=by
  induction hw with
  | nil _=>rfl
  | cons h _ ih=>exact ih.trans (clock_same _ _ _ h)
theorem walk_length {s t:State} {xs ys:List Nat} (hw:Walk s t xs ys):ys.length=xs.length:=by
  induction hw with
  | nil _=>rfl
  | cons _ _ ih=>simp [ih]
theorem mass_append (xs ys:List Nat):mass (xs++ys)=mass xs+mass ys:=by
  induction xs with
  | nil=>simp [mass]
  | cons x xs ih=>simp only [List.cons_append,mass,ih];omega
theorem flat_terminal {s t:State} {xs ys:List Nat} (c:Option Nat) (hw:Walk s t xs ys)
  (hs:s.overflow=0) (hb:s.low=s.high) (ht:Terminal t c):
  ∃k:Int,rawMass (ys++(terminalExtra t c).toList) (terminalCenter t c)=2*rawMass xs c+18*k:=by
  have hto: t.overflow=0:=(walk_clock hw).trans hs
  have hsd:debt s=0:=by simp [debt,hb]
  obtain ⟨k,hk⟩:=flat_sum hw hs
  cases c with
  | none=>
    have hEq:t.low=t.high:=ht.2
    refine ⟨k,?_⟩
    rw [hsd] at hk
    simp [debt,hEq] at hk
    simp [terminalExtra,terminalCenter,hto,rawMass,centerMass]
    omega
  | some v=>
    have hH:(v+t.low)/10=t.high:=ht.2.2.2
    have hmod:(v+t.low)%10+10*t.high=v+t.low:=by rw [←hH];exact Nat.mod_add_div _ _
    refine ⟨k-Int.ofNat t.high,?_⟩
    rw [hsd] at hk
    simp [debt] at hk
    simp [terminalExtra,terminalCenter,hto,rawMass,centerMass]
    omega
theorem grow_terminal {s t:State} {xs ys:List Nat} (c:Option Nat) (hw:Walk s t xs ys)
  (hs:s.overflow=1) (hb:s.low=s.high) (ht:Terminal t c):
  ∃k:Int,rawMass (ys++(terminalExtra t c).toList) (terminalCenter t c)=
    2*rawMass xs c+2*Int.ofNat s.delay.toNat+18*k:=by
  have hto:t.overflow=1:=(walk_clock hw).trans hs
  have hsd:gDebt s=Int.ofNat s.delay.toNat:=by simp [gDebt,debt,hb]
  obtain ⟨k,hk⟩:=grow_sum hw hs
  rw [hsd] at hk
  simp [gDebt,debt] at hk
  cases c with
  | none=>
    have hEq:t.low=t.high:=ht.2
    refine ⟨k,?_⟩
    simp [terminalExtra,terminalCenter,hto,rawMass,centerMass]
    omega
  | some v=>
    have hH:(v+t.low)/10=t.high:=ht.2.2.2
    have hmod:(v+t.low)%10+10*t.high=v+t.low:=by rw [←hH];exact Nat.mod_add_div _ _
    refine ⟨k-Int.ofNat t.high,?_⟩
    simp [terminalExtra,terminalCenter,hto,rawMass,mass_append,mass,centerMass]
    omega
theorem flat_width {s t:State} {xs ys:List Nat} (c:Option Nat) (hw:Walk s t xs ys)
  (hs:s.overflow=0):
  rawWidth (ys++(terminalExtra t c).toList) (terminalCenter t c)=rawWidth xs c:=by
  have hto:t.overflow=0:=(walk_clock hw).trans hs
  have hLen:=walk_length hw
  cases c <;> simp [rawWidth,terminalExtra,terminalCenter,hto,hLen]
theorem grow_width {s t:State} {xs ys:List Nat} (c:Option Nat) (hw:Walk s t xs ys)
  (hs:s.overflow=1):
  rawWidth (ys++(terminalExtra t c).toList) (terminalCenter t c)=rawWidth xs c+1:=by
  have hto:t.overflow=1:=(walk_clock hw).trans hs
  have hLen:=walk_length hw
  cases c <;> simp [rawWidth,terminalExtra,terminalCenter,hto,hLen] <;> omega
theorem flat_relative {s t:State} {xs ys:List Nat} (c:Option Nat) (hw:Walk s t xs ys)
  (hs:s.overflow=0) (hb:s.low=s.high) (ht:Terminal t c) (r R p:Int)
  (hr:R=2*r-18*p):
  ∃k:Int,relMass R (ys++(terminalExtra t c).toList) (terminalCenter t c)=2*relMass r xs c+18*k:=by
  obtain ⟨k,hk⟩:=flat_terminal c hw hs hb ht
  have hW:=flat_width c hw hs
  refine ⟨k+p*rawWidth xs c,?_⟩
  unfold relMass
  rw [hk,hW,hr]
  simp only [Int.sub_mul,Int.mul_assoc,Int.mul_sub,Int.mul_add]
  omega
theorem grow_relative {s t:State} {xs ys:List Nat} (c:Option Nat) (hw:Walk s t xs ys)
  (hs:s.overflow=1) (hb:s.low=s.high) (ht:Terminal t c) (r R p:Int)
  (hr:R=2*r-18*p) (hd:R=2*Int.ofNat s.delay.toNat):
  ∃k:Int,relMass R (ys++(terminalExtra t c).toList) (terminalCenter t c)=2*relMass r xs c+18*k:=by
  obtain ⟨k,hk⟩:=grow_terminal c hw hs hb ht
  have hW:=grow_width c hw hs
  refine ⟨k+p*rawWidth xs c,?_⟩
  unfold relMass
  rw [hk,hW,Int.mul_add R (rawWidth xs c) 1,Int.mul_one]
  calc
    2*rawMass xs c+2*Int.ofNat s.delay.toNat+18*k-(R*rawWidth xs c+R)
      =2*rawMass xs c+18*k-R*rawWidth xs c:=by omega
    _=2*(rawMass xs c-r*rawWidth xs c)+18*(k+p*rawWidth xs c):=by
      rw [hr]
      simp only [Int.sub_mul,Int.mul_assoc,Int.mul_sub,Int.mul_add]
      omega
theorem gauge_local (s t:State) (q r:Nat) (ht:Transition s q t)
    (hs:s.overflow=1) (hl:s.low≤1) (hr1:1≤r) (hr8:r≤8)
    (hq:q=r∨q=r+9)
    (hd:Int.ofNat s.delay.toNat+Int.ofNat s.low-Int.ofNat s.high=Int.ofNat r):
    emit s q t.high=2*r ∧ t.low≤1 ∧
    Int.ofNat t.delay.toNat+Int.ofNat t.low-Int.ofNat t.high=Int.ofNat r:=by
  have hL:t.low=(q+s.low)/10:=congrArg State.low ht.2.2.2.2
  have hH:(q+t.high)/10=s.high:=ht.2.2.2.1
  have hb:t.high≤1:=ht.2.2.1
  have hdt:=congrArg State.delay ht.2.2.2.2
  have hdt0:t.delay=Int.ofNat ((q+t.high)%10):=by simpa [nextState,hs] using hdt
  have hdt1:t.delay.toNat=(q+t.high)%10:=by rw [hdt0,Int.ofNat_eq_coe,Int.toNat_ofNat]
  have eqL:(q+s.low)%10+10*t.low=q+s.low:=by rw [hL];exact Nat.mod_add_div _ _
  have eqH:(q+t.high)%10+10*s.high=q+t.high:=by rw [←hH];exact Nat.mod_add_div _ _
  have he:t.low=s.high:=by
    rcases hq with hq|hq <;> omega
  have hBound:t.low≤1:=by omega
  refine ⟨?_,hBound,?_⟩
  · simp only [emit,hs,Nat.one_ne_zero,if_false]
    simp only [Int.ofNat_eq_coe] at *
    rcases hq with hq|hq <;> omega
  · rw [hdt1]
    simp only [Int.ofNat_eq_coe] at *
    rcases hq with hq|hq <;> omega
theorem gauge_walk {s t:State} {xs ys:List Nat} (hw:Walk s t xs ys)
    (hs:s.overflow=1) (hl:s.low≤1) (r:Nat) (hr1:1≤r) (hr8:r≤8)
    (hq:∀ q:Nat,q∈xs→q=r∨q=r+9)
    (hd:Int.ofNat s.delay.toNat+Int.ofNat s.low-Int.ofNat s.high=Int.ofNat r):
    (∀ y:Nat,y∈ys→y=2*r) ∧ t.low≤1 ∧
    Int.ofNat t.delay.toNat+Int.ofNat t.low-Int.ofNat t.high=Int.ofNat r:=by
  induction hw with
  | nil _=>
    exact ⟨by simp,hl,hd⟩
  | @cons s t u x xs ys ht hw ih=>
    obtain ⟨he,hlt,hdt⟩:=gauge_local s t x r ht hs hl hr1 hr8 (hq x (List.mem_cons_self ..)) hd
    obtain ⟨hg,hlu,hdu⟩:=ih ((clock_same s t x ht).trans hs) hlt (fun q hm=>hq q (List.mem_cons_of_mem _ hm)) hdt
    refine ⟨?_,hlu,hdu⟩
    intro y hy
    rcases List.mem_cons.mp hy with hy|hy
    · exact hy.trans he
    · exact hg y hy
theorem gauge_even_terminal (t:State) (r:Nat) (hg:t.overflow=1) (ht:Terminal t none)
    (hd:Int.ofNat t.delay.toNat+Int.ofNat t.low-Int.ofNat t.high=Int.ofNat r):
    terminalExtra t none=none∧terminalCenter t none=some (2*r):=by
  have hEq:t.low=t.high:=ht.2
  have hd0:t.delay.toNat=r:=by
    simp only [Int.ofNat_eq_coe] at *
    omega
  simp [terminalExtra,terminalCenter,hg,hd0]
theorem gauge_odd_terminal (t:State) (r v:Nat) (hg:t.overflow=1) (ht:Terminal t (some v))
    (hd:Int.ofNat t.delay.toNat+Int.ofNat t.low-Int.ofNat t.high=Int.ofNat r)
    (hr1:1≤r) (hr8:r≤8) (hl:t.low≤1) (hq:v=r∨v=r+9):
    terminalExtra t (some v)=some (2*r)∧terminalCenter t (some v)=none:=by
  have hh:(v+t.low)/10=t.high:=ht.2.2.2
  have hm:(v+t.low)%10+10*t.high=v+t.low:=by rw [←hh];exact Nat.mod_add_div _ _
  simp [terminalExtra,terminalCenter,hg]
  simp only [Int.ofNat_eq_coe] at *
  rcases hq with hq|hq <;> omega
theorem mass_replicate (v q:Nat):mass (List.replicate v q)=Int.ofNat v*Int.ofNat q:=by
  induction v with
  | zero=>simp [mass]
  | succ v ih=>simp [List.replicate_succ,mass,ih,Int.add_mul,Int.ofNat_eq_coe,Int.natCast_succ];omega
theorem initial_relative (v:Nat):
    relMass 4 ([1,17]++List.replicate v 14) (some 14)=30+20*Int.ofNat v:=by
  simp [relMass,rawMass,rawWidth,centerMass,mass_append,mass_replicate,mass,Int.ofNat_eq_coe]
  omega
theorem initial_zero_requires (v:Nat)
    (h:relMass 4 ([1,17]++List.replicate v 14) (some 14)%18=0):v%9=3:=by
  rw [initial_relative] at h
  simp only [Int.ofNat_eq_coe] at h
  omega
#print axioms gauge_walk
#print axioms gauge_even_terminal
#print axioms gauge_odd_terminal
#print axioms initial_zero_requires
#print axioms flat_relative
#print axioms grow_relative
end Fusion196.ScalarCenterRelativeCharge
