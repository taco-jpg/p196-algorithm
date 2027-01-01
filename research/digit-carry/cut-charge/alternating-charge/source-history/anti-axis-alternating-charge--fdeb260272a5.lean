import SingletonRelay
namespace Fusion196.AntiAxisAlternatingCharge
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
set_option autoImplicit false
set_option warningAsError true
def dev : List Nat → Int
  | []=>0
  | q::qs=>Int.ofNat q-9-dev qs
def sign : List Nat → Int
  | []=>1
  | _::qs=> -sign qs
def fDebt (s:State):Int:=Int.ofNat s.low+Int.ofNat s.high-1
def gDebt (s:State):Int:=Int.ofNat s.delay.toNat+Int.ofNat s.low-Int.ofNat s.high+1
theorem clock_same (s t:State) (q:Nat) (ht:Transition s q t):t.overflow=s.overflow:=by
  have h:=congrArg State.overflow ht.2.2.2.2
  exact h
theorem flat_local (s t:State) (q:Nat) (ht:Transition s q t) (hs:s.overflow=0):
  Int.ofNat (emit s q t.high)-9-2*(Int.ofNat q-9)=fDebt s+fDebt t+11*(1-Int.ofNat t.low-Int.ofNat s.high):=by
  have hl : t.low=(q+s.low)/10:=congrArg State.low ht.2.2.2.2
  have hh : (q+t.high)/10=s.high:=ht.2.2.2.1
  have hL:(q+s.low)%10+10*t.low=q+s.low:=by rw [hl];exact Nat.mod_add_div _ _
  have hH:(q+t.high)%10+10*s.high=q+t.high:=by rw [←hh];exact Nat.mod_add_div _ _
  simp only [Int.ofNat_eq_coe,emit,hs,if_pos rfl,if_true,Int.natCast_add,fDebt]
  omega
theorem grow_local (s t:State) (q:Nat) (ht:Transition s q t) (hs:s.overflow=1):
  Int.ofNat (emit s q t.high)-9=gDebt s+gDebt t+11*(Int.ofNat s.high-Int.ofNat t.low-1):=by
  have hl : t.low=(q+s.low)/10:=congrArg State.low ht.2.2.2.2
  have hh : (q+t.high)/10=s.high:=ht.2.2.2.1
  have hL:(q+s.low)%10+10*t.low=q+s.low:=by rw [hl];exact Nat.mod_add_div _ _
  have hH:(q+t.high)%10+10*s.high=q+t.high:=by rw [←hh];exact Nat.mod_add_div _ _
  have hd:=congrArg State.delay ht.2.2.2.2
  have hd0:t.delay=Int.ofNat ((q+t.high)%10):=by simpa [nextState,hs] using hd
  have hd1:t.delay.toNat=(q+t.high)%10:=by rw [hd0,Int.ofNat_eq_coe,Int.toNat_ofNat]
  simp only [Int.ofNat_eq_coe,emit,hs,Nat.one_ne_zero,if_false,Int.natCast_add,gDebt,hd1]
  omega
theorem flat_charge {s t:State} {xs ys:List Nat} (hw:Walk s t xs ys) (hs:s.overflow=0):
  ∃ k:Int,dev ys-2*dev xs=fDebt s-sign xs*fDebt t+11*k:=by
  induction hw with
  | nil s=>exact ⟨0,by simp [dev,sign]⟩
  | @cons s t u x xs ys ht hw ih=>
    have h:=flat_local s t x ht hs
    obtain ⟨k,hk⟩:=ih ((clock_same s t x ht).trans hs)
    refine ⟨(1-Int.ofNat t.low-Int.ofNat s.high)-k,?_⟩
    simp only [dev,sign,Int.neg_mul]
    omega
theorem grow_charge {s t:State} {xs ys:List Nat} (hw:Walk s t xs ys) (hs:s.overflow=1):
  ∃ k:Int,dev ys=gDebt s-sign xs*gDebt t+11*k:=by
  induction hw with
  | nil s=>exact ⟨0,by simp [dev,sign]⟩
  | @cons s t u x xs ys ht hw ih=>
    have h:=grow_local s t x ht hs
    obtain ⟨k,hk⟩:=ih ((clock_same s t x ht).trans hs)
    refine ⟨(Int.ofNat s.high-Int.ofNat t.low-1)-k,?_⟩
    simp only [dev,sign,Int.neg_mul]
    omega
theorem flat_opp {s t:State} {xs ys:List Nat} (hw:Walk s t xs ys) (hs:s.overflow=0)
  (h0:s.low+s.high=1) (h1:t.low+t.high=1):
  ∃k:Int,dev ys=2*dev xs+11*k:=by
  obtain ⟨k,hk⟩:=flat_charge hw hs
  have a:fDebt s=0:=by simp only [fDebt,Int.ofNat_eq_coe];omega
  have b:fDebt t=0:=by simp only [fDebt,Int.ofNat_eq_coe];omega
  refine ⟨k,?_⟩
  rw [a,b,Int.mul_zero] at hk
  omega
theorem flat_nonzero {s t:State} {xs ys:List Nat} (hw:Walk s t xs ys) (hs:s.overflow=0)
  (h0:s.low+s.high=1) (h1:t.low+t.high=1) (hx:dev xs%11≠0):
  dev ys%11≠0:=by
  obtain ⟨k,hk⟩:=flat_opp hw hs h0 h1
  intro hy
  omega
theorem grow_reset {s t:State} {xs ys:List Nat} (hw:Walk s t xs ys) (hs:s.overflow=1)
  (h0:1≤gDebt s) (h1:gDebt s≤10) (h2:gDebt t=0∨gDebt t=11):
  dev ys%11≠0:=by
  obtain ⟨k,hk⟩:=grow_charge hw hs
  rcases h2 with h2|h2 <;> rw [h2] at hk
  · intro hz
    omega
  · intro hz
    omega
theorem strict_opp_cut (a s:State) (q:Nat) (ht:Transition a q s) (hg:a.overflow=1)
  (ha:a.low≤1) (hq:q≠9) (ho:s.low+s.high=1):
  1≤gDebt s∧gDebt s≤10:=by
  have hl : s.low=(q+a.low)/10:=congrArg State.low ht.2.2.2.2
  have hd:=congrArg State.delay ht.2.2.2.2
  have hd0:s.delay=Int.ofNat ((q+s.high)%10):=by simpa [nextState,hg] using hd
  have hd1:s.delay.toNat=(q+s.high)%10:=by rw [hd0,Int.ofNat_eq_coe,Int.toNat_ofNat]
  have hb:q≤18:=ht.1
  by_cases h:q<9
  · have sl:s.low=0:=by omega
    have sh:s.high=1:=by omega
    have hd2:s.delay.toNat=q+1:=by rw [sh] at hd1;omega
    simp only [gDebt,sl,sh,hd2,Int.ofNat_eq_coe]
    omega
  · have sl:s.low=1:=by omega
    have sh:s.high=0:=by omega
    have hd2:s.delay.toNat=q-10:=by rw [sh] at hd1;omega
    simp only [gDebt,sl,sh,hd2,Int.ofNat_eq_coe]
    omega
theorem nine_opp_cut (a s:State) (ht:Transition a 9 s) (hg:a.overflow=1)
  (ho:s.low+s.high=1):
  gDebt s=0∨gDebt s=11:=by
  have hd:=congrArg State.delay ht.2.2.2.2
  have hd0:s.delay=Int.ofNat ((9+s.high)%10):=by simpa [nextState,hg] using hd
  have hd1:s.delay.toNat=(9+s.high)%10:=by rw [hd0,Int.ofNat_eq_coe,Int.toNat_ofNat]
  simp only [gDebt,hd1,Int.ofNat_eq_coe]
  omega
theorem deviation_witness (xs:List Nat) (h:dev xs%11≠0):∃q:Nat,q∈xs∧q≠9:=by
  induction xs with
  | nil=>simp [dev] at h
  | cons x xs ih=>
    by_cases hx:x=9
    · have h':dev xs%11≠0:=by simp only [dev,hx,Int.ofNat_eq_coe] at h;omega
      obtain ⟨q,hq,hn⟩:=ih h'
      exact ⟨q,List.mem_cons_of_mem _ hq,hn⟩
    · exact ⟨x,by simp,hx⟩
#print axioms flat_local
#print axioms grow_local
#print axioms flat_charge
#print axioms grow_charge
#print axioms flat_opp
#print axioms flat_nonzero
#print axioms grow_reset
#print axioms strict_opp_cut
#print axioms nine_opp_cut
#print axioms deviation_witness
end Fusion196.AntiAxisAlternatingCharge
