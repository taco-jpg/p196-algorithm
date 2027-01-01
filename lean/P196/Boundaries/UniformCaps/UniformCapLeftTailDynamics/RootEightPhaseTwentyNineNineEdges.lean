import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeads

/-! Two complete prefix maps constrain the same second cell.  The phase30
bound uses its actual reverse-zero outlet, not the reverse-one outlet of
an empty source.  No independently assigned middle port is introduced. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwentyEightPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem phase29_reverse_digits_cons (a : Nat) (R : List Nat) (c : Nat) :
    (digits (a::R).reverse c).reverse=
      (a+exitCarry R.reverse c)%10::(digits R.reverse c).reverse := by
  simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]

private theorem phase30_nine_tail_word
    (R Z : List Nat) (hr : exitCarry R.reverse 0=1)
    (hmap : phase30Prefix (9::R)=6::Z) :
    Z=List.zipWith (·+·) (digits R 1++[2+exitCarry R 1])
      (0::(digits R.reverse 0).reverse) := by
  have hlo : digits (9::R) 1++[2+exitCarry (9::R) 1]=
      0::(digits R 1++[2+exitCarry R 1]) := rfl
  have hhi : (digits (9::R).reverse 0).reverse=
      0::(digits R.reverse 0).reverse := by
    simpa only [hr,Nat.reduceAdd,Nat.reduceMod] using
      phase29_reverse_digits_cons 9 R 0
  have hex : exitCarry (9::R).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hraw : phase30Prefix (9::R)=
      6::List.zipWith (·+·) (digits R 1++[2+exitCarry R 1])
        (0::(digits R.reverse 0).reverse) := by
    simp only [phase30Prefix,hlo,hhi,hex,List.zipWith_cons_cons,Nat.reduceAdd]
  exact (List.cons.inj (hraw.symm.trans hmap)).2.symm

theorem phase30_nine_tail_head_lower
    (T R Z : List Nat) (l : Nat)
    (hT : bounded T) (hR : bounded R) (hl : l≤1)
    (hc : exitCarry T.reverse 1=1)
    (hRform : R=N152CarrySeparation.NeutralRunInverse.aligned T l 1)
    (hr : exitCarry R.reverse 0=1)
    (hmap : phase30Prefix (9::R)=6::Z)
    (hs : Z.headD 0=2 ∨ Z.headD 0=3 ∨ Z.headD 0=4 ∨
      Z.headD 0=7 ∨ Z.headD 0=8) :
    T≠[] ∧ 15≤T.headD 0 := by
  have hword := phase30_nine_tail_word R Z hr hmap
  cases T with
  | nil =>
    have hRnil : R=[] := by
      simpa [N152CarrySeparation.NeutralRunInverse.aligned,digits] using hRform
    simp [hRnil,exitCarry] at hr
  | cons t C =>
    have hC : bounded C := by
      intro x hx
      exact hT x (List.mem_cons_of_mem t hx)
    let k := exitCarry C.reverse 1
    have hk : k≤1 := exit_bound C.reverse 1 (by decide)
      (by simpa [bounded] using hC)
    have htq : (t+k)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,k] using hc
    let r := (t+l)%10+(t+k)%10
    let V := N152CarrySeparation.NeutralRunInverse.aligned C ((t+l)/10) 1
    have hRf : R=r::V := by
      simpa only [aligned_cons,r,k,V] using hRform
    have hr18 : r≤18 := hR r (by rw [hRf]; exact List.mem_cons_self)
    have hV : bounded V := by
      intro x hx
      exact hR x (by rw [hRf]; exact List.mem_cons_of_mem r hx)
    let q := exitCarry V.reverse 0
    have hq : q≤1 := exit_bound V.reverse 0 (by decide)
      (by simpa [bounded] using hV)
    have hrq : (r+q)/10=1 := by
      simpa only [hRf,List.reverse_cons,exit_append,exitCarry,q] using hr
    have hzhead : Z.headD 0=(r+1)%10 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hword
      change Z.headD 0=
        (List.zipWith (·+·) (digits R 1++[2+exitCarry R 1])
          (0::(digits R.reverse 0).reverse)).headD 0 at hh
      simpa only [hRf,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,Nat.add_zero] using hh
    have hrem : 2≤(r+1)%10 := by
      rw [←hzhead]
      rcases hs with h2|h3|h4|h7|h8 <;> omega
    have hr11 : 11≤r := by omega
    have ht15 : 15≤t := by
      by_cases hlarge : 15≤t
      · exact hlarge
      · have ht14 : t≤14 := by omega
        have ht9 : 9≤t := by omega
        by_cases heq : t=9
        · have hk1 : k=1 := by omega
          have hdef : r=(t+l)%10+(t+k)%10 := rfl
          rw [heq,hk1] at hdef
          change r=(9+l)%10 at hdef
          have hm := Nat.mod_lt (9+l) (by decide : 0<10)
          omega
        · have ht10 : 10≤t := by omega
          have hm0 : (t+l)%10=t+l-10 := by omega
          have hm1 : (t+k)%10=t+k-10 := by omega
          have hdef : r=(t+l)%10+(t+k)%10 := rfl
          rw [hm0,hm1] at hdef
          omega
    exact ⟨List.cons_ne_nil _ _,ht15⟩

theorem phase28_nine_second_upper
    (D T : List Nat) (hD : bounded D) (hne : T≠[])
    (hmap : phase28Prefix D=(9::T)++[10]) :
    T.headD 0≤12 := by
  cases D with
  | nil =>
    have hh := congrArg (fun L : List Nat => L.headD 0) hmap
    change (phase28Prefix []).headD 0=((9::T)++[10]).headD 0 at hh
    simp [phase28Prefix,digits,exitCarry] at hh
  | cons u R =>
    have hu18 : u≤18 := hD u List.mem_cons_self
    have hR : bounded R := by
      intro x hx
      exact hD x (List.mem_cons_of_mem u hx)
    let q := exitCarry R.reverse 1
    have hq : q≤1 := exit_bound R.reverse 1 (by decide)
      (by simpa [bounded] using hR)
    have hrev : exitCarry (u::R).reverse 1=(u+q)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,q]
    have hh := congrArg (fun L : List Nat => L.headD 0) hmap
    change u%10+(7+exitCarry (u::R).reverse 1)=9 at hh
    rw [hrev] at hh
    have hpre : (u+q)/10+u%10=2 := by omega
    have hu : u=2 ∨ u=11 := phase30_digit_preimage u q 2
      hu18 hq (by decide) (Or.inl hpre)
    cases R with
    | nil =>
      have hlast := congrArg (fun L : List Nat => L.getLastD 0) hmap
      change (phase28Prefix [u]).getLastD 0=((9::T)++[10]).getLastD 0 at hlast
      rw [List.getLastD_concat] at hlast
      rcases hu with rfl|rfl <;>
        simp [phase28Prefix,digits,exitCarry,List.getLastD_concat] at hlast
    | cons r S =>
      have htgt : (((9::T)++[10]).tail).headD 0=T.headD 0 := by
        cases T with
        | nil => exact False.elim (hne rfl)
        | cons t U => rfl
      have hsecond := congrArg (fun L : List Nat => L.tail.headD 0) hmap
      change (phase28Prefix (u::r::S)).tail.headD 0=
        (((9::T)++[10]).tail).headD 0 at hsecond
      rw [htgt] at hsecond
      have hhi := phase29_reverse_digits_cons u (r::S) 1
      have he : (r+u/10)%10+(u+exitCarry (r::S).reverse 1)%10=
          T.headD 0 := by
        simpa only [phase28Prefix,hhi,digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
          Nat.add_zero] using hsecond
      rcases hu with h2|h11
      · rw [h2] at he
        change r%10+(2+q)%10=T.headD 0 at he
        have hm : (2+q)%10=2+q := Nat.mod_eq_of_lt (by omega)
        rw [hm] at he
        have hrm := Nat.mod_lt r (by decide : 0<10)
        omega
      · rw [h11] at he
        change (r+1)%10+(11+q)%10=T.headD 0 at he
        have hm : (11+q)%10=1+q := by omega
        rw [hm] at he
        have hrm := Nat.mod_lt (r+1) (by decide : 0<10)
        omega

#print axioms phase30_nine_tail_head_lower
#print axioms phase28_nine_second_upper
end UniformCapLeftTailDynamics
