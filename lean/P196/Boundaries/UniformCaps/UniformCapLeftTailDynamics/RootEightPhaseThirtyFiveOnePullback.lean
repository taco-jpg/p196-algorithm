import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveCoupledTrace

/-! Complete same-word phase34 preimages of a phase35 third cell1.
Both actual K/L arms remain; no earlier phase12 bound is assumed. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveSources PhaseThirtyThreeTwelveTerminalSources
open PhaseThirtyThreeTwelveFortyFiveHeads PhaseThirtyThreeTwelveCoupledTrace
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFiveOnePullback

def phase34AfterCell (m : Nat) (M : List Nat) : List Nat :=
  List.zipWith (·+·) (digits M (m/10)++[4+exitCarry M (m/10)])
    (((m+exitCarry M.reverse 1)%10)::(digits M.reverse 1).reverse)

abbrev OneHeadSources (K L J : List Nat) : Prop :=
  ∃ a m A M N,
    K=a::A ∧ L=m::M ∧ J=1::N ∧
    bounded A ∧ bounded M ∧ bounded N ∧
    M=aligned A 1 1 ∧ exitCarry A 1=1 ∧
    ((a=10 ∧ m=1 ∧ exitCarry A.reverse 1=0 ∧ exitCarry L.reverse 1=0) ∨
      (a=14 ∧ m=10 ∧ exitCarry A.reverse 1=1 ∧ exitCarry L.reverse 1=1)) ∧
    phase34AfterCell m M=N++[10] ∧ N.length=A.length ∧
    (a=10 → 2≤N.headD 0)

private theorem phase34_zero_cell_factor
    (m : Nat) (M : List Nat) (hM : bounded (m::M)) :
    phase34AfterFive (0::m::M)=
      5::(m%10+exitCarry (m::M).reverse 1)::phase34AfterCell m M := by
  have hp : exitCarry (m::M).reverse 1≤1 :=
    exit_bound (m::M).reverse 1 (by decide)
      (fun x hx => hM x (List.mem_reverse.mp hx))
  have hzero : exitCarry (0::m::M).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (0+exitCarry (m::M).reverse 1)/10=0
    exact Nat.div_eq_of_lt (by omega)
  have hpm : (exitCarry (m::M).reverse 1)%10=
      exitCarry (m::M).reverse 1 := Nat.mod_eq_of_lt (by omega)
  have hh0 := ffba_twelve_nine_nine_reverse_digits_cons 0 (m::M) 1
  have hhm := ffba_twelve_nine_nine_reverse_digits_cons m M 1
  rw [hhm] at hh0
  unfold phase34AfterFive
  rw [hzero,hh0]
  simp only [digits,exitCarry,phase34AfterCell,Nat.add_zero,Nat.zero_add,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hpm,
    List.cons_append,List.zipWith_cons_cons]

private theorem source_one_target_one_scalar
    (a f m p r : Nat) (ha : a≤18) (hf : f≤1) (hr : r≤1)
    (hsource : (a+f)/10=1)
    (hm : m=(a+1)%10+(a+f)%10) (hmb : m≤18)
    (hp : p=(m+r)/10) (hcell : m%10+p=1) :
    (a=10 ∧ f=0 ∧ m=1 ∧ p=0) ∨
      (a=14 ∧ f=1 ∧ m=10 ∧ p=1) := by
  have ha9 : 9≤a := by omega
  have hane : a≠9 := by
    intro h9
    have hf1 : f=1 := by omega
    have hm0 : m=0 := by
      simpa only [h9,hf1,Nat.reduceAdd,Nat.reduceMod] using hm
    have hp0 : p=0 := by
      rw [hm0] at hp
      have hr0 : r/10=0 := Nat.div_eq_of_lt (by omega)
      simpa only [Nat.zero_add,hr0] using hp
    omega
  have ha10 : 10≤a := by omega
  have ham : (a+1)%10=a+1-10 := by omega
  have hafm : (a+f)%10=a+f-10 := by omega
  have hlin : m+19=2*a+f := by
    rw [ham,hafm] at hm
    omega
  have hmp : (m=1 ∧ p=0) ∨ (m=10 ∧ p=1) := by
    by_cases hml : m<10
    · have hmm : m%10=m := Nat.mod_eq_of_lt hml
      rw [hmm] at hcell
      have hp0 : p=0 := by omega
      exact Or.inl ⟨by omega,hp0⟩
    · have hmm : m%10=m-10 := by omega
      have hp1 : p=1 := by omega
      rw [hmm,hp1] at hcell
      exact Or.inr ⟨by omega,hp1⟩
  rcases hmp with ⟨hm1,hp0⟩|⟨hm10,hp1⟩
  · exact Or.inl ⟨by omega,by omega,hm1,hp0⟩
  · exact Or.inr ⟨by omega,by omega,hm10,hp1⟩

private theorem residual_length (m : Nat) (M : List Nat) :
    (phase34AfterCell m M).length=M.length+1 := by
  simp [phase34AfterCell,digits_length]

private theorem one_head_scalar_lower
    (m r : Nat) (hmlo : 1≤m) (hmhi : m≤18) (hr : r≤1) :
    2≤m%10+1+(m+r)/10 := by
  by_cases hml : m<10
  · have hm : m%10=m := Nat.mod_eq_of_lt hml
    rw [hm]
    omega
  · have hm : m%10=m-10 := by omega
    have hd : (m+r)/10=1 := by omega
    rw [hm,hd]
    omega

private theorem zero_reverse_aligned_head_positive
    (a : Nat) (A : List Nat) (hA : bounded A)
    (hzero : exitCarry (a::A).reverse 1=0) :
    1≤(a+1)%10+(a+exitCarry A.reverse 1)%10 := by
  have hd : exitCarry A.reverse 1≤1 :=
    exit_bound A.reverse 1 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
  have hq : (a+exitCarry A.reverse 1)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hzero
  have ha9 : a≤9 := by omega
  have hm : (a+exitCarry A.reverse 1)%10=a+exitCarry A.reverse 1 :=
    Nat.mod_eq_of_lt (by omega)
  by_cases ha : a=9
  · have hd0 : exitCarry A.reverse 1=0 := by omega
    simpa only [ha,hd0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using
      (show (1:Nat)≤9 by decide)
  · have ha8 : a≤8 := by omega
    have hm1 : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm1,hm]
    omega

private theorem zero_source_one_residual_lower
    (A M N : List Nat) (hA : bounded A) (hM : bounded M)
    (hAr : exitCarry A.reverse 1=0) (hMword : M=aligned A 1 1)
    (hmap : phase34AfterCell 1 M=N++[10]) (hlen : N.length=A.length) :
    2≤N.headD 0 := by
  cases A with
  | nil =>
    have hMnil : M=[] := hMword
    cases N with
    | nil =>
      have hh : ([6] : List Nat)=[10] := by
        simpa only [hMnil] using hmap
      have hbad : (6:Nat)=10 := (List.cons.inj hh).1
      omega
    | cons n N =>
      simp only [List.length_cons,List.length_nil] at hlen
      omega
  | cons a A =>
    cases N with
    | nil =>
      simp only [List.length_cons,List.length_nil] at hlen
      omega
    | cons n N =>
      have hP : bounded A := by
        intro x hx
        exact hA x (List.mem_cons_of_mem a hx)
      let m := (a+1)%10+(a+exitCarry A.reverse 1)%10
      let R := aligned A ((a+1)/10) 1
      have hMfull : M=m::R := by
        simpa only [aligned_cons,m,R] using hMword
      have hmlo : 1≤m := zero_reverse_aligned_head_positive a A hP hAr
      have hmhi : m≤18 := by
        apply hM m
        rw [hMfull]
        exact List.mem_cons_self
      have hR : bounded R := by
        intro x hx
        apply hM x
        rw [hMfull]
        exact List.mem_cons_of_mem m hx
      let r := exitCarry R.reverse 1
      have hr : r≤1 := exit_bound R.reverse 1 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
      have hMr : exitCarry M.reverse 1=(m+r)/10 := by
        simp only [hMfull,List.reverse_cons,exit_append,exitCarry,r]
      have hq : (m+r)/10≤1 := by omega
      have hpad : (1+(m+r)/10)%10=1+(m+r)/10 :=
        Nat.mod_eq_of_lt (by omega)
      have hn : n=m%10+1+(m+r)/10 := by
        have hh := congrArg (fun X : List Nat => X.headD 0) hmap
        unfold phase34AfterCell at hh
        rw [hMr,hMfull] at hh
        simp only [digits,Nat.reduceDiv,Nat.add_zero,hpad,
          List.cons_append,List.zipWith_cons_cons,List.headD_cons] at hh
        omega
      have hlow := one_head_scalar_lower m r hmlo hmhi hr
      simpa only [List.headD_cons,hn] using hlow

/-- The two source arms come from the same complete terminal10 map.
The remaining inlet is literally m/10: zero for m1 and one for m10. -/
theorem phase34_one_head_sources
    (K L J : List Nat)
    (hK : bounded K) (hKne : K≠[]) (hL : bounded L) (hJ : bounded J)
    (hKr : exitCarry K.reverse 1=1) (hKf : exitCarry K 1=1)
    (hLword : L=aligned K 1 1)
    (hmap : phase34AfterFive (0::L)=(5::J)++[10])
    (hJ1 : J.headD 0=1) :
    OneHeadSources K L J := by
  cases K with
  | nil => exact False.elim (hKne rfl)
  | cons a A =>
    have ha : a≤18 := hK a List.mem_cons_self
    have hA : bounded A := by
      intro x hx
      exact hK x (List.mem_cons_of_mem a hx)
    cases J with
    | nil =>
      change (0:Nat)=1 at hJ1
      omega
    | cons j N =>
      have hj : j=1 := by simpa only [List.headD_cons] using hJ1
      subst j
      have hN : bounded N := by
        intro x hx
        exact hJ x (List.mem_cons_of_mem 1 hx)
      let f := exitCarry A.reverse 1
      have hf : f≤1 := exit_bound A.reverse 1 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
      have hsource : (a+f)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,f] using hKr
      let m := (a+1)%10+(a+f)%10
      let M := aligned A ((a+1)/10) 1
      have hLfull : L=m::M := by
        simpa only [aligned_cons,m,f,M] using hLword
      have hLM : bounded (m::M) := by simpa only [hLfull] using hL
      have hm : m≤18 := hLM m List.mem_cons_self
      have hM : bounded M := by
        intro x hx
        exact hLM x (List.mem_cons_of_mem m hx)
      have hr : exitCarry M.reverse 1≤1 := exit_bound M.reverse 1 (by decide)
        (fun x hx => hM x (List.mem_reverse.mp hx))
      have hp : exitCarry L.reverse 1=(m+exitCarry M.reverse 1)/10 := by
        simp only [hLfull,List.reverse_cons,exit_append,exitCarry]
      have hcut : (m%10+exitCarry (m::M).reverse 1)::
          phase34AfterCell m M=1::(N++[10]) := by
        have hh := hmap
        rw [hLfull,phase34_zero_cell_factor m M hLM] at hh
        simpa only [List.cons_append] using (List.cons.inj hh).2
      have hcell : m%10+exitCarry L.reverse 1=1 := by
        simpa only [hLfull] using (List.cons.inj hcut).1
      have hresidual : phase34AfterCell m M=N++[10] :=
        (List.cons.inj hcut).2
      have hrows := source_one_target_one_scalar a f m
        (exitCarry L.reverse 1) (exitCarry M.reverse 1)
        ha hf hr hsource rfl hm hp hcell
      have hac : a=10 ∨ a=14 := by
        rcases hrows with ⟨h10,_,_,_⟩|⟨h14,_,_,_⟩
        · exact Or.inl h10
        · exact Or.inr h14
      have had : (a+1)/10=1 := by
        rcases hac with rfl|rfl <;> decide
      have hMword : M=aligned A 1 1 := by
        dsimp only [M]
        rw [had]
      have hAf : exitCarry A 1=1 := by
        simpa only [exitCarry,had] using hKf
      have hlenM : M.length=A.length := by
        rw [hMword]
        simp [N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
      have hlen : N.length=A.length := by
        have hh := congrArg List.length hresidual
        rw [residual_length] at hh
        simp only [List.length_append,List.length_cons,List.length_nil,
          Nat.zero_add] at hh
        omega
      have hbranch :
          (a=10 ∧ m=1 ∧ exitCarry A.reverse 1=0 ∧ exitCarry L.reverse 1=0) ∨
          (a=14 ∧ m=10 ∧ exitCarry A.reverse 1=1 ∧ exitCarry L.reverse 1=1) := by
        rcases hrows with ⟨ha10,hf0,hm1,hp0⟩|⟨ha14,hf1,hm10,hp1⟩
        · exact Or.inl ⟨ha10,hm1,hf0,hp0⟩
        · exact Or.inr ⟨ha14,hm10,hf1,hp1⟩
      have hnext : a=10 → 2≤N.headD 0 := by
        intro ha10
        have hm1 : m=1 := by
          rcases hrows with ⟨_,_,hh,_⟩|⟨ha14,_,_,_⟩
          · exact hh
          · omega
        have hf0 : exitCarry A.reverse 1=0 := by
          rcases hrows with ⟨_,hh,_,_⟩|⟨ha14,_,_,_⟩
          · exact hh
          · omega
        exact zero_source_one_residual_lower A M N hA hM hf0 hMword
          (by simpa only [hm1] using hresidual) hlen
      exact ⟨a,m,A,M,N,rfl,hLfull,rfl,hA,hM,hN,hMword,hAf,
        hbranch,hresidual,hlen,hnext⟩

/-- The original complete coupled trace is retained. Under its actual
phase35 second5/third1 cells, the original Q33/Q34/Q35 suffixes obey the
two-arm complete-word pullback, without an extra earlier-word bound. -/
theorem returning_phase35_five_third_one_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Head12CompleteTrace Q ∧
      ((Q 35).tail.headD 0=5 →
        (Q 35).tail.tail.headD 0=1 →
        OneHeadSources (Q 33).tail.tail (Q 34).tail.tail (Q 35).tail.tail) := by
  have hkeep := returning_phase33_head12_complete_coupling Q h
  refine ⟨hkeep,?_⟩
  intro hsecond hthird
  obtain ⟨_,_,_,_,_,_,_,_,hterminal,_,_⟩ := hkeep
  obtain ⟨T,h33,hT,hTr,hTf,hterms⟩ := hterminal
  obtain ⟨b,K,u,L,s,J,V,hTb,hK,hKne,hLword,hL,h34,h35,hJ,hJne,
    hsourceRows,hKf,hJf,h36,h37,hV,hVne,hVtailne,hVhead,hVlo,hVhi,
    hVr,hVnine,hcut34,hcut36,_⟩ := hterms
  have hs5 : s=5 := by
    simpa only [h35,List.tail_cons,List.headD_cons] using hsecond
  have hfront : b=9 ∧ u=0 ∧ exitCarry K.reverse 1=1 := by
    rcases hsourceRows with
      ⟨hb9,hKr,hu0,_,_⟩|⟨_,_,_,hs6,_⟩|⟨_,_,_,hs6,_⟩
    · exact ⟨hb9,hu0,hKr⟩
    · omega
    · omega
  obtain ⟨hb9,hu0,hKr⟩ := hfront
  have hL11 : L=aligned K 1 1 := by
    simpa only [hb9,Nat.reduceAdd,Nat.reduceDiv] using hLword
  have hmap : phase34AfterFive (0::L)=(5::J)++[10] := by
    simpa only [hu0,hs5] using hcut34
  have hJ1 : J.headD 0=1 := by
    simpa only [h35,List.tail_cons] using hthird
  have hraw := phase34_one_head_sources K L J hK hKne hL hJ hKr hKf
    hL11 hmap hJ1
  simpa only [h33,hTb,h34,h35,List.tail_cons] using hraw

#print axioms phase34_one_head_sources
#print axioms returning_phase35_five_third_one_sources
end PhaseThirtyFiveOnePullback
end UniformCapLeftTailDynamics
