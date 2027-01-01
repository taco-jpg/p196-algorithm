import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixteenPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseEighteenPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyPrefix

/-! The complete phase16/18/20 maps contradict the actual later
reverse-tail guards after the retained phase16 prefix0,9. -/
namespace UniformCapLeftTailDynamics.PhaseFifteenNineLater
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseEighteenPrefix PhaseTwentyPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem reverse_digits_cons (a : Nat) (A : List Nat) (c : Nat) :
    (digits (a::A).reverse c).reverse=
      (a+exitCarry A.reverse c)%10::(digits A.reverse c).reverse := by
  simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]

private theorem aligned_ten_second (a c : Nat) (hc : c≤1)
    (ha : a=8 ∨ a=9) (hz : (a+c)/10=0) :
    (a+1)%10+(a+c)%10=9 ∨
    (a+1)%10+(a+c)%10=17 ∨
    (a+1)%10+(a+c)%10=18 := by
  rcases ha with rfl|rfl
  · have hm : (8+c)%10=8+c := Nat.mod_eq_of_lt (by omega)
    have hcases : c=0 ∨ c=1 := by omega
    rcases hcases with rfl|rfl <;> decide
  · have hc0 : c=0 := by omega
    rw [hc0]
    decide

private theorem phase20_second_large (w d : Nat) (hd : d≤1)
    (hw : w=9 ∨ w=17 ∨ w=18) :
    11≤w%10+(3+(w+d)/10)%10 := by
  rcases hw with rfl|rfl|rfl
  · have hq : (9+d)/10≤1 := by omega
    have hm : (3+(9+d)/10)%10=3+(9+d)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm]
    change 11≤9+(3+(9+d)/10)
    omega
  · have hq : (17+d)/10=1 := by omega
    simpa only [hq,Nat.reduceMod,Nat.reduceAdd] using (by decide : 11≤11)
  · have hq : (18+d)/10=1 := by omega
    simpa only [hq,Nat.reduceMod,Nat.reduceAdd] using (by decide : 11≤12)

/-- The source prefix0,9, both full shifted images and all later
reverse-tail guards refer to the same K,E,U,A,W,S. -/
theorem phase16_zero_nine_twenty_rejected
    (K E U A W S : List Nat)
    (hK : bounded K) (hE : bounded E) (hU : bounded U)
    (hA : bounded A) (hW : bounded W)
    (hEform : E=phase16Prefix (0::9::K))
    (hEtail : exitCarry E.tail.reverse 1=1)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned E 1 1)
    (hmap18 : phase18Prefix U=A++[4])
    (hAhead : A.headD 0=11) (hAtail : exitCarry A.tail.reverse 0=0)
    (hWform : W=N152CarrySeparation.NeutralRunInverse.aligned A 1 0)
    (hmap20 : phase20Prefix W=S++[16])
    (hShead : S.headD 0=3) (hStail : exitCarry S.tail.reverse 1=0) :
    False := by
  let q := exitCarry K.reverse 1
  have hq : q≤1 := exit_bound K.reverse 1 (by decide)
    (by simpa [bounded] using hK)
  have hqdiv : (9+q)/10=q := by omega
  have hqmod : q%10=q := Nat.mod_eq_of_lt (by omega)
  have hKrev : exitCarry (9::K).reverse 1=q := by
    rw [List.reverse_cons,exit_append]
    change (9+q)/10=q
    exact hqdiv
  have hDrev : exitCarry (0::9::K).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (0+exitCarry (9::K).reverse 1)/10=0
    rw [hKrev,Nat.zero_add]
    exact Nat.div_eq_of_lt (by omega)
  have hhi : (digits (0::9::K).reverse 1).reverse=
      q::(9+q)%10::(digits K.reverse 1).reverse := by
    rw [reverse_digits_cons,reverse_digits_cons,hKrev]
    simp only [Nat.zero_add]
    change q%10::(9+q)%10::(digits K.reverse 1).reverse=
      q::(9+q)%10::(digits K.reverse 1).reverse
    rw [hqmod]
  let G := List.zipWith (·+·) (digits K 0++[4+exitCarry K 0])
    ((9+q)%10::(digits K.reverse 1).reverse)
  have hEword : E=3::(9+q)::G := by
    rw [hEform]
    simp only [phase16Prefix,hhi,hDrev,digits,exitCarry,
      List.cons_append,List.zipWith_cons_cons,Nat.zero_add,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,G]
  have hG : bounded G := by
    intro x hx
    exact hE x (by rw [hEword]; simp [hx])
  let g := exitCarry G.reverse 1
  have hg : g≤1 := exit_bound G.reverse 1 (by decide)
    (by simpa [bounded] using hG)
  have hErev : exitCarry ((9+q)::G).reverse 1=1 := by
    simpa only [hEword,List.tail_cons] using hEtail
  have heq : (9+q+g)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hErev
  let u := (9+q)%10+(9+q+g)%10
  let H := N152CarrySeparation.NeutralRunInverse.aligned G ((9+q)/10) 1
  have hUword : U=8::u::H := by
    rw [hUform,hEword,aligned_cons,aligned_cons]
    simp only [hErev,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      Nat.add_zero,g,u,H]
  have hucases : u=9 ∨ u≤1 := by
    have hqc : q=0 ∨ q=1 := by omega
    rcases hqc with hq0|hq1
    · have hg1 : g=1 := by rw [hq0] at heq; omega
      left
      simp only [u,hq0,hg1,Nat.reduceAdd,Nat.reduceMod]
    · right
      have hm : (10+g)%10=g := by omega
      simpa only [u,hq1,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add,hm] using hg
  have hu9 : u≤9 := by rcases hucases with hu|hu <;> omega
  have hum : u%10=u := Nat.mod_eq_of_lt (by omega)
  have hUH : bounded (u::H) := by
    intro x hx
    exact hU x (by rw [hUword]; exact List.mem_cons_of_mem 8 hx)
  let t := exitCarry (u::H).reverse 0
  have ht : t≤1 := exit_bound (u::H).reverse 0 (by decide)
    (fun x hx => hUH x (List.mem_reverse.mp hx))
  have htm : (8+t)%10=8+t := Nat.mod_eq_of_lt (by omega)
  have hhiU : (digits (8::u::H).reverse 0).reverse=
      (8+t)%10::(digits (u::H).reverse 0).reverse := by
    exact reverse_digits_cons 8 (u::H) 0
  have hsecond18 : u+8+t=(A++[4]).tail.headD 0 := by
    have he := congrArg (fun L : List Nat => L.tail.headD 0) hmap18
    dsimp only at he
    rw [hUword] at he
    have he' : u%10+(8+t)%10=(A++[4]).tail.headD 0 := by
      simpa only [phase18Prefix,hhiU,digits,List.cons_append,
        List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
        Nat.add_zero,Nat.reduceDiv] using he
    rw [hum,htm] at he'
    simpa only [Nat.add_assoc] using he'
  cases A with
  | nil =>
    change (0:Nat)=11 at hAhead
    exact False.elim ((by decide : (0:Nat)≠11) hAhead)
  | cons a0 P =>
    have ha0 : a0=11 := by simpa only [List.headD_cons] using hAhead
    subst a0
    cases P with
    | nil =>
      change u+8+t=4 at hsecond18
      omega
    | cons a N =>
      change u+8+t=a at hsecond18
      have hN : bounded N := by
        intro x hx
        exact hA x (List.mem_cons_of_mem 11 (List.mem_cons_of_mem a hx))
      let c := exitCarry N.reverse 0
      have hc : c≤1 := exit_bound N.reverse 0 (by decide)
        (by simpa [bounded] using hN)
      have haCarry : (a+c)/10=0 := by
        simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry]
          using hAtail
      have ha9 : a≤9 := by omega
      have ha8 : 8≤a := by omega
      have haCases : a=8 ∨ a=9 := by omega
      let w := (a+1)%10+(a+c)%10
      let J := N152CarrySeparation.NeutralRunInverse.aligned N ((a+1)/10) 0
      have hArev : exitCarry (a::N).reverse 0=0 := by
        simpa only [List.tail_cons] using hAtail
      have hWword : W=3::w::J := by
        rw [hWform,aligned_cons,aligned_cons]
        simp only [hArev,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
          Nat.add_zero,c,w,J]
      have hwCases : w=9 ∨ w=17 ∨ w=18 :=
        aligned_ten_second a c hc haCases haCarry
      have hJ : bounded J := by
        intro x hx
        exact hW x (by rw [hWword]; simp [hx])
      let d := exitCarry J.reverse 0
      have hd : d≤1 := exit_bound J.reverse 0 (by decide)
        (by simpa [bounded] using hJ)
      have hWrev : exitCarry (w::J).reverse 0=(w+d)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,d]
      have hhiW : (digits (3::w::J).reverse 0).reverse=
          (3+exitCarry (w::J).reverse 0)%10::
            (digits (w::J).reverse 0).reverse := by
        exact reverse_digits_cons 3 (w::J) 0
      have hsecond20 :
          w%10+(3+(w+d)/10)%10=(S++[16]).tail.headD 0 := by
        have he := congrArg (fun L : List Nat => L.tail.headD 0) hmap20
        dsimp only at he
        rw [hWword] at he
        simpa only [phase20Prefix,hhiW,digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
          Nat.add_zero,Nat.reduceDiv,hWrev] using he
      have hlarge := phase20_second_large w d hd hwCases
      cases S with
      | nil =>
        change (0:Nat)=3 at hShead
        exact False.elim ((by decide : (0:Nat)≠3) hShead)
      | cons s0 T =>
        cases T with
        | nil =>
          change (1:Nat)=0 at hStail
          exact False.elim ((by decide : (1:Nat)≠0) hStail)
        | cons s Z =>
          change w%10+(3+(w+d)/10)%10=s at hsecond20
          have hsCarry : (s+exitCarry Z.reverse 1)/10=0 := by
            simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry]
              using hStail
          have hs9 : s≤9 := by omega
          omega

#print axioms phase16_zero_nine_twenty_rejected
end UniformCapLeftTailDynamics.PhaseFifteenNineLater
