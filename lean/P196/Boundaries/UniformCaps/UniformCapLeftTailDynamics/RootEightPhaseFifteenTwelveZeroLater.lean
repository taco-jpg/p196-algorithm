import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixteenPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseEighteenPrefix

/-! The phase15 head12/reverse-tail0 alternative conflicts with the
same phase17 and phase19 reverse-tail0 guards. All full words remain. -/
namespace UniformCapLeftTailDynamics.PhaseFifteenTwelveZero
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseEighteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem reverse_digits_cons (a : Nat) (A : List Nat) (c : Nat) :
    (digits (a::A).reverse c).reverse=
      (a+exitCarry A.reverse c)%10::(digits A.reverse c).reverse := by
  simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]

private theorem aligned_reverse_zero_positive (x c : Nat)
    (hc : c≤1) (hz : (x+c)/10=0) :
    1≤(x+1)%10+(x+c)%10 := by
  have hxc : x+c<10 := by omega
  have hx9 : x≤9 := by omega
  have hm : (x+c)%10=x+c := Nat.mod_eq_of_lt hxc
  by_cases h9 : x=9
  · have hc0 : c=0 := by omega
    simpa only [h9,hc0,Nat.reduceAdd,Nat.reduceMod] using (by decide : 1≤9)
  · have hm1 : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm,hm1]
    omega

/-- The reverse inlet1 carry of C and E.tail is zero on the same
source/image words. The complete phase18 image retains terminal4. -/
theorem phase16_twelve_zero_eighteen_rejected
    (C D E U A : List Nat)
    (hC : bounded C) (hD : bounded D) (hE : bounded E) (hU : bounded U)
    (hCrev : exitCarry C.reverse 1=0)
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned (12::C) 1 1)
    (hEform : E=phase16Prefix D)
    (hEtail : exitCarry E.tail.reverse 1=0)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned E 1 1)
    (hmap18 : phase18Prefix U=A++[4])
    (hAhead : A.headD 0=11) (hAtail : exitCarry A.tail.reverse 0=0) :
    False := by
  cases C with
  | nil =>
    change (1:Nat)=0 at hCrev
    exact False.elim ((by decide : (1:Nat)≠0) hCrev)
  | cons x X =>
    have hX : bounded X := by
      intro y hy
      exact hC y (List.mem_cons_of_mem x hy)
    let c := exitCarry X.reverse 1
    have hc : c≤1 := exit_bound X.reverse 1 (by decide)
      (by simpa [bounded] using hX)
    have hxc : (x+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hCrev
    let r := (x+1)%10+(x+c)%10
    let J := N152CarrySeparation.NeutralRunInverse.aligned X ((x+1)/10) 1
    let R := r::J
    have hrpos : 1≤r := aligned_reverse_zero_positive x c hc hxc
    have hDword : D=5::R := by
      simpa only [R,r,J,c,aligned_cons,hCrev,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv] using hDform
    have hR : bounded R := by
      intro y hy
      exact hD y (by rw [hDword]; exact List.mem_cons_of_mem 5 hy)
    have hr : r≤18 := hR r (by simp [R])
    have hJ : bounded J := by
      intro y hy
      exact hR y (List.mem_cons_of_mem r hy)
    let d := exitCarry J.reverse 1
    let q := exitCarry R.reverse 1
    have hd : d≤1 := exit_bound J.reverse 1 (by decide)
      (by simpa [bounded] using hJ)
    have hq : q≤1 := exit_bound R.reverse 1 (by decide)
      (by simpa [bounded] using hR)
    have hqform : q=(r+d)/10 := by
      simp only [q,R,List.reverse_cons,exit_append,exitCarry,d]
    have hDrev : exitCarry (5::r::J).reverse 1=0 := by
      rw [List.reverse_cons,exit_append]
      change (5+q)/10=0
      exact Nat.div_eq_of_lt (by omega)
    have hqm : (5+q)%10=5+q := Nat.mod_eq_of_lt (by omega)
    have hhi : (digits (5::r::J).reverse 1).reverse=
        (5+q)%10::(r+d)%10::(digits J.reverse 1).reverse := by
      simp only [reverse_digits_cons,q,R,d]
    let e := r%10+5+q
    let G := List.zipWith (·+·)
      (digits J (r/10)++[4+exitCarry J (r/10)])
      ((r+d)%10::(digits J.reverse 1).reverse)
    have hEword : E=8::e::G := by
      rw [hEform,hDword]
      change phase16Prefix (5::r::J)=8::e::G
      simp only [phase16Prefix,hhi,hDrev,hqm,digits,exitCarry,
        List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,
        Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,e,G,Nat.add_assoc]
    have hG : bounded G := by
      intro y hy
      exact hE y (by rw [hEword]; simp [hy])
    let g := exitCarry G.reverse 1
    have hg : g≤1 := exit_bound G.reverse 1 (by decide)
      (by simpa [bounded] using hG)
    have hErev : exitCarry (e::G).reverse 1=0 := by
      simpa only [hEword,List.tail_cons] using hEtail
    have heg : (e+g)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hErev
    have he9 : e≤9 := by omega
    have he5 : 5≤e := by dsimp only [e]; omega
    have hem : e%10=e := Nat.mod_eq_of_lt (by omega)
    have hegm : (e+g)%10=e+g := Nat.mod_eq_of_lt (by omega)
    let u := e+e+g
    let H := N152CarrySeparation.NeutralRunInverse.aligned G (e/10) 1
    have hUword : U=17::u::H := by
      rw [hUform,hEword,aligned_cons,aligned_cons]
      simp only [hErev,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        Nat.add_zero,hem,hegm,g,u,H,Nat.add_assoc]
    have hu : u≤18 := hU u (by rw [hUword]; simp)
    have hu10 : 10≤u := by dsimp only [u]; omega
    have hum : (u+1)%10=u-9 := by omega
    have hUH : bounded (u::H) := by
      intro y hy
      exact hU y (by rw [hUword]; exact List.mem_cons_of_mem 17 hy)
    let t := exitCarry (u::H).reverse 0
    have ht : t≤1 := exit_bound (u::H).reverse 0 (by decide)
      (fun x hx => hUH x (List.mem_reverse.mp hx))
    have htm : (17+t)%10=7+t := by omega
    have hhiU : (digits (17::u::H).reverse 0).reverse=
        (17+t)%10::(digits (u::H).reverse 0).reverse := by
      exact reverse_digits_cons 17 (u::H) 0
    have hsecond18 : (u-9)+(7+t)=(A++[4]).tail.headD 0 := by
      have he := congrArg (fun L : List Nat => L.tail.headD 0) hmap18
      dsimp only at he
      rw [hUword] at he
      have he' : (u+1)%10+(17+t)%10=(A++[4]).tail.headD 0 := by
        simpa only [phase18Prefix,hhiU,digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
          Nat.add_zero,Nat.reduceDiv] using he
      simpa only [hum,htm] using he'
    cases A with
    | nil =>
      change (0:Nat)=11 at hAhead
      exact False.elim ((by decide : (0:Nat)≠11) hAhead)
    | cons a0 P =>
      have ha0 : a0=11 := by simpa only [List.headD_cons] using hAhead
      subst a0
      cases P with
      | nil =>
        change (u-9)+(7+t)=4 at hsecond18
        omega
      | cons a N =>
        change (u-9)+(7+t)=a at hsecond18
        have haCarry : (a+exitCarry N.reverse 0)/10=0 := by
          simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry]
            using hAtail
        have ha9 : a≤9 := by omega
        have hu11 : u≤11 := by omega
        have huform : u=e+e+g := rfl
        have heq5 : e=5 := by omega
        have heform : e=r%10+5+q := rfl
        have hq0 : q=0 := by omega
        have hrmod : r%10=0 := by omega
        have hrlt : r<10 := by omega
        have hrsmall : r%10=r := Nat.mod_eq_of_lt hrlt
        rw [hrsmall] at hrmod
        omega

#print axioms phase16_twelve_zero_eighteen_rejected
end UniformCapLeftTailDynamics.PhaseFifteenTwelveZero
