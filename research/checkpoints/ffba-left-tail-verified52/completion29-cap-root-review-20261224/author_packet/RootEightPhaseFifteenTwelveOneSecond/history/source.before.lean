import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenPrefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenPrefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyPrefix

/-! Necessary second-cell relations for the same phase15 head12,
reverse-tail1 branch. Every scalar below is transported from the
complete phase16/18/20/22 words; no realizability is asserted. -/
namespace UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseEighteenPrefix PhaseTwentyPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev TwelveOneSourceSecondState (x c r e g a : Nat) : Prop :=
  (x,c,r,e,g,a) ∈
    ([(9,1,0,6,0,3),(10,0,1,7,0,5),(14,1,10,7,0,5),
      (10,1,2,8,0,7),(15,0,11,8,0,7),
      (10,1,2,8,1,8),(15,0,11,8,1,8)] :
      List (Nat × Nat × Nat × Nat × Nat × Nat))

abbrev TwelveOneLaterSecondState (a c w s h v p : Nat) : Prop :=
  (a,c,w,s,h,v,p) ∈
    ([(3,0,7,14,1,9,6),(3,1,8,15,0,10,7),
      (5,0,11,9,1,9,6),(5,1,12,10,0,0,6),
      (5,1,12,10,1,1,7),(7,1,16,14,1,9,6),
      (8,0,17,15,0,10,7)] :
      List (Nat × Nat × Nat × Nat × Nat × Nat × Nat))

private theorem reverse_digits_cons (a : Nat) (A : List Nat) (c : Nat) :
    (digits (a::A).reverse c).reverse=
      (a+exitCarry A.reverse c)%10::(digits A.reverse c).reverse := by
  simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]

private theorem phase22_second_predecessor
    (s h v d p : Nat) (hs : s≤18) (hh : h≤1) (hv : v≤18) (hd : d≤1)
    (hcarry : (s+h)/10=1) (hvform : v=s%10+(s+h)%10)
    (hpform : p=(v+1)%10+5+(v+d)/10) (hp : p=6 ∨ p=7) :
    (s=9 ∧ h=1 ∧ v=9 ∧ p=6) ∨
    (s=10 ∧ h=0 ∧ v=0 ∧ p=6) ∨
    (s=10 ∧ h=1 ∧ v=1 ∧ p=7) ∨
    (s=14 ∧ h=1 ∧ v=9 ∧ p=6) ∨
    (s=15 ∧ h=0 ∧ v=10 ∧ p=7) := by
  have hvcases :
      (v=0 ∧ p=6) ∨ (v=1 ∧ p=7) ∨
      (v=9 ∧ p=6) ∨ (v=10 ∧ p=7) := by
    by_cases hv9 : v<9
    · have hm : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
      have hq : (v+d)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hm,hq] at hpform
      rcases hp with hp6|hp7
      · exact Or.inl ⟨by omega,hp6⟩
      · exact Or.inr (Or.inl ⟨by omega,hp7⟩)
    · by_cases he9 : v=9
      · have hq : (v+d)/10≤1 := by omega
        have hm : (v+1)%10=0 := by rw [he9]
        rw [hm] at hpform
        exact Or.inr (Or.inr (Or.inl ⟨he9,by omega⟩))
      · have hq : (v+d)/10=1 := by omega
        have hm : (v+1)%10=v-9 := by omega
        rw [hm,hq] at hpform
        exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))
  have hsm : (s+h)%10=s+h-10 := by omega
  rw [hsm] at hvform
  by_cases hs10 : s<10
  · have hm : s%10=s := Nat.mod_eq_of_lt hs10
    rw [hm] at hvform
    rcases hvcases with ⟨hv0,hp6⟩|⟨hv1,hp7⟩|⟨hv9,hp6⟩|⟨hv10,hp7⟩
    · omega
    · omega
    · exact Or.inl ⟨by omega,by omega,hv9,hp6⟩
    · omega
  · have hm : s%10=s-10 := by omega
    rw [hm] at hvform
    rcases hvcases with ⟨hv0,hp6⟩|⟨hv1,hp7⟩|⟨hv9,hp6⟩|⟨hv10,hp7⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega,hv0,hp6⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,hv1,hp7⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,hv9,hp6⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by omega,hv10,hp7⟩)))

private theorem phase20_second_linear
    (w k s : Nat) (hw : w≤18) (hk : k≤1) (hs : s≤15)
    (he : s=w%10+7+(w+k)/10) :
    s=w+7 ∨ w=s+2 := by
  by_cases hw10 : w<10
  · have hm : w%10=w := Nat.mod_eq_of_lt hw10
    rw [hm] at he
    have hw8 : w≤8 := by omega
    have hq : (w+k)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hq] at he
    exact Or.inl (by omega)
  · have hm : w%10=w-10 := by omega
    have hq : (w+k)/10=1 := by omega
    rw [hm,hq] at he
    exact Or.inr (by omega)

private theorem later_second_scalar
    (a c w k s h v d p : Nat)
    (ha3 : 3≤a) (ha9 : a≤9) (hc : c≤1)
    (hzero : (a+c)/10=0)
    (hwform : w=(a+1)%10+(a+c)%10)
    (hw : w≤18) (hk : k≤1)
    (hsform : s=w%10+7+(w+k)/10)
    (hs : s≤18) (hh : h≤1) (hv : v≤18) (hd : d≤1)
    (hcarry : (s+h)/10=1) (hvform : v=s%10+(s+h)%10)
    (hpform : p=(v+1)%10+5+(v+d)/10) (hp : p=6 ∨ p=7) :
    TwelveOneLaterSecondState a c w s h v p := by
  have hscases := phase22_second_predecessor s h v d p
    hs hh hv hd hcarry hvform hpform hp
  have hs15 : s≤15 := by
    rcases hscases with ⟨hs9,_⟩|⟨hs10,_⟩|⟨hs10,_⟩|⟨hs14,_⟩|⟨hs15,_⟩ <;> omega
  have hlinear := phase20_second_linear w k s hw hk hs15 hsform
  have ha8 : a≤8 := by
    by_cases haeq9 : a=9
    · have hc0 : c=0 := by omega
      have hw9 : w=9 := by
        simpa only [haeq9,hc0,Nat.reduceAdd,Nat.reduceMod] using hwform
      rcases hlinear with hl|hl <;> omega
    · omega
  have hm1 : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
  have hm2 : (a+c)%10=a+c := Nat.mod_eq_of_lt (by omega)
  have hwlinear : w=2*a+1+c := by
    rw [hm1,hm2] at hwform
    omega
  have hw7 : 7≤w := by omega
  rcases hscases with ⟨hs9,hh1,hv9,hp6⟩|⟨hs10,hh0,hv0,hp6⟩|
    ⟨hs10,hh1,hv1,hp7⟩|⟨hs14,hh1,hv9,hp6⟩|⟨hs15,hh0,hv10,hp7⟩
  · have hw11 : w=11 := by rcases hlinear with hl|hl <;> omega
    have ha5 : a=5 := by omega
    have hc0 : c=0 := by omega
    simp [TwelveOneLaterSecondState,ha5,hc0,hw11,hs9,hh1,hv9,hp6]
  · have hw12 : w=12 := by rcases hlinear with hl|hl <;> omega
    have ha5 : a=5 := by omega
    have hc1 : c=1 := by omega
    simp [TwelveOneLaterSecondState,ha5,hc1,hw12,hs10,hh0,hv0,hp6]
  · have hw12 : w=12 := by rcases hlinear with hl|hl <;> omega
    have ha5 : a=5 := by omega
    have hc1 : c=1 := by omega
    simp [TwelveOneLaterSecondState,ha5,hc1,hw12,hs10,hh1,hv1,hp7]
  · rcases hlinear with hl|hl
    · have hw7 : w=7 := by omega
      have ha3 : a=3 := by omega
      have hc0 : c=0 := by omega
      simp [TwelveOneLaterSecondState,ha3,hc0,hw7,hs14,hh1,hv9,hp6]
    · have hw16 : w=16 := by omega
      have ha7 : a=7 := by omega
      have hc1 : c=1 := by omega
      simp [TwelveOneLaterSecondState,ha7,hc1,hw16,hs14,hh1,hv9,hp6]
  · rcases hlinear with hl|hl
    · have hw8 : w=8 := by omega
      have ha3 : a=3 := by omega
      have hc1 : c=1 := by omega
      simp [TwelveOneLaterSecondState,ha3,hc1,hw8,hs15,hh0,hv10,hp7]
    · have hw17 : w=17 := by omega
      have ha8 : a=8 := by omega
      have hc0 : c=0 := by omega
      simp [TwelveOneLaterSecondState,ha8,hc0,hw17,hs15,hh0,hv10,hp7]

private theorem source_second_scalar
    (x c r d e g u a : Nat)
    (hx : x≤18) (hc : c≤1) (hd : d≤1) (hg : g≤1)
    (hxc : (x+c)/10=1)
    (hrform : r=(x+1)%10+(x+c)%10) (hr : r≤18)
    (heform : e=r%10+6+(r+d)/10)
    (hzero : (e+g)/10=0)
    (huform : u=(e+1)%10+(e+g)%10) (haform : a=u%10)
    (ha : a=3 ∨ a=5 ∨ a=7 ∨ a=8) :
    TwelveOneSourceSecondState x c r e g a ∧ u=a+10 := by
  have he6 : 6≤e := by omega
  have he9 : e≤9 := by omega
  have he8 : e≤8 := by
    by_cases heq9 : e=9
    · have hg0 : g=0 := by omega
      have hu9 : u=9 := by
        simpa only [heq9,hg0,Nat.reduceAdd,Nat.reduceMod] using huform
      have ha9 : a=9 := by simpa only [hu9,Nat.reduceMod] using haform
      rcases ha with h3|h5|h7|h8 <;> omega
    · omega
  have hm1 : (e+1)%10=e+1 := Nat.mod_eq_of_lt (by omega)
  have hm2 : (e+g)%10=e+g := Nat.mod_eq_of_lt (by omega)
  have hulin : u=2*e+1+g := by
    rw [hm1,hm2] at huform
    omega
  have hu13 : 13≤u := by omega
  have hu18 : u≤18 := by omega
  have hum : u%10=u-10 := by omega
  rw [hum] at haform
  have hau : u=a+10 := by omega
  have her : (e=r+6 ∧ r<10) ∨ (r=e+3 ∧ 10≤r) := by
    by_cases hr10 : r<10
    · have hm : r%10=r := Nat.mod_eq_of_lt hr10
      rw [hm] at heform
      have hr2 : r≤2 := by omega
      have hq : (r+d)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hq] at heform
      exact Or.inl ⟨by omega,hr10⟩
    · have hm : r%10=r-10 := by omega
      have hq : (r+d)/10=1 := by omega
      rw [hm,hq] at heform
      exact Or.inr ⟨by omega,by omega⟩
  have hxr : (x=9 ∧ c=1 ∧ r=0) ∨
      (10≤x ∧ r+19=2*x+c) := by
    by_cases hx9 : x=9
    · have hc1 : c=1 := by omega
      have hr0 : r=0 := by
        simpa only [hx9,hc1,Nat.reduceAdd,Nat.reduceMod] using hrform
      exact Or.inl ⟨hx9,hc1,hr0⟩
    · have hx10 : 10≤x := by omega
      have hm1 : (x+1)%10=x-9 := by omega
      have hm2 : (x+c)%10=x+c-10 := by omega
      rw [hm1,hm2] at hrform
      exact Or.inr ⟨hx10,by omega⟩
  refine ⟨?_,hau⟩
  rcases ha with ha3|ha5|ha7|ha8
  · have he6 : e=6 := by omega
    have hg0 : g=0 := by omega
    have hr0 : r=0 := by rcases her with he|he <;> omega
    have hx9 : x=9 := by rcases hxr with ht|ht <;> omega
    have hc1 : c=1 := by omega
    simp [TwelveOneSourceSecondState,hx9,hc1,hr0,he6,hg0,ha3]
  · have he7 : e=7 := by omega
    have hg0 : g=0 := by omega
    rcases her with he|he
    · have hr1 : r=1 := by omega
      have hx10 : x=10 := by rcases hxr with ht|ht <;> omega
      have hc0 : c=0 := by rcases hxr with ht|ht <;> omega
      simp [TwelveOneSourceSecondState,hx10,hc0,hr1,he7,hg0,ha5]
    · have hr10 : r=10 := by omega
      have hx14 : x=14 := by rcases hxr with ht|ht <;> omega
      have hc1 : c=1 := by rcases hxr with ht|ht <;> omega
      simp [TwelveOneSourceSecondState,hx14,hc1,hr10,he7,hg0,ha5]
  · have he8 : e=8 := by omega
    have hg0 : g=0 := by omega
    rcases her with he|he
    · have hr2 : r=2 := by omega
      have hx10 : x=10 := by rcases hxr with ht|ht <;> omega
      have hc1 : c=1 := by rcases hxr with ht|ht <;> omega
      simp [TwelveOneSourceSecondState,hx10,hc1,hr2,he8,hg0,ha7]
    · have hr11 : r=11 := by omega
      have hx15 : x=15 := by rcases hxr with ht|ht <;> omega
      have hc0 : c=0 := by rcases hxr with ht|ht <;> omega
      simp [TwelveOneSourceSecondState,hx15,hc0,hr11,he8,hg0,ha7]
  · have he8 : e=8 := by omega
    have hg1 : g=1 := by omega
    rcases her with he|he
    · have hr2 : r=2 := by omega
      have hx10 : x=10 := by rcases hxr with ht|ht <;> omega
      have hc1 : c=1 := by rcases hxr with ht|ht <;> omega
      simp [TwelveOneSourceSecondState,hx10,hc1,hr2,he8,hg1,ha8]
    · have hr11 : r=11 := by omega
      have hx15 : x=15 := by rcases hxr with ht|ht <;> omega
      have hc0 : c=0 := by rcases hxr with ht|ht <;> omega
      simp [TwelveOneSourceSecondState,hx15,hc0,hr11,he8,hg1,ha8]

/-- The complete shifted images, their terminal4/16 and the consumed10
are retained. All displayed carries belong to these same word tails. -/
theorem phase16_twelve_one_second_states
    (C D E U A W S Z P : List Nat)
    (hC : bounded C) (hD : bounded D) (hE : bounded E) (hU : bounded U)
    (hA : bounded A) (hW : bounded W) (hS : bounded S) (hZ : bounded Z)
    (hCrev : exitCarry C.reverse 1=1)
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned (12::C) 1 1)
    (hEform : E=phase16Prefix D) (hEtail : exitCarry E.tail.reverse 1=0)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned E 1 1)
    (hmap18 : phase18Prefix U=A++[4])
    (hAhead : A.headD 0=13) (hAtail : exitCarry A.tail.reverse 0=0)
    (hWform : W=N152CarrySeparation.NeutralRunInverse.aligned A 1 0)
    (hmap20 : phase20Prefix W=S++[16])
    (hShead : S.headD 0=7) (hStail : exitCarry S.tail.reverse 1=1)
    (hZform : Z=N152CarrySeparation.NeutralRunInverse.aligned S 0 1)
    (hmap22 : phase22Prefix Z=10::P)
    (hPhead : P.headD 0=6 ∨ P.headD 0=7) :
    C≠[] ∧ A.tail≠[] ∧ S.tail≠[] ∧
      TwelveOneSourceSecondState (C.headD 0) (exitCarry C.tail.reverse 1)
        (D.tail.headD 0) (E.tail.headD 0)
        (exitCarry E.tail.tail.reverse 1) (A.tail.headD 0) ∧
      TwelveOneLaterSecondState (A.tail.headD 0)
        (exitCarry A.tail.tail.reverse 0) (W.tail.headD 0)
        (S.tail.headD 0) (exitCarry S.tail.tail.reverse 1)
        (Z.tail.headD 0) (P.headD 0) ∧
      U.tail.headD 0=A.tail.headD 0+10 := by
  cases C with
  | nil =>
    rw [hEform,hDform] at hEtail
    change (1:Nat)=0 at hEtail
    exact False.elim ((by decide : (1:Nat)≠0) hEtail)
  | cons x X =>
    have hx : x≤18 := hC x (by simp)
    have hX : bounded X := by
      intro y hy
      exact hC y (List.mem_cons_of_mem x hy)
    let c := exitCarry X.reverse 1
    have hc : c≤1 := exit_bound X.reverse 1 (by decide)
      (fun y hy => hX y (List.mem_reverse.mp hy))
    have hxc : (x+c)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hCrev
    let r := (x+1)%10+(x+c)%10
    let J := N152CarrySeparation.NeutralRunInverse.aligned X ((x+1)/10) 1
    let R := r::J
    have hDword : D=6::R := by
      simpa only [R,r,J,c,aligned_cons,hCrev,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv] using hDform
    have hR : bounded R := by
      intro y hy
      exact hD y (by rw [hDword]; exact List.mem_cons_of_mem 6 hy)
    have hr : r≤18 := hR r (by simp [R])
    have hJ : bounded J := by
      intro y hy
      exact hR y (List.mem_cons_of_mem r hy)
    let d := exitCarry J.reverse 1
    let q := exitCarry R.reverse 1
    have hd : d≤1 := exit_bound J.reverse 1 (by decide)
      (fun y hy => hJ y (List.mem_reverse.mp hy))
    have hq : q≤1 := exit_bound R.reverse 1 (by decide)
      (fun y hy => hR y (List.mem_reverse.mp hy))
    have hqform : q=(r+d)/10 := by
      simp only [q,R,List.reverse_cons,exit_append,exitCarry,d]
    have hDrev : exitCarry (6::r::J).reverse 1=0 := by
      rw [List.reverse_cons,exit_append]
      change (6+q)/10=0
      exact Nat.div_eq_of_lt (by omega)
    have hqm : (6+q)%10=6+q := Nat.mod_eq_of_lt (by omega)
    have hhi : (digits (6::r::J).reverse 1).reverse=
        (6+q)%10::(r+d)%10::(digits J.reverse 1).reverse := by
      simp only [reverse_digits_cons,q,R,d]
    let e := r%10+6+q
    let G := List.zipWith (·+·)
      (digits J (r/10)++[4+exitCarry J (r/10)])
      ((r+d)%10::(digits J.reverse 1).reverse)
    have hEword : E=9::e::G := by
      rw [hEform,hDword]
      change phase16Prefix (6::r::J)=9::e::G
      simp only [phase16Prefix,hhi,hDrev,hqm,digits,exitCarry,
        List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,
        Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,e,G,Nat.add_assoc]
    have hG : bounded G := by
      intro y hy
      exact hE y (by rw [hEword]; simp [hy])
    let g := exitCarry G.reverse 1
    have hg : g≤1 := exit_bound G.reverse 1 (by decide)
      (fun y hy => hG y (List.mem_reverse.mp hy))
    have hErev : exitCarry (e::G).reverse 1=0 := by
      simpa only [hEword,List.tail_cons] using hEtail
    have heg : (e+g)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,g] using hErev
    have he6 : 6≤e := by dsimp only [e]; omega
    have he9 : e≤9 := by omega
    let u := (e+1)%10+(e+g)%10
    let H := N152CarrySeparation.NeutralRunInverse.aligned G ((e+1)/10) 1
    have hUword : U=9::u::H := by
      rw [hUform,hEword,aligned_cons,aligned_cons]
      simp only [hErev,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        Nat.add_zero,g,u,H]
    have hu : u≤18 := hU u (by rw [hUword]; simp)
    have hUH : bounded (u::H) := by
      intro y hy
      exact hU y (by rw [hUword]; exact List.mem_cons_of_mem 9 hy)
    let t := exitCarry (u::H).reverse 0
    have ht : t≤1 := exit_bound (u::H).reverse 0 (by decide)
      (fun y hy => hUH y (List.mem_reverse.mp hy))
    have hhiU : (digits (9::u::H).reverse 0).reverse=
        (9+t)%10::(digits (u::H).reverse 0).reverse :=
      reverse_digits_cons 9 (u::H) 0
    cases A with
    | nil =>
      change (0:Nat)=13 at hAhead
      exact False.elim ((by decide : (0:Nat)≠13) hAhead)
    | cons a0 N0 =>
      have ha0 : a0=13 := by simpa only [List.headD_cons] using hAhead
      subst a0
      have hfirst18 : 9+(3+(9+t)/10)=13 := by
        have he := congrArg (fun L : List Nat => L.headD 0) hmap18
        dsimp only at he
        rw [hUword] at he
        simpa only [phase18Prefix,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
          exit_append,exitCarry,t,Nat.add_zero,Nat.reduceMod] using he
      have ht1 : t=1 := by omega
      have htm : (9+t)%10=0 := by rw [ht1]
      have hsecond18 : u%10=((13::N0)++[4]).tail.headD 0 := by
        have he := congrArg (fun L : List Nat => L.tail.headD 0) hmap18
        dsimp only at he
        rw [hUword] at he
        simpa only [phase18Prefix,hhiU,htm,digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
          Nat.add_zero,Nat.reduceDiv] using he
      cases N0 with
      | nil =>
        have hlen := congrArg List.length hmap18
        rw [hUword] at hlen
        simp [phase18Prefix,digits_length] at hlen <;> omega
      | cons a N =>
        change u%10=a at hsecond18
        have ha9 : a≤9 := by
          have hm := Nat.mod_lt u (by decide : 0<10)
          omega
        have ha3 : 3≤a := by
          by_cases heq9 : e=9
          · have hg0 : g=0 := by omega
            have hu9 : u=9 := by simp only [u,heq9,hg0,Nat.reduceAdd,Nat.reduceMod]
            rw [hu9] at hsecond18
            change (9:Nat)=a at hsecond18
            omega
          · have he8 : e≤8 := by omega
            have hm1 : (e+1)%10=e+1 := Nat.mod_eq_of_lt (by omega)
            have hm2 : (e+g)%10=e+g := Nat.mod_eq_of_lt (by omega)
            have hulin : u=2*e+1+g := by
              dsimp only [u]
              rw [hm1,hm2]
              omega
            have hum : u%10=u-10 := by omega
            rw [hum] at hsecond18
            omega
        have hN : bounded N := by
          intro y hy
          exact hA y (List.mem_cons_of_mem 13 (List.mem_cons_of_mem a hy))
        let cA := exitCarry N.reverse 0
        have hcA : cA≤1 := exit_bound N.reverse 0 (by decide)
          (fun y hy => hN y (List.mem_reverse.mp hy))
        have haCarry : (a+cA)/10=0 := by
          simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry,cA]
            using hAtail
        have hArev : exitCarry (a::N).reverse 0=0 := by
          simpa only [List.tail_cons] using hAtail
        let w := (a+1)%10+(a+cA)%10
        let K := N152CarrySeparation.NeutralRunInverse.aligned N ((a+1)/10) 0
        have hWword : W=7::w::K := by
          rw [hWform,aligned_cons,aligned_cons]
          simp only [hArev,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
            Nat.add_zero,cA,w,K]
        have hw : w≤18 := hW w (by rw [hWword]; simp)
        have hK : bounded K := by
          intro y hy
          exact hW y (by rw [hWword]; simp [hy])
        let k := exitCarry K.reverse 0
        have hk : k≤1 := exit_bound K.reverse 0 (by decide)
          (fun y hy => hK y (List.mem_reverse.mp hy))
        have hWtail : exitCarry (w::K).reverse 0=(w+k)/10 := by
          simp only [List.reverse_cons,exit_append,exitCarry,k]
        have hWtailbit : (w+k)/10≤1 := by omega
        have hwm : (7+(w+k)/10)%10=7+(w+k)/10 :=
          Nat.mod_eq_of_lt (by omega)
        have hhiW : (digits (7::w::K).reverse 0).reverse=
            (7+exitCarry (w::K).reverse 0)%10::
              (digits (w::K).reverse 0).reverse :=
          reverse_digits_cons 7 (w::K) 0
        have hsecond20 : w%10+7+(w+k)/10=(S++[16]).tail.headD 0 := by
          have he := congrArg (fun L : List Nat => L.tail.headD 0) hmap20
          dsimp only at he
          rw [hWword] at he
          have he' : w%10+(7+(w+k)/10)%10=(S++[16]).tail.headD 0 := by
            simpa only [phase20Prefix,hhiW,digits,List.cons_append,
              List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
              Nat.add_zero,Nat.reduceDiv,hWtail] using he
          simpa only [hwm,Nat.add_assoc] using he'
        cases S with
        | nil =>
          change (0:Nat)=7 at hShead
          exact False.elim ((by decide : (0:Nat)≠7) hShead)
        | cons s0 T =>
          have hs0 : s0=7 := by simpa only [List.headD_cons] using hShead
          subst s0
          cases T with
          | nil =>
            have hlen := congrArg List.length hmap20
            rw [hWword] at hlen
            simp [phase20Prefix,digits_length] at hlen <;> omega
          | cons s Y =>
            change w%10+7+(w+k)/10=s at hsecond20
            have hs : s≤18 := hS s (by simp)
            have hY : bounded Y := by
              intro y hy
              exact hS y (List.mem_cons_of_mem 7 (List.mem_cons_of_mem s hy))
            let hYrev := exitCarry Y.reverse 1
            have hh : hYrev≤1 := exit_bound Y.reverse 1 (by decide)
              (fun y hy => hY y (List.mem_reverse.mp hy))
            have hsCarry : (s+hYrev)/10=1 := by
              simpa only [List.tail_cons,List.reverse_cons,exit_append,
                exitCarry,hYrev] using hStail
            have hSrev : exitCarry (s::Y).reverse 1=1 := by
              simpa only [List.tail_cons] using hStail
            let v := s%10+(s+hYrev)%10
            let L := N152CarrySeparation.NeutralRunInverse.aligned Y (s/10) 1
            have hZword : Z=15::v::L := by
              rw [hZform,aligned_cons,aligned_cons]
              simp only [hSrev,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
                Nat.reduceDiv,v,L,hYrev]
            have hv : v≤18 := hZ v (by rw [hZword]; simp)
            have hL : bounded L := by
              intro y hy
              exact hZ y (by rw [hZword]; simp [hy])
            let dZ := exitCarry L.reverse 1
            have hdZ : dZ≤1 := exit_bound L.reverse 1 (by decide)
              (fun y hy => hL y (List.mem_reverse.mp hy))
            have hZtail : exitCarry (v::L).reverse 1=(v+dZ)/10 := by
              simp only [List.reverse_cons,exit_append,exitCarry,dZ]
            have hqZ : (v+dZ)/10≤1 := by omega
            have hzm : (15+(v+dZ)/10)%10=5+(v+dZ)/10 := by omega
            have hhiZ : (digits (15::v::L).reverse 1).reverse=
                (15+exitCarry (v::L).reverse 1)%10::
                  (digits (v::L).reverse 1).reverse :=
              reverse_digits_cons 15 (v::L) 1
            have hpform : P.headD 0=(v+1)%10+5+(v+dZ)/10 := by
              have he := congrArg (fun A : List Nat => A.tail.headD 0) hmap22
              dsimp only at he
              rw [hZword] at he
              have he' : (v+1)%10+(15+(v+dZ)/10)%10=P.headD 0 := by
                simpa only [phase22Prefix,hhiZ,digits,List.cons_append,
                  List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
                  Nat.add_zero,Nat.reduceDiv,hZtail] using he
              simpa only [hzm,Nat.add_assoc] using he'.symm
            have hlate := later_second_scalar a cA w k s hYrev v dZ
              (P.headD 0) ha3 ha9 hcA haCarry rfl hw hk hsecond20.symm
              hs hh hv hdZ hsCarry rfl hpform hPhead
            have hacases : a=3 ∨ a=5 ∨ a=7 ∨ a=8 := by
              have hl := hlate
              simp only [TwelveOneLaterSecondState,List.mem_cons,List.not_mem_nil,
                or_false,Prod.mk.injEq] at hl
              rcases hl with ⟨ha,_,_,_,_,_,_⟩|⟨ha,_,_,_,_,_,_⟩|
                ⟨ha,_,_,_,_,_,_⟩|⟨ha,_,_,_,_,_,_⟩|⟨ha,_,_,_,_,_,_⟩|
                ⟨ha,_,_,_,_,_,_⟩|⟨ha,_,_,_,_,_,_⟩ <;> omega
            have heform : e=r%10+6+(r+d)/10 := by
              dsimp only [e]
              rw [hqform]
            have hearly := source_second_scalar x c r d e g u a
              hx hc hd hg hxc rfl hr heform heg rfl hsecond18.symm hacases
            refine ⟨by simp,by simp,by simp,?_,?_,?_⟩
            · simpa only [hDword,R,hEword,List.headD_cons,List.tail_cons,c,g]
                using hearly.1
            · simpa only [hWword,hZword,List.headD_cons,List.tail_cons,cA,hYrev]
                using hlate
            · simpa only [hUword,List.headD_cons,List.tail_cons] using hearly.2

#print axioms phase16_twelve_one_second_states
end UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond
