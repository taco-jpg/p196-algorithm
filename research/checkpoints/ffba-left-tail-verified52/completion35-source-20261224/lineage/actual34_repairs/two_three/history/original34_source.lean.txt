import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseTenNineElevenSource
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixThirteenExclusion
import Lean.PrivateName

/-! The same head10 branch cannot have phase13 prefix 2,3 when its
phase11 word is the full phase10 image. Every source tail is retained. -/
namespace UniformCapLeftTailDynamics.PhaseTenTwoThreeExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTenFourteenPrefix PhaseTwelvePrefix PhaseFourteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

macro "ffba_two3_first10" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion
    `UniformCapLeftTailDynamics.PhaseTenTwoEightExclusion.first10))

private theorem first10 (r : Nat) (A : List Nat) (z : Nat) :
    (phase10Prefix (r::A) z).headD 0=
      r%10+(6+(r+exitCarry A.reverse ((z+1)/10))/10) := by
  exact ffba_two3_first10 r A z

macro "ffba_two3_second10" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion
    `UniformCapLeftTailDynamics.PhaseTenTwoEightExclusion.second10))

private theorem second10 (r a : Nat) (A : List Nat) (z : Nat) :
    (phase10Prefix (r::a::A) z).tail.headD 0=
      (a+r/10)%10+(r+exitCarry (a::A).reverse ((z+1)/10))%10 := by
  exact ffba_two3_second10 r a A z

macro "ffba_two3_phase10_nine_second" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion
    `UniformCapLeftTailDynamics.PhaseTenTwoEightExclusion.phase10_nine_second))

private theorem phase10_nine_second
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hR : bounded R) (hh : (phase10Prefix R z).headD 0=9) :
    (phase10Prefix R z).tail.headD 0≤13 ∧
      ((phase10Prefix R z).tail.headD 0=13 →
        (phase10Prefix R z).tail.tail≠[] ∧
        (phase10Prefix R z).tail.tail.headD 0≤9) := by
  exact ffba_two3_phase10_nine_second R z hz hR hh

macro "ffba_two3_first12" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion
    `UniformCapLeftTailDynamics.PhaseTenTwoEightExclusion.first12))

private theorem first12 (u : Nat) (A : List Nat) :
    (phase12Prefix (u::A)).headD 0=
      u%10+(2+(u+exitCarry A.reverse 0)/10) := by
  exact ffba_two3_first12 u A

macro "ffba_two3_second12" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion
    `UniformCapLeftTailDynamics.PhaseTenTwoEightExclusion.second12))

private theorem second12 (u r : Nat) (D : List Nat) :
    (phase12Prefix (u::r::D)).tail.headD 0=
      (r+u/10)%10+(u+exitCarry (r::D).reverse 0)%10 := by
  exact ffba_two3_second12 u r D

macro "ffba_two3_third12" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion
    `UniformCapLeftTailDynamics.PhaseTenTwoEightExclusion.third12))

private theorem third12 (u r w : Nat) (D : List Nat) :
    (phase12Prefix (u::r::w::D)).tail.tail.headD 0=
      (w+(r+u/10)/10)%10+(r+exitCarry (w::D).reverse 0)%10 := by
  exact ffba_two3_third12 u r w D

macro "ffba_two3_high_two" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixThirteenExclusion
    `UniformCapLeftTailDynamics.PhaseTwelveSixThirteenExclusion.high_two))

private theorem high_two (a b : Nat) (D : List Nat) (k : Nat) :
    (digits (a::b::D).reverse k).reverse =
      (a+exitCarry (b::D).reverse k)%10::
        (b+exitCarry D.reverse k)%10::(digits D.reverse k).reverse := by
  exact ffba_two3_high_two a b D k

macro "ffba_two3_third14" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixThirteenExclusion
    `UniformCapLeftTailDynamics.PhaseTwelveSixThirteenExclusion.third14))

private theorem third14 (a b c : Nat) (D : List Nat) :
    (phase14Prefix (a::b::c::D)).tail.tail.headD 0 =
      (c+(b+a/10)/10)%10+(b+exitCarry (c::D).reverse 0)%10 := by
  exact ffba_two3_third14 a b c D

macro "ffba_two3_reverse_zero_head_upper" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixThirteenExclusion
    `UniformCapLeftTailDynamics.PhaseTwelveSixThirteenExclusion.reverse_zero_head_upper))

private theorem reverse_zero_head_upper (L : List Nat) (i : Nat)
    (h : exitCarry L.reverse i=0) : L.headD 0≤9 := by
  exact ffba_two3_reverse_zero_head_upper L i h

private theorem third10 (r a b : Nat) (D : List Nat) (z : Nat) :
    (phase10Prefix (r::a::b::D) z).tail.tail.headD 0 =
      (b+(a+r/10)/10)%10+
        (a+exitCarry (b::D).reverse ((z+1)/10))%10 := by
  have hh := high_two r a (b::D) ((z+1)/10)
  simp only [phase10Prefix,hh,digits,List.cons_append,
    List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero]

private theorem phase10_nine_eleven_third_lower
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14) (hR : bounded R)
    (hhead : (phase10Prefix R z).headD 0=9)
    (hsecond : (phase10Prefix R z).tail.headD 0=11) :
    7≤(phase10Prefix R z).tail.tail.headD 0 := by
  cases hS : phase10Prefix R z with
  | nil =>
    simp only [hS,List.headD_nil] at hhead
    omega
  | cons u C =>
    have hu : u=9 := by
      simpa only [hS,List.headD_cons] using hhead
    subst u
    cases C with
    | nil =>
      simp only [hS,List.tail_cons,List.headD_nil] at hsecond
      omega
    | cons v T =>
      have hv : v=11 := by
        simpa only [hS,List.tail_cons,List.headD_cons] using hsecond
      subst v
      obtain ⟨r,t,A,hA,hRword,hr,ht,hT,hNil⟩ :=
        PhaseTenNineElevenSource.phase10_nine_eleven_source R T z hz hR hS
      have hlow : 7≤T.headD 0 := by
        cases A with
        | nil =>
          have hT13 : T=[13] := hNil rfl
          rw [hT13]
          decide
        | cons a D =>
          have hk : (z+1)/10≤1 := by
            rcases hz with rfl|rfl <;> decide
          have hc : exitCarry (a::D).reverse ((z+1)/10)≤1 :=
            exit_bound (a::D).reverse ((z+1)/10) hk
              (fun x hx => hA x (List.mem_reverse.mp hx))
          have hlast : 7≤(t+exitCarry (a::D).reverse ((z+1)/10))%10 := by
            rcases ht with rfl|rfl <;> omega
          rw [hT]
          change 7≤(a+t/10)%10+
            (t+exitCarry (a::D).reverse ((z+1)/10))%10
          omega
      simpa only [hS,List.tail_cons] using hlow

private theorem second_three_controls (a c r e q : Nat)
    (ha : a≤13) (hc : c≤1) (hr : r≤18) (he : e≤1) (hqbit : q≤1)
    (hin : (a+c)/10=1)
    (hrform : r=(a+1)%10+(a+c)%10)
    (hqform : q=(r+e)/10) (hout : r%10+q=3) :
    a=11 ∧ c=0 := by
  have has : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 := by omega
  have hcs : c=0 ∨ c=1 := by omega
  have hes : e=0 ∨ e=1 := by omega
  rcases has with rfl|rfl|rfl|rfl|rfl <;>
    rcases hcs with rfl|rfl <;>
    first
    | exact ⟨rfl,rfl⟩
    | rcases hes with rfl|rfl <;>
        simp_all only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] <;> omega

private theorem phase10_two_three_predecessor
    (R S U V : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hR : bounded R) (hS : bounded S) (hU : bounded U)
    (hSform : S=phase10Prefix R z)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned S 1 1)
    (hVform : V=phase12Prefix U)
    (hSr : exitCarry S.reverse 1=1)
    (hhead : V.headD 0=2) (hsecond : V.tail.headD 0=3) :
    ∃ T, bounded T ∧ S=9::11::T ∧ exitCarry T.reverse 1=0 := by
  have hUa : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 1) := by
    simpa only [hUform] using hU
  have hvh : (phase12Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 1)).headD 0=2 := by
    simpa only [hVform,hUform] using hhead
  obtain ⟨A,hA,hcases⟩ := phase12_head_two_or_six_predecessor
    S hS hSr hUa (Or.inl hvh)
  rcases hcases with ⟨hS9,hAr⟩|⟨hS11,hAr⟩|⟨hS16,hAr⟩
  · have hs9 : (phase10Prefix R z).headD 0=9 := by
      simp only [←hSform,hS9,List.headD_cons]
    have hlimit := phase10_nine_second R z hz hR hs9
    rw [←hSform] at hlimit
    cases A with
    | nil =>
      rw [hVform,hUform,hS9] at hsecond
      simp [N152CarrySeparation.NeutralRunInverse.aligned,
        phase12Prefix,digits,exitCarry] at hsecond
    | cons a T =>
      have ha : a≤18 := hA a List.mem_cons_self
      have ha13bound : a≤13 := by
        simpa only [hS9,List.tail_cons,List.headD_cons] using hlimit.1
      have hT : bounded T := by
        intro x hx
        exact hA x (List.mem_cons_of_mem a hx)
      let c := exitCarry T.reverse 1
      have hc : c≤1 := exit_bound T.reverse 1 (by decide)
        (fun x hx => hT x (List.mem_reverse.mp hx))
      have hin : (a+c)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,c] using hAr
      let r := (a+1)%10+(a+c)%10
      let D := N152CarrySeparation.NeutralRunInverse.aligned T ((a+1)/10) 1
      have hUword : U=0::r::D := by
        simp only [hUform,hS9,aligned_cons,hAr,Nat.reduceAdd,
          Nat.reduceMod,Nat.reduceDiv,r,c,D]
      have hr : r≤18 := hU r (by rw [hUword]; simp)
      have hD : bounded D := by
        intro x hx
        apply hU x
        rw [hUword]
        exact List.mem_cons_of_mem 0 (List.mem_cons_of_mem r hx)
      let e := exitCarry D.reverse 0
      have he : e≤1 := exit_bound D.reverse 0 (by decide)
        (fun x hx => hD x (List.mem_reverse.mp hx))
      let q := exitCarry (r::D).reverse 0
      have hqform : q=(r+e)/10 := by
        simp only [q,List.reverse_cons,exit_append,exitCarry,e]
      have hq : q≤1 := by omega
      have h3 : r%10+q%10=3 := by
        simpa only [hVform,hUword,second12,Nat.reduceDiv,
          Nat.add_zero,Nat.zero_add,q] using hsecond
      have hqm : q%10=q := Nat.mod_eq_of_lt (by omega)
      rw [hqm] at h3
      have hrdef : r=(a+1)%10+(a+c)%10 := rfl
      obtain ⟨ha11,hc0⟩ := second_three_controls a c r e q
        ha13bound hc hr he hq hin hrdef hqform h3
      exact ⟨T,hT,by simpa only [ha11] using hS9,hc0⟩

  · let D := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
    have hUword : U=4::D := by
      simp only [hUform,hS11,aligned_cons,hAr,Nat.reduceAdd,
        Nat.reduceMod,Nat.reduceDiv,D]
    have hD : bounded D := by
      intro x hx
      exact hU x (by rw [hUword]; exact List.mem_cons_of_mem 4 hx)
    have he : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
      (fun x hx => hD x (List.mem_reverse.mp hx))
    have hh := hhead
    rw [hVform,hUword,first12] at hh
    simp only [Nat.reduceMod] at hh
    omega
  · let D := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
    have hUword : U=13::D := by
      simp only [hUform,hS16,aligned_cons,hAr,Nat.reduceAdd,
        Nat.reduceMod,Nat.reduceDiv,D]
    have hD : bounded D := by
      intro x hx
      exact hU x (by rw [hUword]; exact List.mem_cons_of_mem 13 hx)
    have he : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
      (fun x hx => hD x (List.mem_reverse.mp hx))
    have hh := hhead
    rw [hVform,hUword,first12] at hh
    simp only [Nat.reduceMod] at hh
    omega


private theorem phase14_two_three_third_upper
    (V W B : List Nat) (hV : bounded V) (hW : bounded W)
    (hhead : V.headD 0=2) (hsecond : V.tail.headD 0=3)
    (hVr : exitCarry V.tail.tail.reverse 0=0)
    (hWform : W=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (hBtail : exitCarry B.tail.reverse 1=0)
    (hmap : phase14Prefix W=(11::B)++[16]) :
    V.tail.tail.headD 0≤6 := by
  cases V with
  | nil => simp at hhead
  | cons a A =>
    have ha : a=2 := by simpa only [List.headD_cons] using hhead
    subst a
    cases A with
    | nil => simp at hsecond
    | cons b T =>
      have hb : b=3 := by
        simpa only [List.tail_cons,List.headD_cons] using hsecond
      subst b
      cases T with
      | nil => simp
      | cons w E =>
        have hw : w≤18 := hV w (by simp)
        have hE : bounded E := by
          intro x hx
          exact hV x (by simp [hx])
        let d := exitCarry E.reverse 0
        have hd : d≤1 := exit_bound E.reverse 0 (by decide)
          (fun x hx => hE x (List.mem_reverse.mp hx))
        have hT0 : exitCarry (w::E).reverse 0=0 := by
          simpa only [List.tail_cons] using hVr
        have hin : (w+d)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,d] using hT0
        have h3 : exitCarry (3::w::E).reverse 0=0 := by
          rw [List.reverse_cons,exit_append,hT0]
          rfl
        let r := w%10+(w+d)%10
        let F := N152CarrySeparation.NeutralRunInverse.aligned E (w/10) 0
        have hWword : W=4::6::r::F := by
          simp only [hWform,aligned_cons,h3,hT0,Nat.add_zero,
            Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,r,d,F]
        have hF : bounded F := by
          intro x hx
          exact hW x (by rw [hWword]; simp [hx])
        have hr : r≤18 := hW r (by rw [hWword]; simp)
        let e := exitCarry F.reverse 0
        let q := exitCarry (r::F).reverse 0
        have he : e≤1 := exit_bound F.reverse 0 (by decide)
          (fun x hx => hF x (List.mem_reverse.mp hx))
        have hqform : q=(r+e)/10 := by
          simp only [q,List.reverse_cons,exit_append,exitCarry,e]
        have hq : q≤1 := by omega
        have hBne : B.tail≠[] := by
          intro hz
          rw [hz] at hBtail
          change (1:Nat)=0 at hBtail
          omega
        have hBbound : B.tail.headD 0≤9 :=
          reverse_zero_head_upper B.tail 1 hBtail
        have hcat : (((11::B)++[16]).tail.tail).headD 0=B.tail.headD 0 := by
          cases B with
          | nil => simp at hBne
          | cons b C =>
            cases C with
            | nil => simp at hBne
            | cons c C => rfl
        have hh := congrArg (fun L : List Nat => L.tail.tail.headD 0) hmap
        dsimp only at hh
        rw [hcat,hWword,third14] at hh
        have hthird : r%10+6+q=B.tail.headD 0 := by
          simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero,q] at hh
          have hm : (6+q)%10=6+q := Nat.mod_eq_of_lt (by omega)
          rw [hm] at hh
          omega
        have hrform : r=w%10+(w+d)%10 := rfl
        have hw10 : w<10 := by omega
        have hwd10 : w+d<10 := by omega
        have hrlinear : r=w+(w+d) := by
          rw [hrform,Nat.mod_eq_of_lt hw10,Nat.mod_eq_of_lt hwd10]
        change w≤6
        by_cases hle : w≤6
        · exact hle
        · have hw7 : 7≤w := by omega
          have hr14 : 14≤r := by omega
          have hrmod : r%10=r-10 := by omega
          rw [hrmod] at hthird
          omega

/-- The same full phase10/11/12/14 words have incompatible third-cell
bounds in the phase13 head2/second3 and phase15 head10 branch. -/
theorem phase10_twelve_two_three_rejected
    (R S U V W B : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hR : bounded R) (hS : bounded S) (hU : bounded U)
    (hV : bounded V) (hW : bounded W)
    (hSform : S=phase10Prefix R z)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned S 1 1)
    (hVform : V=phase12Prefix U)
    (hSr : exitCarry S.reverse 1=1)
    (hhead : V.headD 0=2) (hsecond : V.tail.headD 0=3)
    (hVr : exitCarry V.tail.tail.reverse 0=0)
    (hWform : W=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (hBtail : exitCarry B.tail.reverse 1=0)
    (hmap : phase14Prefix W=(11::B)++[16]) : False := by
  obtain ⟨T,hT,hS9,hTr⟩ := phase10_two_three_predecessor
    R S U V z hz hR hS hU hSform hUform hVform hSr hhead hsecond
  have hh : (phase10Prefix R z).headD 0=9 := by
    simp only [←hSform,hS9,List.headD_cons]
  have hs : (phase10Prefix R z).tail.headD 0=11 := by
    simp only [←hSform,hS9,List.tail_cons,List.headD_cons]
  have hTlower : 7≤T.headD 0 := by
    simpa only [←hSform,hS9,List.tail_cons] using
      phase10_nine_eleven_third_lower R z hz hR hh hs
  cases T with
  | nil => simp at hTlower
  | cons t E =>
    have ht : t≤18 := hT t List.mem_cons_self
    have ht7 : 7≤t := by simpa only [List.headD_cons] using hTlower
    have hE : bounded E := by
      intro x hx
      exact hT x (List.mem_cons_of_mem t hx)
    let d := exitCarry E.reverse 1
    have hd : d≤1 := exit_bound E.reverse 1 (by decide)
      (fun x hx => hE x (List.mem_reverse.mp hx))
    have hin : (t+d)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,d] using hTr
    have h11 : exitCarry (11::t::E).reverse 1=1 := by
      rw [List.reverse_cons,exit_append,hTr]
      rfl
    let r := (t+1)%10+(t+d)%10
    let F := N152CarrySeparation.NeutralRunInverse.aligned E ((t+1)/10) 1
    have hUword : U=0::3::r::F := by
      simp only [hUform,hS9,aligned_cons,h11,hTr,Nat.reduceAdd,
        Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,r,d,F]
    have hF : bounded F := by
      intro x hx
      exact hU x (by rw [hUword]; simp [hx])
    have hr : r≤18 := hU r (by rw [hUword]; simp)
    let e := exitCarry F.reverse 0
    let q := exitCarry (r::F).reverse 0
    have he : e≤1 := exit_bound F.reverse 0 (by decide)
      (fun x hx => hF x (List.mem_reverse.mp hx))
    have hqform : q=(r+e)/10 := by
      simp only [q,List.reverse_cons,exit_append,exitCarry,e]
    have hq : q≤1 := by omega
    have hv : V.tail.tail.headD 0=r%10+(3+q)%10 := by
      simp only [hVform,hUword,third12,Nat.reduceDiv,Nat.reduceAdd,
        Nat.add_zero,q]
    have hrform : r=(t+1)%10+(t+d)%10 := rfl
    have hlower : 9≤V.tail.tail.headD 0 := by
      have hm3 : (3+q)%10=3+q := Nat.mod_eq_of_lt (by omega)
      rw [hv,hm3]
      by_cases ht9 : t=9
      · have hd0 : d=0 := by omega
        have hr9 : r=9 := by
          simp only [hrform,ht9,hd0,Nat.reduceAdd,Nat.reduceMod]
        rw [hr9,Nat.reduceMod]
        omega
      · have htp : t+1<10 := by omega
        have htd : t+d<10 := by omega
        have hrlinear : r=(t+1)+(t+d) := by
          rw [hrform,Nat.mod_eq_of_lt htp,Nat.mod_eq_of_lt htd]
        have hr15 : 15≤r := by omega
        have hrmod : r%10=r-10 := by omega
        have hq1 : q=1 := by
          rw [hqform]
          omega
        rw [hrmod,hq1]
        omega
    have hupper := phase14_two_three_third_upper V W B
      hV hW hhead hsecond hVr hWform hBtail hmap
    omega

#print axioms phase10_twelve_two_three_rejected
end UniformCapLeftTailDynamics.PhaseTenTwoThreeExclusion
