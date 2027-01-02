import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeHeads
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineNineExclusion

/-! Complete phase22 and phase24--30 words exclude the SAME head14 arm.
Every carry is an exit of a displayed physical word. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwentyPrefix PhaseTwentyFourPrefix PhaseTwentyEightPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem fourteen_reverse_digits_cons (a : Nat) (A : List Nat) (c : Nat) :
    (digits (a::A).reverse c).reverse=
      (a+exitCarry A.reverse c)%10::(digits A.reverse c).reverse := by
  simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]

private theorem fourteen_aligned_length (A : List Nat) (l h : Nat) :
    (N152CarrySeparation.NeutralRunInverse.aligned A l h).length=A.length := by
  simp [N152CarrySeparation.NeutralRunInverse.aligned,List.length_zipWith,digits_length]

private theorem fourteen_phase24_length (D : List Nat) :
    (phase24Prefix D).length=D.length+1 := by
  simp [phase24Prefix,List.length_zipWith,digits_length]

private theorem fourteen_phase26_length (D : List Nat) :
    (phase26Prefix D).length=D.length+1 := by
  simp [phase26Prefix,List.length_zipWith,digits_length]

private theorem fourteen_phase28_length (D : List Nat) :
    (phase28Prefix D).length=D.length+1 := by
  simp [phase28Prefix,List.length_zipWith,digits_length]

private theorem fourteen_two_le_length (A : List Nat) (h : A.tail≠[]) :
    2≤A.length := by
  cases A with
  | nil => exact False.elim (h rfl)
  | cons a T =>
    cases T with
    | nil => exact False.elim (h rfl)
    | cons b S =>
      simp only [List.length_cons]
      omega

private theorem fourteen_two_cells (A : List Nat) (h : 2≤A.length) :
    ∃ a b C, A=a::b::C := by
  cases A with
  | nil =>
    change 2≤0 at h
    omega
  | cons a T =>
    cases T with
    | nil =>
      change 2≤1 at h
      omega
    | cons b S => exact ⟨a,b,S,rfl⟩

/-- The two-cell source uses its actual terminal coefficient. The
longer source uses its next digit pair; both retain consumed head10. -/
theorem phase22_six_seven_second_upper
    (D A : List Nat) (hD : bounded D) (hhead : D.headD 0=15)
    (hmap : phase22Prefix D=10::A)
    (ha : A.headD 0=6 ∨ A.headD 0=7) :
    A.tail.headD 0≤11 := by
  cases D with
  | nil =>
    change (0:Nat)=15 at hhead
    omega
  | cons u R =>
    have hu : u=15 := by simpa only [List.headD_cons] using hhead
    subst u
    cases R with
    | nil =>
      have hh := congrArg (fun L : List Nat => L.tail.headD 0) hmap
      change (11:Nat)=A.headD 0 at hh
      rcases ha with h6|h7 <;> omega
    | cons r S =>
      have hr18 : r≤18 := hD r (by simp)
      have hS : bounded S := by
        intro x hx
        exact hD x (List.mem_cons_of_mem 15 (List.mem_cons_of_mem r hx))
      let e := exitCarry S.reverse 1
      have he : e≤1 := exit_bound S.reverse 1 (by decide)
        (fun x hx => hS x (List.mem_reverse.mp hx))
      have hq : exitCarry (r::S).reverse 1=(r+e)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,e]
      have hh := congrArg (fun L : List Nat => L.tail.headD 0) hmap
      have hhi := fourteen_reverse_digits_cons 15 (r::S) 1
      have hp : (r+1)%10+5+(r+e)/10=A.headD 0 := by
        have ht : (r+1)%10+(15+exitCarry (r::S).reverse 1)%10=
            A.headD 0 := by
          simpa only [phase22Prefix,hhi,digits,List.cons_append,
            List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
            Nat.add_zero,Nat.reduceDiv] using hh
        rw [hq] at ht
        have hqb : (r+e)/10≤1 := by omega
        have hm : (15+(r+e)/10)%10=5+(r+e)/10 := by omega
        rw [hm] at ht
        omega
      have hcases : r=0 ∨ r=9 ∨ r=1 ∨ r=10 := by
        rcases ha with h6|h7
        · have hx := phase30_digit_preimage r e 0 hr18 he (by decide)
            (Or.inr (by omega))
          rcases hx with h0|h9
          · exact Or.inl h0
          · exact Or.inr (Or.inl h9)
        · have hx := phase30_digit_preimage r e 1 hr18 he (by decide)
            (Or.inr (by omega))
          rcases hx with h1|h10
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr h10))
      have hnine : r=9 → e=1 := by
        intro h9
        rw [h9] at hp
        change 0+5+(9+e)/10=A.headD 0 at hp
        rcases ha with h6|h7 <;> omega
      cases S with
      | nil =>
        have ht := congrArg (fun L : List Nat => L.tail.tail.headD 0) hmap
        have ht' : 4+(r+1)/10+(r+1)%10=A.tail.headD 0 := by
          simpa only [phase22Prefix,digits,exitCarry,List.reverse_cons,
            List.reverse_nil,List.reverse_append,List.nil_append,
            List.cons_append,List.append_nil,List.zipWith_cons_cons,
            List.zipWith_nil_left,List.tail_cons,List.headD_cons,
            Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using ht
        rcases hcases with rfl|rfl|rfl|rfl <;>
          simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at ht' <;> omega
      | cons s T =>
        have ht := congrArg (fun L : List Nat => L.tail.tail.headD 0) hmap
        have hhi0 := fourteen_reverse_digits_cons 15 (r::s::T) 1
        have hhi1 := fourteen_reverse_digits_cons r (s::T) 1
        have ht' : (s+(r+1)/10)%10+(r+e)%10=A.tail.headD 0 := by
          simpa only [phase22Prefix,hhi0,hhi1,digits,List.cons_append,
            List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
            Nat.add_zero,Nat.reduceDiv,e] using ht
        have hm := Nat.mod_lt (s+(r+1)/10) (by decide : 0<10)
        rcases hcases with h0|h9|h1|h10
        · rw [h0] at ht'
          have hme : (0+e)%10=e := by omega
          rw [hme] at ht'
          omega
        · have he1 := hnine h9
          rw [h9,he1] at ht'
          change (s+1)%10+0=A.tail.headD 0 at ht'
          have hm1 := Nat.mod_lt (s+1) (by decide : 0<10)
          omega
        · rw [h1] at ht'
          have hme : (1+e)%10=1+e := Nat.mod_eq_of_lt (by omega)
          rw [hme] at ht'
          omega
        · rw [h10] at ht'
          have hme : (10+e)%10=e := by omega
          rw [hme] at ht'
          omega


private theorem fourteen_phase24_small_second
    (p x k r e y : Nat) (hp : p=6 ∨ p=7)
    (hx : x≤11) (hk : k≤1) (he : e≤1)
    (hc : (x+k)/10=1) (hr : r=x%10+(x+k)%10)
    (hy : y=(r+1)%10+(2*p+2+(r+e)/10)%10) :
    (p=6 → y≤8) ∧ (p=7 → y≤10) := by
  have _ := hp
  have hx9 : 9≤x := by omega
  by_cases h9 : x=9
  · have hk1 : k=1 := by omega
    have hr9 : r=9 := by simpa only [h9,hk1,Nat.reduceAdd,Nat.reduceMod] using hr
    rw [hr9] at hy
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at hy
    constructor
    · intro hp6
      rw [hp6] at hy
      omega
    · intro hp7
      rw [hp7] at hy
      omega
  · have hx10 : 10≤x := by omega
    have hm0 : x%10=x-10 := by omega
    have hm1 : (x+k)%10=x+k-10 := by omega
    rw [hm0,hm1] at hr
    have hr3 : r≤3 := by omega
    have hq0 : (r+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
    rw [hq0,hm] at hy
    constructor
    · intro hp6
      rw [hp6] at hy
      change y=r+1+4 at hy
      omega
    · intro hp7
      rw [hp7] at hy
      change y=r+1+6 at hy
      omega

private theorem fourteen_phase26_small_second
    (y f r e z g : Nat) (hy : y≤10) (hf : f≤1) (he : e≤1)
    (hg : g≤1) (hc : (y+f)/10=1)
    (hr : r=y%10+(y+f)%10)
    (hz : z=(r+1)%10+7+(r+e)/10)
    (hcz : (z+g)/10=1) :
    z=9 ∧ g=1 := by
  have hy9 : 9≤y := by omega
  by_cases h9 : y=9
  · have hf1 : f=1 := by omega
    have hr9 : r=9 := by simpa only [h9,hf1,Nat.reduceAdd,Nat.reduceMod] using hr
    rw [hr9] at hz
    change z=0+7+(9+e)/10 at hz
    omega
  · have hy10 : y=10 := by omega
    have hrF : r=f := by
      rw [hy10] at hr
      have hm : (10+f)%10=f := by omega
      simpa only [hm,Nat.reduceMod,Nat.zero_add] using hr
    have hr1 : r≤1 := by omega
    have hq0 : (r+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
    rw [hq0,hm] at hz
    omega

/-- The head-only rows are pulled through the full phase22 map and the
same phase24/26/28 maps. The lower bound is the existing phase30/31
consequence, with its true tail and consumed-head boundary. -/
theorem phase29_fourteen_head_excluded
    (Q : Nat → List Nat) (h22b : bounded (Q 22))
    (h22head : (Q 22).headD 0=15)
    (hm22 : phase22Prefix (Q 22)=10::Q 23)
    (h23 : PhaseTwentyThreeTwentySevenTrace Q (Q 23))
    (h27 : PhaseTwentySevenThirtyOneTrace Q (Q 27))
    (hs31 : PhaseThirtyOneHeadState ((Q 31).headD 0)
      (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0))
    (hs23 : PhaseTwentyThreeHeadState ((Q 23).headD 0)
      (exitCarry (Q 23).tail.reverse 1)
      ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
      ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1)
      ((Q 29).headD 0)) :
    (Q 29).headD 0≠14 := by
  intro h14
  have hlow := phase29_nine_fourteen_second_lower Q h27 hs31 (Or.inr h14)
  have hrows :
      ((Q 23).headD 0=6 ∧ exitCarry (Q 23).tail.reverse 1=1 ∧
        (Q 25).headD 0=6 ∧ exitCarry (Q 25).tail.reverse 0=1 ∧
        (Q 27).headD 0=3 ∧ exitCarry (Q 27).tail.reverse 1=0) ∨
      ((Q 23).headD 0=7 ∧ exitCarry (Q 23).tail.reverse 1=1 ∧
        (Q 25).headD 0=8 ∧ exitCarry (Q 25).tail.reverse 0=1 ∧
        (Q 27).headD 0=7 ∧ exitCarry (Q 27).tail.reverse 1=1) := by
    simp only [PhaseTwentyThreeHeadState,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hs23
    rcases hs23 with ⟨_,_,_,_,_,_,h10⟩|⟨hp,hc,hb,hd,ha,hk,_⟩|
      ⟨_,_,_,_,_,_,h10⟩|⟨hp,hc,hb,hd,ha,hk,_⟩
    · omega
    · exact Or.inl ⟨hp,hc,hb,hd,ha,hk⟩
    · omega
    · exact Or.inr ⟨hp,hc,hb,hd,ha,hk⟩
  have hpCases : (Q 23).headD 0=6 ∨ (Q 23).headD 0=7 := by
    rcases hrows with h6|h7
    · exact Or.inl h6.1
    · exact Or.inr h7.1
  have hxBound := phase22_six_seven_second_upper (Q 22) (Q 23)
    h22b h22head hm22 hpCases
  rcases h23 with ⟨hP,_,_,_,_,h24,hD24,hm24,hA,_,_,h26,hD26,_,hm26,_⟩
  rcases h27 with ⟨hC,_,_,_,h28,hD28,hm28,_,_,_,_,_,_,_,_⟩
  have hl24 : (Q 24).length=(Q 23).length := by
    rw [h24]
    exact fourteen_aligned_length _ _ _
  have hl26 : (Q 26).length=(Q 25).length := by
    rw [h26]
    exact fourteen_aligned_length _ _ _
  have hl28 : (Q 28).length=(Q 27).length := by
    rw [h28]
    exact fourteen_aligned_length _ _ _
  have hl25 := congrArg List.length hm24
  have hl27 := congrArg List.length hm26
  have hl29 := congrArg List.length hm28
  simp only [fourteen_phase24_length,List.length_append,List.length_singleton] at hl25
  simp only [fourteen_phase26_length,List.length_append,List.length_singleton] at hl27
  simp only [fourteen_phase28_length,List.length_append,List.length_singleton] at hl29
  have h29len := fourteen_two_le_length (Q 29) hlow.1
  obtain ⟨p,x,X,hPword⟩ := fourteen_two_cells (Q 23) (by omega)
  obtain ⟨b,y,Y,hAword⟩ := fourteen_two_cells (Q 25) (by omega)
  obtain ⟨a,z,Z,hCword⟩ := fourteen_two_cells (Q 27) (by omega)
  have hpc : p=6 ∨ p=7 := by
    simpa only [hPword,List.headD_cons] using hpCases
  have hx11 : x≤11 := by
    simpa only [hPword,List.tail_cons,List.headD_cons] using hxBound
  have hX : bounded X := by
    intro t ht
    exact hP t (by rw [hPword]; exact List.mem_cons_of_mem p (List.mem_cons_of_mem x ht))
  have hY : bounded Y := by
    intro t ht
    exact hA t (by rw [hAword]; exact List.mem_cons_of_mem b (List.mem_cons_of_mem y ht))
  have hZ : bounded Z := by
    intro t ht
    exact hC t (by rw [hCword]; exact List.mem_cons_of_mem a (List.mem_cons_of_mem z ht))
  let k := exitCarry X.reverse 1
  let f := exitCarry Y.reverse 0
  let g := exitCarry Z.reverse 1
  have hk : k≤1 := exit_bound X.reverse 1 (by decide)
    (fun t ht => hX t (List.mem_reverse.mp ht))
  have hf : f≤1 := exit_bound Y.reverse 0 (by decide)
    (fun t ht => hY t (List.mem_reverse.mp ht))
  have hg : g≤1 := exit_bound Z.reverse 1 (by decide)
    (fun t ht => hZ t (List.mem_reverse.mp ht))
  have hc23 : exitCarry (x::X).reverse 1=1 := by
    have hc : exitCarry (Q 23).tail.reverse 1=1 := by
      rcases hrows with h6|h7
      · exact h6.2.1
      · exact h7.2.1
    simpa only [hPword,List.tail_cons] using hc
  have hc25 : exitCarry (y::Y).reverse 0=1 := by
    have hc : exitCarry (Q 25).tail.reverse 0=1 := by
      rcases hrows with h6|h7
      · exact h6.2.2.2.1
      · exact h7.2.2.2.1
    simpa only [hAword,List.tail_cons] using hc
  have hxCarry : (x+k)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,k] using hc23
  have hyCarry : (y+f)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,f] using hc25
  let r := x%10+(x+k)%10
  let R := N152CarrySeparation.NeutralRunInverse.aligned X (x/10) 1
  have hpdiv : (p+1)/10=0 := by rcases hpc with h6|h7 <;> omega
  have hpsum : (p+1)%10+(p+1)%10=2*p+2 := by
    rcases hpc with h6|h7 <;> omega
  have hDword : Q 24=(2*p+2)::r::R := by
    have ht := h24
    rw [hPword,aligned_cons,hc23,hpsum,hpdiv,aligned_cons] at ht
    simpa only [Nat.add_zero] using ht
  have hR : bounded R := by
    intro t ht
    exact hD24 t (by rw [hDword]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
  let e := exitCarry R.reverse 0
  have he : e≤1 := exit_bound R.reverse 0 (by decide)
    (fun t ht => hR t (List.mem_reverse.mp ht))
  have hqr : exitCarry (r::R).reverse 0=(r+e)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry,e]
  have hsecond := congrArg (fun L : List Nat => L.tail.headD 0) hm24
  rw [hDword,hAword] at hsecond
  have hhi := fourteen_reverse_digits_cons (2*p+2) (r::R) 0
  have huDiv : (2*p+2)/10=1 := by rcases hpc with h6|h7 <;> omega
  have hyEq : y=(r+1)%10+(2*p+2+(r+e)/10)%10 := by
    have ht : (r+(2*p+2)/10)%10+
        (2*p+2+exitCarry (r::R).reverse 0)%10=y := by
      simpa only [phase24Prefix,hhi,digits,List.cons_append,
        List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero] using hsecond
    rw [huDiv,hqr] at ht
    exact ht.symm
  have hysmall := fourteen_phase24_small_second p x k r e y
    hpc hx11 hk he hxCarry rfl hyEq
  rcases hrows with hrow6|hrow7
  · have hp6 : p=6 := by simpa only [hPword,List.headD_cons] using hrow6.1
    have hy8 := hysmall.1 hp6
    omega
  · have hp7 : p=7 := by simpa only [hPword,List.headD_cons] using hrow7.1
    have hb8 : b=8 := by simpa only [hAword,List.headD_cons] using hrow7.2.2.1
    have ha7 : a=7 := by simpa only [hCword,List.headD_cons] using hrow7.2.2.2.2.1
    have hc27 : exitCarry (z::Z).reverse 1=1 := by
      simpa only [hCword,List.tail_cons] using hrow7.2.2.2.2.2
    have hzCarry : (z+g)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,g] using hc27
    have hy10 := hysmall.2 hp7
    let r26 := y%10+(y+f)%10
    let R26 := N152CarrySeparation.NeutralRunInverse.aligned Y (y/10) 0
    have hD26word : Q 26=17::r26::R26 := by
      have ht := h26
      rw [hAword,hb8,aligned_cons,hc25] at ht
      simpa only [Nat.reduceMod,Nat.reduceAdd,Nat.reduceDiv,aligned_cons,Nat.add_zero] using ht
    have hR26 : bounded R26 := by
      intro t ht
      exact hD26 t (by rw [hD26word]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
    let e26 := exitCarry R26.reverse 0
    have he26 : e26≤1 := exit_bound R26.reverse 0 (by decide)
      (fun t ht => hR26 t (List.mem_reverse.mp ht))
    have hq26 : exitCarry (r26::R26).reverse 0=(r26+e26)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,e26]
    have h26second := congrArg (fun L : List Nat => L.tail.headD 0) hm26
    rw [hD26word,hCword] at h26second
    have h26hi := fourteen_reverse_digits_cons 17 (r26::R26) 0
    have hzEq : z=(r26+1)%10+7+(r26+e26)/10 := by
      have ht : (r26+1)%10+(17+exitCarry (r26::R26).reverse 0)%10=z := by
        simpa only [phase26Prefix,h26hi,digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero,
          Nat.reduceDiv] using h26second
      rw [hq26] at ht
      have hr26 : r26≤18 := hD26 r26 (by rw [hD26word]; simp)
      have hq26b : (r26+e26)/10≤1 := by omega
      have hm : (17+(r26+e26)/10)%10=7+(r26+e26)/10 := by omega
      rw [hm] at ht
      omega
    obtain ⟨hz9,hg1⟩ := fourteen_phase26_small_second y f r26 e26 z g
      hy10 hf he26 hg hyCarry rfl hzEq hzCarry
    let R28 := N152CarrySeparation.NeutralRunInverse.aligned Z (z/10) 1
    have hD28base : Q 28=16::(z%10+(z+g)%10)::R28 := by
      have ht := h28
      rw [hCword,ha7,aligned_cons,hc27] at ht
      simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,aligned_cons,Nat.add_zero] using ht
    have hD28word : Q 28=16::9::R28 := by
      simpa only [hz9,hg1,Nat.reduceAdd,Nat.reduceMod] using hD28base
    have hR28 : bounded R28 := by
      intro t ht
      exact hD28 t (by rw [hD28word]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
    let e28 := exitCarry R28.reverse 1
    have he28 : e28≤1 := exit_bound R28.reverse 1 (by decide)
      (fun t ht => hR28 t (List.mem_reverse.mp ht))
    have hq28 : exitCarry (9::R28).reverse 1=(9+e28)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,e28]
    obtain ⟨j,w,J,h29word⟩ := fourteen_two_cells (Q 29) h29len
    have h28second := congrArg (fun L : List Nat => L.tail.headD 0) hm28
    rw [hD28word,h29word] at h28second
    have h28hi := fourteen_reverse_digits_cons 16 (9::R28) 1
    have hwEq : w=(16+(9+e28)/10)%10 := by
      have ht : (16+exitCarry (9::R28).reverse 1)%10=w := by
        simpa only [phase28Prefix,h28hi,digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero,
          Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using h28second
      rw [hq28] at ht
      exact ht.symm
    have hw15 : 15≤w := by
      simpa only [h29word,List.tail_cons,List.headD_cons] using hlow.2
    omega

#print axioms phase22_six_seven_second_upper
#print axioms phase29_fourteen_head_excluded
end UniformCapLeftTailDynamics
