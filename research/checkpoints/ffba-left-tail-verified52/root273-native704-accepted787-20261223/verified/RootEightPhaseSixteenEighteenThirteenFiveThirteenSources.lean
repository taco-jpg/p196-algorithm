import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenEighteenThirteenOneEightBounds

/-! SAME E/S phase16/phase18 cuts for output prefix 13,5,13.
Every suffix comes from the original E. The terminal13 state and the
complete terminal4 image are retained. No finite prefix census is used.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "tf13_first_scalar" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenEighteenThirteenOneEightBounds
    `UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenOneEightBounds.first_thirteen_scalar))
macro "tf13_nonempty" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenEighteenThirteenOneEightBounds
    `UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenOneEightBounds.aligned_scan_nonempty))
macro "tf13_small_quotient" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenEighteenThirteenOneEightBounds
    `UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenOneEightBounds.small_source_quotient))
macro "tf13_head_cases" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenEighteenThirteenOneEightBounds
    `UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenOneEightBounds.source_head_cases))
macro "tf13_head_bounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenEighteenThirteenOneEightBounds
    `UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenOneEightBounds.source_head_terminal_bounds))
macro "tf13_normal_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
    `UniformCapLeftTailDynamics.PhaseSixteenTwentyPaddedTerminalStates.normal_aligned_cell))

namespace PhaseSixteenEighteenThirteenFiveThirteenSources

abbrev ThirteenFiveRows (E X : List Nat) : Prop :=
  (∃ F, E=4::7::F ∧ Terminal16State (F++[13]) 6 ∧
    AlignedPaddedState F (X++[4]) 0 1 0 6 2 1) ∨
  (∃ F, E=9::7::F ∧ Terminal16State (F++[13]) 1 ∧
    AlignedPaddedState F (X++[4]) 0 1 0 6 2 0)

abbrev ThirteenFiveThirdRows (E R : List Nat) (d : Nat) : Prop :=
  (∃ T, E=4::7::13::T ∧ Terminal16State (T++[13]) 7 ∧
    AlignedPaddedState T ((d::R)++[4]) 1 1 0 7 2 1) ∨
  (∃ T, E=9::7::3::T ∧ Terminal16State (T++[13]) 2 ∧
    AlignedPaddedState T ((d::R)++[4]) 0 1 0 7 2 1) ∨
  (∃ T, E=9::7::8::T ∧ Terminal16State (T++[13]) 7 ∧
    AlignedPaddedState T ((d::R)++[4]) 0 1 0 7 2 0)

abbrev ThirteenFiveFourthRows (E : List Nat) (d : Nat) : Prop :=
  (d=12 ∧
    (E.take 4=[4,7,13,12] ∨ E.take 4=[4,7,13,16] ∨
      E.take 4=[9,7,3,12] ∨ E.take 4=[9,7,8,7])) ∨
  (d=15 ∧ (E.take 4=[4,7,13,13] ∨ E.take 4=[9,7,8,8])) ∨
  (d=16 ∧
    (E.take 4=[4,7,13,14] ∨ E.take 4=[9,7,3,9] ∨ E.take 4=[9,7,8,9]))

private theorem second_five_scalar
    (f l s a u : Nat) (hf : f≤18) (hl : l≤1) (hs : s≤1)
    (ha : a≤18) (hu : u≤1)
    (hsource : (f+s)/10=0) (himage : (a+u)/10=1)
    (hhead : a%10=5) (hdef : a=(f+l)%10+(f+s)%10) :
    f=7 ∧ s+l=1 ∧ (f+l)/10=0 ∧ (a+u)%10=5+u ∧ a/10=1 := by
  have ha15 : a=15 := by omega
  have hfs : f+s<10 := by omega
  have hfl : f+l<10 := by
    by_cases hlt : f+l<10
    · exact hlt
    · have hf9 : f=9 := by omega
      have hl1 : l=1 := by omega
      have hs0 : s=0 := by omega
      rw [hf9,hl1,hs0] at hdef
      simp only [Nat.reduceAdd,Nat.reduceMod] at hdef
      omega
  have hsum : a=(f+l)+(f+s) := by
    simpa only [Nat.mod_eq_of_lt hfl,Nat.mod_eq_of_lt hfs] using hdef
  have hf7 : f=7 := by omega
  have hsl : s+l=1 := by omega
  refine ⟨hf7,hsl,Nat.div_eq_of_lt hfl,?_,?_⟩ <;> omega

private theorem five_pad_state (u : Nat) : (5+u)+1=6+u := by
  omega

theorem phase18_thirteen_five_complete_cut
    (E X : List Nat)
    (hE : bounded E)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hHead : E.headD 0=4 ∨ E.headD 0=9)
    (h16 : Terminal16State (E++[13]) 3)
    (h18 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
        (13::5::X)++[4]) :
    ThirteenFiveRows E X := by
  have hEne : E≠[] :=
    tf13_nonempty E (5::X) 1 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0)
      2 13 h18
  obtain ⟨e,D,hEword⟩ : ∃ e D, E=e::D := by
    cases E with
    | nil => exact False.elim (hEne rfl)
    | cons e D => exact ⟨e,D,rfl⟩
  have he : e=4 ∨ e=9 := by
    simpa only [hEword,List.headD_cons] using hHead
  have heBound : e≤18 := hE e (by rw [hEword]; exact List.mem_cons_self)
  have hD : bounded D := fun x hx => hE x
    (by rw [hEword]; exact List.mem_cons_of_mem e hx)
  let l := (e+1)/10
  have hl : l≤1 := tf13_small_quotient e 1 heBound (by decide)
  let r := exitCarry D.reverse 1
  have hr : r≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  let g := (e+1)%10+(e+r)%10
  let M := N152CarrySeparation.NeutralRunInverse.aligned D l 1
  have hWord :
      N152CarrySeparation.NeutralRunInverse.aligned E 1 1=g::M := by
    simp only [hEword,N152CarrySeparation.NeutralRunInverse.aligned_cons,g,M,l,r]
  have hM : bounded M := fun x hx => hImage x
    (by rw [hWord]; exact List.mem_cons_of_mem g hx)
  let q := exitCarry M.reverse 0
  have hq : q≤1 := exit_bound M.reverse 0 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
  have hMap :
      (g%10+(3+(g+q)/10))::paddedScan M (g/10) 0 ((g+q)%10) 2=
        13::((5::X)++[4]) := by
    simpa only [hWord,padded_scan_cons,List.reverse_cons,exit_append,
      exitCarry,List.cons_append,Nat.add_zero,q] using h18
  obtain ⟨hg9,hr0,hq1⟩ :=
    tf13_first_scalar e r q g he hr hq rfl (List.cons.inj hMap).1
  have hCutD : paddedScan M 0 0 0 2=(5::X)++[4] := by
    simpa only [hg9,hq1,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using (List.cons.inj hMap).2
  have hDne : D≠[] := tf13_nonempty D X l 0 0 0 2 5 hCutD
  obtain ⟨f,F,hDword⟩ : ∃ f F, D=f::F := by
    cases D with
    | nil => exact False.elim (hDne rfl)
    | cons f F => exact ⟨f,F,rfl⟩
  have hf : f≤18 := hD f (by rw [hDword]; exact List.mem_cons_self)
  have hF : bounded F := fun x hx => hD x
    (by rw [hDword]; exact List.mem_cons_of_mem f hx)
  let s := exitCarry F.reverse 1
  have hs : s≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  let a := (f+l)%10+(f+s)%10
  let N := N152CarrySeparation.NeutralRunInverse.aligned F ((f+l)/10) 1
  have hMword : M=a::N := by
    simp only [M,hDword,N152CarrySeparation.NeutralRunInverse.aligned_cons,a,N,s]
  have ha : a≤18 := hM a (by rw [hMword]; exact List.mem_cons_self)
  have hN : bounded N := fun x hx => hM x
    (by rw [hMword]; exact List.mem_cons_of_mem a hx)
  let u := exitCarry N.reverse 0
  have hu : u≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hDreverse : (f+s)/10=0 := by
    simpa only [r,hDword,List.reverse_cons,exit_append,exitCarry,s] using hr0
  have hMreverse : (a+u)/10=1 := by
    simpa only [q,hMword,List.reverse_cons,exit_append,exitCarry,u] using hq1
  have hMapF :
      (a%10)::paddedScan N (a/10) 0 ((a+u)%10) 2=(5::X)++[4] := by
    simpa only [hMword,padded_scan_cons,Nat.add_zero] using hCutD
  obtain ⟨hf7,hsl,hforward,hmod,hdiv⟩ :=
    second_five_scalar f l s a u hf hl hs ha hu hDreverse hMreverse
      (List.cons.inj hMapF).1 rfl
  have hNword : N=N152CarrySeparation.NeutralRunInverse.aligned F 0 1 := by
    dsimp [N]
    rw [hforward]
  have hCutF :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned F 0 1) 1 0
        (5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned F 0 1).reverse 0) 2=
        X++[4] := by
    have ht := (List.cons.inj hMapF).2
    rw [hdiv,hmod] at ht
    simpa only [u,hNword] using ht
  have hEshape : E=e::7::F := by rw [hEword,hDword,hf7]
  have hEBounds : 3≤e ∧ e≤12 := tf13_head_bounds e he
  have hTermD : Terminal16State (7::(F++[13])) (e-3) :=
    terminal16_normal_step (7::(F++[13])) 3 e
      (by simpa only [hEshape,List.cons_append] using h16)
      hEBounds.1 hEBounds.2
  have hState : AlignedPaddedState F (X++[4]) 0 1 0 6 2 s :=
    { source_bounded := hF
      image_bounded := by simpa only [hNword] using hN
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := rfl
      source_reverse_bit := hs
      scan := ⟨1,5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned F 0 1).reverse 0,
        by decide,five_pad_state _,hCutF⟩ }
  have hCases : (e=4 ∧ s=1) ∨ (e=9 ∧ s=0) :=
    tf13_head_cases e s he hsl
  rcases hCases with ⟨he4,hs1⟩|⟨he9,hs0⟩
  · have hTermF : Terminal16State (F++[13]) 6 :=
      terminal16_normal_step (F++[13]) 1 7
        (by simpa only [he4,Nat.reduceSub] using hTermD) (by decide) (by decide)
    exact Or.inl ⟨F,by simpa only [he4] using hEshape,hTermF,
      by simpa only [hs1] using hState⟩
  · have hTermF : Terminal16State (F++[13]) 1 :=
      terminal16_normal_step (F++[13]) 6 7
        (by simpa only [he9,Nat.reduceSub] using hTermD) (by decide) (by decide)
    exact Or.inr ⟨F,by simpa only [he9] using hEshape,hTermF,
      by simpa only [hs0] using hState⟩

private theorem third_high_scalar
    (x s k : Nat) (hx : x≤16) (hs : s≤1) (hk : k≤1)
    (heq : 2*x+0+s=7+9*k+20*1) : x=13 ∧ s=1 := by
  omega

private theorem third_low_scalar
    (x s k : Nat) (hs : s≤1) (hk : k≤1)
    (heq : 2*x+0+s=7+9*k+20*0) :
    (x=3 ∧ s=1) ∨ (x=8 ∧ s=0) := by
  have hsCases : s=0 ∨ s=1 := by omega
  have hkCases : k=0 ∨ k=1 := by omega
  rcases hsCases with rfl|rfl <;> rcases hkCases with rfl|rfl <;> omega

theorem phase18_thirteen_five_thirteen_complete_cut
    (E R : List Nat) (d : Nat)
    (hRows : ThirteenFiveRows E (13::d::R)) :
    ThirteenFiveThirdRows E R d := by
  rcases hRows with ⟨F,hEF,hTerm,hState⟩|⟨F,hEF,hTerm,hState⟩
  · obtain ⟨x,T,s,k,hF,hx,hs,hk,heq,hNext⟩ :=
      aligned_padded_normal_step F ((d::R)++[4]) 0 1 0 6 2 1 7
        (by simpa only [List.cons_append] using hState)
        (by simp) (by decide) (by decide)
    have hx16 : x≤16 := by
      simpa only [hF,List.cons_append,List.headD_cons]
        using (terminal16_head_bounds (F++[13]) 6 hTerm).2
    obtain ⟨hx13,hs1⟩ := third_high_scalar x s k hx16 hs hk heq
    have hF13 : F=13::T := by simpa only [hx13] using hF
    have hTermT : Terminal16State (T++[13]) 7 :=
      terminal16_normal_step (T++[13]) 6 13
        (by simpa only [hF13,List.cons_append] using hTerm) (by decide) (by decide)
    exact Or.inl ⟨T,by rw [hEF,hF13],hTermT,
      by simpa only [hs1] using hNext⟩
  · obtain ⟨x,T,s,k,hF,hx,hs,hk,heq,hNext⟩ :=
      aligned_padded_normal_step F ((d::R)++[4]) 0 1 0 6 2 0 7
        (by simpa only [List.cons_append] using hState)
        (by simp) (by decide) (by decide)
    rcases third_low_scalar x s k hs hk heq with ⟨hx3,hs1⟩|⟨hx8,hs0⟩
    · have hF3 : F=3::T := by simpa only [hx3] using hF
      have hTermT : Terminal16State (T++[13]) 2 :=
        terminal16_normal_step (T++[13]) 1 3
          (by simpa only [hF3,List.cons_append] using hTerm) (by decide) (by decide)
      exact Or.inr (Or.inl ⟨T,by rw [hEF,hF3],hTermT,
        by simpa only [hs1] using hNext⟩)
    · have hF8 : F=8::T := by simpa only [hx8] using hF
      have hTermT : Terminal16State (T++[13]) 7 :=
        terminal16_normal_step (T++[13]) 1 8
          (by simpa only [hF8,List.cons_append] using hTerm) (by decide) (by decide)
      exact Or.inr (Or.inr ⟨T,by rw [hEF,hF8],hTermT,
        by simpa only [hs0] using hNext⟩)

private theorem fourth_cell_parameters
    (T R : List Nat) (l r b d : Nat)
    (hState : AlignedPaddedState T ((d::R)++[4]) l 1 0 7 2 r)
    (hTerm : Terminal16State (T++[13]) b) :
    ∃ y U q g u i p, T=y::U ∧ y≤18 ∧ q≤1 ∧ g≤18 ∧ u≤1 ∧ i≤1 ∧
      b≤y+1 ∧ y≤b+10 ∧ (y+q)/10=r ∧
      g=(y+l)%10+(y+q)%10 ∧
      p+i=7+(g+u)/10 ∧ (g+i)%10+p=d := by
  obtain ⟨i,p,hi,hSum,hMap⟩ := hState.scan
  have hTne : T≠[] := tf13_nonempty T R l i 0 p 2 d hMap
  obtain ⟨y,U,hTword⟩ : ∃ y U, T=y::U := by
    cases T with
    | nil => exact False.elim (hTne rfl)
    | cons y U => exact ⟨y,U,rfl⟩
  have hy : y≤18 := hState.source_bounded y
    (by rw [hTword]; exact List.mem_cons_self)
  have hU : bounded U := fun a ha => hState.source_bounded a
    (by rw [hTword]; exact List.mem_cons_of_mem y ha)
  let q := exitCarry U.reverse 1
  have hq : q≤1 := exit_bound U.reverse 1 (by decide)
    (fun a ha => hU a (List.mem_reverse.mp ha))
  let g := (y+l)%10+(y+q)%10
  let N := N152CarrySeparation.NeutralRunInverse.aligned U ((y+l)/10) 1
  have hWord : N152CarrySeparation.NeutralRunInverse.aligned T l 1=g::N := by
    simp only [hTword,N152CarrySeparation.NeutralRunInverse.aligned_cons,g,N,q]
  have hg : g≤18 := hState.image_bounded g
    (by rw [hWord]; exact List.mem_cons_self)
  have hN : bounded N := fun a ha => hState.image_bounded a
    (by rw [hWord]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry N.reverse 0
  have hu : u≤1 := exit_bound N.reverse 0 (by decide)
    (fun a ha => hN a (List.mem_reverse.mp ha))
  have hBounds : b≤y+1 ∧ y≤b+10 := by
    simpa only [hTword,List.cons_append,List.headD_cons]
      using terminal16_head_bounds (T++[13]) b hTerm
  have hReverse : (y+q)/10=r := by
    simpa only [hTword,List.reverse_cons,exit_append,exitCarry,q]
      using hState.source_reverse
  have hSum' : p+i=7+(g+u)/10 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,u] using hSum
  have hMap' :
      ((g+i)%10+p)::paddedScan N ((g+i)/10) 0 ((g+u)%10) 2=d::(R++[4]) := by
    simpa only [hWord,padded_scan_cons,List.cons_append,u] using hMap
  exact ⟨y,U,q,g,u,i,p,hTword,hy,hq,hg,hu,hi,hBounds.1,hBounds.2,
    hReverse,rfl,hSum',(List.cons.inj hMap').1⟩

private theorem fourth_normal_equation
    (y l q r g u i p d : Nat)
    (hy : y≤18) (hl : l≤1) (hq : q≤1) (hr : r≤1)
    (hg : g≤18) (hu : u≤1) (hi : i≤1)
    (hReverse : (y+q)/10=r)
    (hDef : g=(y+l)%10+(y+q)%10)
    (hSum : p+i=7+(g+u)/10) (hHead : (g+i)%10+p=d)
    (hd : d=12 ∨ d=15) :
    ∃ k, k≤1 ∧ 2*y+l+q=(d-7)+9*k+20*r := by
  have hd0 : 1≤d-7 := by omega
  have hd8 : d-7≤8 := by omega
  have hHead' : (g+i)%10+p=7+(d-7) := by omega
  have hCell := tf13_normal_cell y l q r g u i p 7 (d-7)
    hy hl hq hr hg hu hi hReverse hDef hSum hHead' hd0 hd8
  exact ⟨(g+u)/10,by omega,hCell.2.2.1⟩

private theorem neutral_sixteen_scalar
    (g u i p : Nat) (hg : g≤18) (hu : u≤1) (hi : i≤1)
    (hSum : p+i=7+(g+u)/10) (hHead : (g+i)%10+p=16) :
    g=9 ∨ g=18 := by
  by_cases hLow : g<9
  · have hReverse : (g+u)/10=0 := Nat.div_eq_of_lt (by omega)
    have hMod : (g+i)%10=g+i := Nat.mod_eq_of_lt (by omega)
    rw [hReverse] at hSum
    rw [hMod] at hHead
    omega
  · by_cases hNine : g=9
    · exact Or.inl hNine
    · have hTen : 10≤g := by omega
      have hReverse : (g+u)/10=1 := by omega
      have hMod : (g+i)%10=g+i-10 := by omega
      rw [hReverse] at hSum
      rw [hMod] at hHead
      exact Or.inr (by omega)

private theorem fourth_4713_scalar
    (y q g u i p d : Nat)
    (hy : y≤18) (hq : q≤1) (hg : g≤18) (hu : u≤1) (hi : i≤1)
    (hlo : 7≤y+1) (hhi : y≤7+10)
    (hReverse : (y+q)/10=1)
    (hDef : g=(y+1)%10+(y+q)%10)
    (hSum : p+i=7+(g+u)/10) (hHead : (g+i)%10+p=d)
    (hd : d=12 ∨ d=15 ∨ d=16) :
    (d=12 ∧ (y=12 ∨ y=16)) ∨ (d=15 ∧ y=13) ∨ (d=16 ∧ y=14) := by
  rcases hd with hd12|hd15|hd16
  · obtain ⟨k,hk,heq⟩ := fourth_normal_equation y 1 q 1 g u i p d
      hy (by decide) hq (by decide) hg hu hi hReverse hDef hSum hHead (Or.inl hd12)
    exact Or.inl ⟨hd12,by omega⟩
  · obtain ⟨k,hk,heq⟩ := fourth_normal_equation y 1 q 1 g u i p d
      hy (by decide) hq (by decide) hg hu hi hReverse hDef hSum hHead (Or.inr hd15)
    exact Or.inr (Or.inl ⟨hd15,by omega⟩)
  · have hCases : g=9 ∨ g=18 :=
      neutral_sixteen_scalar g u i p hg hu hi hSum (by simpa only [hd16] using hHead)
    have hForward : (y+1)/10=1 := by omega
    exact Or.inr (Or.inr ⟨hd16,by omega⟩)

private theorem fourth_973_scalar
    (y q g u i p d : Nat)
    (hy : y≤18) (hq : q≤1) (hg : g≤18) (hu : u≤1) (hi : i≤1)
    (hlo : 2≤y+1) (hhi : y≤2+10)
    (hReverse : (y+q)/10=1)
    (hDef : g=(y+0)%10+(y+q)%10)
    (hSum : p+i=7+(g+u)/10) (hHead : (g+i)%10+p=d)
    (hd : d=12 ∨ d=15 ∨ d=16) :
    (d=12 ∧ y=12) ∨ (d=16 ∧ y=9) := by
  rcases hd with hd12|hd15|hd16
  · obtain ⟨k,hk,heq⟩ := fourth_normal_equation y 0 q 1 g u i p d
      hy (by decide) hq (by decide) hg hu hi hReverse hDef hSum hHead (Or.inl hd12)
    exact Or.inl ⟨hd12,by omega⟩
  · obtain ⟨k,hk,heq⟩ := fourth_normal_equation y 0 q 1 g u i p d
      hy (by decide) hq (by decide) hg hu hi hReverse hDef hSum hHead (Or.inr hd15)
    omega
  · have hCases : g=9 ∨ g=18 :=
      neutral_sixteen_scalar g u i p hg hu hi hSum (by simpa only [hd16] using hHead)
    have hForward : (y+0)/10≤1 := by omega
    exact Or.inr ⟨hd16,by omega⟩

private theorem fourth_978_scalar
    (y q g u i p d : Nat)
    (hy : y≤18) (hq : q≤1) (hg : g≤18) (hu : u≤1) (hi : i≤1)
    (hlo : 7≤y+1) (hhi : y≤7+10)
    (hReverse : (y+q)/10=0)
    (hDef : g=(y+0)%10+(y+q)%10)
    (hSum : p+i=7+(g+u)/10) (hHead : (g+i)%10+p=d)
    (hd : d=12 ∨ d=15 ∨ d=16) :
    (d=12 ∧ y=7) ∨ (d=15 ∧ y=8) ∨ (d=16 ∧ y=9) := by
  rcases hd with hd12|hd15|hd16
  · obtain ⟨k,hk,heq⟩ := fourth_normal_equation y 0 q 0 g u i p d
      hy (by decide) hq (by decide) hg hu hi hReverse hDef hSum hHead (Or.inl hd12)
    exact Or.inl ⟨hd12,by omega⟩
  · obtain ⟨k,hk,heq⟩ := fourth_normal_equation y 0 q 0 g u i p d
      hy (by decide) hq (by decide) hg hu hi hReverse hDef hSum hHead (Or.inr hd15)
    exact Or.inr (Or.inl ⟨hd15,by omega⟩)
  · have hCases : g=9 ∨ g=18 :=
      neutral_sixteen_scalar g u i p hg hu hi hSum (by simpa only [hd16] using hHead)
    have hForward : (y+0)/10=0 := by omega
    exact Or.inr (Or.inr ⟨hd16,by omega⟩)

theorem phase18_thirteen_five_thirteen_fourth_rows
    (E R : List Nat) (d : Nat)
    (hRows : ThirteenFiveThirdRows E R d)
    (hd : d=12 ∨ d=15 ∨ d=16) :
    ThirteenFiveFourthRows E d := by
  rcases hRows with ⟨T,hEword,hTerm,hState⟩|
    ⟨T,hEword,hTerm,hState⟩|⟨T,hEword,hTerm,hState⟩
  · obtain ⟨y,U,q,g,u,i,p,hTword,hy,hq,hg,hu,hi,hlo,hhi,hRev,hDef,hSum,hHead⟩ :=
      fourth_cell_parameters T R 1 1 7 d hState hTerm
    have hTake : E.take 4=[4,7,13,y] := by
      simp only [hEword,hTword,List.take_succ_cons,List.take_zero]
    rcases fourth_4713_scalar y q g u i p d hy hq hg hu hi hlo hhi
      hRev hDef hSum hHead hd with ⟨hd12,hy12|hy16⟩|⟨hd15,hy13⟩|⟨hd16,hy14⟩
    · exact Or.inl ⟨hd12,Or.inl (by simpa only [hy12] using hTake)⟩
    · exact Or.inl ⟨hd12,Or.inr (Or.inl (by simpa only [hy16] using hTake))⟩
    · exact Or.inr (Or.inl ⟨hd15,Or.inl (by simpa only [hy13] using hTake)⟩)
    · exact Or.inr (Or.inr ⟨hd16,Or.inl (by simpa only [hy14] using hTake)⟩)
  · obtain ⟨y,U,q,g,u,i,p,hTword,hy,hq,hg,hu,hi,hlo,hhi,hRev,hDef,hSum,hHead⟩ :=
      fourth_cell_parameters T R 0 1 2 d hState hTerm
    have hTake : E.take 4=[9,7,3,y] := by
      simp only [hEword,hTword,List.take_succ_cons,List.take_zero]
    rcases fourth_973_scalar y q g u i p d hy hq hg hu hi hlo hhi
      hRev hDef hSum hHead hd with ⟨hd12,hy12⟩|⟨hd16,hy9⟩
    · exact Or.inl ⟨hd12,Or.inr (Or.inr (Or.inl (by simpa only [hy12] using hTake)))⟩
    · exact Or.inr (Or.inr ⟨hd16,Or.inr (Or.inl (by simpa only [hy9] using hTake))⟩)
  · obtain ⟨y,U,q,g,u,i,p,hTword,hy,hq,hg,hu,hi,hlo,hhi,hRev,hDef,hSum,hHead⟩ :=
      fourth_cell_parameters T R 0 0 7 d hState hTerm
    have hTake : E.take 4=[9,7,8,y] := by
      simp only [hEword,hTword,List.take_succ_cons,List.take_zero]
    rcases fourth_978_scalar y q g u i p d hy hq hg hu hi hlo hhi
      hRev hDef hSum hHead hd with ⟨hd12,hy7⟩|⟨hd15,hy8⟩|⟨hd16,hy9⟩
    · exact Or.inl ⟨hd12,Or.inr (Or.inr (Or.inr (by simpa only [hy7] using hTake)))⟩
    · exact Or.inr (Or.inl ⟨hd15,Or.inr (by simpa only [hy8] using hTake)⟩)
    · exact Or.inr (Or.inr ⟨hd16,Or.inr (Or.inr (by simpa only [hy9] using hTake))⟩)

theorem phase16_phase18_thirteen_five_thirteen_sources
    (E R : List Nat) (d : Nat)
    (hE : bounded E)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hHead : E.headD 0=4 ∨ E.headD 0=9)
    (h16 : Terminal16State (E++[13]) 3)
    (h18 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
        (13::5::13::d::R)++[4])
    (hd : d=12 ∨ d=15 ∨ d=16) :
    bounded E ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) ∧
    (E.headD 0=4 ∨ E.headD 0=9) ∧
    Terminal16State (E++[13]) 3 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
      (13::5::13::d::R)++[4] ∧
    ThirteenFiveThirdRows E R d ∧ ThirteenFiveFourthRows E d := by
  have hTwo := phase18_thirteen_five_complete_cut E (13::d::R)
    hE hImage hHead h16 h18
  have hThree := phase18_thirteen_five_thirteen_complete_cut E R d hTwo
  exact ⟨hE,hImage,hHead,h16,h18,hThree,
    phase18_thirteen_five_thirteen_fourth_rows E R d hThree hd⟩

end PhaseSixteenEighteenThirteenFiveThirteenSources
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenFiveThirteenSources.second_five_scalar
#print axioms UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenFiveThirteenSources.five_pad_state
#print axioms UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenFiveThirteenSources.phase18_thirteen_five_complete_cut
#print axioms UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenFiveThirteenSources.third_high_scalar
#print axioms UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenFiveThirteenSources.third_low_scalar
#print axioms UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenFiveThirteenSources.phase18_thirteen_five_thirteen_complete_cut
#print axioms UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenFiveThirteenSources.fourth_cell_parameters
#print axioms UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenFiveThirteenSources.fourth_normal_equation
#print axioms UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenFiveThirteenSources.neutral_sixteen_scalar
#print axioms UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenFiveThirteenSources.fourth_4713_scalar
#print axioms UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenFiveThirteenSources.fourth_973_scalar
#print axioms UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenFiveThirteenSources.fourth_978_scalar
#print axioms UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenFiveThirteenSources.phase18_thirteen_five_thirteen_fourth_rows
#print axioms UniformCapLeftTailDynamics.PhaseSixteenEighteenThirteenFiveThirteenSources.phase16_phase18_thirteen_five_thirteen_sources
