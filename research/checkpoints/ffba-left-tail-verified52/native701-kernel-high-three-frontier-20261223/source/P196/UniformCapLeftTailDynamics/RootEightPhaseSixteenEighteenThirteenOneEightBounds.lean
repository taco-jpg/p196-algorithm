import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! SAME-word strengthening of the phase16/phase18 prefix 13,1,8.
The complete terminal13 source and terminal4 image are retained.
The old BadSevenPrefix theorem is unchanged. No finite search is used.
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
namespace PhaseSixteenEighteenThirteenOneEightBounds

private theorem small_source_quotient
    (x c : Nat) (hx : x≤18) (hc : c≤1) : (x+c)/10≤1 := by
  omega

private theorem first_thirteen_scalar
    (e r q g : Nat) (he : e=4 ∨ e=9) (hr : r≤1) (hq : q≤1)
    (hgdef : g=(e+1)%10+(e+r)%10)
    (hhead : g%10+(3+(g+q)/10)=13) :
    g=9 ∧ r=0 ∧ q=1 := by
  have hrCases : r=0 ∨ r=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases he with rfl|rfl <;>
    rcases hrCases with rfl|rfl <;>
    rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hgdef <;>
    subst g <;>
    simp_all

private theorem second_one_scalar
    (f l s a u : Nat)
    (hf : f≤18) (hl : l≤1) (hs : s≤1) (ha : a≤18) (hu : u≤1)
    (hsource : (f+s)/10=0) (himage : (a+u)/10=1)
    (hhead : a%10=1) (hdef : a=(f+l)%10+(f+s)%10) :
    f=5 ∧ s+l=1 ∧ (f+l)/10=0 ∧
      (a+u)%10=1+u ∧ a/10=1 := by
  have ha11 : a=11 := by omega
  have hforward : (f+l)/10≤1 := small_source_quotient f l hf hl
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem source_head_cases
    (e s : Nat) (he : e=4 ∨ e=9) (hs : s+(e+1)/10=1) :
    (e=4 ∧ s=1) ∨ (e=9 ∧ s=0) := by
  rcases he with rfl|rfl <;> omega

private theorem source_head_terminal_bounds
    (e : Nat) (he : e=4 ∨ e=9) : 3≤e ∧ e≤12 := by
  omega

private theorem one_pad_state (q : Nat) : (1+q)+1=2+q := by
  omega

private theorem third_eight_scalar
    (x s k : Nat) (hx : x≤14) (hs : s≤1) (hk : k≤1)
    (heq : 2*x+0+s=6+9*k+20*1) :
    x=13 ∧ s=0 := by
  omega

private theorem six_with_bit
    (q : Nat) (hq : q≤1) : (6+q)/10=0 ∧ (6+q)%10=6+q := by
  omega

private theorem fourth_choices_scalar
    (y s a u d : Nat)
    (hlo : 9≤y+1) (hs : s≤1) (hu : u≤1)
    (hr : (y+s)/10=0)
    (ha : a=(y+1)%10+(y+s)%10)
    (hd : a%10+(6+(a+u)/10)=d) :
    d=14 ∨ d=15 ∨ d=16 := by
  have hy : y=8 ∨ y=9 := by omega
  rcases hy with rfl|rfl <;> omega

private theorem fourth_choices_not_low
    (d : Nat) (hd : d≤13) (hc : d=14 ∨ d=15 ∨ d=16) : False := by
  omega

private theorem aligned_scan_nonempty
    (D X : List Nat) (l i j p t c : Nat)
    (hscan :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D l 1) i j p t=
        (c::X)++[4]) : D≠[] := by
  intro hn
  have hlen := congrArg List.length hscan
  rw [padded_scan_length,
    PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hlen
  simp only [hn,List.length_nil,List.length_cons,List.length_append] at hlen
  omega

private theorem thirteen_one_complete_cut
    (E X : List Nat)
    (hE : bounded E)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hHead : E.headD 0=4 ∨ E.headD 0=9)
    (h16 : Terminal16State (E++[13]) 3)
    (h18 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
        (13::1::X)++[4]) :
    ∃ F, E=4::5::F ∧ bounded F ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned F 0 1) ∧
      exitCarry F.reverse 1=1 ∧ Terminal16State (F++[13]) 4 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned F 0 1) 1 0
        (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned F 0 1).reverse 0) 2=
        X++[4] := by
  have hEne : E≠[] :=
    aligned_scan_nonempty E (1::X) 1 0 0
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
  have hl : l≤1 := small_source_quotient e 1 heBound (by decide)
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
        13::((1::X)++[4]) := by
    simpa only [hWord,padded_scan_cons,List.reverse_cons,exit_append,
      exitCarry,List.cons_append,Nat.add_zero,q] using h18
  obtain ⟨hg9,hr0,hq1⟩ :=
    first_thirteen_scalar e r q g he hr hq rfl (List.cons.inj hMap).1
  have hCutD : paddedScan M 0 0 0 2=(1::X)++[4] := by
    simpa only [hg9,hq1,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using (List.cons.inj hMap).2
  have hDne : D≠[] := aligned_scan_nonempty D X l 0 0 0 2 1 hCutD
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
      (a%10)::paddedScan N (a/10) 0 ((a+u)%10) 2=(1::X)++[4] := by
    simpa only [hMword,padded_scan_cons,Nat.add_zero] using hCutD
  obtain ⟨hf5,hsl,hforward,hmod,hdiv⟩ :=
    second_one_scalar f l s a u hf hl hs ha hu hDreverse hMreverse
      (List.cons.inj hMapF).1 rfl
  have hNword : N=N152CarrySeparation.NeutralRunInverse.aligned F 0 1 := by
    dsimp [N]
    rw [hforward]
  have hCutF :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned F 0 1) 1 0
        (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned F 0 1).reverse 0) 2=
        X++[4] := by
    have ht := (List.cons.inj hMapF).2
    rw [hdiv,hmod] at ht
    simpa only [u,hNword] using ht
  have hEshape : E=e::5::F := by rw [hEword,hDword,hf5]
  have hEBounds : 3≤e ∧ e≤12 := source_head_terminal_bounds e he
  have hTermD : Terminal16State (5::(F++[13])) (e-3) :=
    terminal16_normal_step (5::(F++[13])) 3 e
      (by simpa only [hEshape,List.cons_append] using h16)
      hEBounds.1 hEBounds.2
  have hCases : (e=4 ∧ s=1) ∨ (e=9 ∧ s=0) :=
    source_head_cases e s he hsl
  rcases hCases with ⟨he4,hs1⟩|⟨he9,hs0⟩
  · have hTermF : Terminal16State (F++[13]) 4 :=
      terminal16_normal_step (F++[13]) 1 5
        (by simpa only [he4,Nat.reduceSub] using hTermD) (by decide) (by decide)
    exact ⟨F,by simpa only [he4] using hEshape,hF,
      by simpa only [hNword] using hN,hs1,hTermF,hCutF⟩
  · have hFr : exitCarry (F++[13]).reverse 1=0 := by
      have hBase : exitCarry F.reverse 1=0 := hs0
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hBase
    exact False.elim (terminal16_deficit_reverse_zero_impossible (F++[13]) 6
      (by decide) (by simpa only [he9,Nat.reduceSub] using hTermD) hFr)

private theorem eight_complete_cut
    (F R : List Nat) (d : Nat)
    (hF : bounded F)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned F 0 1))
    (hFr : exitCarry F.reverse 1=1)
    (hTermF : Terminal16State (F++[13]) 4)
    (hscan :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned F 0 1) 1 0
        (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned F 0 1).reverse 0) 2=
        (8::d::R)++[4]) :
    ∃ G, F=13::G ∧ bounded G ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned G 1 1) ∧
      exitCarry G.reverse 1=0 ∧ Terminal16State (G++[13]) 9 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned G 1 1) 0 0
        (6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned G 1 1).reverse 0) 2=
        (d::R)++[4] := by
  have hState : AlignedPaddedState F ((8::d::R)++[4]) 0 1 0 2 2 1 :=
    { source_bounded := hF
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hFr
      source_reverse_bit := by decide
      scan := ⟨1,1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned F 0 1).reverse 0,
        by decide,one_pad_state _,hscan⟩ }
  obtain ⟨x,G,s,k,hFword,hx,hs,hk,heq,hGstate⟩ :=
    aligned_padded_normal_step F ((d::R)++[4]) 0 1 0 2 2 1 6
      (by simpa only [List.cons_append] using hState)
      (by simp) (by decide) (by decide)
  have hUpper := (terminal16_head_bounds (F++[13]) 4 hTermF).2
  have hx14 : x≤14 := by
    simpa only [hFword,List.cons_append,List.headD_cons] using hUpper
  obtain ⟨hx13,hs0⟩ := third_eight_scalar x s k hx14 hs hk heq
  have hF13 : F=13::G := by simpa only [hx13] using hFword
  have hG : bounded G := hGstate.source_bounded
  let K := N152CarrySeparation.NeutralRunInverse.aligned G 1 1
  have hK : bounded K := hGstate.image_bounded
  have hGr : exitCarry G.reverse 1=0 := hGstate.source_reverse.trans hs0
  have hTermG : Terminal16State (G++[13]) 9 :=
    terminal16_normal_step (G++[13]) 4 13
      (by simpa only [hF13,List.cons_append] using hTermF) (by decide) (by decide)
  have hWord : N152CarrySeparation.NeutralRunInverse.aligned F 0 1=6::K := by
    simp only [hF13,N152CarrySeparation.NeutralRunInverse.aligned_cons,hGr,K,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hKr : exitCarry K.reverse 0≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  obtain ⟨hdiv,hmod⟩ := six_with_bit (exitCarry K.reverse 0) hKr
  have hCut :
      (8:Nat)::paddedScan K 0 0 (6+exitCarry K.reverse 0) 2=
        8::((d::R)++[4]) := by
    simpa only [hWord,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      hdiv,hmod,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,List.cons_append]
      using hscan
  exact ⟨G,hF13,hG,hK,hGr,hTermG,(List.cons.inj hCut).2⟩

private theorem final_fourth_choices
    (G R : List Nat) (d : Nat)
    (hG : bounded G)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned G 1 1))
    (hGr : exitCarry G.reverse 1=0)
    (hTerm : Terminal16State (G++[13]) 9)
    (hscan :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned G 1 1) 0 0
        (6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned G 1 1).reverse 0) 2=
        (d::R)++[4]) :
    d=14 ∨ d=15 ∨ d=16 := by
  have hGne : G≠[] :=
    aligned_scan_nonempty G R 1 0 0
      (6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned G 1 1).reverse 0)
      2 d hscan
  obtain ⟨y,H,hGword⟩ : ∃ y H, G=y::H := by
    cases G with
    | nil => exact False.elim (hGne rfl)
    | cons y H => exact ⟨y,H,rfl⟩
  have hH : bounded H := fun x hx => hG x
    (by rw [hGword]; exact List.mem_cons_of_mem y hx)
  let s := exitCarry H.reverse 1
  have hs : s≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hReverse : (y+s)/10=0 := by
    simpa only [hGword,List.reverse_cons,exit_append,exitCarry,s] using hGr
  have hLower := (terminal16_head_bounds (G++[13]) 9 hTerm).1
  have hyLower : 9≤y+1 := by
    simpa only [hGword,List.cons_append,List.headD_cons] using hLower
  let a := (y+1)%10+(y+s)%10
  let N := N152CarrySeparation.NeutralRunInverse.aligned H ((y+1)/10) 1
  have hWord : N152CarrySeparation.NeutralRunInverse.aligned G 1 1=a::N := by
    simp only [hGword,N152CarrySeparation.NeutralRunInverse.aligned_cons,a,N,s]
  have hN : bounded N := fun x hx => hImage x
    (by rw [hWord]; exact List.mem_cons_of_mem a hx)
  let u := exitCarry N.reverse 0
  have hu : u≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hCut :
      (a%10+(6+(a+u)/10))::paddedScan N (a/10) 0 ((a+u)%10) 2=
        d::(R++[4]) := by
    simpa only [hWord,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      Nat.add_zero,u,List.cons_append] using hscan
  exact fourth_choices_scalar y s a u d hyLower hs hu hReverse rfl
    (List.cons.inj hCut).1

theorem phase16_phase18_thirteen_one_eight_fourth_choices
    (E R : List Nat) (d : Nat)
    (hE : bounded E)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hHead : E.headD 0=4 ∨ E.headD 0=9)
    (h16 : Terminal16State (E++[13]) 3)
    (h18 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
        (13::1::8::d::R)++[4]) :
    d=14 ∨ d=15 ∨ d=16 := by
  obtain ⟨F,_,hF,hFImage,hFr,hFTerm,hFscan⟩ :=
    thirteen_one_complete_cut E (8::d::R) hE hImage hHead h16 h18
  obtain ⟨G,_,hG,hGImage,hGr,hGTerm,hGscan⟩ :=
    eight_complete_cut F R d hF hFImage hFr hFTerm hFscan
  exact final_fourth_choices G R d hG hGImage hGr hGTerm hGscan

theorem phase16_phase18_thirteen_one_eight_low_impossible
    (E R : List Nat) (d : Nat)
    (hE : bounded E)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hHead : E.headD 0=4 ∨ E.headD 0=9)
    (h16 : Terminal16State (E++[13]) 3)
    (h18 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
        (13::1::8::d::R)++[4])
    (hd : d≤13) : False :=
  fourth_choices_not_low d hd
    (phase16_phase18_thirteen_one_eight_fourth_choices E R d hE hImage hHead h16 h18)

#print axioms small_source_quotient
#print axioms first_thirteen_scalar
#print axioms second_one_scalar
#print axioms source_head_cases
#print axioms source_head_terminal_bounds
#print axioms one_pad_state
#print axioms third_eight_scalar
#print axioms six_with_bit
#print axioms fourth_choices_scalar
#print axioms fourth_choices_not_low
#print axioms aligned_scan_nonempty
#print axioms thirteen_one_complete_cut
#print axioms eight_complete_cut
#print axioms final_fourth_choices
#print axioms phase16_phase18_thirteen_one_eight_fourth_choices
#print axioms phase16_phase18_thirteen_one_eight_low_impossible
end PhaseSixteenEighteenThirteenOneEightBounds
end UniformCapLeftTailDynamics
