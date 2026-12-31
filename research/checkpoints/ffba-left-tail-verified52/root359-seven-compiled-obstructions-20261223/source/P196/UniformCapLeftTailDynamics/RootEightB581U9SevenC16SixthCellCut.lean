import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! A complete phase44/46/48 contraction for the original C16 tail.
All three source/image maps and terminal borders are retained.
SOURCE_ONLY_NATIVE_PENDING. No finite-word evaluator or native replay. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenC16SixthCellCut

structure C16SixthCellData (R P J S : List Nat) : Prop where
  original_phase44 :
    paddedScan (aligned R 1 0) 1 0
      (1+exitCarry (aligned R 1 0).reverse 0) 8=P++[16]
  original_phase46 :
    paddedScan (aligned P 0 1) 1 1
      (1+exitCarry (aligned P 0 1).reverse 1) 4=J
  original_phase48 :
    paddedScan (aligned J 0 1) 1 0
      (7+exitCarry (aligned J 0 1).reverse 0) 2=S++[4]
  source_state : Terminal16State (R++[4,10]) 7
  phase45_state : Terminal16State (P++[16,16]) 2
  phase47_state : Terminal16State (J++[13]) 2
  phase49_state : Terminal16State (S++[4,10]) 8
  source_length : P.length=R.length
  middle_length : J.length=P.length+1
  target_length : S.length=J.length
  source_seven : R=7::R.tail
  phase45_eight : P=8::P.tail
  phase47_head : J=(9+exitCarry P.tail.reverse 1)::J.tail
  source_tail_bounded : bounded R.tail
  phase45_tail_bounded : bounded P.tail
  phase47_tail_bounded : bounded J.tail
  phase49_tail_bounded : bounded S.tail
  source_image_tail_bounded : bounded (aligned R.tail 0 0)
  phase45_image_tail_bounded : bounded (aligned P.tail 0 1)
  phase47_image_tail_bounded :
    bounded (aligned J.tail (exitCarry P.tail.reverse 1) 1)
  source_tail_reverse : exitCarry R.tail.reverse 0=0
  source_tail_forward : exitCarry R.tail 0=0
  phase45_tail_forward : exitCarry P.tail 0=1
  phase47_tail_forward :
    exitCarry J.tail (exitCarry P.tail.reverse 1)=1
  phase45_tail_reverse_le_one : exitCarry P.tail.reverse 1≤1
  phase47_tail_reverse_le_one : exitCarry J.tail.reverse 1≤1
  phase49_tail_reverse_le_one : exitCarry S.tail.reverse 0≤1
  source_tail_state : Terminal16State (R.tail++[4,10]) 0
  phase45_tail_state : Terminal16State (P.tail++[16,16]) 6
  phase47_tail_state :
    Terminal16State (J.tail++[13]) (7+exitCarry P.tail.reverse 1)
  phase44_tail_map :
    paddedScan (aligned R.tail 0 0) 1 0
      (5+exitCarry (aligned R.tail 0 0).reverse 0) 8=P.tail++[16]
  phase46_tail_map :
    paddedScan (aligned P.tail 0 1) 1 1
      (6+exitCarry P.tail.reverse 1+
        exitCarry (aligned P.tail 0 1).reverse 1) 4=J.tail
  following_cases :
    (exitCarry P.tail.reverse 1=0 ∧ exitCarry J.tail.reverse 1=1 ∧
      S=(7+exitCarry (aligned J.tail 0 1).reverse 0)::S.tail ∧
      paddedScan (aligned J.tail 0 1) 1 0
        ((9+exitCarry (aligned J.tail 0 1).reverse 0)%10) 2=
          S.tail++[4] ∧
      exitCarry S.tail 0=0 ∧
      (exitCarry (aligned J.tail 0 1).reverse 0=0 →
        exitCarry S.tail.reverse 0=1) ∧
      (exitCarry (aligned J.tail 0 1).reverse 0=1 →
        Terminal16State (S.tail++[4,10]) 0)) ∨
    (exitCarry P.tail.reverse 1=1 ∧
      S=(8+exitCarry J.tail.reverse 1)::S.tail ∧
      paddedScan (aligned J.tail 1 1) 0 0
        (exitCarry J.tail.reverse 1+
          exitCarry (aligned J.tail 1 1).reverse 0) 2=S.tail++[4] ∧
      exitCarry S.tail (exitCarry J.tail.reverse 1)=0 ∧
      Terminal16State (S.tail++[4,10]) (exitCarry J.tail.reverse 1) ∧
      (exitCarry J.tail.reverse 1=1 → exitCarry S.tail.reverse 0=0))

/- Proof-only repair helpers isolate arithmetic from the complete word maps.
They add no caller assumptions and do not change the public result. -/
private theorem repair_middle_rows
    (p b j e c d f v s : Nat)
    (hb : b≤1) (he : e≤1) (hd : d≤1) (hv : v≤1)
    (hc : c≤18) (hpR : (p+b)/10=0) (hjR : (j+e)/10=1)
    (hC : c=p%10+(p+b)%10)
    (hJ : j=(c+1)%10+1+(c+d)/10)
    (hF : f=j%10+(j+e)%10)
    (hS : s=(f+1)%10+7+(f+v)/10) (hs : s≤9) :
    c=2*p+b ∧ (p=3 ∨ p=4 ∨ p=8) := by
  have hp : p≤9 := by omega
  have hcEq : c=2*p+b := by omega
  have hjUpper : j≤11 := by
    have hm := Nat.mod_lt (c+1) (show 0<10 by decide)
    have hq : (c+d)/10≤1 := by omega
    omega
  have hjLower : 9≤j := by omega
  have hjNe : j≠11 := by
    intro h11
    have hfEq : f=2+e := by omega
    have hsLarge : s=10+e := by
      clear p b c d hb hc hd hpR hC hJ hp hcEq hjUpper hjLower
      omega
    omega
  have hjSmall : j≤10 := by omega
  have hcCases : c=7 ∨ c=8 ∨ c=16 ∨ c=17 := by
    clear e f v s he hv hjR hF hS hs hjNe
    omega
  clear j e d f v s he hd hv hjR hJ hF hS hs hjUpper hjLower hjNe hjSmall
  exact ⟨hcEq,by omega⟩

private theorem repair_source_rows
    (x a g u p : Nat) (ha : a≤1) (hu : u≤1)
    (hx : 6≤x) (hr : (x+a)/10=0)
    (hg : g=(x+1)%10+(x+a)%10)
    (hp : p=(g+1)%10+1+(g+u)/10)
    (hRows : p=3 ∨ p=4 ∨ p=8) :
    x=7 ∧ a=0 ∧ p=8 ∧ g=15 := by
  have hxUpper : x≤9 := by omega
  have hxNe : x≠9 := by
    intro h9
    have ha0 : a=0 := by omega
    have hg9 : g=9 := by omega
    have hpSmall : p≤2 := by omega
    omega
  have hgLinear : g=2*x+1+a := by omega
  have hpLinear : p+7=g := by omega
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

private theorem repair_middle_eight
    (c b d j : Nat) (hb : b≤1) (hd : d≤1)
    (hc : c=16+b) (hj : j=(c+1)%10+1+(c+d)/10) :
    j=9+b ∧ j/10=b ∧ (c+1)/10=1 ∧
      (c+d)%10=6+b+d := by
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

private theorem repair_zero_tail
    (j e f v s : Nat) (hj : j=9) (he : e≤1) (hv : v≤1)
    (hr : (j+e)/10=1) (hf : f=j%10+(j+e)%10)
    (hs : s=(f+1)%10+7+(f+v)/10) :
    e=1 ∧ f=9 ∧ s=7+v ∧ (s+1)/10=0 := by
  have he1 : e=1 := by omega
  have hf9 : f=9 := by omega
  constructor
  · exact he1
  constructor
  · exact hf9
  constructor <;> omega

private theorem repair_one_tail
    (j e f v s : Nat) (hj : j=10) (he : e≤1) (hv : v≤1)
    (hf : f=j%10+(j+e)%10)
    (hs : s=(f+1)%10+7+(f+v)/10) :
    f=e ∧ s=8+e ∧ (f+1)/10=0 ∧
      (f+v)%10=e+v ∧ (s+1)/10=e := by
  have hfe : f=e := by omega
  constructor
  · exact hfe
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

private theorem repair_bit_facts (u : Nat) (hu : u≤1) :
    (u=0 ∨ u=1) ∧ (15+u)%10=5+u ∧
      2≤9+u ∧ 9+u≤11 ∧ (9+u)-2=7+u ∧
      8≤8+u ∧ 8+u≤17 ∧ (8+u)-8=u := by
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

private theorem repair_balance (u n : Nat) :
    (n+u)+1=(n+1)+u := by omega

private theorem repair_bit_nonzero_one (u : Nat) (hu : u≤1)
    (hn : u≠0) : u=1 := by omega

private theorem repair_nine_reverse_zero (u : Nat) (hu : u≤1)
    (hr : (9+u)/10=0) : u=0 := by omega

theorem phase44_phase46_phase48_c16_sixth_cell_cut
    (R P J S : List Nat)
    (hR : bounded R) (hP : bounded P) (hJ : bounded J) (hS : bounded S)
    (hER : bounded (aligned R 1 0))
    (hCP : bounded (aligned P 0 1))
    (hFJ : bounded (aligned J 0 1))
    (hStateR : Terminal16State (R++[4,10]) 7)
    (hRr : exitCarry R.reverse 0=0) (hRf : exitCarry R 1=0)
    (hPr : exitCarry P.reverse 1=0) (hPf : exitCarry P 0=1)
    (hJr : exitCarry J.reverse 1=1) (hJf : exitCarry J 0=1)
    (hSr : exitCarry S.reverse 0=0) (hSf : exitCarry S 1=0)
    (hSupper : S.headD 0≤9)
    (h44 : paddedScan (aligned R 1 0) 1 0
      (1+exitCarry (aligned R 1 0).reverse 0) 8=P++[16])
    (h46 : paddedScan (aligned P 0 1) 1 1
      (1+exitCarry (aligned P 0 1).reverse 1) 4=J)
    (h48 : paddedScan (aligned J 0 1) 1 0
      (7+exitCarry (aligned J 0 1).reverse 0) 2=S++[4]) :
    C16SixthCellData R P J S := by
  have hPL : P.length=R.length := by
    have hl := congrArg List.length h44
    simp only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil] at hl
    omega
  have hJL : J.length=P.length+1 := by
    have hl := congrArg List.length h46
    simpa only [padded_scan_length,aligned_length] using hl.symm
  have hSL : S.length=J.length := by
    have hl := congrArg List.length h48
    simp only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil] at hl
    omega
  have hRne : R≠[] := by
    intro hz
    have hl := (terminal16_head_bounds (R++[4,10]) 7 hStateR).1
    simp only [hz,List.nil_append,List.cons_append,List.headD_cons] at hl
    omega
  have hRpos : 0<R.length := by
    cases R with
    | nil => exact False.elim (hRne rfl)
    | cons x A => simp only [List.length_cons]; omega
  have hPne : P≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_nil] at hl
    omega
  have hJne : J≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_nil] at hl
    omega
  have hSne : S≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_nil] at hl
    omega
  obtain ⟨x,A,hRw⟩ : ∃ x A, R=x::A := by
    cases R with
    | nil => exact False.elim (hRne rfl)
    | cons x A => exact ⟨x,A,rfl⟩
  obtain ⟨p,B,hPw⟩ : ∃ p B, P=p::B := by
    cases P with
    | nil => exact False.elim (hPne rfl)
    | cons p B => exact ⟨p,B,rfl⟩
  obtain ⟨j,K,hJw⟩ : ∃ j K, J=j::K := by
    cases J with
    | nil => exact False.elim (hJne rfl)
    | cons j K => exact ⟨j,K,rfl⟩
  obtain ⟨s,T,hSw⟩ : ∃ s T, S=s::T := by
    cases S with
    | nil => exact False.elim (hSne rfl)
    | cons s T => exact ⟨s,T,rfl⟩
  have hA : bounded A := fun y hy => hR y
    (by rw [hRw]; exact List.mem_cons_of_mem x hy)
  have hB : bounded B := fun y hy => hP y
    (by rw [hPw]; exact List.mem_cons_of_mem p hy)
  have hK : bounded K := fun y hy => hJ y
    (by rw [hJw]; exact List.mem_cons_of_mem j hy)
  have hT : bounded T := fun y hy => hS y
    (by rw [hSw]; exact List.mem_cons_of_mem s hy)
  let a := exitCarry A.reverse 0
  let b := exitCarry B.reverse 1
  let e := exitCarry K.reverse 1
  let G := aligned A ((x+1)/10) 0
  let D := aligned B (p/10) 1
  let F := aligned K (j/10) 1
  let g := (x+1)%10+(x+a)%10
  let c := p%10+(p+b)%10
  let f := j%10+(j+e)%10
  have ha : a≤1 := exit_bound A.reverse 0 (by decide)
    (fun y hy => hA y (List.mem_reverse.mp hy))
  have hb : b≤1 := exit_bound B.reverse 1 (by decide)
    (fun y hy => hB y (List.mem_reverse.mp hy))
  have he : e≤1 := exit_bound K.reverse 1 (by decide)
    (fun y hy => hK y (List.mem_reverse.mp hy))
  have hTrev : exitCarry T.reverse 0≤1 :=
    exit_bound T.reverse 0 (by decide)
      (fun y hy => hT y (List.mem_reverse.mp hy))
  have hERw : aligned R 1 0=g::G := by
    simp only [hRw,aligned_cons,g,G,a]
  have hCPw : aligned P 0 1=c::D := by
    simp only [hPw,aligned_cons,Nat.add_zero,c,D,b]
  have hFJw : aligned J 0 1=f::F := by
    simp only [hJw,aligned_cons,Nat.add_zero,f,F,e]
  have hG : bounded G := fun y hy => hER y
    (by rw [hERw]; exact List.mem_cons_of_mem g hy)
  have hD : bounded D := fun y hy => hCP y
    (by rw [hCPw]; exact List.mem_cons_of_mem c hy)
  have hF : bounded F := fun y hy => hFJ y
    (by rw [hFJw]; exact List.mem_cons_of_mem f hy)
  have hg : g≤18 := hER g (by rw [hERw]; exact List.mem_cons_self)
  have hc : c≤18 := hCP c (by rw [hCPw]; exact List.mem_cons_self)
  let u := exitCarry G.reverse 0
  let d := exitCarry D.reverse 1
  let v := exitCarry F.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun y hy => hG y (List.mem_reverse.mp hy))
  have hd : d≤1 := exit_bound D.reverse 1 (by decide)
    (fun y hy => hD y (List.mem_reverse.mp hy))
  have hv : v≤1 := exit_bound F.reverse 0 (by decide)
    (fun y hy => hF y (List.mem_reverse.mp hy))
  have hxR : (x+a)/10=0 := by
    simpa only [hRw,List.reverse_cons,exit_append,exitCarry] using hRr
  have hpR : (p+b)/10=0 := by
    simpa only [hPw,List.reverse_cons,exit_append,exitCarry] using hPr
  have hjR : (j+e)/10=1 := by
    simpa only [hJw,List.reverse_cons,exit_append,exitCarry] using hJr
  have hxLower : 6≤x := by
    have hl := (terminal16_head_bounds (R++[4,10]) 7 hStateR).1
    simp only [hRw,List.cons_append,List.headD_cons] at hl
    omega
  have hsUpper : s≤9 := by
    simpa only [hSw,List.headD_cons] using hSupper
  have hpEq : p=(g+1)%10+1+(g+u)/10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h44
    simp only [hERw,hPw,padded_scan_cons,List.cons_append,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry] at hh
    change (g+1)%10+(1+(g+u)/10)=p at hh
    simpa only [Nat.add_assoc] using hh.symm
  have hjEq : j=(c+1)%10+1+(c+d)/10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h46
    simp only [hCPw,hJw,padded_scan_cons,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry] at hh
    change (c+1)%10+(1+(c+d)/10)=j at hh
    simpa only [Nat.add_assoc] using hh.symm
  have hsEq : s=(f+1)%10+7+(f+v)/10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h48
    simp only [hFJw,hSw,padded_scan_cons,List.cons_append,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry] at hh
    change (f+1)%10+(7+(f+v)/10)=s at hh
    simpa only [Nat.add_assoc] using hh.symm
  have hCFormula : c=p%10+(p+b)%10 := rfl
  have hFFormula : f=j%10+(j+e)%10 := rfl
  obtain ⟨hcEq,hpCases⟩ := repair_middle_rows p b j e c d f v s
    hb he hd hv hc hpR hjR hCFormula hjEq hFFormula hsEq hsUpper
  obtain ⟨hxSeven,haZero,hpEight,hgFifteen⟩ :=
    repair_source_rows x a g u p ha hu hxLower hxR rfl hpEq hpCases
  have hcSixteen : c=16+b := by
    simpa only [hpEight,Nat.reduceMul] using hcEq
  obtain ⟨hjNine,hjDiv,hcIn,hcPad⟩ :=
    repair_middle_eight c b d j hb hd hcSixteen hjEq
  obtain ⟨hbCases,hbMod,hbLower,hbUpper,hbSub,hbEightLower,hbEightUpper,hbEightSub⟩ :=
    repair_bit_facts b hb
  obtain ⟨heCases,heMod,heLower,heUpper,heSub,heEightLower,heEightUpper,heEightSub⟩ :=
    repair_bit_facts e he
  have hUMod : (15+u)%10=5+u := (repair_bit_facts u hu).2.1
  have hGword : G=aligned A 0 0 := by
    simp only [G,hxSeven,Nat.reduceAdd,Nat.reduceDiv]
  have hDword : D=aligned B 0 1 := by
    simp only [D,hpEight,Nat.reduceDiv]
  have hFword : F=aligned K b 1 := by
    simp only [F,hjDiv]
  have hAState : Terminal16State (A++[4,10]) 0 := by
    have hh : Terminal16State (7::(A++[4,10])) 7 := by
      simpa only [hRw,hxSeven,List.cons_append] using hStateR
    simpa only [Nat.sub_self] using
      terminal16_normal_step (A++[4,10]) 7 7 hh (by decide) (by decide)
  have hPState : Terminal16State (P++[16,16]) 2 := by
    have hh := padded_terminal16_state (aligned R 1 0) (P++[16])
      1 0 (1+exitCarry (aligned R 1 0).reverse 0) 8 2 hER
      (by decide) (by decide) (by decide)
      (repair_balance _ 1) h44.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hh
  have hJState : Terminal16State (J++[13]) 2 := by
    have hh := padded_terminal16_state (aligned P 0 1) J
      1 1 (1+exitCarry (aligned P 0 1).reverse 1) 4 2 hCP
      (by decide) (by decide) (by decide)
      (repair_balance _ 1) h46.symm
    simpa only [Nat.reduceAdd] using hh
  have hSState : Terminal16State (S++[4,10]) 8 := by
    have hh := padded_terminal16_state (aligned J 0 1) (S++[4])
      1 0 (7+exitCarry (aligned J 0 1).reverse 0) 2 8 hFJ
      (by decide) (by decide) (by decide)
      (repair_balance _ 7) h48.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hh
  have hBState : Terminal16State (B++[16,16]) 6 := by
    have hh : Terminal16State (8::(B++[16,16])) 2 := by
      simpa only [hPw,hpEight,List.cons_append] using hPState
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (B++[16,16]) 2 8 hh (by decide) (by decide)
  have hKState : Terminal16State (K++[13]) (7+b) := by
    have hh : Terminal16State ((9+b)::(K++[13])) 2 := by
      simpa only [hJw,hjNine,List.cons_append] using hJState
    simpa only [hbSub] using terminal16_normal_step
      (K++[13]) 2 (9+b) hh hbLower hbUpper
  have hAf : exitCarry A 0=0 := by
    simpa only [hRw,hxSeven,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hRf
  have hBf : exitCarry B 0=1 := by
    simpa only [hPw,hpEight,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hPf
  have hKf : exitCarry K b=1 := by
    simpa only [hJw,exitCarry,Nat.add_zero,hjDiv] using hJf
  have h44Tail : paddedScan (aligned A 0 0) 1 0
      (5+exitCarry (aligned A 0 0).reverse 0) 8=B++[16] := by
    have hh := congrArg List.tail h44
    simp only [hERw,hPw,padded_scan_cons,List.cons_append,List.tail_cons] at hh
    have hmod : (15+exitCarry G.reverse 0)%10=5+exitCarry G.reverse 0 := hUMod
    have hh0 : paddedScan G 1 0 (5+exitCarry G.reverse 0) 8=B++[16] := by
      simpa only [hgFifteen,Nat.reduceAdd,Nat.reduceDiv,hmod] using hh
    simpa only [hGword] using hh0
  have h46Tail : paddedScan (aligned B 0 1) 1 1
      (6+b+exitCarry (aligned B 0 1).reverse 1) 4=K := by
    have hh := congrArg List.tail h46
    simp only [hCPw,hJw,padded_scan_cons,List.tail_cons] at hh
    have hp : (c+exitCarry D.reverse 1)%10=6+b+exitCarry D.reverse 1 := hcPad
    have hh0 : paddedScan D 1 1 (6+b+exitCarry D.reverse 1) 4=K := by
      simpa only [hcIn,hp] using hh
    simpa only [hDword] using hh0
  have h48Tail : paddedScan F ((f+1)/10) 0
      ((f+exitCarry F.reverse 0)%10) 2=T++[4] := by
    have hh := congrArg List.tail h48
    simpa only [hFJw,hSw,padded_scan_cons,List.cons_append,List.tail_cons] using hh
  have hFollowing :
      (b=0 ∧ e=1 ∧
        S=(7+exitCarry (aligned K 0 1).reverse 0)::T ∧
        paddedScan (aligned K 0 1) 1 0
          ((9+exitCarry (aligned K 0 1).reverse 0)%10) 2=T++[4] ∧
        exitCarry T 0=0 ∧
        (exitCarry (aligned K 0 1).reverse 0=0 →
          exitCarry T.reverse 0=1) ∧
        (exitCarry (aligned K 0 1).reverse 0=1 →
          Terminal16State (T++[4,10]) 0)) ∨
      (b=1 ∧ S=(8+e)::T ∧
        paddedScan (aligned K 1 1) 0 0
          (e+exitCarry (aligned K 1 1).reverse 0) 2=T++[4] ∧
        exitCarry T e=0 ∧ Terminal16State (T++[4,10]) e ∧
        (e=1 → exitCarry T.reverse 0=0)) := by
    rcases hbCases with hb0|hb1
    · have hj9 : j=9 := by simpa only [hb0,Nat.add_zero] using hjNine
      obtain ⟨he1,hf9,hsScalar,hsIn⟩ :=
        repair_zero_tail j e f v s hj9 he hv hjR hFFormula hsEq
      have hF0 : F=aligned K 0 1 := by simpa only [hb0] using hFword
      have hs : s=7+exitCarry (aligned K 0 1).reverse 0 := by
        have hvSame : v=exitCarry (aligned K 0 1).reverse 0 := by
          change exitCarry F.reverse 0=exitCarry (aligned K 0 1).reverse 0
          exact congrArg (fun W : List Nat => exitCarry W.reverse 0) hF0
        simpa only [hvSame] using hsScalar
      have hSshape : S=(7+exitCarry (aligned K 0 1).reverse 0)::T :=
        hSw.trans (congrArg (fun q : Nat => q::T) hs)
      have hTail : paddedScan (aligned K 0 1) 1 0
          ((9+exitCarry (aligned K 0 1).reverse 0)%10) 2=T++[4] := by
        simpa only [hf9,Nat.reduceAdd,Nat.reduceDiv,hF0] using h48Tail
      have hTf : exitCarry T 0=0 := by
        simpa only [hSw,exitCarry,hsIn] using hSf
      have hDeficit :
          exitCarry (aligned K 0 1).reverse 0=0 →
          exitCarry T.reverse 0=1 := by
        intro hz
        have hs7 : s=7 := by simpa only [hz,Nat.add_zero] using hs
        have hSt : Terminal16State (7::(T++[4,10])) 8 := by
          simpa only [hSw,hs7,List.cons_append] using hSState
        have hTneZero : exitCarry T.reverse 0≠0 := by
          intro ht0
          have hPad : exitCarry (T++[4,10]).reverse 1=0 := by
            simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
              List.nil_append,List.cons_append,exit_append,exitCarry,
              Nat.reduceAdd,Nat.reduceDiv] using ht0
          exact terminal16_deficit_reverse_zero_impossible
            (T++[4,10]) 8 (by decide) hSt hPad
        exact repair_bit_nonzero_one (exitCarry T.reverse 0) hTrev hTneZero
      have hNormal :
          exitCarry (aligned K 0 1).reverse 0=1 →
          Terminal16State (T++[4,10]) 0 := by
        intro ho
        have hs8 : s=8 := by simpa only [ho,Nat.reduceAdd] using hs
        have hSt : Terminal16State (8::(T++[4,10])) 8 := by
          simpa only [hSw,hs8,List.cons_append] using hSState
        simpa only [Nat.sub_self] using
          terminal16_normal_step (T++[4,10]) 8 8 hSt (by decide) (by decide)
      exact Or.inl ⟨hb0,he1,hSshape,hTail,hTf,hDeficit,hNormal⟩
    · have hj10 : j=10 := by simpa only [hb1,Nat.reduceAdd] using hjNine
      obtain ⟨hfE,hs,hIn,hPadScalar,hsIn⟩ :=
        repair_one_tail j e f v s hj10 he hv hFFormula hsEq
      have hF1 : F=aligned K 1 1 := by simpa only [hb1] using hFword
      have hSshape : S=(8+e)::T :=
        hSw.trans (congrArg (fun q : Nat => q::T) hs)
      have hPad : (f+exitCarry F.reverse 0)%10=e+exitCarry F.reverse 0 := hPadScalar
      have hTail : paddedScan (aligned K 1 1) 0 0
          (e+exitCarry (aligned K 1 1).reverse 0) 2=T++[4] := by
        have hh0 : paddedScan F 0 0 (e+exitCarry F.reverse 0) 2=T++[4] := by
          simpa only [hIn,hPad] using h48Tail
        simpa only [hF1] using hh0
      have hTf : exitCarry T e=0 := by
        simpa only [hSw,exitCarry,hsIn] using hSf
      have hTState : Terminal16State (T++[4,10]) e := by
        have hSt : Terminal16State ((8+e)::(T++[4,10])) 8 := by
          simpa only [hSw,hs,List.cons_append] using hSState
        simpa only [heEightSub] using terminal16_normal_step
          (T++[4,10]) 8 (8+e) hSt heEightLower heEightUpper
      have hTargetPort : e=1 → exitCarry T.reverse 0=0 := by
        intro he1
        have hq : (s+exitCarry T.reverse 0)/10=0 := by
          simpa only [hSw,List.reverse_cons,exit_append,exitCarry] using hSr
        have hs9 : s=9 := by simpa only [he1,Nat.reduceAdd] using hs
        have hq9 : (9+exitCarry T.reverse 0)/10=0 := by
          simpa only [hs9] using hq
        exact repair_nine_reverse_zero (exitCarry T.reverse 0) hTrev hq9
      exact Or.inr ⟨hb1,hSshape,hTail,hTf,hTState,hTargetPort⟩
  have hRA : R.tail=A := by simp only [hRw,List.tail_cons]
  have hPB : P.tail=B := by simp only [hPw,List.tail_cons]
  have hJK : J.tail=K := by simp only [hJw,List.tail_cons]
  have hST : S.tail=T := by simp only [hSw,List.tail_cons]
  refine {
    original_phase44 := h44, original_phase46 := h46, original_phase48 := h48
    source_state := hStateR, phase45_state := hPState
    phase47_state := hJState, phase49_state := hSState
    source_length := hPL, middle_length := hJL, target_length := hSL
    source_seven := ?_, phase45_eight := ?_, phase47_head := ?_
    source_tail_bounded := ?_, phase45_tail_bounded := ?_
    phase47_tail_bounded := ?_, phase49_tail_bounded := ?_
    source_image_tail_bounded := ?_, phase45_image_tail_bounded := ?_
    phase47_image_tail_bounded := ?_
    source_tail_reverse := ?_, source_tail_forward := ?_
    phase45_tail_forward := ?_, phase47_tail_forward := ?_
    phase45_tail_reverse_le_one := ?_, phase47_tail_reverse_le_one := ?_
    phase49_tail_reverse_le_one := ?_
    source_tail_state := ?_, phase45_tail_state := ?_, phase47_tail_state := ?_
    phase44_tail_map := ?_, phase46_tail_map := ?_, following_cases := ?_ }
  · simpa only [hRA,hxSeven] using hRw
  · simpa only [hPB,hpEight] using hPw
  · simpa only [hPB,hJK,hjNine] using hJw
  · simpa only [hRA] using hA
  · simpa only [hPB] using hB
  · simpa only [hJK] using hK
  · simpa only [hST] using hT
  · simpa only [hRA,hGword] using hG
  · simpa only [hPB,hDword] using hD
  · simpa only [hPB,hJK,hFword] using hF
  · simpa only [hRA] using haZero
  · simpa only [hRA] using hAf
  · simpa only [hPB] using hBf
  · simpa only [hPB,hJK] using hKf
  · simpa only [hPB] using hb
  · simpa only [hJK] using he
  · simpa only [hST] using hTrev
  · simpa only [hRA] using hAState
  · simpa only [hPB] using hBState
  · simpa only [hPB,hJK] using hKState
  · simpa only [hRA,hPB] using h44Tail
  · simpa only [hPB,hJK] using h46Tail
  · simpa only [hPB,hJK,hST] using hFollowing

#print axioms phase44_phase46_phase48_c16_sixth_cell_cut
end B581U9SevenC16SixthCellCut
end UniformCapLeftTailDynamics
