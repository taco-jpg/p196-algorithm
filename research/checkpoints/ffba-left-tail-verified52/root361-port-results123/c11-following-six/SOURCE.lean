import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenElevenEarlierResiduals

/-! The C11 complete earlier record fixes its next phase49/51/53
cells through the SAME maps. The accepted normal aligned-cell theorem
supplies the linear phase50 equation; every earlier record stays.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiftyThreeSeventeenHeadSeventeenCollar
open PhaseFiftyThreeSeventeenElevenEarlierResiduals
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenElevenFollowingSix

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil =>
    have hz : (0:Nat)=n := hh
    omega
  | cons w T =>
    have hw : w=n := hh
    simpa only [List.tail_cons] using congrArg (fun a : Nat => a::T) hw

private theorem following52_equation
    (Q : Nat → List Nat) (C D E F K R A B X S : List Nat)
    (h : SeventeenElevenEarlierData Q C D E F K R A B X S)
    (v : Nat) (hV : X.tail=v::X.tail.tail) :
    v≤9 ∧ exitCarry X.tail.tail.reverse 1≤1 ∧
    exitCarry (aligned X.tail.tail 0 1).reverse 1≤1 ∧
    9≤C.tail.headD 0 ∧ C.tail.headD 0≤13 ∧
    (v+exitCarry X.tail.tail.reverse 1)/10=0 ∧
    C.tail.headD 0=
      (2*v+exitCarry X.tail.tail.reverse 1+1)%10+3+
      (2*v+exitCarry X.tail.tail.reverse 1+
        exitCarry (aligned X.tail.tail 0 1).reverse 1)/10 := by
  have hTail : bounded X.tail.tail := fun y hy => h.bounded51_following y
    (by rw [hV]; exact List.mem_cons_of_mem v hy)
  let gamma := exitCarry X.tail.tail.reverse 1
  have hGamma : gamma≤1 := reverse_bit X.tail.tail 1 hTail (by decide)
  have hVPort : (v+gamma)/10=0 := by
    have hh := h.reverse51_following
    rw [hV] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,gamma] using hh
  have hv9 : v≤9 := by omega
  have hvlt : v<10 := by omega
  have hTailLt : v+gamma<10 := by omega
  have hDiv : v/10=0 := Nat.div_eq_of_lt hvlt
  have hCoeff : v%10+(v+gamma)%10=2*v+gamma := by
    rw [Nat.mod_eq_of_lt hvlt,Nat.mod_eq_of_lt hTailLt]
    omega
  have hImage : aligned X.tail 0 1=
      (2*v+gamma)::aligned X.tail.tail 0 1 := by
    have hh := aligned_cons v X.tail.tail 0 1
    change aligned (v::X.tail.tail) 0 1=
      (v%10+(v+gamma)%10)::aligned X.tail.tail (v/10) 1 at hh
    exact (congrArg (fun W : List Nat => aligned W 0 1) hV).trans
      (by simpa only [hDiv,hCoeff] using hh)
  have hImageTail : bounded (aligned X.tail.tail 0 1) := fun y hy =>
    h.image52_following_bounded y
      (by rw [hImage]; exact List.mem_cons_of_mem (2*v+gamma) hy)
  let q := exitCarry (aligned X.tail.tail 0 1).reverse 1
  have hq : q≤1 := reverse_bit (aligned X.tail.tail 0 1) 1 hImageTail (by decide)
  have hWhole : exitCarry (aligned X.tail 0 1).reverse 1=
      (2*v+gamma+q)/10 := by
    rw [hImage,List.reverse_cons,exit_append]
    rfl
  have hWholeBit := reverse_bit (aligned X.tail 0 1) 1
    h.image52_following_bounded (by decide)
  have hCne : C.tail≠[] := by
    intro hz
    have hh := congrArg List.length h.residual52
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hh
    simp only [hz,List.length_append,List.length_cons,List.length_nil] at hh
    have hn : X.tail=[] := List.length_eq_zero.mp (by omega)
    exact h.nonempty51_following hn
  obtain ⟨c,U,hCWord⟩ := List.exists_cons_of_ne_nil hCne
  have hHead : C.tail.headD 0=
      (2*v+gamma+1)%10+3+(2*v+gamma+q)/10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h.residual52
    rw [hWhole,hImage,padded_scan_cons] at hh
    simpa only [hCWord,List.cons_append,List.headD_cons,Nat.add_assoc] using hh.symm
  have hCB : bounded C.tail := fun y hy =>
    h.earlier.earlier.earlier.earlier.bounded_tail y
      (by rw [h.word53_tail]; exact List.mem_cons_of_mem 11 hy)
  have hU : bounded U := fun y hy => hCB y
    (by rw [hCWord]; exact List.mem_cons_of_mem c hy)
  have hu := reverse_bit U 1 hU (by decide)
  have hCPort : (c+exitCarry U.reverse 1)/10=1 := by
    simpa only [hCWord,List.reverse_cons,exit_append,exitCarry]
      using h.reverse53_following
  have hLower : 9≤C.tail.headD 0 := by
    simp only [hCWord,List.headD_cons]
    omega
  have hUpper : C.tail.headD 0≤13 := by
    have hm := Nat.mod_lt (2*v+gamma+1) (by decide : 0<10)
    rw [hWhole] at hWholeBit
    omega
  exact ⟨hv9,hGamma,hq,hLower,hUpper,hVPort,hHead⟩

private theorem following52_high_rows (v gamma q c : Nat)
    (hv : v≤9) (hg : gamma≤1) (hq : q≤1)
    (hPort : (v+gamma)/10=0) (hc : 12≤c)
    (hHead : c=(2*v+gamma+1)%10+3+(2*v+gamma+q)/10) :
    (v=4 ∧ gamma=0 ∧ c=12) ∨
    (v=8 ∧ gamma=1 ∧ c=12) ∨
    (v=9 ∧ gamma=0 ∧ c=13) := by
  have hvCases : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨
      v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨ v=9 := by omega
  have hgCases : gamma=0 ∨ gamma=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hvCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hgCases with rfl|rfl <;> rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hPort hHead
  all_goals omega

private theorem following50_normal_relation
    (Q : Nat → List Nat) (C D E F K R A B X S : List Nat)
    (h : SeventeenElevenEarlierData Q C D E F K R A B X S)
    (v : Nat) (hv : v=4 ∨ v=8 ∨ v=9)
    (hV : X.tail=v::X.tail.tail) :
    ∃ t k : Nat, S.tail=t::S.tail.tail ∧ t≤18 ∧ k≤1 ∧
      2*t+1+exitCarry S.tail.tail.reverse 0=
        v-1+9*k+20*exitCarry S.tail.reverse 0 ∧
      AlignedPaddedState S.tail.tail (X.tail.tail++[16])
        (exitCarry S.tail.reverse 0) 0 0 (v-1) 8
        (exitCarry S.tail.tail.reverse 0) := by
  let r := exitCarry S.tail.reverse 0
  have hR : r≤1 := reverse_bit S.tail 0 h.bounded49_following (by decide)
  have hAP : AlignedPaddedState S.tail (X.tail++[16]) 1 0 0 1 8 r := by
    refine
      { source_bounded := h.bounded49_following
        image_bounded := h.image50_following_bounded
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := rfl
        source_reverse_bit := hR
        scan := ?_ }
    rcases h.rows50 with hTen|hFourteen
    · refine ⟨0,1+exitCarry (aligned S.tail 1 0).reverse 0,by decide,?_,hTen.2.2.2⟩
      omega
    · refine ⟨1,exitCarry (aligned S.tail 1 0).reverse 0,by decide,?_,hFourteen.2.2.2⟩
      omega
  have hRestNe : X.tail.tail++[16]≠[] := by
    intro hz
    have hh := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  have hvEq : 1+(v-1)=v := by omega
  have hNormal : AlignedPaddedState S.tail
      ((1+(v-1))::(X.tail.tail++[16])) 1 0 0 1 8 r := by
    have hWord : X.tail++[16]=(v::X.tail.tail)++[16] :=
      congrArg (fun W : List Nat => W++[16]) hV
    rw [hWord] at hAP
    simpa only [List.cons_append,hvEq] using hAP
  obtain ⟨t,T,s,k,hT,ht18,hs,hk,heq,hStep⟩ :=
    aligned_padded_normal_step S.tail (X.tail.tail++[16]) 1 0 0 1 8 r (v-1)
      hNormal hRestNe (by omega) (by omega)
  have hST : S.tail.tail=T := by rw [hT]; rfl
  have hTR0 : exitCarry T.reverse 0=s := hStep.source_reverse
  have hTR : exitCarry S.tail.tail.reverse 0=s := by
    simpa only [hST] using hTR0
  have hWord : S.tail=t::S.tail.tail := by
    simpa only [hST] using hT
  refine ⟨t,k,hWord,ht18,hk,?_,?_⟩
  · simpa only [hTR] using heq
  · simpa only [hST,hTR0] using hStep

private theorem c_next_image_bounds (c w : Nat)
    (hc : c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13)
    (hw : w≤1) (hPort : (c+w)/10=1) :
    (c+1)%10+(c+w)%10≤8 ∧
    (c≤11 → (c+1)%10+(c+w)%10≤4) := by
  have hwCases : w=0 ∨ w=1 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl <;> rcases hwCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hPort ⊢
  all_goals (first | decide | omega)

private theorem middle_image_bound (m d : Nat)
    (hm9 : 9≤m) (hm12 : m≤12) (hd : d≤1)
    (hPort : (m+d)/10=1) :
    (m+1)%10+(m+d)%10≤6 := by
  have hmCases : m=9 ∨ m=10 ∨ m=11 ∨ m=12 := by omega
  have hdCases : d=0 ∨ d=1 := by omega
  rcases hmCases with rfl|rfl|rfl|rfl <;> rcases hdCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort ⊢
  all_goals (first | decide | omega)

private theorem c11_small_following_forces_six
    (Q : Nat → List Nat) (C D E F K R A B X S : List Nat)
    (h : SeventeenElevenEarlierData Q C D E F K R A B X S)
    (c : Nat) (hc : c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13)
    (hC2 : C.tail=c::C.tail.tail) :
    12≤c ∧ D.headD 0=10 ∧ E.headD 0=10 ∧ F.headD 0=6 := by
  have hHead := h.earlier.earlier
  have hLate := hHead.earlier
  have hCWord : C=11::c::C.tail.tail :=
    h.word53_tail.trans (congrArg (fun W : List Nat => 11::W) hC2)
  have hCT : bounded C.tail.tail := fun y hy => hLate.earlier.bounded_tail y
    (by rw [hCWord]; exact List.mem_cons_of_mem 11 (List.mem_cons_of_mem c hy))
  let w := exitCarry C.tail.tail.reverse 1
  have hw : w≤1 := reverse_bit C.tail.tail 1 hCT (by decide)
  have hCPort : (c+w)/10=1 := by
    have hh := h.reverse53_following
    rw [hC2] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,w] using hh
  let g := (c+1)%10+(c+w)%10
  have hg := c_next_image_bounds c w hc hw hCPort
  have hg8 : g≤8 := hg.1
  let J := aligned C.tail.tail 1 1
  have hcDiv : (c+1)/10=1 := by omega
  have hFirstImage : aligned C 1 1=4::aligned C.tail 1 1 :=
    (congrArg (fun W : List Nat => aligned W 1 1) h.word53_tail).trans
      (by simpa only [h.reverse53_following,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using aligned_cons 11 C.tail 1 1)
  have hSecondImage : aligned C.tail 1 1=g::J :=
    (congrArg (fun W : List Nat => aligned W 1 1) hC2).trans
      (by simpa only [hcDiv] using aligned_cons c C.tail.tail 1 1)
  have hImageC : aligned C 1 1=4::g::J :=
    hFirstImage.trans (congrArg (fun W : List Nat => 4::W) hSecondImage)
  have hJ : bounded J := fun y hy => hLate.image54_bounded y
    (by rw [hImageC]; exact List.mem_cons_of_mem 4 (List.mem_cons_of_mem g hy))
  let q := exitCarry J.reverse 0
  have hq : q≤1 := reverse_bit J 0 hJ (by decide)
  have hInnerZero : exitCarry (g::J).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (g+q)/10=0
    exact Nat.div_eq_of_lt (by omega)
  have hWhole54 : exitCarry (aligned C 1 1).reverse 0=0 := by
    rw [hImageC,List.reverse_cons,exit_append,hInnerZero]
    rfl
  have hgMod : g%10=g := Nat.mod_eq_of_lt (by omega)
  have hgDiv : g/10=0 := Nat.div_eq_of_lt (by omega)
  have hgqMod : (g+q)%10=g+q := Nat.mod_eq_of_lt (by omega)
  let T := paddedScan J 0 0 (g+q) 2
  let m := g+4
  have hDWord : D=10::m::T := by
    have hh := hLate.residual54
    rw [hWhole54,hImageC,padded_scan_cons,hInnerZero] at hh
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hh
    rw [padded_scan_cons] at hh
    simpa only [Nat.add_zero,hgMod,hgDiv,hgqMod] using hh.symm
  have hT : bounded T := fun y hy => hLate.first_bounded y
    (by rw [hDWord]; exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem m hy))
  have hmT : bounded (m::T) := fun y hy => hLate.first_bounded y
    (by rw [hDWord]; exact List.mem_cons_of_mem 10 hy)
  let d := exitCarry T.reverse 0
  have hd : d≤1 := reverse_bit T 0 hT (by decide)
  let r := exitCarry (m::T).reverse 0
  have hr : r≤1 := reverse_bit (m::T) 0 hmT (by decide)
  have hRdef : (m+d)/10=r := by
    change (m+exitCarry T.reverse 0)/10=exitCarry (m::T).reverse 0
    rw [List.reverse_cons,exit_append]
    rfl
  have hrMod : (10+r)%10=r := by
    have hcases : r=0 ∨ r=1 := by omega
    rcases hcases with hz|ho
    · simp only [hz,Nat.reduceAdd,Nat.reduceMod]
    · simp only [ho,Nat.reduceAdd,Nat.reduceMod]
  let a := (m+1)%10+(m+d)%10
  let H := aligned T ((m+1)/10) 0
  have hImageD : aligned D 0 0=r::a::H := by
    rw [hDWord,aligned_cons]
    change (10%10+(10+r)%10)::aligned (m::T) (10/10) 0=r::a::H
    simpa only [hrMod,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add] using
      congrArg (fun W : List Nat => r::W) (aligned_cons m T 1 0)
  have hH : bounded H := fun y hy => hLate.image56_bounded y
    (by rw [hImageD]; exact List.mem_cons_of_mem r (List.mem_cons_of_mem a hy))
  have ha18 : a≤18 := hLate.image56_bounded a
    (by rw [hImageD]; exact List.mem_cons_of_mem r List.mem_cons_self)
  let qH := exitCarry H.reverse 0
  have hqH : qH≤1 := reverse_bit H 0 hH (by decide)
  let u := exitCarry (a::H).reverse 0
  have hu : u≤1 := reverse_bit (a::H) 0
    (fun y hy => hLate.image56_bounded y (by rw [hImageD]; exact List.mem_cons_of_mem r hy))
    (by decide)
  have hUdef : (a+qH)/10=u := by
    change (a+exitCarry H.reverse 0)/10=exitCarry (a::H).reverse 0
    rw [List.reverse_cons,exit_append]
    rfl
  have hWhole56 : exitCarry (aligned D 0 0).reverse 0=0 := by
    rw [hImageD,List.reverse_cons,exit_append]
    change (r+u)/10=0
    exact Nat.div_eq_of_lt (by omega)
  have hrMod1 : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
  have hrDiv1 : (r+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hruMod : (r+u)%10=r+u := Nat.mod_eq_of_lt (by omega)
  let e2 := a%10+r+u
  have he2 : e2≤11 := by
    have hh := Nat.mod_lt a (by decide : 0<10)
    dsimp [e2]
    omega
  let ETailMap := paddedScan H (a/10) 0 ((a+qH)%10) 8
  have hEMap : (9+r)::e2::ETailMap=E++[16] := by
    have hh := hLate.residual56
    rw [hWhole56,hImageD,padded_scan_cons] at hh
    change ((r+1)%10+(7+1+0))::paddedScan (a::H) ((r+1)/10) 0
      ((r+u)%10) 8=E++[16] at hh
    rw [hrMod1,hrDiv1,hruMod,padded_scan_cons] at hh
    change ((r+1)+8)::(a%10+(r+u))::ETailMap=E++[16] at hh
    have hFirst : (r+1)+8=9+r := by omega
    have hSecond : a%10+(r+u)=e2 := by dsimp [e2]; omega
    simpa only [hFirst,hSecond] using hh
  have hEWords : ∃ U : List Nat, E=(9+r)::e2::U := by
    cases E with
    | nil =>
      have hh := congrArg (fun W : List Nat => W.headD 0) hEMap
      simp only [List.nil_append,List.headD_cons] at hh
      omega
    | cons y L =>
      cases L with
      | nil =>
        have hh := congrArg (fun W : List Nat => W.tail.headD 0) hEMap
        simp only [List.cons_append,List.nil_append,List.tail_cons,List.headD_cons] at hh
        omega
      | cons z U =>
        have hy : 9+r=y := (List.cons.inj hEMap).1
        have hz : e2=z := (List.cons.inj (List.cons.inj hEMap).2).1
        exact ⟨U,by rw [hy,hz]⟩
  obtain ⟨U,hEWord⟩ := hEWords
  have hU : bounded U := fun y hy => hLate.second_bounded y
    (by rw [hEWord]; exact List.mem_cons_of_mem (9+r) (List.mem_cons_of_mem e2 hy))
  have heU : bounded (e2::U) := fun y hy => hLate.second_bounded y
    (by rw [hEWord]; exact List.mem_cons_of_mem (9+r) hy)
  let eta := exitCarry (e2::U).reverse 1
  have hEta : eta≤1 := reverse_bit (e2::U) 1 heU (by decide)
  have hEPort : (9+r+eta)/10=1 := by
    have hh := hLate.second_port.symm
    rw [hEWord,List.reverse_cons,exit_append] at hh
    exact hh
  let f := (9+r+1)%10+(9+r+eta)%10
  have hf2 : f≤2 := by
    have hrCases : r=0 ∨ r=1 := by omega
    have heCases : eta=0 ∨ eta=1 := by omega
    dsimp [f]
    rcases hrCases with hrCase|hrCase <;> rcases heCases with heCase|heCase <;>
      simp only [hrCase,heCase,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hEPort ⊢
    all_goals (first | decide | omega)
  let I := aligned (e2::U) ((9+r+1)/10) 1
  have hImageE : aligned E 1 1=f::I := by
    rw [hEWord]
    exact aligned_cons (9+r) (e2::U) 1 1
  have hI : bounded I := fun y hy => hLate.image58_bounded y
    (by rw [hImageE]; exact List.mem_cons_of_mem f hy)
  have hi := reverse_bit I 1 hI (by decide)
  have hWhole58 : exitCarry (aligned E 1 1).reverse 1=0 := by
    rw [hImageE,List.reverse_cons,exit_append]
    change (f+exitCarry I.reverse 1)/10=0
    exact Nat.div_eq_of_lt (by omega)
  have hFPositive : 0<F.headD 0 := by
    have hh := hHead.source59_head_lower
    omega
  have hFWord : F=F.headD 0::F.tail :=
    head_word F (F.headD 0) hFPositive rfl
  have hFHead : F.headD 0=f+5 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hLate.residual58
    rw [hWhole58,hImageE,padded_scan_cons,hFWord] at hh
    have hfMod : f%10=f := Nat.mod_eq_of_lt (by omega)
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMul,hfMod] using hh.symm
  have hr1 : r=1 := by
    by_cases hone : r=1
    · exact hone
    · have hr0 : r=0 := by omega
      have heta1 : eta=1 := by omega
      have hf0 : f=0 := by simp only [f,hr0,heta1,Nat.reduceAdd,Nat.reduceMod]
      have hLower := hHead.source59_head_lower
      omega
  have hm9 : 9≤m := by omega
  have hm12 : m≤12 := by dsimp [m]; omega
  have hcLower : 12≤c := by
    by_cases hsmall : c≤11
    · have hg4 : g≤4 := hg.2 hsmall
      dsimp [m] at hm9
      omega
    · omega
  have hA6 : a≤6 := middle_image_bound m d hm9 hm12 hd (by omega)
  have hu0 : u=0 := by omega
  have he7 : e2≤7 := by
    have haMod : a%10=a := Nat.mod_eq_of_lt (by omega)
    dsimp [e2]
    rw [haMod,hr1,hu0]
    omega
  have hUbit := reverse_bit U 1 hU (by decide)
  have heta0 : eta=0 := by
    change exitCarry (e2::U).reverse 1=0
    rw [List.reverse_cons,exit_append]
    change (e2+exitCarry U.reverse 1)/10=0
    exact Nat.div_eq_of_lt (by omega)
  have hf1 : f=1 := by simp only [f,hr1,heta0,Nat.reduceAdd,Nat.reduceMod]
  have hD10 : D.headD 0=10 := by simp only [hDWord,List.headD_cons]
  have hE10 : E.headD 0=10 := by simp only [hEWord,hr1,List.headD_cons,Nat.reduceAdd]
  exact ⟨hcLower,hD10,hE10,by omega⟩

private theorem six_complete60
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenHeadSeventeenData Q C D E F K R A B)
    (hF : F=6::F.tail) :
    bounded F.tail ∧ bounded (aligned F.tail 0 1) ∧
    exitCarry F.tail.reverse 1≤1 ∧
    Terminal16State (F.tail++[10,13]) 1 ∧
    K=(11+exitCarry F.tail.reverse 1)::K.tail ∧
    Terminal16State (K.tail++[10]) (4+exitCarry F.tail.reverse 1) ∧
    exitCarry K.tail 1=0 ∧ K.tail≠[] ∧
    paddedScan (aligned F.tail 0 1) 1 0
      (3+exitCarry F.tail.reverse 1+
        exitCarry (aligned F.tail 0 1).reverse 0) 2=K.tail := by
  have hLate := h.earlier
  have hTail : bounded F.tail := fun y hy => hLate.third_bounded y
    (by rw [hF]; exact List.mem_cons_of_mem 6 hy)
  let alpha := exitCarry F.tail.reverse 1
  have ha : alpha≤1 := reverse_bit F.tail 1 hTail (by decide)
  have hFState : Terminal16State (F.tail++[10,13]) 1 := by
    have hh := hLate.third_state
    rw [hF] at hh
    have hs : Terminal16State (6::(F.tail++[10,13])) 5 := by
      simpa only [List.cons_append,Nat.reduceMul,Nat.reduceAdd] using hh
    exact terminal16_normal_step (F.tail++[10,13]) 5 6 hs (by decide) (by decide)
  have hSmall : (6+alpha)%10=6+alpha := Nat.mod_eq_of_lt (by omega)
  have hCoeff : (6+1)%10+(6+alpha)%10=13+alpha := by
    rw [hSmall]
    simp only [Nat.reduceAdd,Nat.reduceMod]
    omega
  have hImage : aligned F 1 1=(13+alpha)::aligned F.tail 0 1 := by
    have hh := aligned_cons 6 F.tail 1 1
    change aligned (6::F.tail) 1 1=
      ((6+1)%10+(6+alpha)%10)::aligned F.tail ((6+1)/10) 1 at hh
    exact (congrArg (fun W : List Nat => aligned W 1 1) hF).trans
      (by simpa only [hCoeff,Nat.reduceAdd,Nat.reduceDiv] using hh)
  have hG : bounded (aligned F.tail 0 1) := fun y hy => hLate.image60_bounded y
    (by rw [hImage]; exact List.mem_cons_of_mem (13+alpha) hy)
  let q := exitCarry (aligned F.tail 0 1).reverse 0
  have hq : q≤1 := reverse_bit (aligned F.tail 0 1) 0 hG (by decide)
  have hWhole : exitCarry (aligned F 1 1).reverse 0=1 := by
    rw [hImage,List.reverse_cons,exit_append]
    change (13+alpha+q)/10=1
    omega
  have hMod : (13+alpha)%10=3+alpha := by
    have hc : alpha=0 ∨ alpha=1 := by omega
    rcases hc with hc|hc <;> simp only [hc,Nat.reduceAdd,Nat.reduceMod]
  have hDiv : (13+alpha)/10=1 := by omega
  have hModQ : (13+alpha+q)%10=3+alpha+q := by
    have hc : alpha=0 ∨ alpha=1 := by omega
    have hd : q=0 ∨ q=1 := by omega
    rcases hc with hc|hc <;> rcases hd with hd|hd <;>
      simp only [hc,hd,Nat.reduceAdd,Nat.reduceMod]
  have hMap : paddedScan (aligned F 1 1) 0 0
      (7+exitCarry (aligned F 1 1).reverse 0) 2=K := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hLate.residual60
  have hHead : K.headD 0=11+alpha := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hMap
    rw [hWhole,hImage,padded_scan_cons] at hh
    simp only [List.headD_cons,Nat.add_zero,Nat.reduceAdd,hMod] at hh
    omega
  have hKWord : K=(11+alpha)::K.tail :=
    head_word K (11+alpha) (by omega) hHead
  have hKState : Terminal16State (K.tail++[10]) (4+alpha) := by
    have hh := hLate.final_state
    rw [hKWord] at hh
    have hs : Terminal16State ((11+alpha)::(K.tail++[10])) 7 := by
      simpa only [List.cons_append,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hh
    have ht := terminal16_normal_step (K.tail++[10]) 7 (11+alpha) hs
      (by omega) (by omega)
    have hd : (11+alpha)-7=4+alpha := by omega
    simpa only [hd] using ht
  have hKForward : exitCarry K.tail 1=0 := by
    have hh := h.forward61_tail
    rw [hKWord] at hh
    change exitCarry K.tail ((11+alpha+1)/10)=0 at hh
    have hd : (11+alpha+1)/10=1 := by omega
    simpa only [hd] using hh
  have hKne : K.tail≠[] := by
    intro hz
    have hh := hKForward
    rw [hz] at hh
    change (1:Nat)=0 at hh
    omega
  have hResidual : paddedScan (aligned F.tail 0 1) 1 0
      (3+alpha+q) 2=K.tail := by
    have hh := congrArg List.tail hMap
    rw [hWhole,hImage,padded_scan_cons,hKWord] at hh
    simp only [List.tail_cons,Nat.add_zero] at hh
    change paddedScan (aligned F.tail 0 1) ((13+alpha)/10) 0
      ((13+alpha+q)%10) 2=K.tail at hh
    simpa only [hDiv,hModQ] using hh
  exact ⟨hTail,hG,ha,hFState,hKWord,hKState,hKForward,hKne,hResidual⟩

/-- The full earlier carrier is retained. The phase51 head4 case remains,
and the phase50 successor uses the exact public aligned normal step.
The existential k is its normal-step witness, with no identification
to an unrelated image carry. All named ports remain exits of the SAME words. -/
structure SeventeenElevenFollowingSixData
    (Q : Nat → List Nat) (C D E F K R A B X S : List Nat) : Prop where
  earlier : SeventeenElevenEarlierData Q C D E F K R A B X S
  word55_tail : D=10::D.tail
  word57_tail : E=10::E.tail
  word59_tail : F=6::F.tail
  following_cells :
    (X.tail=4::X.tail.tail ∧ exitCarry X.tail.tail.reverse 1=0 ∧
      C.tail=12::C.tail.tail) ∨
    (X.tail=8::X.tail.tail ∧ exitCarry X.tail.tail.reverse 1=1 ∧
      C.tail=12::C.tail.tail) ∨
    (X.tail=9::X.tail.tail ∧ exitCarry X.tail.tail.reverse 1=0 ∧
      C.tail=13::C.tail.tail)
  phase50_next : ∃ t k : Nat, S.tail=t::S.tail.tail ∧ t≤18 ∧ k≤1 ∧
    2*t+1+exitCarry S.tail.tail.reverse 0=
      X.tail.headD 0-1+9*k+20*exitCarry S.tail.reverse 0 ∧
    AlignedPaddedState S.tail.tail (X.tail.tail++[16])
      (exitCarry S.tail.reverse 0) 0 0 (X.tail.headD 0-1) 8
      (exitCarry S.tail.tail.reverse 0)
  bounded59_following : bounded F.tail
  image60_following_bounded : bounded (aligned F.tail 0 1)
  following59_bit : exitCarry F.tail.reverse 1≤1
  state59_following : Terminal16State (F.tail++[10,13]) 1
  word61_tail : K=(11+exitCarry F.tail.reverse 1)::K.tail
  state61_following :
    Terminal16State (K.tail++[10]) (4+exitCarry F.tail.reverse 1)
  forward61_following : exitCarry K.tail 1=0
  nonempty61_following : K.tail≠[]
  residual60 : paddedScan (aligned F.tail 0 1) 1 0
    (3+exitCarry F.tail.reverse 1+
      exitCarry (aligned F.tail 0 1).reverse 0) 2=K.tail

theorem phase53_eleven_complete_following_six
    (Q : Nat → List Nat) (C D E F K R A B X S : List Nat)
    (h : SeventeenElevenEarlierData Q C D E F K R A B X S) :
    SeventeenElevenFollowingSixData Q C D E F K R A B X S := by
  obtain ⟨v,V,hVX⟩ := List.exists_cons_of_ne_nil h.nonempty51_following
  have hVTail : X.tail.tail=V := by rw [hVX]; rfl
  have hV : X.tail=v::X.tail.tail :=
    hVX.trans (congrArg (fun W : List Nat => v::W) hVTail.symm)
  obtain ⟨hv9,hGamma,hq,hc9,hc13,hPort,hEquation⟩ :=
    following52_equation Q C D E F K R A B X S h v hV
  let c := C.tail.headD 0
  have hcCases : c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13 := by omega
  have hCWord : C.tail=c::C.tail.tail :=
    head_word C.tail c (by omega) rfl
  obtain ⟨hc12,hD10,hE10,hF6⟩ :=
    c11_small_following_forces_six Q C D E F K R A B X S h c hcCases hCWord
  have hRows := following52_high_rows v (exitCarry X.tail.tail.reverse 1)
    (exitCarry (aligned X.tail.tail 0 1).reverse 1) c
    hv9 hGamma hq hPort hc12 hEquation
  have hvCases : v=4 ∨ v=8 ∨ v=9 := by
    rcases hRows with h4|h8|h9 <;> omega
  have hStep := following50_normal_relation Q C D E F K R A B X S h v hvCases hV
  have hvHead : X.tail.headD 0=v := by
    simpa only [List.headD_cons] using congrArg (fun W : List Nat => W.headD 0) hV
  have hDWord : D=10::D.tail := head_word D 10 (by decide) hD10
  have hEWord : E=10::E.tail := head_word E 10 (by decide) hE10
  have hFWord : F=6::F.tail := head_word F 6 (by decide) hF6
  obtain ⟨hFT,hGI,ha,hFS,hK,hKS,hKF,hKne,h60⟩ :=
    six_complete60 Q C D E F K R A B h.earlier.earlier hFWord
  refine
    { earlier := h
      word55_tail := hDWord
      word57_tail := hEWord
      word59_tail := hFWord
      following_cells := ?_
      phase50_next := ?_
      bounded59_following := hFT
      image60_following_bounded := hGI
      following59_bit := ha
      state59_following := hFS
      word61_tail := hK
      state61_following := hKS
      forward61_following := hKF
      nonempty61_following := hKne
      residual60 := h60 }
  · rcases hRows with h4|h8|h9
    · exact Or.inl
        ⟨hV.trans (congrArg (fun n : Nat => n::X.tail.tail) h4.1),
         h4.2.1,hCWord.trans (congrArg (fun n : Nat => n::C.tail.tail) h4.2.2)⟩
    · exact Or.inr (Or.inl
        ⟨hV.trans (congrArg (fun n : Nat => n::X.tail.tail) h8.1),
         h8.2.1,hCWord.trans (congrArg (fun n : Nat => n::C.tail.tail) h8.2.2)⟩)
    · exact Or.inr (Or.inr
        ⟨hV.trans (congrArg (fun n : Nat => n::X.tail.tail) h9.1),
         h9.2.1,hCWord.trans (congrArg (fun n : Nat => n::C.tail.tail) h9.2.2)⟩)
  · simpa only [hvHead] using hStep

theorem phase53_head17_eleven_following_six
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenHeadSeventeenData Q C D E F K R A B)
    (hEleven : C.headD 0=11) :
    ∃ X S : List Nat, SeventeenElevenFollowingSixData Q C D E F K R A B X S := by
  obtain ⟨X,S,hEarlier⟩ :=
    phase53_head17_eleven_complete_earlier_residuals Q C D E F K R A B h hEleven
  exact ⟨X,S,phase53_eleven_complete_following_six Q C D E F K R A B X S hEarlier⟩

#print axioms phase53_eleven_complete_following_six
#print axioms phase53_head17_eleven_following_six
end PhaseFiftyThreeSeventeenElevenFollowingSix
end UniformCapLeftTailDynamics
