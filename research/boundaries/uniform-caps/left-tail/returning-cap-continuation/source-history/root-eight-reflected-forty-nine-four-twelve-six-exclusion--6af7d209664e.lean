import P196.UniformCapLeftTailDynamics.RootEightReflectedFortyNineFourPredecessor

/-! The SAME reflected44/46/48 predecessor excludes the correlated
phase45 prefix [12,6] when the retained reflected49 second cell is6.
The complete source record remains an input; no independent tail,
extra original guard, or global head17 exclusion is introduced.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ReflectedFortyNineFourPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ReflectedFortyNineFourTwelveSixExclusion

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem thirteen_bit_arithmetic (s q : Nat)
    (hs : s≤1) (hq : q≤1) :
    (13+s)%10=3+s ∧ (13+s)/10=1 ∧
      (13+s+q)%10=3+s+q := by
  have hss : s=0 ∨ s=1 := by omega
  have hqq : q=0 ∨ q=1 := by omega
  rcases hss with rfl|rfl <;> rcases hqq with rfl|rfl <;> decide

private theorem nine_ten_four_rows (s t q : Nat)
    (hs : s≤1) (ht : t≤1) (hq : q≤1)
    (hPort : (9+s+t)/10=1)
    (hHead : ((9+s+1)%10+(9+s+t)%10)%10+2+
      ((9+s+1)%10+(9+s+t)%10+q)/10=4) :
    s=1 ∧ t=1 := by
  have hss : s=0 ∨ s=1 := by omega
  have htt : t=0 ∨ t=1 := by omega
  have hqq : q=0 ∨ q=1 := by omega
  rcases hss with rfl|rfl <;> rcases htt with rfl|rfl <;>
    rcases hqq with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort hHead ⊢ <;> omega

private theorem state_two_head_scalar (x s q : Nat)
    (hx : x≤12) (hs : s≤1) (hq : q≤1)
    (hPort : (x+s)/10=1) :
    ((x%10+(x+s)%10)+1)%10+4+
      (x%10+(x+s)%10+q)/10≤10 := by
  have hxs : x=9 ∨ x=10 ∨ x=11 ∨ x=12 := by omega
  have hss : s=0 ∨ s=1 := by omega
  have hqq : q=0 ∨ q=1 := by omega
  rcases hxs with rfl|rfl|rfl|rfl <;>
    rcases hss with rfl|rfl <;> rcases hqq with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort ⊢ <;> omega

private theorem small_positive_six_scalar (x s q : Nat)
    (hx : x≤10) (hs : s≤1) (hq : q≤1)
    (hPort : (x+s)/10=1)
    (hHead : ((x+1)%10+(x+s)%10)%10+2+
      ((x+1)%10+(x+s)%10+q)/10=6) : False := by
  have hxs : x=9 ∨ x=10 := by omega
  have hss : s=0 ∨ s=1 := by omega
  have hqq : q=0 ∨ q=1 := by omega
  rcases hxs with rfl|rfl <;> rcases hss with rfl|rfl <;>
    rcases hqq with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort hHead <;> omega

private theorem nine_ten_four_complete
    (Z M : List Nat) (s v : Nat)
    (hs : s≤1) (hZ : bounded Z)
    (hI : bounded (aligned ((9+s)::Z) 1 1))
    (hReverse : exitCarry ((9+s)::Z).reverse 1=1)
    (hMap : paddedScan (aligned ((9+s)::Z) 1 1) 0 1
      (2+exitCarry (aligned ((9+s)::Z) 1 1).reverse 1) 1=4::v::M) :
    s=1 ∧ exitCarry Z.reverse 1=1 ∧
      bounded (aligned Z 1 1) ∧
      paddedScan (aligned Z 1 1) 0 1
        (2+exitCarry (aligned Z 1 1).reverse 1) 1=v::M := by
  have ht := reverse_bit Z 1 hZ (by decide)
  have hPort : (9+s+exitCarry Z.reverse 1)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hReverse
  let g := (9+s+1)%10+(9+s+exitCarry Z.reverse 1)%10
  let G := aligned Z 1 1
  have hDiv : (9+s+1)/10=1 := by omega
  have hImage : aligned ((9+s)::Z) 1 1=g::G := by
    simpa only [hDiv] using (aligned_cons (9+s) Z 1 1)
  have hG : bounded G := fun x hx => hI x (by rw [hImage]; exact List.mem_cons_of_mem g hx)
  have hq := reverse_bit G 1 hG (by decide)
  have hWhole : exitCarry (aligned ((9+s)::Z) 1 1).reverse 1=
      (g+exitCarry G.reverse 1)/10 := by
    rw [hImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hFirst : g%10+2+(g+exitCarry G.reverse 1)/10=4 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hWhole,hImage,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
  obtain ⟨hsOne,htOne⟩ :=
    nine_ten_four_rows s (exitCarry Z.reverse 1) (exitCarry G.reverse 1)
      hs ht hq hPort hFirst
  have hImageTwo : aligned ((9+s)::Z) 1 1=2::aligned Z 1 1 := by
    simp only [hsOne,aligned_cons,htOne,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hJ : bounded (aligned Z 1 1) := fun x hx =>
    hI x (by rw [hImageTwo]; exact List.mem_cons_of_mem 2 hx)
  have hk := reverse_bit (aligned Z 1 1) 1 hJ (by decide)
  have hWholeZero : exitCarry (aligned ((9+s)::Z) 1 1).reverse 1=0 := by
    rw [hImageTwo,List.reverse_cons,exit_append] <;>
      simp only [exitCarry] <;> omega
  have hTail : paddedScan (aligned Z 1 1) 0 1
      (2+exitCarry (aligned Z 1 1).reverse 1) 1=v::M := by
    have hh := hMap
    rw [hWholeZero,hImageTwo,padded_scan_cons] at hh
    have htMap := (List.cons.inj hh).2
    have hm : (2+exitCarry (aligned Z 1 1).reverse 1)%10=
        2+exitCarry (aligned Z 1 1).reverse 1 :=
      Nat.mod_eq_of_lt (by omega)
    simpa only [Nat.add_zero,Nat.reduceDiv,hm] using htMap
  exact ⟨hsOne,htOne,hJ,hTail⟩

private theorem state_two_complete_head_bound
    (R Z : List Nat) (hR : bounded R)
    (hI : bounded (aligned R 0 0))
    (hReverse : exitCarry R.reverse 0=1)
    (hState : Terminal16State (R++[8,13]) 2)
    (hMap : paddedScan (aligned R 0 0) 1 1
      (4+exitCarry (aligned R 0 0).reverse 1) 6=Z) :
    Z.headD 0≤10 := by
  cases R with
  | nil =>
    change (0:Nat)=1 at hReverse
    omega
  | cons x T =>
    have hT : bounded T := fun y hy => hR y (List.mem_cons_of_mem x hy)
    have hs := reverse_bit T 0 hT (by decide)
    have hx : x≤12 := by
      have hh := (terminal16_head_bounds ((x::T)++[8,13]) 2 hState).2
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    have hPort : (x+exitCarry T.reverse 0)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hReverse
    let g := x%10+(x+exitCarry T.reverse 0)%10
    let G := aligned T (x/10) 0
    have hImage : aligned (x::T) 0 0=g::G := by
      simpa only [Nat.add_zero] using (aligned_cons x T 0 0)
    have hG : bounded G := fun y hy => hI y (by rw [hImage]; exact List.mem_cons_of_mem g hy)
    have hq := reverse_bit G 1 hG (by decide)
    have hWhole : exitCarry (aligned (x::T) 0 0).reverse 1=
        (g+exitCarry G.reverse 1)/10 := by
      rw [hImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
    have hScalar := state_two_head_scalar x (exitCarry T.reverse 0)
      (exitCarry G.reverse 1) hx hs hq hPort
    have hHead : (g+1)%10+4+(g+exitCarry G.reverse 1)/10=Z.headD 0 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hMap
      rw [hWhole,hImage,padded_scan_cons] at hh
      simpa only [List.headD_cons,Nat.add_assoc] using hh
    have hh : (g+1)%10+4+(g+exitCarry G.reverse 1)/10≤10 := hScalar
    omega

private theorem small_positive_six_complete_impossible
    (Z M : List Nat) (hZ : bounded Z)
    (hI : bounded (aligned Z 1 1))
    (hUpper : Z.headD 0≤10) (hReverse : exitCarry Z.reverse 1=1)
    (hMap : paddedScan (aligned Z 1 1) 0 1
      (2+exitCarry (aligned Z 1 1).reverse 1) 1=6::M) : False := by
  cases Z with
  | nil =>
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    simp only [N152CarrySeparation.NeutralRunInverse.aligned,digits,paddedScan,
      List.reverse_nil,exitCarry,List.nil_append,List.zipWith_cons_cons,
      List.zipWith_nil_left,List.headD_cons] at hh <;> omega
  | cons x T =>
    have hT : bounded T := fun y hy => hZ y (List.mem_cons_of_mem x hy)
    have hs := reverse_bit T 1 hT (by decide)
    have hx : x≤10 := by simpa only [List.headD_cons] using hUpper
    have hPort : (x+exitCarry T.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hReverse
    let g := (x+1)%10+(x+exitCarry T.reverse 1)%10
    let G := aligned T ((x+1)/10) 1
    have hImage : aligned (x::T) 1 1=g::G := aligned_cons x T 1 1
    have hG : bounded G := fun y hy => hI y (by rw [hImage]; exact List.mem_cons_of_mem g hy)
    have hq := reverse_bit G 1 hG (by decide)
    have hWhole : exitCarry (aligned (x::T) 1 1).reverse 1=
        (g+exitCarry G.reverse 1)/10 := by
      rw [hImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
    have hHead : g%10+2+(g+exitCarry G.reverse 1)/10=6 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hMap
      rw [hWhole,hImage,padded_scan_cons] at hh
      simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
    exact small_positive_six_scalar x (exitCarry T.reverse 1)
      (exitCarry G.reverse 1) hx hs hq hPort hHead

theorem reflected_four_twelve_six_six_impossible
    (Q : Nat → List Nat) (M R X Y : List Nat)
    (h : ReflectedFourPredecessorData Q 6 M (12::6::R) X Y) : False := by
  have hR : bounded R := fun x hx =>
    h.bounded45 x (List.mem_cons_of_mem 12 (List.mem_cons_of_mem 6 hx))
  have hBImageBound : bounded (aligned (6::R) 1 0) := by
    simpa only [List.tail_cons] using h.bounded46_tail_image
  have hTwelve :
      Terminal16State ((6::R)++[8,13]) 4 ∧
      paddedScan (aligned (6::R) 1 0) 0 1
        (5+exitCarry (aligned (6::R) 1 0).reverse 1) 6=Y := by
    rcases h.predecessor_rows with h12|h16
    · exact ⟨by simpa only [List.tail_cons] using h12.2.2.1,
        by simpa only [List.tail_cons] using h12.2.2.2⟩
    · have hh := congrArg (fun L : List Nat => L.headD 0) h16.1
      simp only [List.headD_cons] at hh <;> omega
  have hStateR : Terminal16State (R++[8,13]) 2 :=
    terminal16_normal_step (R++[8,13]) 4 6
      (by simpa only [List.cons_append] using hTwelve.1) (by decide) (by decide)
  let s := exitCarry R.reverse 0
  let G := aligned R 0 0
  have hs : s≤1 := reverse_bit R 0 hR (by decide)
  have hSixMod : (6+s)%10=6+s := Nat.mod_eq_of_lt (by omega)
  have hImage : aligned (6::R) 1 0=(13+s)::G := by
    rw [aligned_cons]
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    change (7+(6+s)%10)::G=(13+s)::G
    rw [hSixMod]
    have he : 7+(6+s)=13+s := by omega
    rw [he]
  have hG : bounded G := fun x hx =>
    hBImageBound x (by rw [hImage]; exact List.mem_cons_of_mem (13+s) hx)
  let q := exitCarry G.reverse 1
  have hq : q≤1 := reverse_bit G 1 hG (by decide)
  have hWhole : exitCarry (aligned (6::R) 1 0).reverse 1=1 := by
    rw [hImage,List.reverse_cons,exit_append]
    change (13+s+q)/10=1
    omega
  obtain ⟨hMod,hDiv,hModQ⟩ := thirteen_bit_arithmetic s q hs hq
  let Z := paddedScan G 1 1 (3+s+q) 6
  have hNormal : paddedScan (aligned (6::R) 1 0) 0 1
      (5+exitCarry (aligned (6::R) 1 0).reverse 1) 6=(9+s)::Z := by
    rw [hWhole,hImage,padded_scan_cons]
    have hh : 3+s+6=9+s := by omega
    simpa only [Nat.add_zero,Nat.reduceAdd,hMod,hDiv,hModQ,hh]
  have hWordY : Y=(9+s)::Z := hTwelve.2.symm.trans hNormal
  have hZ : bounded Z := fun x hx =>
    h.bounded47_tail x (by rw [hWordY]; exact List.mem_cons_of_mem (9+s) hx)
  have hYImage : bounded (aligned ((9+s)::Z) 1 1) := by
    simpa only [hWordY] using h.bounded48_tail_image
  have hYReverse : exitCarry ((9+s)::Z).reverse 1=1 := by
    simpa only [hWordY] using h.reverse47_tail_one
  have hYMap : paddedScan (aligned ((9+s)::Z) 1 1) 0 1
      (2+exitCarry (aligned ((9+s)::Z) 1 1).reverse 1) 1=4::6::M := by
    simpa only [hWordY] using h.residual48
  obtain ⟨hsOne,hZReverse,hZImage,hZMap⟩ :=
    nine_ten_four_complete Z M s 6 hs hZ hYImage hYReverse hYMap
  have hRReverse : exitCarry R.reverse 0=1 := hsOne
  have hMapR : paddedScan (aligned R 0 0) 1 1
      (4+exitCarry (aligned R 0 0).reverse 1) 6=Z := by
    change paddedScan G 1 1 (4+q) 6=paddedScan G 1 1 (3+s+q) 6
    rw [hsOne]
  have hUpper : Z.headD 0≤10 :=
    state_two_complete_head_bound R Z hR hG hRReverse hStateR hMapR
  exact small_positive_six_complete_impossible Z M hZ hZImage hUpper hZReverse hZMap


/-- The positive second port and the complete reflected48 map with second2
force the SAME reflected47 following word to start9. -/
private theorem small_positive_two_complete
    (Z M : List Nat) (hZ : bounded Z)
    (hI : bounded (aligned Z 1 1))
    (hUpper : Z.headD 0≤10) (hReverse : exitCarry Z.reverse 1=1)
    (hMap : paddedScan (aligned Z 1 1) 0 1
      (2+exitCarry (aligned Z 1 1).reverse 1) 1=2::M) :
    Z=9::Z.tail ∧ exitCarry Z.tail.reverse 1=1 ∧
      bounded (aligned Z.tail 1 1) ∧
      paddedScan (aligned Z.tail 1 1) 0 1
        (exitCarry (aligned Z.tail 1 1).reverse 1) 1=M := by
  cases Z with
  | nil =>
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    change (4:Nat)=2 at hh
    omega
  | cons z N =>
    have hN : bounded N := fun x hx => hZ x (List.mem_cons_of_mem z hx)
    let s := exitCarry N.reverse 1
    have hs : s≤1 := reverse_bit N 1 hN (by decide)
    have hPort : (z+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    let g := (z+1)%10+(z+s)%10
    let G := aligned N ((z+1)/10) 1
    have hImage : aligned (z::N) 1 1=g::G := aligned_cons z N 1 1
    have hG : bounded G := fun x hx => hI x
      (by rw [hImage]; exact List.mem_cons_of_mem g hx)
    let q := exitCarry G.reverse 1
    have hq : q≤1 := reverse_bit G 1 hG (by decide)
    have hWhole : exitCarry (aligned (z::N) 1 1).reverse 1=(g+q)/10 := by
      rw [hImage,List.reverse_cons,exit_append] <;> rfl
    have hHead : g%10+2+(g+q)/10=2 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hMap
      rw [hWhole,hImage,padded_scan_cons] at hh
      simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
    have hz : z≤10 := by simpa only [List.headD_cons] using hUpper
    have hCases : z=9 ∨ z=10 := by omega
    have hsCases : s=0 ∨ s=1 := by omega
    have hqCases : q=0 ∨ q=1 := by omega
    have hNine : z=9 ∧ s=1 := by
      change ((z+1)%10+(z+s)%10)%10+2+
        ((z+1)%10+(z+s)%10+q)/10=2 at hHead
      rcases hCases with rfl|rfl <;>
        rcases hsCases with rfl|rfl <;> rcases hqCases with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort hHead ⊢ <;>
        first | decide | omega
    have hNReverse : exitCarry N.reverse 1=1 := hNine.2
    have hImageZero : aligned (z::N) 1 1=0::aligned N 1 1 := by
      rw [hNine.1,aligned_cons,hNReverse] <;>
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hNI : bounded (aligned N 1 1) := fun x hx => hI x
      (by rw [hImageZero]; exact List.mem_cons_of_mem 0 hx)
    have hNq := reverse_bit (aligned N 1 1) 1 hNI (by decide)
    have hZero : exitCarry (aligned (z::N) 1 1).reverse 1=0 := by
      rw [hImageZero,List.reverse_cons,exit_append]
      change (0+exitCarry (aligned N 1 1).reverse 1)/10=0
      exact Nat.div_eq_of_lt (by omega)
    have hTail : paddedScan (aligned N 1 1) 0 1
        (exitCarry (aligned N 1 1).reverse 1) 1=M := by
      have hh := hMap
      rw [hZero,hImageZero,padded_scan_cons] at hh
      have ht := (List.cons.inj hh).2
      have hm : (exitCarry (aligned N 1 1).reverse 1)%10=
          exitCarry (aligned N 1 1).reverse 1 :=
        Nat.mod_eq_of_lt (by omega)
      simpa only [Nat.add_zero,Nat.zero_add,Nat.reduceDiv,hm] using ht
    exact ⟨by simp only [List.tail_cons,hNine.1],
      by simpa only [List.tail_cons] using hNReverse,
      by simpa only [List.tail_cons] using hNI,
      by simpa only [List.tail_cons] using hTail⟩

private theorem state_two_nine_preimage
    (R N : List Nat) (hR : bounded R)
    (hI : bounded (aligned R 0 0))
    (hReverse : exitCarry R.reverse 0=1)
    (hState : Terminal16State (R++[8,13]) 2)
    (hMap : paddedScan (aligned R 0 0) 1 1
      (4+exitCarry (aligned R 0 0).reverse 1) 6=9::N) :
    R=12::R.tail ∧ exitCarry R.tail.reverse 0=0 ∧
      bounded (aligned R.tail 1 0) ∧
      paddedScan (aligned R.tail 1 0) 0 1
        (4+exitCarry (aligned R.tail 1 0).reverse 1) 6=N := by
  cases R with
  | nil =>
    change (0:Nat)=1 at hReverse
    omega
  | cons x T =>
    have hT : bounded T := fun y hy => hR y (List.mem_cons_of_mem x hy)
    let s := exitCarry T.reverse 0
    have hs : s≤1 := reverse_bit T 0 hT (by decide)
    have hx : x≤12 := by
      have hh := (terminal16_head_bounds ((x::T)++[8,13]) 2 hState).2
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    have hPort : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    let g := x%10+(x+s)%10
    let G := aligned T (x/10) 0
    have hImage : aligned (x::T) 0 0=g::G := by
      simpa only [Nat.add_zero] using aligned_cons x T 0 0
    have hG : bounded G := fun y hy => hI y
      (by rw [hImage]; exact List.mem_cons_of_mem g hy)
    let q := exitCarry G.reverse 1
    have hq : q≤1 := reverse_bit G 1 hG (by decide)
    have hWhole : exitCarry (aligned (x::T) 0 0).reverse 1=(g+q)/10 := by
      rw [hImage,List.reverse_cons,exit_append] <;> rfl
    have hHead : (g+1)%10+4+(g+q)/10=9 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hMap
      rw [hWhole,hImage,padded_scan_cons] at hh
      simpa only [List.headD_cons,Nat.add_assoc] using hh
    have hxCases : x=9 ∨ x=10 ∨ x=11 ∨ x=12 := by omega
    have hsCases : s=0 ∨ s=1 := by omega
    have hqCases : q=0 ∨ q=1 := by omega
    have hTwelve : x=12 ∧ s=0 := by
      change (x%10+(x+s)%10+1)%10+4+
        (x%10+(x+s)%10+q)/10=9 at hHead
      rcases hxCases with rfl|rfl|rfl|rfl <;>
        rcases hsCases with rfl|rfl <;> rcases hqCases with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort hHead ⊢ <;>
        first | decide | omega
    have hTReverse : exitCarry T.reverse 0=0 := hTwelve.2
    have hImageFour : aligned (x::T) 0 0=4::aligned T 1 0 := by
      rw [hTwelve.1,aligned_cons,hTReverse] <;>
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hTI : bounded (aligned T 1 0) := fun y hy => hI y
      (by rw [hImageFour]; exact List.mem_cons_of_mem 4 hy)
    have hTq := reverse_bit (aligned T 1 0) 1 hTI (by decide)
    have hZero : exitCarry (aligned (x::T) 0 0).reverse 1=0 := by
      rw [hImageFour,List.reverse_cons,exit_append]
      change (4+exitCarry (aligned T 1 0).reverse 1)/10=0
      exact Nat.div_eq_of_lt (by omega)
    have hMod : (4+exitCarry (aligned T 1 0).reverse 1)%10=
        4+exitCarry (aligned T 1 0).reverse 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hTail : paddedScan (aligned T 1 0) 0 1
        (4+exitCarry (aligned T 1 0).reverse 1) 6=N := by
      have hh := hMap
      rw [hZero,hImageFour,padded_scan_cons] at hh
      have ht := (List.cons.inj hh).2
      simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,hMod] using ht
    exact ⟨by simp only [List.tail_cons,hTwelve.1],
      by simpa only [List.tail_cons] using hTReverse,
      by simpa only [List.tail_cons] using hTI,
      by simpa only [List.tail_cons] using hTail⟩

/-- All words remain the canonical tails of the same reflected45/47 carrier.
The literal state2 excess12 is retained; no extra zero/one inlet is substituted. -/
structure ReflectedTwelveSixTwoData
    (Q : Nat → List Nat) (M R X Y Z : List Nat) : Prop where
  earlier : ReflectedFourPredecessorData Q 2 M (12::6::R) X Y
  canonical47_following : Z=Y.tail
  word47_tail : Y=10::Z
  bounded47_following : bounded Z
  reverse47_following : exitCarry Z.reverse 1=1
  image48_following_bounded : bounded (aligned Z 1 1)
  state47_following : Terminal16State (Z++[15]) 5
  word47_following : Z=9::Z.tail
  reverse47_next : exitCarry Z.tail.reverse 1=1
  image48_next_bounded : bounded (aligned Z.tail 1 1)
  state47_next : Terminal16State (Z.tail++[15]) 4
  residual48_next : paddedScan (aligned Z.tail 1 1) 0 1
    (exitCarry (aligned Z.tail 1 1).reverse 1) 1=M
  reverse45_following : exitCarry R.reverse 0=1
  state45_following : Terminal16State (R++[8,13]) 2
  word45_following : R=12::R.tail
  reverse45_next : exitCarry R.tail.reverse 0=0
  image46_next_bounded : bounded (aligned R.tail 1 0)
  residual46_next : paddedScan (aligned R.tail 1 0) 0 1
    (4+exitCarry (aligned R.tail 1 0).reverse 1) 6=Z.tail

theorem reflected_four_twelve_six_two_complete_tail
    (Q : Nat → List Nat) (M R X Y : List Nat)
    (h : ReflectedFourPredecessorData Q 2 M (12::6::R) X Y) :
    ∃ Z, ReflectedTwelveSixTwoData Q M R X Y Z := by
  have hR : bounded R := fun x hx =>
    h.bounded45 x (List.mem_cons_of_mem 12 (List.mem_cons_of_mem 6 hx))
  have hBImageBound : bounded (aligned (6::R) 1 0) := by
    simpa only [List.tail_cons] using h.bounded46_tail_image
  have hTwelve :
      Terminal16State ((6::R)++[8,13]) 4 ∧
      paddedScan (aligned (6::R) 1 0) 0 1
        (5+exitCarry (aligned (6::R) 1 0).reverse 1) 6=Y := by
    rcases h.predecessor_rows with h12|h16
    · exact ⟨by simpa only [List.tail_cons] using h12.2.2.1,
        by simpa only [List.tail_cons] using h12.2.2.2⟩
    · have hh := congrArg (fun L : List Nat => L.headD 0) h16.1
      simp only [List.headD_cons] at hh <;> omega
  have hStateR : Terminal16State (R++[8,13]) 2 :=
    terminal16_normal_step (R++[8,13]) 4 6
      (by simpa only [List.cons_append] using hTwelve.1) (by decide) (by decide)
  let s := exitCarry R.reverse 0
  let G := aligned R 0 0
  have hs : s≤1 := reverse_bit R 0 hR (by decide)
  have hSixMod : (6+s)%10=6+s := Nat.mod_eq_of_lt (by omega)
  have hImage : aligned (6::R) 1 0=(13+s)::G := by
    rw [aligned_cons]
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    change (7+(6+s)%10)::G=(13+s)::G
    rw [hSixMod]
    have he : 7+(6+s)=13+s := by omega
    rw [he]
  have hG : bounded G := fun x hx =>
    hBImageBound x (by rw [hImage]; exact List.mem_cons_of_mem (13+s) hx)
  let q := exitCarry G.reverse 1
  have hq : q≤1 := reverse_bit G 1 hG (by decide)
  have hWhole : exitCarry (aligned (6::R) 1 0).reverse 1=1 := by
    rw [hImage,List.reverse_cons,exit_append]
    change (13+s+q)/10=1
    omega
  obtain ⟨hMod,hDiv,hModQ⟩ := thirteen_bit_arithmetic s q hs hq
  let Z := paddedScan G 1 1 (3+s+q) 6
  have hNormal : paddedScan (aligned (6::R) 1 0) 0 1
      (5+exitCarry (aligned (6::R) 1 0).reverse 1) 6=(9+s)::Z := by
    rw [hWhole,hImage,padded_scan_cons]
    have hh : 3+s+6=9+s := by omega
    simpa only [Nat.add_zero,Nat.reduceAdd,hMod,hDiv,hModQ,hh]
  have hWordY : Y=(9+s)::Z := hTwelve.2.symm.trans hNormal
  have hZ : bounded Z := fun x hx =>
    h.bounded47_tail x (by rw [hWordY]; exact List.mem_cons_of_mem (9+s) hx)
  have hYImage : bounded (aligned ((9+s)::Z) 1 1) := by
    simpa only [hWordY] using h.bounded48_tail_image
  have hYReverse : exitCarry ((9+s)::Z).reverse 1=1 := by
    simpa only [hWordY] using h.reverse47_tail_one
  have hYMap : paddedScan (aligned ((9+s)::Z) 1 1) 0 1
      (2+exitCarry (aligned ((9+s)::Z) 1 1).reverse 1) 1=4::2::M := by
    simpa only [hWordY] using h.residual48
  obtain ⟨hsOne,hZReverse,hZImage,hZMap⟩ :=
    nine_ten_four_complete Z M s 2 hs hZ hYImage hYReverse hYMap
  have hRReverse : exitCarry R.reverse 0=1 := hsOne
  have hMapR : paddedScan (aligned R 0 0) 1 1
      (4+exitCarry (aligned R 0 0).reverse 1) 6=Z := by
    change paddedScan G 1 1 (4+q) 6=paddedScan G 1 1 (3+s+q) 6
    rw [hsOne]
  have hUpper : Z.headD 0≤10 :=
    state_two_complete_head_bound R Z hR hG hRReverse hStateR hMapR
  obtain ⟨hZWord,hNReverse,hNImage,hNMap⟩ :=
    small_positive_two_complete Z M hZ hZImage hUpper hZReverse hZMap
  have hMapRN : paddedScan (aligned R 0 0) 1 1
      (4+exitCarry (aligned R 0 0).reverse 1) 6=9::Z.tail :=
    hMapR.trans hZWord
  obtain ⟨hRWord,hTReverse,hTImage,hTMap⟩ :=
    state_two_nine_preimage R Z.tail hR hG hRReverse hStateR hMapRN
  have hWordYTen : Y=10::Z := by
    simpa only [hsOne,Nat.reduceAdd] using hWordY
  have hZCanonical : Z=Y.tail := by
    rw [hWordYTen,List.tail_cons]
  have hStateZ : Terminal16State (Z++[15]) 5 :=
    terminal16_normal_step (Z++[15]) 5 10
      (by simpa only [hWordYTen,List.cons_append] using h.state47_tail)
      (by decide) (by decide)
  have hStateN : Terminal16State (Z.tail++[15]) 4 :=
    terminal16_normal_step (Z.tail++[15]) 5 9
      (by
        have hh := hStateZ
        rw [hZWord,List.cons_append] at hh
        exact hh)
      (by decide) (by decide)
  exact ⟨Z,{
    earlier := h
    canonical47_following := hZCanonical
    word47_tail := hWordYTen
    bounded47_following := hZ
    reverse47_following := hZReverse
    image48_following_bounded := hZImage
    state47_following := hStateZ
    word47_following := hZWord
    reverse47_next := hNReverse
    image48_next_bounded := hNImage
    state47_next := hStateN
    residual48_next := hNMap
    reverse45_following := hRReverse
    state45_following := hStateR
    word45_following := hRWord
    reverse45_next := hTReverse
    image46_next_bounded := hTImage
    residual46_next := hTMap }⟩


#print axioms reflected_four_twelve_six_six_impossible
#print axioms reflected_four_twelve_six_two_complete_tail
end ReflectedFortyNineFourTwelveSixExclusion
end UniformCapLeftTailDynamics
