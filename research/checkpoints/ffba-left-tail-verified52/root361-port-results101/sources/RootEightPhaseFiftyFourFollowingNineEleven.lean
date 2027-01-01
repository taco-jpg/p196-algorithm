import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Complete-map continuation of the C9 following-nine arm.
The state-zero excess boundary is handled through its original terminal
witness. Source and image outlets remain independent.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace PhaseFiftyFourFollowingNineEleven

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem carry_mono (W : List Nat) (i j : Nat) (h : i≤j) :
    exitCarry W i≤exitCarry W j := by
  induction W generalizing i j with
  | nil => exact h
  | cons x X ih =>
    simp only [exitCarry]
    exact ih _ _ (by omega)

private theorem reverse_zero_head (W : List Nat) (h : exitCarry W.reverse 0=0) :
    W.headD 0≤9 := by
  cases W with
  | nil => simp only [List.headD_nil]; omega
  | cons x X =>
    have hh : (x+exitCarry X.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using h
    simp only [List.headD_cons]
    omega

private theorem middle_rows (c cr ci d dr di e er : Nat)
    (hc : c≤17) (hcr : cr≤1) (hci : ci≤1)
    (hdr : dr≤1) (hdi : di≤1) (her : er≤1)
    (hCQ : (c+cr)/10=1) (hDQ : (d+dr)/10=1)
    (hEQ : (e+er)/10=0)
    (h54 : ((c+1)%10+(c+cr)%10)%10+
      (((c+1)%10+(c+cr)%10+ci)/10)=d)
    (h56 : (d%10+(d+dr)%10)%10+1+
      ((d%10+(d+dr)%10+di)/10)=e) :
    c=14 ∧ cr=0 ∧ ci=1 ∧ d=10 ∧ e=1+dr := by
  have hcCases : c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13 ∨
      c=14 ∨ c=15 ∨ c=16 ∨ c=17 := by omega
  have hcrCases : cr=0 ∨ cr=1 := by omega
  have hciCases : ci=0 ∨ ci=1 := by omega
  have hdrCases : dr=0 ∨ dr=1 := by omega
  have hdiCases : di=0 ∨ di=1 := by omega
  have herCases : er=0 ∨ er=1 := by omega
  rcases hcCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hcrCases with rfl|rfl <;> rcases hciCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hCQ h54
  all_goals
    subst d
    rcases hdrCases with rfl|rfl <;> rcases hdiCases with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hDQ h56
  all_goals
    subst e
    rcases herCases with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hEQ ⊢
  all_goals first | omega | decide

theorem phase54_phase56_state_zero_positive_heads (C D E : List Nat)
    (hC : bounded C) (hD : bounded D) (hE : bounded E)
    (hCI : bounded (aligned C 1 1)) (hDI : bounded (aligned D 0 0))
    (hCS : Terminal16State (C++[10,13]) 7)
    (hDS : Terminal16State (D++[10]) 0)
    (hCr : exitCarry C.reverse 1=1)
    (hDr : exitCarry D.reverse 0=1)
    (hEr : exitCarry E.reverse 1=0)
    (h54 : paddedScan (aligned C 1 1) 0 0
      (exitCarry (aligned C 1 1).reverse 0) 2=D)
    (h56 : paddedScan (aligned D 0 0) 0 0
      (1+exitCarry (aligned D 0 0).reverse 0) 8=E++[16]) :
    C.headD 0=14 ∧ D.headD 0=10 ∧ E.headD 0=1 ∧
      exitCarry D.tail.reverse 1=0 := by
  have hCne : C≠[] := by
    intro hn
    have hh := h54
    rw [hn] at hh
    change [2]=D at hh
    have hDtwo : D=[2] := hh.symm
    have hBad : (0:Nat)=1 := by
      simpa only [hDtwo,List.reverse_cons,List.reverse_nil,List.nil_append,
        exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hDr
    omega
  have hDne : D≠[] := by
    intro hn
    have hBad : (0:Nat)=1 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hDr
    omega
  have hEne : E≠[] := by
    intro hn
    have hBad : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hEr
    omega
  obtain ⟨c,C3,hCW⟩ := List.exists_cons_of_ne_nil hCne
  obtain ⟨d,D3,hDW⟩ := List.exists_cons_of_ne_nil hDne
  obtain ⟨e,E3,hEW⟩ := List.exists_cons_of_ne_nil hEne
  have hC3 : bounded C3 := fun x hx => hC x
    (by rw [hCW]; exact List.mem_cons_of_mem c hx)
  have hD3 : bounded D3 := fun x hx => hD x
    (by rw [hDW]; exact List.mem_cons_of_mem d hx)
  have hE3 : bounded E3 := fun x hx => hE x
    (by rw [hEW]; exact List.mem_cons_of_mem e hx)
  have hcr := reverse_bit C3 1 hC3 (by decide)
  have hdr := reverse_bit D3 0 hD3 (by decide)
  have her := reverse_bit E3 1 hE3 (by decide)
  have hc17 : c≤17 := by
    simpa only [hCW,List.cons_append,List.headD_cons,Nat.reduceAdd] using
      (terminal16_head_bounds (C++[10,13]) 7 hCS).2
  have hCQ : (c+exitCarry C3.reverse 1)/10=1 := by
    simpa only [hCW,List.reverse_cons,exit_append,exitCarry] using hCr
  have hDQ : (d+exitCarry D3.reverse 0)/10=1 := by
    simpa only [hDW,List.reverse_cons,exit_append,exitCarry] using hDr
  have hEQ : (e+exitCarry E3.reverse 1)/10=0 := by
    simpa only [hEW,List.reverse_cons,exit_append,exitCarry] using hEr
  let gc := (c+1)%10+(c+exitCarry C3.reverse 1)%10
  let Gc := aligned C3 ((c+1)/10) 1
  let gd := d%10+(d+exitCarry D3.reverse 0)%10
  let Gd := aligned D3 (d/10) 0
  have hCImage : aligned C 1 1=gc::Gc := by
    simp only [hCW,aligned_cons,gc,Gc]
  have hDImage : aligned D 0 0=gd::Gd := by
    simp only [hDW,aligned_cons,Nat.add_zero,gd,Gd]
  have hGc : bounded Gc := fun x hx => hCI x
    (by rw [hCImage]; exact List.mem_cons_of_mem gc hx)
  have hGd : bounded Gd := fun x hx => hDI x
    (by rw [hDImage]; exact List.mem_cons_of_mem gd hx)
  have hci := reverse_bit Gc 0 hGc (by decide)
  have hdi := reverse_bit Gd 0 hGd (by decide)
  have hCPort : exitCarry (aligned C 1 1).reverse 0=
      (gc+exitCarry Gc.reverse 0)/10 := by
    rw [hCImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hDPort : exitCarry (aligned D 0 0).reverse 0=
      (gd+exitCarry Gd.reverse 0)/10 := by
    rw [hDImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hCell54 : gc%10+(gc+exitCarry Gc.reverse 0)/10=d := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h54
    rw [hCPort,hCImage,padded_scan_cons] at hh
    simpa only [hDW,List.headD_cons,Nat.add_zero] using hh
  have hCell56 : gd%10+1+(gd+exitCarry Gd.reverse 0)/10=e := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h56
    rw [hDPort,hDImage,padded_scan_cons] at hh
    simpa only [hEW,List.cons_append,List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
  obtain ⟨hc14,_,_,hd10,he⟩ := middle_rows c (exitCarry C3.reverse 1)
    (exitCarry Gc.reverse 0) d (exitCarry D3.reverse 0)
    (exitCarry Gd.reverse 0) e (exitCarry E3.reverse 1)
    hc17 hcr hci hdr hdi her hCQ hDQ hEQ
    (by simpa only [gc] using hCell54)
    (by simpa only [gd] using hCell56)
  have hDten : D=10::D3 := by simpa only [hd10] using hDW
  have hD3onebit := reverse_bit D3 1 hD3 (by decide)
  have hD3one : exitCarry D3.reverse 1=0 := by
    by_cases hn : exitCarry D3.reverse 1=0
    · exact hn
    · have hp : exitCarry D3.reverse 1=1 := by omega
      have hS : Terminal16State (10::(D3++[10])) 0 := by
        simpa only [hDten,List.cons_append] using hDS
      have hPad : bounded (D3++[10]) := by
        intro x hx
        rcases List.mem_append.mp hx with hx|hx
        · exact hD3 x hx
        · have heq : x=10 := List.mem_singleton.mp hx
          rw [heq]
          decide
      have hPadR : exitCarry (D3++[10]).reverse 1=1 := by
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hp
      exact False.elim (terminal16_excess_reverse_impossible (D3++[10]) 0 hS hPad hPadR)
  have hD3zero : exitCarry D3.reverse 0=0 := by
    have hm := carry_mono D3.reverse 0 1 (by decide)
    omega
  have he1 : e=1 := by omega
  exact ⟨by simpa only [hCW,List.headD_cons] using hc14,
    by simpa only [hDW,List.headD_cons] using hd10,
    by simpa only [hEW,List.headD_cons] using he1,
    by simpa only [hDW,List.tail_cons] using hD3one⟩

private theorem twelve_cell_large (s r : Nat) (hs : s≤1) (hr : r≤1) :
    9<((12+1)%10+(12+s)%10)%10+5+
      (((12+1)%10+(12+s)%10+r)/10) := by
  have hsc : s=0 ∨ s=1 := by omega
  have hrc : r=0 ∨ r=1 := by omega
  rcases hsc with rfl|rfl <;> rcases hrc with rfl|rfl <;> decide

theorem phase60_twelve_zero_reverse_impossible (T U : List Nat)
    (hT : bounded T) (hTI : bounded (aligned T 1 1))
    (hHead : T.headD 0=12)
    (hUr : exitCarry U.reverse 0=0)
    (h60 : paddedScan (aligned T 1 1) 0 0
      (5+exitCarry (aligned T 1 1).reverse 0) 2=U) : False := by
  have hTwelve : T=12::T.tail := by
    cases T with
    | nil => simp only [List.headD_nil] at hHead; omega
    | cons t T3 =>
      simp only [List.headD_cons] at hHead
      simpa only [List.tail_cons,hHead]
  have hTail : bounded T.tail := fun x hx => hT x
    (by rw [hTwelve]; exact List.mem_cons_of_mem 12 hx)
  have hs := reverse_bit T.tail 1 hTail (by decide)
  let g := (12+1)%10+(12+exitCarry T.tail.reverse 1)%10
  let G := aligned T.tail 1 1
  have hImage : aligned T 1 1=g::G := by
    rw [hTwelve,aligned_cons] <;>
      simp only [List.tail_cons,g,G,Nat.reduceAdd,Nat.reduceDiv]
  have hG : bounded G := fun x hx => hTI x
    (by rw [hImage]; exact List.mem_cons_of_mem g hx)
  have hv := reverse_bit G 0 hG (by decide)
  have hPort : exitCarry (aligned T 1 1).reverse 0=
      (g+exitCarry G.reverse 0)/10 := by
    rw [hImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hCell : g%10+5+(g+exitCarry G.reverse 0)/10=U.headD 0 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h60
    rw [hPort,hImage,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
  have hLarge := twelve_cell_large (exitCarry T.tail.reverse 1)
    (exitCarry G.reverse 0) hs hv
  have hSmall := reverse_zero_head U hUr
  change 9<g%10+5+(g+exitCarry G.reverse 0)/10 at hLarge
  rw [hCell] at hLarge
  omega

theorem phase58_one_phase60_forces_eleven (E T U : List Nat)
    (hE : bounded E) (hT : bounded T)
    (hEI : bounded (aligned E 0 1))
    (hTI : bounded (aligned T 1 1))
    (hHead : E.headD 0=1)
    (hUr : exitCarry U.reverse 0=0)
    (h58 : paddedScan (aligned E 0 1) 0 1 9 4=T++[10])
    (h60 : paddedScan (aligned T 1 1) 0 0
      (5+exitCarry (aligned T 1 1).reverse 0) 2=U) :
    T.headD 0=11 ∧ exitCarry E.tail.reverse 1=0 := by
  have hEword : E=1::E.tail := by
    cases E with
    | nil => simp only [List.headD_nil] at hHead; omega
    | cons e E3 =>
      simp only [List.headD_cons] at hHead
      simpa only [List.tail_cons,hHead]
  have hE3 : bounded E.tail := fun x hx => hE x
    (by rw [hEword]; exact List.mem_cons_of_mem 1 hx)
  have hr := reverse_bit E.tail 1 hE3 (by decide)
  have hEImage : aligned E 0 1=
      (1+(1+exitCarry E.tail.reverse 1)%10)::aligned E.tail 0 1 := by
    rw [hEword,aligned_cons] <;>
      simp only [List.tail_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hHead58 : (1+(1+exitCarry E.tail.reverse 1)%10)%10+9=
      (T++[10]).headD 0 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h58
    rw [hEImage,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero] using hh
  have hSourceHead : (T++[10]).headD 0=11+exitCarry E.tail.reverse 1 := by
    have hrCases : exitCarry E.tail.reverse 1=0 ∨ exitCarry E.tail.reverse 1=1 := by omega
    rcases hrCases with hz|ho
    · simp only [hz,Nat.reduceAdd,Nat.reduceMod] at hHead58 ⊢
      omega
    · simp only [ho,Nat.reduceAdd,Nat.reduceMod] at hHead58 ⊢
      omega
  have hTne : T≠[] := by
    intro hn
    have hh : (10:Nat)=11+exitCarry E.tail.reverse 1 := by
      simpa only [hn,List.nil_append,List.headD_cons] using hSourceHead
    omega
  obtain ⟨t,T3,hTword⟩ := List.exists_cons_of_ne_nil hTne
  have ht : t=11+exitCarry E.tail.reverse 1 := by
    simpa only [hTword,List.cons_append,List.headD_cons] using hSourceHead
  have hT3 : bounded T3 := fun x hx => hT x
    (by rw [hTword]; exact List.mem_cons_of_mem t hx)
  have hs := reverse_bit T3 1 hT3 (by decide)
  have hrZero : exitCarry E.tail.reverse 1=0 := by
    by_cases hn : exitCarry E.tail.reverse 1=0
    · exact hn
    · have hrOne : exitCarry E.tail.reverse 1=1 := by omega
      have ht12 : t=12 := by omega
      have hHeadTwelve : T.headD 0=12 := by
        simpa only [hTword,List.headD_cons] using ht12
      exact False.elim (phase60_twelve_zero_reverse_impossible T U hT hTI hHeadTwelve hUr h60)
  have ht11 : t=11 := by omega
  exact ⟨by simpa only [hTword,List.headD_cons] using ht11,hrZero⟩

#print axioms phase54_phase56_state_zero_positive_heads
#print axioms phase60_twelve_zero_reverse_impossible
#print axioms phase58_one_phase60_forces_eleven
end PhaseFiftyFourFollowingNineEleven
end UniformCapLeftTailDynamics
