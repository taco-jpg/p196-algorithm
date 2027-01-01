import P196.UniformCapLeftTailDynamics.RootEightReflectedFortyThreeEightFortyNineTwoExclusion
import P196.UniformCapLeftTailDynamics.RootEightReflectedFortyNineFourTwelveSixExclusion

/-! Exact earlier44 correlations for the same reflected45 prefix12,6,12.
Both alternatives retain their actual source/image ports and full residual.
The complete original carrier remains in the final record.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ReflectedFortyNineFourPredecessor
open ReflectedFortyThreeEightFortyNineTwoExclusion
open ReflectedFortyNineFourTwelveSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ReflectedFortyThreeTwelveSixTwelve

private theorem reverse_bit (W : List Nat) (i : Nat)
    (hW : bounded W) (hi : i≤1) : exitCarry W.reverse i≤1 :=
  exit_bound W.reverse i hi (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem first_twelve_rows (x s q : Nat)
    (hx : x≤9) (hs : s≤1) (hq : q≤1)
    (hPort : (x+s)/10=0)
    (hHead : (x%10+(x+s)%10)%10+8+
      (x%10+(x+s)%10+q)/10=12) :
    (x=2 ∧ s=0) ∨ (x=6 ∧ s=1) := by
  have hxs : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨
      x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  have hss : s=0 ∨ s=1 := by omega
  have hqq : q=0 ∨ q=1 := by omega
  rcases hxs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hss with rfl|rfl <;> rcases hqq with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort hHead ⊢ <;>
    first | decide | omega

private theorem second_six_zero_rows (x s q : Nat)
    (hx : x≤9) (hs : s≤1) (hq : q≤1)
    (hPort : (x+s)/10=0)
    (hHead : (x%10+(x+s)%10)%10+4+
      (x%10+(x+s)%10+q)/10=6) :
    (x=1 ∧ s=0) ∨ (x=5 ∧ s=1) := by
  have hxs : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨
      x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  have hss : s=0 ∨ s=1 := by omega
  have hqq : q=0 ∨ q=1 := by omega
  rcases hxs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hss with rfl|rfl <;> rcases hqq with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort hHead ⊢ <;>
    first | decide | omega

private theorem second_six_one_rows (x s q : Nat)
    (hx0 : 9≤x) (hx : x≤14) (hs : s≤1) (hq : q≤1)
    (hPort : (x+s)/10=1)
    (hHead : (x%10+(x+s)%10+1)%10+3+
      (x%10+(x+s)%10+q)/10=6) :
    x=11 ∧ s=0 := by
  have hxs : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 := by omega
  have hss : s=0 ∨ s=1 := by omega
  have hqq : q=0 ∨ q=1 := by omega
  rcases hxs with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hss with rfl|rfl <;> rcases hqq with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort hHead ⊢ <;>
    first | decide | omega

private theorem last_twelve_rows (x l s q : Nat)
    (hx : x≤9) (hl : l≤1) (hs : s≤1) (hq : q≤1)
    (hLower : 6*l≤x) (hPort : (x+s)/10=0)
    (hHead : ((x+l)%10+(x+s)%10)%10+2+
      ((x+l)%10+(x+s)%10+q)/10=12) :
    (l=0 ∧ x=4 ∧ s=1 ∧ q=1) ∨
      (l=1 ∧ x=9 ∧ s=0 ∧ q=1) := by
  have hxs : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨
      x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  have hll : l=0 ∨ l=1 := by omega
  have hss : s=0 ∨ s=1 := by omega
  have hqq : q=0 ∨ q=1 := by omega
  rcases hxs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hll with rfl|rfl <;> rcases hss with rfl|rfl <;>
    rcases hqq with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod,Nat.reduceDiv]
      at hLower hPort hHead ⊢ <;>
    first | decide | omega

private theorem small_positive_padding (G T : List Nat)
    (hG : bounded G)
    (hMap : paddedScan G 1 1 (1+exitCarry G.reverse 1) 4=12::T) :
    False := by
  cases G with
  | nil =>
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    change (7:Nat)=12 at hh
    omega
  | cons g V =>
    have hq := reverse_bit (g::V) 1 hG (by decide)
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [padded_scan_cons] at hh
    have hHead : (g+1)%10+(1+exitCarry (g::V).reverse 1)=12 := by
      simpa only [List.headD_cons] using hh
    have hm : (g+1)%10<10 := Nat.mod_lt _ (by decide)
    omega

private theorem last_twelve_complete
    (U T : List Nat) (l : Nat) (hl : l≤1)
    (hU : bounded U) (hI : bounded (aligned U l 0))
    (hReverse : exitCarry U.reverse 0=0)
    (hState : Terminal16State (U++[13]) (1+6*l))
    (hMap : paddedScan (aligned U l 0) 0 1
      (2+exitCarry (aligned U l 0).reverse 1) 4=12::(T++[8])) :
    ∃ V, bounded V ∧
      ((l=0 ∧ U=4::V ∧ exitCarry V.reverse 0=1 ∧
        Terminal16State (V++[13]) 3 ∧ bounded (aligned V 0 0) ∧
        exitCarry (aligned V 0 0).reverse 1=1 ∧
        paddedScan (aligned V 0 0) 0 1 0 4=T++[8]) ∨
       (l=1 ∧ U=9::V ∧ exitCarry V.reverse 0=0 ∧
        Terminal16State (V++[13]) 2 ∧ bounded (aligned V 1 0) ∧
        exitCarry (aligned V 1 0).reverse 1=1 ∧
        paddedScan (aligned V 1 0) 0 1 0 4=T++[8])) := by
  cases U with
  | nil =>
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    change (7:Nat)=12 at hh
    omega
  | cons u V =>
    have hV : bounded V := fun x hx => hU x (List.mem_cons_of_mem u hx)
    let s := exitCarry V.reverse 0
    have hs : s≤1 := reverse_bit V 0 hV (by decide)
    have hPort : (u+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    have hu : u≤9 := by omega
    have hLower : 6*l≤u := by
      have hh := (terminal16_head_bounds ((u::V)++[13]) (1+6*l) hState).1
      simp only [List.cons_append,List.headD_cons] at hh
      omega
    let g := (u+l)%10+(u+s)%10
    let G := aligned V ((u+l)/10) 0
    have hImage : aligned (u::V) l 0=g::G := aligned_cons u V l 0
    have hG : bounded G := fun x hx => hI x
      (by rw [hImage]; exact List.mem_cons_of_mem g hx)
    let q := exitCarry G.reverse 1
    have hq : q≤1 := reverse_bit G 1 hG (by decide)
    have hWhole : exitCarry (aligned (u::V) l 0).reverse 1=(g+q)/10 := by
      rw [hImage,List.reverse_cons,exit_append] <;> rfl
    have hHead : g%10+2+(g+q)/10=12 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hMap
      rw [hWhole,hImage,padded_scan_cons] at hh
      simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
    have hRows := last_twelve_rows u l s q hu hl hs hq hLower hPort hHead
    rcases hRows with ⟨hl0,hu4,hs1,hq1⟩|⟨hl1,hu9,hs0,hq1⟩
    · have hVr : exitCarry V.reverse 0=1 := hs1
      have hVI : bounded (aligned V 0 0) := by
        simpa only [G,hl0,hu4,Nat.reduceAdd,Nat.reduceDiv] using hG
      have hVq : exitCarry (aligned V 0 0).reverse 1=1 := by
        simpa only [q,G,hl0,hu4,Nat.reduceAdd,Nat.reduceDiv] using hq1
      have hState4 : Terminal16State (4::(V++[13])) 1 := by
        simpa only [hl0,hu4,List.cons_append,Nat.reduceMul,Nat.reduceAdd] using hState
      have hVState : Terminal16State (V++[13]) 3 :=
        terminal16_normal_step (V++[13]) 1 4 hState4 (by decide) (by decide)
      have hImage9 : aligned (u::V) l 0=9::aligned V 0 0 := by
        rw [hl0,hu4,aligned_cons,hVr] <;>
          simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      have hWhole1 : exitCarry (aligned (u::V) l 0).reverse 1=1 := by
        rw [hImage9,List.reverse_cons,exit_append]
        simp only [exitCarry,hVq,Nat.reduceAdd,Nat.reduceDiv]
      have hTail : paddedScan (aligned V 0 0) 0 1 0 4=T++[8] := by
        have hh := hMap
        rw [hWhole1,hImage9,padded_scan_cons] at hh
        have ht := (List.cons.inj hh).2
        simpa only [Nat.add_zero,hVq,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using ht
      exact ⟨V,hV,Or.inl ⟨hl0,by rw [hu4],hVr,hVState,hVI,hVq,hTail⟩⟩
    · have hVr : exitCarry V.reverse 0=0 := hs0
      have hVI : bounded (aligned V 1 0) := by
        simpa only [G,hl1,hu9,Nat.reduceAdd,Nat.reduceDiv] using hG
      have hVq : exitCarry (aligned V 1 0).reverse 1=1 := by
        simpa only [q,G,hl1,hu9,Nat.reduceAdd,Nat.reduceDiv] using hq1
      have hState9 : Terminal16State (9::(V++[13])) 7 := by
        simpa only [hl1,hu9,List.cons_append,Nat.reduceMul,Nat.reduceAdd] using hState
      have hVState : Terminal16State (V++[13]) 2 :=
        terminal16_normal_step (V++[13]) 7 9 hState9 (by decide) (by decide)
      have hImage9 : aligned (u::V) l 0=9::aligned V 1 0 := by
        rw [hl1,hu9,aligned_cons,hVr] <;>
          simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      have hWhole1 : exitCarry (aligned (u::V) l 0).reverse 1=1 := by
        rw [hImage9,List.reverse_cons,exit_append]
        simp only [exitCarry,hVq,Nat.reduceAdd,Nat.reduceDiv]
      have hTail : paddedScan (aligned V 1 0) 0 1 0 4=T++[8] := by
        have hh := hMap
        rw [hWhole1,hImage9,padded_scan_cons] at hh
        have ht := (List.cons.inj hh).2
        simpa only [Nat.add_zero,hVq,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using ht
      exact ⟨V,hV,Or.inr ⟨hl1,by rw [hu9],hVr,hVState,hVI,hVq,hTail⟩⟩

private theorem second_six_zero_complete
    (S T : List Nat) (hS : bounded S)
    (hI : bounded (aligned S 0 0))
    (hReverse : exitCarry S.reverse 0=0)
    (hState : Terminal16State (S++[13]) 0)
    (hMap : paddedScan (aligned S 0 0) 0 1
      (4+exitCarry (aligned S 0 0).reverse 1) 4=6::12::(T++[8])) :
    ∃ U, S=1::U ∧ bounded U ∧ bounded (aligned U 0 0) ∧
      exitCarry U.reverse 0=0 ∧ Terminal16State (U++[13]) 1 ∧
      paddedScan (aligned U 0 0) 0 1
        (2+exitCarry (aligned U 0 0).reverse 1) 4=12::(T++[8]) := by
  cases S with
  | nil =>
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    change (9:Nat)=6 at hh
    omega
  | cons t U =>
    have hU : bounded U := fun x hx => hS x (List.mem_cons_of_mem t hx)
    let s := exitCarry U.reverse 0
    have hs : s≤1 := reverse_bit U 0 hU (by decide)
    have hPort : (t+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    have ht : t≤9 := by omega
    let g := t%10+(t+s)%10
    let G := aligned U (t/10) 0
    have hImage : aligned (t::U) 0 0=g::G := by
      simpa only [Nat.add_zero] using aligned_cons t U 0 0
    have hG : bounded G := fun x hx => hI x
      (by rw [hImage]; exact List.mem_cons_of_mem g hx)
    let q := exitCarry G.reverse 1
    have hq : q≤1 := reverse_bit G 1 hG (by decide)
    have hWhole : exitCarry (aligned (t::U) 0 0).reverse 1=(g+q)/10 := by
      rw [hImage,List.reverse_cons,exit_append] <;> rfl
    have hHead : g%10+4+(g+q)/10=6 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hMap
      rw [hWhole,hImage,padded_scan_cons] at hh
      simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
    have hRows := second_six_zero_rows t s q ht hs hq hPort hHead
    rcases hRows with ⟨ht1,hs0⟩|⟨ht5,hs1⟩
    · have hUr : exitCarry U.reverse 0=0 := hs0
      have hUI : bounded (aligned U 0 0) := by
        simpa only [G,ht1,Nat.reduceDiv] using hG
      have hUq := reverse_bit (aligned U 0 0) 1 hUI (by decide)
      have hImage2 : aligned (t::U) 0 0=2::aligned U 0 0 := by
        rw [ht1,aligned_cons,hUr] <;>
          simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      have hWhole0 : exitCarry (aligned (t::U) 0 0).reverse 1=0 := by
        rw [hImage2,List.reverse_cons,exit_append]
        change (2+exitCarry (aligned U 0 0).reverse 1)/10=0
        exact Nat.div_eq_of_lt (by omega)
      have hm : (2+exitCarry (aligned U 0 0).reverse 1)%10=
          2+exitCarry (aligned U 0 0).reverse 1 := Nat.mod_eq_of_lt (by omega)
      have hTail : paddedScan (aligned U 0 0) 0 1
          (2+exitCarry (aligned U 0 0).reverse 1) 4=12::(T++[8]) := by
        have hh := hMap
        rw [hWhole0,hImage2,padded_scan_cons] at hh
        have hht := (List.cons.inj hh).2
        simpa only [Nat.add_zero,Nat.reduceDiv,hm] using hht
      have hState1 : Terminal16State (1::(U++[13])) 0 := by
        simpa only [ht1,List.cons_append] using hState
      have hUState : Terminal16State (U++[13]) 1 :=
        terminal16_normal_step (U++[13]) 0 1 hState1 (by decide) (by decide)
      exact ⟨U,by rw [ht1],hU,hUI,hUr,hUState,hTail⟩
    · have hUr : exitCarry U.reverse 0=1 := hs1
      have hUI : bounded (aligned U 0 0) := by
        simpa only [G,ht5,Nat.reduceDiv] using hG
      have hUq := reverse_bit (aligned U 0 0) 1 hUI (by decide)
      have hImage11 : aligned (t::U) 0 0=11::aligned U 0 0 := by
        rw [ht5,aligned_cons,hUr] <;>
          simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      have hWhole1 : exitCarry (aligned (t::U) 0 0).reverse 1=1 := by
        rw [hImage11,List.reverse_cons,exit_append]
        change (11+exitCarry (aligned U 0 0).reverse 1)/10=1
        omega
      have hm : (11+exitCarry (aligned U 0 0).reverse 1)%10=
          1+exitCarry (aligned U 0 0).reverse 1 := by
        have hqCases : exitCarry (aligned U 0 0).reverse 1=0 ∨
            exitCarry (aligned U 0 0).reverse 1=1 := by omega
        rcases hqCases with h0|h1
        · simp only [h0,Nat.reduceAdd,Nat.reduceMod]
        · simp only [h1,Nat.reduceAdd,Nat.reduceMod]
      have hTail : paddedScan (aligned U 0 0) 1 1
          (1+exitCarry (aligned U 0 0).reverse 1) 4=12::(T++[8]) := by
        have hh := hMap
        rw [hWhole1,hImage11,padded_scan_cons] at hh
        have hht := (List.cons.inj hh).2
        simpa only [Nat.add_zero,Nat.reduceDiv,hm] using hht
      exact False.elim (small_positive_padding (aligned U 0 0) (T++[8]) hUI hTail)

private theorem second_six_one_complete
    (S T : List Nat) (hS : bounded S)
    (hI : bounded (aligned S 0 0))
    (hReverse : exitCarry S.reverse 0=1)
    (hState : Terminal16State (S++[13]) 4)
    (hMap : paddedScan (aligned S 0 0) 1 1
      (3+exitCarry (aligned S 0 0).reverse 1) 4=6::12::(T++[8])) :
    ∃ U, S=11::U ∧ bounded U ∧ bounded (aligned U 1 0) ∧
      exitCarry U.reverse 0=0 ∧ Terminal16State (U++[13]) 7 ∧
      paddedScan (aligned U 1 0) 0 1
        (2+exitCarry (aligned U 1 0).reverse 1) 4=12::(T++[8]) := by
  cases S with
  | nil =>
    change (0:Nat)=1 at hReverse
    omega
  | cons t U =>
    have hU : bounded U := fun x hx => hS x (List.mem_cons_of_mem t hx)
    let s := exitCarry U.reverse 0
    have hs : s≤1 := reverse_bit U 0 hU (by decide)
    have hPort : (t+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    have ht0 : 9≤t := by omega
    have ht : t≤14 := by
      have hh := (terminal16_head_bounds ((t::U)++[13]) 4 hState).2
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    let g := t%10+(t+s)%10
    let G := aligned U (t/10) 0
    have hImage : aligned (t::U) 0 0=g::G := by
      simpa only [Nat.add_zero] using aligned_cons t U 0 0
    have hG : bounded G := fun x hx => hI x
      (by rw [hImage]; exact List.mem_cons_of_mem g hx)
    let q := exitCarry G.reverse 1
    have hq : q≤1 := reverse_bit G 1 hG (by decide)
    have hWhole : exitCarry (aligned (t::U) 0 0).reverse 1=(g+q)/10 := by
      rw [hImage,List.reverse_cons,exit_append] <;> rfl
    have hHead : (g+1)%10+3+(g+q)/10=6 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hMap
      rw [hWhole,hImage,padded_scan_cons] at hh
      simpa only [List.headD_cons,Nat.add_assoc] using hh
    obtain ⟨ht11,hs0⟩ := second_six_one_rows t s q ht0 ht hs hq hPort hHead
    have hUr : exitCarry U.reverse 0=0 := hs0
    have hUI : bounded (aligned U 1 0) := by
      simpa only [G,ht11,Nat.reduceDiv] using hG
    have hUq := reverse_bit (aligned U 1 0) 1 hUI (by decide)
    have hImage2 : aligned (t::U) 0 0=2::aligned U 1 0 := by
      rw [ht11,aligned_cons,hUr] <;>
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hWhole0 : exitCarry (aligned (t::U) 0 0).reverse 1=0 := by
      rw [hImage2,List.reverse_cons,exit_append]
      change (2+exitCarry (aligned U 1 0).reverse 1)/10=0
      exact Nat.div_eq_of_lt (by omega)
    have hm : (2+exitCarry (aligned U 1 0).reverse 1)%10=
        2+exitCarry (aligned U 1 0).reverse 1 := Nat.mod_eq_of_lt (by omega)
    have hTail : paddedScan (aligned U 1 0) 0 1
        (2+exitCarry (aligned U 1 0).reverse 1) 4=12::(T++[8]) := by
      have hh := hMap
      rw [hWhole0,hImage2,padded_scan_cons] at hh
      have hht := (List.cons.inj hh).2
      simpa only [Nat.reduceAdd,Nat.reduceDiv,hm] using hht
    have hState11 : Terminal16State (11::(U++[13])) 4 := by
      simpa only [ht11,List.cons_append] using hState
    have hUState : Terminal16State (U++[13]) 7 :=
      terminal16_normal_step (U++[13]) 4 11 hState11 (by decide) (by decide)
    exact ⟨U,by rw [ht11],hU,hUI,hUr,hUState,hTail⟩

theorem reflected44_twelve_six_twelve_complete
    (P T : List Nat) (hP : bounded P)
    (hI : bounded (aligned P 0 0))
    (hReverse : exitCarry P.reverse 0=0)
    (hState : Terminal16State (P++[13]) 2)
    (hMap : paddedScan (aligned P 0 0) 0 1
      (8+exitCarry (aligned P 0 0).reverse 1) 4=12::6::12::(T++[8])) :
    ∃ V, bounded V ∧ V=P.drop 3 ∧
      ((P=2::1::4::V ∧ exitCarry V.reverse 0=1 ∧
        Terminal16State (V++[13]) 3 ∧ bounded (aligned V 0 0) ∧
        exitCarry (aligned V 0 0).reverse 1=1 ∧
        paddedScan (aligned V 0 0) 0 1 0 4=T++[8]) ∨
       (P=6::11::9::V ∧ exitCarry V.reverse 0=0 ∧
        Terminal16State (V++[13]) 2 ∧ bounded (aligned V 1 0) ∧
        exitCarry (aligned V 1 0).reverse 1=1 ∧
        paddedScan (aligned V 1 0) 0 1 0 4=T++[8])) := by
  cases P with
  | nil =>
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    change (13:Nat)=12 at hh
    omega
  | cons p S =>
    have hS : bounded S := fun x hx => hP x (List.mem_cons_of_mem p hx)
    let s := exitCarry S.reverse 0
    have hs : s≤1 := reverse_bit S 0 hS (by decide)
    have hPort : (p+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    have hp : p≤9 := by omega
    have hDiv : p/10=0 := Nat.div_eq_of_lt (by omega)
    let g := p%10+(p+s)%10
    let G := aligned S 0 0
    have hImage : aligned (p::S) 0 0=g::G := by
      simpa only [Nat.add_zero,hDiv] using aligned_cons p S 0 0
    have hG : bounded G := fun x hx => hI x
      (by rw [hImage]; exact List.mem_cons_of_mem g hx)
    let q := exitCarry G.reverse 1
    have hq : q≤1 := reverse_bit G 1 hG (by decide)
    have hWhole : exitCarry (aligned (p::S) 0 0).reverse 1=(g+q)/10 := by
      rw [hImage,List.reverse_cons,exit_append] <;> rfl
    have hHead : g%10+8+(g+q)/10=12 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hMap
      rw [hWhole,hImage,padded_scan_cons] at hh
      simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
    have hRows := first_twelve_rows p s q hp hs hq hPort hHead
    rcases hRows with ⟨hp2,hs0⟩|⟨hp6,hs1⟩
    · have hSr : exitCarry S.reverse 0=0 := hs0
      have hImage4 : aligned (p::S) 0 0=4::aligned S 0 0 := by
        rw [hp2,aligned_cons,hSr] <;>
          simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      have hWhole0 : exitCarry (aligned (p::S) 0 0).reverse 1=0 := by
        rw [hImage4,List.reverse_cons,exit_append]
        change (4+exitCarry (aligned S 0 0).reverse 1)/10=0
        exact Nat.div_eq_of_lt (by omega)
      have hm : (4+exitCarry (aligned S 0 0).reverse 1)%10=
          4+exitCarry (aligned S 0 0).reverse 1 := Nat.mod_eq_of_lt (by omega)
      have hTail : paddedScan (aligned S 0 0) 0 1
          (4+exitCarry (aligned S 0 0).reverse 1) 4=6::12::(T++[8]) := by
        have hh := hMap
        rw [hWhole0,hImage4,padded_scan_cons] at hh
        have ht := (List.cons.inj hh).2
        simpa only [Nat.add_zero,Nat.reduceDiv,hm] using ht
      have hState2 : Terminal16State (2::(S++[13])) 2 := by
        simpa only [hp2,List.cons_append] using hState
      have hSState : Terminal16State (S++[13]) 0 :=
        terminal16_normal_step (S++[13]) 2 2 hState2 (by decide) (by decide)
      obtain ⟨U,hSWord,hU,hUI,hUr,hUState,hUMap⟩ :=
        second_six_zero_complete S T hS hG hSr hSState hTail
      obtain ⟨V,hV,hVRows⟩ :=
        last_twelve_complete U T 0 (by decide) hU hUI hUr hUState hUMap
      rcases hVRows with ⟨hl,hUWord,hVr,hVState,hVI,hVq,hVMap⟩|hOther
      · exact ⟨V,hV,
          by simp only [hp2,hSWord,hUWord,List.drop_succ_cons,List.drop_zero],
          Or.inl ⟨by rw [hp2,hSWord,hUWord],hVr,hVState,hVI,hVq,hVMap⟩⟩
      · have hh : (0:Nat)=1 := hOther.1
        omega
    · have hSr : exitCarry S.reverse 0=1 := hs1
      have hImage13 : aligned (p::S) 0 0=13::aligned S 0 0 := by
        rw [hp6,aligned_cons,hSr] <;>
          simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      have hWhole1 : exitCarry (aligned (p::S) 0 0).reverse 1=1 := by
        rw [hImage13,List.reverse_cons,exit_append]
        change (13+exitCarry (aligned S 0 0).reverse 1)/10=1
        omega
      have hm : (13+exitCarry (aligned S 0 0).reverse 1)%10=
          3+exitCarry (aligned S 0 0).reverse 1 := by
        have hqCases : exitCarry (aligned S 0 0).reverse 1=0 ∨
            exitCarry (aligned S 0 0).reverse 1=1 := by omega
        rcases hqCases with h0|h1
        · simp only [h0,Nat.reduceAdd,Nat.reduceMod]
        · simp only [h1,Nat.reduceAdd,Nat.reduceMod]
      have hTail : paddedScan (aligned S 0 0) 1 1
          (3+exitCarry (aligned S 0 0).reverse 1) 4=6::12::(T++[8]) := by
        have hh := hMap
        rw [hWhole1,hImage13,padded_scan_cons] at hh
        have ht := (List.cons.inj hh).2
        simpa only [Nat.add_zero,Nat.reduceDiv,hm] using ht
      have hState6 : Terminal16State (6::(S++[13])) 2 := by
        simpa only [hp6,List.cons_append] using hState
      have hSState : Terminal16State (S++[13]) 4 :=
        terminal16_normal_step (S++[13]) 2 6 hState6 (by decide) (by decide)
      obtain ⟨U,hSWord,hU,hUI,hUr,hUState,hUMap⟩ :=
        second_six_one_complete S T hS hG hSr hSState hTail
      obtain ⟨V,hV,hVRows⟩ :=
        last_twelve_complete U T 1 (by decide) hU hUI hUr hUState hUMap
      rcases hVRows with hOther|⟨hl,hUWord,hVr,hVState,hVI,hVq,hVMap⟩
      · have hh : (1:Nat)=0 := hOther.1
        omega
      · exact ⟨V,hV,
          by simp only [hp6,hSWord,hUWord,List.drop_succ_cons,List.drop_zero],
          Or.inr ⟨by rw [hp6,hSWord,hUWord],hVr,hVState,hVI,hVq,hVMap⟩⟩


private theorem zero_four_eight_length
    (V T : List Nat) (l : Nat)
    (hMap : paddedScan (aligned V l 0) 0 1 0 4=T++[8]) :
    V.length=T.length ∧ V≠[] := by
  have hLength : V.length=T.length := by
    have hh := congrArg List.length hMap
    simp only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    omega
  refine ⟨hLength,?_⟩
  intro hn
  have hTnil : T=[] := List.eq_nil_of_length_eq_zero (by
    have hh := hLength
    rw [hn,List.length_nil] at hh
    omega)
  have hh := congrArg (fun L : List Nat => L.headD 0) hMap
  rw [hn,hTnil] at hh
  change (4:Nat)=8 at hh
  omega

structure ReflectedTwelveSixTwelveData
    (Q : Nat → List Nat) (M R X Y Z P43 V : List Nat) : Prop where
  earlier46 : ReflectedTwelveSixTwoData Q M R X Y Z
  earlier43 : ReflectedFortyThreeFourData Q M (6::R) X Y P43
  bounded43_next : bounded V
  canonical43_next : V=P43.drop 3
  following_lengths : V.length=R.tail.length
  nonempty43_next : V≠[]
  nonempty45_next : R.tail≠[]
  rows :
    (P43=2::1::4::V ∧ exitCarry V.reverse 0=1 ∧
      Terminal16State (V++[13]) 3 ∧ bounded (aligned V 0 0) ∧
      exitCarry (aligned V 0 0).reverse 1=1 ∧
      paddedScan (aligned V 0 0) 0 1 0 4=R.tail++[8]) ∨
    (P43=6::11::9::V ∧ exitCarry V.reverse 0=0 ∧
      Terminal16State (V++[13]) 2 ∧ bounded (aligned V 1 0) ∧
      exitCarry (aligned V 1 0).reverse 1=1 ∧
      paddedScan (aligned V 1 0) 0 1 0 4=R.tail++[8])

theorem reflected_four_twelve_six_complete_earlier_rows
    (Q : Nat → List Nat) (M R X Y : List Nat)
    (h : ReflectedFourPredecessorData Q 2 M (12::6::R) X Y) :
    ∃ Z P43 V, ReflectedTwelveSixTwelveData Q M R X Y Z P43 V := by
  obtain ⟨Z,h46⟩ := reflected_four_twelve_six_two_complete_tail Q M R X Y h
  obtain ⟨P43,h43⟩ :=
    reflected45_twelve_reflected49_two_forces_reflected43_four Q M (6::R) X Y h
  have hFull : paddedScan (aligned P43 0 0) 0 1
      (8+exitCarry (aligned P43 0 0).reverse 1) 4=
      12::6::12::(R.tail++[8]) := by
    have hh := h43.residual44
    rw [h46.word45_following] at hh
    simpa only [List.cons_append] using hh
  obtain ⟨V,hV,hVCut,hRows⟩ :=
    reflected44_twelve_six_twelve_complete P43 R.tail h43.bounded43_tail
      h43.bounded44_tail_image h43.reverse43_tail h43.state43_tail hFull
  have hLengths : V.length=R.tail.length ∧ V≠[] := by
    rcases hRows with hLow|hHigh
    · exact zero_four_eight_length V R.tail 0 hLow.2.2.2.2.2
    · exact zero_four_eight_length V R.tail 1 hHigh.2.2.2.2.2
  have hTne : R.tail≠[] := by
    intro hn
    apply hLengths.2
    apply List.eq_nil_of_length_eq_zero
    have hh := hLengths.1
    rw [hn,List.length_nil] at hh
    exact hh
  exact ⟨Z,P43,V,{
    earlier46 := h46
    earlier43 := h43
    bounded43_next := hV
    canonical43_next := hVCut
    following_lengths := hLengths.1
    nonempty43_next := hLengths.2
    nonempty45_next := hTne
    rows := hRows }⟩

#print axioms reflected44_twelve_six_twelve_complete
#print axioms reflected_four_twelve_six_complete_earlier_rows
end ReflectedFortyThreeTwelveSixTwelve
end UniformCapLeftTailDynamics
