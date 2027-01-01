import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFifteenNineC9
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftySixTwoFiveTen

/-! SAME complete C9 history, second following branch only.
C1-head10 forces the correlated C2-head13/17, D2-head9, E2-head15,
and T-head10 continuation. Full maps and independent carry ports remain.
No contradiction or native acceptance is claimed.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixtyOneThirteenFifteenNineC9 PhaseFiftySixTwoFiveTen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseSixtyOneThirteenC9TenFullRows

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem positive_head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil => simp only [List.headD_nil] at hh; omega
  | cons x X =>
    simp only [List.headD_cons] at hh
    simpa only [List.tail_cons,hh]

private theorem c_rows (c r q : Nat)
    (hc : c≤18) (hr : r≤1) (hq : q≤1)
    (hReverse : (c+r)/10=1)
    (hCell : ((c+1)%10+(c+r)%10)%10+2+
      (((c+1)%10+(c+r)%10+q)/10)=9) :
    (c=13 ∧ r=0) ∨ (c=17 ∧ r=1) := by
  have hcCases : c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13 ∨
      c=14 ∨ c=15 ∨ c=16 ∨ c=17 ∨ c=18 := by omega
  have hrCases : r=0 ∨ r=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hcCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hrCases with rfl|rfl <;>
    rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hReverse hCell
  all_goals first
    | exact Or.inl ⟨rfl,rfl⟩
    | exact Or.inr ⟨rfl,rfl⟩
    | omega

structure ThirteenC9TenFullData
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C1 C2 D2 E2 : List Nat) : Prop where
  earlier : ThirteenFifteenNineC9Data Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C1
  word53_following : C1=10::C2
  word55_following : D1=2::D2
  word57_following : E1=8::E2
  canonical53_second : C2=C1.tail
  canonical55_second : D2=D1.tail
  canonical57_second : E2=E1.tail
  bounded53_second : bounded C2
  bounded55_second : bounded D2
  bounded57_second : bounded E2
  image53_second_bounded : bounded (aligned C2 1 1)
  image55_second_bounded : bounded (aligned D2 0 0)
  image57_second_bounded : bounded (aligned E2 0 1)
  reverse53_second : exitCarry C2.reverse 1=1
  reverse55_second : exitCarry D2.reverse 0=1
  reverse57_second : exitCarry E2.reverse 1=1
  state53_second : Terminal16State (C2++[10,13]) 8
  state55_second : Terminal16State (D2++[10]) 2
  state57_second : Terminal16State (E2++[16,16]) 5
  residual54_second : paddedScan (aligned C2 1 1) 0 0
    (2+exitCarry (aligned C2 1 1).reverse 0) 2=D2
  residual56_second : paddedScan (aligned D2 0 0) 0 0
    (5+exitCarry (aligned D2 0 0).reverse 0) 8=E2++[16]
  residual58_second : paddedScan (aligned E2 0 1) 1 1
    (8+exitCarry (aligned E2 0 1).reverse 1) 4=T++[10]
  word55_third : D2=9::D2.tail
  reverse55_third : exitCarry D2.tail.reverse 0=1
  image55_third_positive : exitCarry (aligned D2.tail 0 0).reverse 0=1
  state55_third : Terminal16State (D2.tail++[10]) 7
  word57_third : E2=15::E2.tail
  reverse57_third : exitCarry E2.tail.reverse 1=0
  state57_excess : Terminal16State (15::(E2.tail++[16,16])) 5
  residual56_third : paddedScan (aligned D2.tail 0 0) 0 0 0 8=E2.tail++[16]
  word59_third : T=10::T.tail
  state59_third : Terminal16State (T.tail++[10,13]) 1
  residual58_third : paddedScan (aligned E2.tail 1 1) 1 1
    (exitCarry (aligned E2.tail 1 1).reverse 1) 4=T.tail++[10]
  next_bit : exitCarry T.tail.reverse 1≤1
  word61_third : U=(6+exitCarry T.tail.reverse 1)::U.tail
  state61_third : Terminal16State (U.tail++[10]) (1+exitCarry T.tail.reverse 1)
  residual60_third : paddedScan (aligned T.tail 1 1) 0 0
    (1+exitCarry T.tail.reverse 1+exitCarry (aligned T.tail 1 1).reverse 0) 2=U.tail
  correlated53_third :
    (C2=13::C2.tail ∧ exitCarry C2.tail.reverse 1=0 ∧
      Terminal16State (C2.tail++[10,13]) 5 ∧
      paddedScan (aligned C2.tail 1 1) 0 0
        (7+exitCarry (aligned C2.tail 1 1).reverse 0) 2=D2.tail) ∨
    (C2=17::C2.tail ∧ exitCarry C2.tail.reverse 1=1 ∧
      Terminal16State (C2.tail++[10,13]) 9 ∧
      paddedScan (aligned C2.tail 1 1) 1 0
        (6+exitCarry (aligned C2.tail 1 1).reverse 0) 2=D2.tail)

theorem c9_ten_following_full_reduction
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C1 : List Nat)
    (h : ThirteenFifteenNineC9Data Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C1)
    (hTen : C1.headD 0=10) :
    ∃ C2 D2 E2, ThirteenC9TenFullData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C1 C2 D2 E2 := by
  have hRows : C1.headD 0=10 ∧ exitCarry C1.tail.reverse 1=1 ∧
      D1.headD 0=2 ∧ exitCarry D1.tail.reverse 0=1 ∧
      E1.headD 0=8 ∧ exitCarry E1.tail.reverse 1=1 := by
    rcases h.rows53_55_57_following with hn|ht
    · omega
    · exact ht
  let C2 := C1.tail
  let D2 := D1.tail
  let E2 := E1.tail
  have hCr : exitCarry C2.reverse 1=1 := hRows.2.1
  have hDr : exitCarry D2.reverse 0=1 := hRows.2.2.2.1
  have hEr : exitCarry E2.reverse 1=1 := hRows.2.2.2.2.2
  have hCW : C1=10::C2 := positive_head_word C1 10 (by decide) hTen
  have hDW : D1=2::D2 := positive_head_word D1 2 (by decide) hRows.2.2.1
  have hEW : E1=8::E2 := positive_head_word E1 8 (by decide) hRows.2.2.2.2.1
  have hC2 : bounded C2 := fun x hx => h.bounded53_following x
    (by rw [hCW]; exact List.mem_cons_of_mem 10 hx)
  have hD2 : bounded D2 := fun x hx => h.earlier.bounded55_following x
    (by rw [hDW]; exact List.mem_cons_of_mem 2 hx)
  have hE2 : bounded E2 := fun x hx => h.earlier.earlier.bounded57_following x
    (by rw [hEW]; exact List.mem_cons_of_mem 8 hx)
  have hCImage : aligned C1 1 1=2::aligned C2 1 1 := by
    rw [hCW,aligned_cons,hCr] <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hDImage : aligned D1 0 0=5::aligned D2 0 0 := by
    rw [hDW,aligned_cons,hDr] <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hEImage : aligned E1 1 1=18::aligned E2 0 1 := by
    rw [hEW,aligned_cons,hEr] <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hCI : bounded (aligned C2 1 1) := fun x hx => h.image53_following_bounded x
    (by rw [hCImage]; exact List.mem_cons_of_mem 2 hx)
  have hDI : bounded (aligned D2 0 0) := fun x hx => h.earlier.image55_following_bounded x
    (by rw [hDImage]; exact List.mem_cons_of_mem 5 hx)
  have hEI : bounded (aligned E2 0 1) := fun x hx => h.earlier.earlier.image57_following_bounded x
    (by rw [hEImage]; exact List.mem_cons_of_mem 18 hx)
  have hci := reverse_bit (aligned C2 1 1) 0 hCI (by decide)
  have hdi := reverse_bit (aligned D2 0 0) 0 hDI (by decide)
  have hei := reverse_bit (aligned E2 0 1) 1 hEI (by decide)
  have hCPort : exitCarry (aligned C1 1 1).reverse 0=0 := by
    rw [hCImage,List.reverse_cons,exit_append]
    change (2+exitCarry (aligned C2 1 1).reverse 0)/10=0
    omega
  have hDPort : exitCarry (aligned D1 0 0).reverse 0=0 := by
    rw [hDImage,List.reverse_cons,exit_append]
    change (5+exitCarry (aligned D2 0 0).reverse 0)/10=0
    omega
  have hEPort : exitCarry (aligned E1 1 1).reverse 1=1 := by
    rw [hEImage,List.reverse_cons,exit_append]
    change (18+exitCarry (aligned E2 0 1).reverse 1)/10=1
    omega
  have hCS : Terminal16State (C2++[10,13]) 8 :=
    terminal16_normal_step (C2++[10,13]) 2 10
      (by simpa only [hCW,List.cons_append] using h.state53_following)
      (by decide) (by decide)
  have hDS : Terminal16State (D2++[10]) 2 :=
    terminal16_normal_step (D2++[10]) 0 2
      (by simpa only [hDW,List.cons_append] using h.earlier.state55_following)
      (by decide) (by decide)
  have hES : Terminal16State (E2++[16,16]) 5 :=
    terminal16_normal_step (E2++[16,16]) 3 8
      (by simpa only [hEW,List.cons_append] using h.earlier.earlier.state57_following)
      (by decide) (by decide)
  have h54 : paddedScan (aligned C2 1 1) 0 0
      (2+exitCarry (aligned C2 1 1).reverse 0) 2=D2 := by
    have hh := h.residual54_following
    rw [hCPort,hCImage,padded_scan_cons,hDW] at hh
    have ht := (List.cons.inj hh).2
    have hm : (2+exitCarry (aligned C2 1 1).reverse 0)%10=
        2+exitCarry (aligned C2 1 1).reverse 0 := Nat.mod_eq_of_lt (by omega)
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hm] using ht
  have h56 : paddedScan (aligned D2 0 0) 0 0
      (5+exitCarry (aligned D2 0 0).reverse 0) 8=E2++[16] := by
    have hh := h.earlier.residual56_following
    rw [hDPort,hDImage,padded_scan_cons,hEW,List.cons_append] at hh
    have ht := (List.cons.inj hh).2
    have hm : (5+exitCarry (aligned D2 0 0).reverse 0)%10=
        5+exitCarry (aligned D2 0 0).reverse 0 := Nat.mod_eq_of_lt (by omega)
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hm] using ht
  have h58 : paddedScan (aligned E2 0 1) 1 1
      (8+exitCarry (aligned E2 0 1).reverse 1) 4=T++[10] := by
    have hh := h.earlier.earlier.residual58_following
    rw [hEPort,hEImage,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    have hm : (18+exitCarry (aligned E2 0 1).reverse 1)%10=
        8+exitCarry (aligned E2 0 1).reverse 1 := by omega
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hm] using ht
  have hPositive := h.earlier.earlier.earlier
  have hForward := hPositive.forward
  have hNineZ : exitCarry (9::Z).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,
      hForward.reverse63_following,Nat.reduceAdd,Nat.reduceDiv]
  have hRImage : aligned R 0 1=10::9::aligned Z 1 1 := by
    rw [hForward.word63_tail,aligned_cons,aligned_cons,hNineZ,
      hForward.reverse63_following] <;>
      simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hZI : bounded (aligned Z 1 1) := fun x hx => hForward.earlier.bounded63_image x
    (by rw [hRImage]; exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 9 hx))
  obtain ⟨hD9,hD3r,hD3I,hE15,hE3r,hT10,hUHead⟩ :=
    phase56_phase62_two_five_forces_ten D2 E2 T U Z
      hD2 hE2 hPositive.bounded59_following hPositive.bounded61_following
      hForward.bounded63_following hDI hEI
      hPositive.image59_following_bounded hPositive.image61_following_bounded hZI
      hDS hES hPositive.state59_following hDr hEr hPositive.reverse59_following
      hPositive.reverse61_following hForward.reverse63_following
      hForward.image63_following_positive h56 h58
      hPositive.residual60_following hPositive.residual62_following
  have hD9W : D2=9::D2.tail := positive_head_word D2 9 (by decide) hD9
  have hE15W : E2=15::E2.tail := positive_head_word E2 15 (by decide) hE15
  have hT10W : T=10::T.tail := positive_head_word T 10 (by decide) hT10
  have hD3S : Terminal16State (D2.tail++[10]) 7 :=
    terminal16_normal_step (D2.tail++[10]) 2 9
      (by simpa only [hD9W,List.cons_append] using hDS)
      (by decide) (by decide)
  have hEExcess : Terminal16State (15::(E2.tail++[16,16])) 5 := by
    simpa only [hE15W,List.cons_append] using hES
  have hT3S : Terminal16State (T.tail++[10,13]) 1 :=
    terminal16_normal_step (T.tail++[10,13]) 9 10
      (by simpa only [hT10W,List.cons_append] using hPositive.state59_following)
      (by decide) (by decide)
  have hDImage3 : aligned D2 0 0=9::aligned D2.tail 0 0 := by
    rw [hD9W,aligned_cons,hD3r] <;>
      simp only [List.tail_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hDPort3 : exitCarry (aligned D2 0 0).reverse 0=1 := by
    rw [hDImage3,List.reverse_cons,exit_append] <;>
      simp only [exitCarry,hD3I,Nat.reduceAdd,Nat.reduceDiv]
  have h56Third : paddedScan (aligned D2.tail 0 0) 0 0 0 8=E2.tail++[16] := by
    have hh := h56
    rw [hDPort3,hDImage3,padded_scan_cons,hE15W,List.cons_append] at hh
    have ht := (List.cons.inj hh).2
    simpa only [hD3I,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using ht
  have hEImage3 : aligned E2 0 1=10::aligned E2.tail 1 1 := by
    rw [hE15W,aligned_cons,hE3r] <;>
      simp only [List.tail_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hE3I : bounded (aligned E2.tail 1 1) := fun x hx => hEI x
    (by rw [hEImage3]; exact List.mem_cons_of_mem 10 hx)
  have hE3bit := reverse_bit (aligned E2.tail 1 1) 1 hE3I (by decide)
  have hEPort3 : exitCarry (aligned E2 0 1).reverse 1=1 := by
    rw [hEImage3,List.reverse_cons,exit_append]
    change (10+exitCarry (aligned E2.tail 1 1).reverse 1)/10=1
    omega
  have h58Third : paddedScan (aligned E2.tail 1 1) 1 1
      (exitCarry (aligned E2.tail 1 1).reverse 1) 4=T.tail++[10] := by
    have hh := h58
    rw [hEPort3,hEImage3,padded_scan_cons,hT10W,List.cons_append] at hh
    have ht := (List.cons.inj hh).2
    have hm : (10+exitCarry (aligned E2.tail 1 1).reverse 1)%10=
        exitCarry (aligned E2.tail 1 1).reverse 1 := by omega
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hm] using ht
  have hT3 : bounded T.tail := fun x hx => hPositive.bounded59_following x
    (by rw [hT10W]; exact List.mem_cons_of_mem 10 hx)
  have hT3bit := reverse_bit T.tail 1 hT3 (by decide)
  have hUW : U=(6+exitCarry T.tail.reverse 1)::U.tail :=
    positive_head_word U (6+exitCarry T.tail.reverse 1) (by omega) hUHead
  have hUS : Terminal16State (U.tail++[10]) (1+exitCarry T.tail.reverse 1) := by
    have hs := terminal16_normal_step (U.tail++[10]) 5
      (6+exitCarry T.tail.reverse 1)
      (by simpa only [hUW,List.cons_append] using hPositive.state61_following)
      (by omega) (by omega)
    have heq : 6+exitCarry T.tail.reverse 1-5=1+exitCarry T.tail.reverse 1 := by omega
    simpa only [heq] using hs
  have hTImage3 : aligned T 1 1=
      (1+exitCarry T.tail.reverse 1)::aligned T.tail 1 1 := by
    rw [hT10W,aligned_cons]
    have hm : (10+exitCarry T.tail.reverse 1)%10=exitCarry T.tail.reverse 1 := by omega
    simp only [List.tail_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hm]
  have hT3I : bounded (aligned T.tail 1 1) := fun x hx => hPositive.image59_following_bounded x
    (by rw [hTImage3]; exact List.mem_cons_of_mem _ hx)
  have hT3Ibit := reverse_bit (aligned T.tail 1 1) 0 hT3I (by decide)
  have hTPort3 : exitCarry (aligned T 1 1).reverse 0=0 := by
    rw [hTImage3,List.reverse_cons,exit_append]
    change (1+exitCarry T.tail.reverse 1+exitCarry (aligned T.tail 1 1).reverse 0)/10=0
    omega
  have h60Third : paddedScan (aligned T.tail 1 1) 0 0
      (1+exitCarry T.tail.reverse 1+exitCarry (aligned T.tail 1 1).reverse 0) 2=U.tail := by
    have hh := hPositive.residual60_following
    rw [hTPort3,hTImage3,padded_scan_cons,hUW] at hh
    have ht := (List.cons.inj hh).2
    have hq : (1+exitCarry T.tail.reverse 1+0)/10=0 := by omega
    have hm : (1+exitCarry T.tail.reverse 1+
        exitCarry (aligned T.tail 1 1).reverse 0)%10=
        1+exitCarry T.tail.reverse 1+exitCarry (aligned T.tail 1 1).reverse 0 := by omega
    simpa only [hq,hm] using ht
  have hCne : C2≠[] := by
    intro hn
    have hh := h54
    rw [hn] at hh
    change [4]=D2 at hh
    have hBad : (4:Nat)=9 := by
      simpa only [←hh,List.headD_cons] using hD9
    omega
  obtain ⟨c,C3,hC2W⟩ := List.exists_cons_of_ne_nil hCne
  have hC3 : bounded C3 := fun x hx => hC2 x
    (by rw [hC2W]; exact List.mem_cons_of_mem c hx)
  have hC3bit := reverse_bit C3 1 hC3 (by decide)
  have hc18 : c≤18 := hC2 c (by rw [hC2W]; exact List.mem_cons_self)
  have hCReverse : (c+exitCarry C3.reverse 1)/10=1 := by
    simpa only [hC2W,List.reverse_cons,exit_append,exitCarry] using hCr
  let gc := (c+1)%10+(c+exitCarry C3.reverse 1)%10
  let Gc := aligned C3 ((c+1)/10) 1
  have hC2Image : aligned C2 1 1=gc::Gc := by
    simp only [hC2W,aligned_cons,gc,Gc]
  have hGc : bounded Gc := fun x hx => hCI x
    (by rw [hC2Image]; exact List.mem_cons_of_mem gc hx)
  have hGcbit := reverse_bit Gc 0 hGc (by decide)
  have hC2Port : exitCarry (aligned C2 1 1).reverse 0=
      (gc+exitCarry Gc.reverse 0)/10 := by
    rw [hC2Image,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hCHead : gc%10+2+(gc+exitCarry Gc.reverse 0)/10=9 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h54
    change (paddedScan (aligned C2 1 1) 0 0
      (2+exitCarry (aligned C2 1 1).reverse 0) 2).headD 0=D2.headD 0 at hh
    rw [hC2Port,hC2Image,padded_scan_cons,hD9] at hh
    simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
  have hCrows := c_rows c (exitCarry C3.reverse 1)
    (exitCarry Gc.reverse 0) hc18 hC3bit hGcbit hCReverse
    (by simpa only [gc] using hCHead)
  have hCfollowing :
      (C2=13::C2.tail ∧ exitCarry C2.tail.reverse 1=0 ∧
        Terminal16State (C2.tail++[10,13]) 5 ∧
        paddedScan (aligned C2.tail 1 1) 0 0
          (7+exitCarry (aligned C2.tail 1 1).reverse 0) 2=D2.tail) ∨
      (C2=17::C2.tail ∧ exitCarry C2.tail.reverse 1=1 ∧
        Terminal16State (C2.tail++[10,13]) 9 ∧
        paddedScan (aligned C2.tail 1 1) 1 0
          (6+exitCarry (aligned C2.tail 1 1).reverse 0) 2=D2.tail) := by
    rcases hCrows with ⟨hc13,hr0⟩|⟨hc17,hr1⟩
    · have hW : C2=13::C2.tail := by
        simpa only [hC2W,List.tail_cons,hc13]
      have hr : exitCarry C2.tail.reverse 1=0 := by
        simpa only [hC2W,List.tail_cons] using hr0
      have hs : Terminal16State (C2.tail++[10,13]) 5 :=
        terminal16_normal_step (C2.tail++[10,13]) 8 13
          (by simpa only [hW,List.cons_append] using hCS)
          (by decide) (by decide)
      have hI : aligned C2 1 1=7::aligned C2.tail 1 1 := by
        rw [hW,aligned_cons,hr] <;>
          simp only [List.tail_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      have hIB : bounded (aligned C2.tail 1 1) := fun x hx => hCI x
        (by rw [hI]; exact List.mem_cons_of_mem 7 hx)
      have hb := reverse_bit (aligned C2.tail 1 1) 0 hIB (by decide)
      have hp : exitCarry (aligned C2 1 1).reverse 0=0 := by
        rw [hI,List.reverse_cons,exit_append]
        change (7+exitCarry (aligned C2.tail 1 1).reverse 0)/10=0
        omega
      have hm : (7+exitCarry (aligned C2.tail 1 1).reverse 0)%10=
          7+exitCarry (aligned C2.tail 1 1).reverse 0 := by omega
      have hCut : paddedScan (aligned C2.tail 1 1) 0 0
          (7+exitCarry (aligned C2.tail 1 1).reverse 0) 2=D2.tail := by
        have hh := h54
        rw [hp,hI,padded_scan_cons,hD9W] at hh
        have ht := (List.cons.inj hh).2
        simpa only [Nat.reduceAdd,Nat.reduceDiv,hm] using ht
      exact Or.inl ⟨hW,hr,hs,hCut⟩
    · have hW : C2=17::C2.tail := by
        simpa only [hC2W,List.tail_cons,hc17]
      have hr : exitCarry C2.tail.reverse 1=1 := by
        simpa only [hC2W,List.tail_cons] using hr1
      have hs : Terminal16State (C2.tail++[10,13]) 9 :=
        terminal16_normal_step (C2.tail++[10,13]) 8 17
          (by simpa only [hW,List.cons_append] using hCS)
          (by decide) (by decide)
      have hI : aligned C2 1 1=16::aligned C2.tail 1 1 := by
        rw [hW,aligned_cons,hr] <;>
          simp only [List.tail_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      have hIB : bounded (aligned C2.tail 1 1) := fun x hx => hCI x
        (by rw [hI]; exact List.mem_cons_of_mem 16 hx)
      have hb := reverse_bit (aligned C2.tail 1 1) 0 hIB (by decide)
      have hp : exitCarry (aligned C2 1 1).reverse 0=1 := by
        rw [hI,List.reverse_cons,exit_append]
        change (16+exitCarry (aligned C2.tail 1 1).reverse 0)/10=1
        omega
      have hm : (16+exitCarry (aligned C2.tail 1 1).reverse 0)%10=
          6+exitCarry (aligned C2.tail 1 1).reverse 0 := by omega
      have hCut : paddedScan (aligned C2.tail 1 1) 1 0
          (6+exitCarry (aligned C2.tail 1 1).reverse 0) 2=D2.tail := by
        have hh := h54
        rw [hp,hI,padded_scan_cons,hD9W] at hh
        have ht := (List.cons.inj hh).2
        simpa only [Nat.reduceAdd,Nat.reduceDiv,hm] using ht
      exact Or.inr ⟨hW,hr,hs,hCut⟩
  exact ⟨C2,D2,E2,{
    earlier := h
    word53_following := hCW
    word55_following := hDW
    word57_following := hEW
    canonical53_second := rfl
    canonical55_second := rfl
    canonical57_second := rfl
    bounded53_second := hC2
    bounded55_second := hD2
    bounded57_second := hE2
    image53_second_bounded := hCI
    image55_second_bounded := hDI
    image57_second_bounded := hEI
    reverse53_second := hCr
    reverse55_second := hDr
    reverse57_second := hEr
    state53_second := hCS
    state55_second := hDS
    state57_second := hES
    residual54_second := h54
    residual56_second := h56
    residual58_second := h58
    word55_third := hD9W
    reverse55_third := hD3r
    image55_third_positive := hD3I
    state55_third := hD3S
    word57_third := hE15W
    reverse57_third := hE3r
    state57_excess := hEExcess
    residual56_third := h56Third
    word59_third := hT10W
    state59_third := hT3S
    residual58_third := h58Third
    next_bit := hT3bit
    word61_third := hUW
    state61_third := hUS
    residual60_third := h60Third
    correlated53_third := hCfollowing }⟩

#print axioms c9_ten_following_full_reduction
end PhaseSixtyOneThirteenC9TenFullRows
end UniformCapLeftTailDynamics
