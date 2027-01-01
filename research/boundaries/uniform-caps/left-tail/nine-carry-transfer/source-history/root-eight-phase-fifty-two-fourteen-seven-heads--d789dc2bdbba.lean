import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! Whole-map head refinement for the phase53 prefix14,7 branch.
The exact phase52/54/56/58 maps and both terminal exclusions are explicit.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyTwoFourteenSevenHeads

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem bit_cases (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem tail_bounded (W : List Nat) (hW : bounded W) : bounded W.tail := by
  cases W with
  | nil => exact hW
  | cons x W => exact fun y hy => hW y (List.mem_cons_of_mem x hy)

private theorem head_word (W : List Nat) (hW : W≠[]) :
    W=W.headD 0::W.tail := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x W => rfl

private theorem head_append (W V : List Nat) (hW : W≠[]) :
    (W++V).headD 0=W.headD 0 := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x W => rfl

private theorem reverse_head (W : List Nat) (c : Nat) (hW : W≠[]) :
    exitCarry W.reverse c=(W.headD 0+exitCarry W.tail.reverse c)/10 := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x W =>
    rw [List.reverse_cons,exit_append] <;> rfl

private theorem image_word (W : List Nat) (l h : Nat) (hW : W≠[]) :
    aligned W l h=
      ((W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10)::
        aligned W.tail ((W.headD 0+l)/10) h := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x W => exact aligned_cons x W l h

private theorem image_tail_bounded (W : List Nat) (l h : Nat)
    (hW : W≠[]) (hI : bounded (aligned W l h)) :
    bounded (aligned W.tail ((W.headD 0+l)/10) h) := by
  intro x hx
  apply hI x
  rw [image_word W l h hW]
  exact List.mem_cons_of_mem _ hx

private theorem reverse_zero_nonempty (W : List Nat)
    (h : exitCarry W.reverse 1=0) : W≠[] := by
  intro hn
  have hh : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using h
  exact (by decide : ¬((1:Nat)=0)) hh

private theorem scan_target_nonempty (G W : List Nat) (i j p t : Nat)
    (h : paddedScan G i j p t=W) : W≠[] := by
  intro hn
  have hh := congrArg List.length h
  simp only [padded_scan_length,hn,List.length_nil] at hh
  omega

private theorem flush_target_nonempty (W V : List Nat) (l h i j p t k : Nat)
    (hW : W≠[])
    (hm : paddedScan (aligned W l h) i j p t=V++[k]) : V≠[] := by
  intro hn
  have hh := congrArg List.length hm
  simp only [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
    hn,List.length_nil,List.length_append,List.length_cons,Nat.add_zero,Nat.zero_add] at hh
  have hz : W.length=0 := by omega
  exact hW (List.eq_nil_of_length_eq_zero hz)

private theorem state_head_lower (W V : List Nat) (b : Nat)
    (hW : W≠[]) (hs : Terminal16State (W++V) b) :
    b≤W.headD 0+1 := by
  have hh := (terminal16_head_bounds (W++V) b hs).1
  simpa only [List.append_assoc,head_append W (V++[16]) hW] using hh

private theorem padded_aligned_head (W V S : List Nat)
    (l h i j b t : Nat) (hW : W≠[]) (hV : V≠[])
    (hm : paddedScan (aligned W l h) i j
      (b+exitCarry (aligned W l h).reverse j) t=V++S) :
    (((W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10)+i)%10+
      (b+(((W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10)+
        exitCarry (aligned W.tail ((W.headD 0+l)/10) h).reverse j)/10)=V.headD 0 := by
  let g := (W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10
  let G := aligned W.tail ((W.headD 0+l)/10) h
  have hWord : aligned W l h=g::G := image_word W l h hW
  have hReverse : exitCarry (aligned W l h).reverse j=(g+exitCarry G.reverse j)/10 := by
    rw [hWord,List.reverse_cons,exit_append] <;> rfl
  have hCut := hm
  rw [hReverse,hWord,padded_scan_cons] at hCut
  have hh := congrArg (fun A : List Nat => A.headD 0) hCut
  simpa only [List.headD_cons,head_append V S hV,g,G] using hh

private theorem source_image_upper (x s : Nat) (hx : x≤18) (hs : s≤1)
    (hr : (x+s)/10=1) : x%10+(x+s)%10≤17 := by omega

private theorem zero_padding_head_bound (g q : Nat)
    (hg : g≤17) (hq : q≤1) (hr : (g+q)/10=1) :
    (g+1)%10≤8 := by omega

theorem positive_source_image_zero_padding_reverse_zero (W V : List Nat)
    (hW : bounded W) (hI : bounded (aligned W 0 1)) (hV : bounded V)
    (hSource : exitCarry W.reverse 1=1)
    (hImage : exitCarry (aligned W 0 1).reverse 0=1)
    (hm : paddedScan (aligned W 0 1) 1 0 0 2=V) :
    exitCarry V.reverse 0=0 := by
  have hWne : W≠[] := by
    intro hn
    have hh : (0:Nat)=1 := by simpa only [hn] using hImage
    exact (by decide : ¬((0:Nat)=1)) hh
  have hVne := scan_target_nonempty (aligned W 0 1) V 1 0 0 2 hm
  obtain ⟨x,X,hWord⟩ := List.exists_cons_of_ne_nil hWne
  obtain ⟨v,V1,hVWord⟩ := List.exists_cons_of_ne_nil hVne
  have hx : x≤18 := hW x (by rw [hWord]; exact List.mem_cons_self)
  have hX : bounded X := fun y hy => hW y (by rw [hWord]; exact List.mem_cons_of_mem x hy)
  have hV1 : bounded V1 := fun y hy => hV y (by rw [hVWord]; exact List.mem_cons_of_mem v hy)
  have hs := reverse_bit X 1 hX (by decide)
  have hv := reverse_bit V1 0 hV1 (by decide)
  have hr : (x+exitCarry X.reverse 1)/10=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry] using hSource
  let g := x%10+(x+exitCarry X.reverse 1)%10
  let G := aligned X (x/10) 1
  have hIWord : aligned W 0 1=g::G := by
    simp only [hWord,aligned_cons,Nat.add_zero,g,G]
  have hG : bounded G := fun y hy => hI y (by rw [hIWord]; exact List.mem_cons_of_mem g hy)
  have hq := reverse_bit G 0 hG (by decide)
  have hIr : (g+exitCarry G.reverse 0)/10=1 := by
    simpa only [hIWord,List.reverse_cons,exit_append,exitCarry] using hImage
  have hFirst : (g+1)%10=v := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hm
    simpa only [hIWord,padded_scan_cons,hVWord,List.headD_cons,Nat.add_zero] using hh
  have hSmall : v≤8 := hFirst ▸
    zero_padding_head_bound g (exitCarry G.reverse 0)
      (source_image_upper x (exitCarry X.reverse 1) hx hs hr) hq hIr
  have hZero : (v+exitCarry V1.reverse 0)/10=0 := by omega
  simpa only [hVWord,List.reverse_cons,exit_append,exitCarry] using hZero

private theorem lower_seven (y : Nat) (h : 8≤y+1) : 7≤y := by omega

private theorem positive_head_lower (x r : Nat) (hr : r≤1)
    (h : (x+r)/10=1) : 9≤x := by omega

private theorem phase52_first_rows (y s q c r : Nat)
    (hy : 7≤y) (hs : s≤1) (hq : q≤1) (hr : r≤1)
    (hSource : (y+s)/10=0) (hTarget : (c+r)/10=1)
    (hHead : ((y+1)%10+(y+s)%10)%10+
      (((y+1)%10+(y+s)%10+q)/10)=c) :
    (c=9 ∧ r=1) ∨ c=10 := by
  have hyCases : y=7 ∨ y=8 ∨ y=9 := by omega
  have hLower : 9≤c := by omega
  have hUpper : c≤10 := by
    rcases hyCases with rfl|rfl|rfl <;>
      rcases bit_cases s hs with rfl|rfl <;>
      rcases bit_cases q hq with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hHead hSource <;> omega
  by_cases hc : c=9
  · exact Or.inl ⟨hc,by omega⟩
  · exact Or.inr (by omega)

private theorem state_zero_ten_tail_zero (W : List Nat)
    (hW : bounded W) (hNe : W≠[]) (hHead : W.headD 0=10)
    (hState : Terminal16State (W++[10,13]) 0) :
    exitCarry W.tail.reverse 1=0 := by
  have hTail := tail_bounded W hW
  have hBit := reverse_bit W.tail 1 hTail (by decide)
  by_cases hZero : exitCarry W.tail.reverse 1=0
  · exact hZero
  · have hOne : exitCarry W.tail.reverse 1=1 := by
      exact (bit_cases _ hBit).resolve_left hZero
    have hWord : W=10::W.tail := by simpa only [hHead] using head_word W hNe
    have hPad : bounded (W.tail++[10,13]) := by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hTail x hx
      · rcases List.mem_cons.mp hx with hx|hx
        · subst x
          decide
        · have hx13 : x=13 := List.mem_singleton.mp hx
          subst x
          decide
    have hReverse : exitCarry (W.tail++[10,13]).reverse 1=1 := by
      rw [List.reverse_append,exit_append]
      simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,
        exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hOne
    have hTransport : Terminal16State ((10::W.tail)++[10,13]) 0 :=
      Eq.mp (congrArg (fun L : List Nat => Terminal16State (L++[10,13]) 0) hWord) hState
    have hStart : Terminal16State ((0+10)::(W.tail++[10,13])) 0 := by
      simpa only [List.cons_append,Nat.reduceAdd] using hTransport
    exact False.elim
      (terminal16_excess_reverse_impossible (W.tail++[10,13]) 0 hStart hPad hReverse)

private theorem first_nine (q d : Nat) (hq : q≤1)
    (h : (9+1)%10+(6+(9+q)/10)=d) : d=6+q := by omega

private theorem first_ten (q d : Nat) (hq : q≤1)
    (h : (0+1)%10+(6+(0+q)/10)=d) : d=7 := by omega

private theorem six_following_impossible (r k e s j t : Nat)
    (hr : r≤1) (hk : k≤1) (hs : s≤1) (hj : j≤1)
    (hE : (e+s)/10=1) (hT : 9≤t) (hNotNine : t≠9)
    (h56 : ((6%10+(6+r)%10)+1)%10+
      (4+((6%10+(6+r)%10)+k)/10)=e)
    (h58 : ((e%10+(e+s)%10)+1)%10+
      (8+((e%10+(e+s)%10)+j)/10)=t) : False := by
  rcases bit_cases r hr with rfl|rfl
  · have he : e=8 := by omega
    omega
  · have he : e=9 := by omega
    subst e
    have hsOne : s=1 := by omega
    subst s
    have ht : t=9 := by omega
    exact hNotNine ht

private theorem seven_following_rows (r k e s j t : Nat)
    (hr : r≤1) (hk : k≤1) (hs : s≤1) (hj : j≤1)
    (hNotNine : t≠9) (hNotTwelve : t≠12)
    (h56 : ((7%10+(7+r)%10)+1)%10+
      (4+((7%10+(7+r)%10)+k)/10)=e)
    (h58 : ((e%10+(e+s)%10)+1)%10+
      (8+((e%10+(e+s)%10)+j)/10)=t) :
    (r=0 ∧ e=10 ∧ s=1 ∧ t=10) ∨ (r=1 ∧ e=11 ∧ s=0 ∧ t=11) := by
  rcases bit_cases r hr with rfl|rfl
  · have he : e=10 := by omega
    rw [he] at h58 ⊢
    have hsOne : s=1 := by omega
    have ht : t=10 := by omega
    exact Or.inl ⟨rfl,rfl,hsOne,ht⟩
  · have he : e=11 := by omega
    rw [he] at h58 ⊢
    have hsZero : s=0 := by omega
    have ht : t=11 := by omega
    exact Or.inr ⟨rfl,rfl,hsZero,ht⟩

theorem phase52_seven_complete_head_rows (C D E Y T : List Nat)
    (hC : bounded C) (hCI : bounded (aligned C 0 1))
    (hD : bounded D) (hDI : bounded (aligned D 0 0))
    (hE : bounded E) (hEI : bounded (aligned E 0 1))
    (hY : bounded Y) (hYI : bounded (aligned Y 1 1))
    (hT : bounded T)
    (hCr : exitCarry C.reverse 1=1)
    (hDr : exitCarry D.reverse 0=0)
    (hEr : exitCarry E.reverse 1=1)
    (hYr : exitCarry Y.reverse 1=0)
    (hTr : exitCarry T.reverse 1=1)
    (hStateC : Terminal16State (C++[10,13]) 0)
    (hStateY : Terminal16State (Y++[16,16]) 8)
    (hNotNine : T.headD 0≠9) (hNotTwelve : T.headD 0≠12)
    (h52 : paddedScan (aligned Y 1 1) 0 1
      (exitCarry (aligned Y 1 1).reverse 1) 4=C++[10])
    (h54 : paddedScan (aligned C 0 1) 1 0
      (6+exitCarry (aligned C 0 1).reverse 0) 2=D)
    (h56 : paddedScan (aligned D 0 0) 1 0
      (4+exitCarry (aligned D 0 0).reverse 0) 8=E++[16])
    (h58 : paddedScan (aligned E 0 1) 1 1
      (8+exitCarry (aligned E 0 1).reverse 1) 4=T++[10]) :
    (C.headD 0=9 ∧ exitCarry C.tail.reverse 1=1 ∧
      D.headD 0=7 ∧ exitCarry D.tail.reverse 0=0 ∧
      E.headD 0=10 ∧ exitCarry E.tail.reverse 1=1 ∧ T.headD 0=10) ∨
    (C.headD 0=10 ∧ exitCarry C.tail.reverse 1=0 ∧
      D.headD 0=7 ∧ exitCarry D.tail.reverse 0=0 ∧
      E.headD 0=10 ∧ exitCarry E.tail.reverse 1=1 ∧ T.headD 0=10) ∨
    (C.headD 0=10 ∧ exitCarry C.tail.reverse 1=0 ∧
      D.headD 0=7 ∧ exitCarry D.tail.reverse 0=1 ∧
      E.headD 0=11 ∧ exitCarry E.tail.reverse 1=0 ∧ T.headD 0=11) := by
  have hYne := reverse_zero_nonempty Y hYr
  have hCne := flush_target_nonempty Y C 1 1 0 1
    (exitCarry (aligned Y 1 1).reverse 1) 4 10 hYne h52
  have hDne := scan_target_nonempty (aligned C 0 1) D 1 0
    (6+exitCarry (aligned C 0 1).reverse 0) 2 h54
  have hEne := flush_target_nonempty D E 0 0 1 0
    (4+exitCarry (aligned D 0 0).reverse 0) 8 16 hDne h56
  have hTne := flush_target_nonempty E T 0 1 1 1
    (8+exitCarry (aligned E 0 1).reverse 1) 4 10 hEne h58
  have hCt := tail_bounded C hC
  have hDt := tail_bounded D hD
  have hEt := tail_bounded E hE
  have hYt := tail_bounded Y hY
  have hTt := tail_bounded T hT
  have hCbit := reverse_bit C.tail 1 hCt (by decide)
  have hDbit := reverse_bit D.tail 0 hDt (by decide)
  have hEbit := reverse_bit E.tail 1 hEt (by decide)
  have hYbit := reverse_bit Y.tail 1 hYt (by decide)
  have hTbit := reverse_bit T.tail 1 hTt (by decide)
  have hCIt := image_tail_bounded C 0 1 hCne hCI
  have hDIt := image_tail_bounded D 0 0 hDne hDI
  have hEIt := image_tail_bounded E 0 1 hEne hEI
  have hYIt := image_tail_bounded Y 1 1 hYne hYI
  let qC := exitCarry (aligned C.tail ((C.headD 0+0)/10) 1).reverse 0
  let qD := exitCarry (aligned D.tail ((D.headD 0+0)/10) 0).reverse 0
  let qE := exitCarry (aligned E.tail ((E.headD 0+0)/10) 1).reverse 1
  let qY := exitCarry (aligned Y.tail ((Y.headD 0+1)/10) 1).reverse 1
  have hCq : qC≤1 := reverse_bit _ 0 hCIt (by decide)
  have hDq : qD≤1 := reverse_bit _ 0 hDIt (by decide)
  have hEq : qE≤1 := reverse_bit _ 1 hEIt (by decide)
  have hYq : qY≤1 := reverse_bit _ 1 hYIt (by decide)
  have hCReverse := (reverse_head C 1 hCne).symm.trans hCr
  have hDReverse := (reverse_head D 0 hDne).symm.trans hDr
  have hEReverse := (reverse_head E 1 hEne).symm.trans hEr
  have hYReverse := (reverse_head Y 1 hYne).symm.trans hYr
  have hTReverse := (reverse_head T 1 hTne).symm.trans hTr
  have hTLower := positive_head_lower (T.headD 0) _ hTbit hTReverse
  have hYLower := lower_seven (Y.headD 0) (state_head_lower Y [16,16] 8 hYne hStateY)

  have h52Cell : ((Y.headD 0+1)%10+(Y.headD 0+exitCarry Y.tail.reverse 1)%10)%10+
      (((Y.headD 0+1)%10+(Y.headD 0+exitCarry Y.tail.reverse 1)%10+qY)/10)=C.headD 0 := by
    simpa only [Nat.add_zero,Nat.zero_add] using
      padded_aligned_head Y C [10] 1 1 0 1 0 4 hYne hCne
        (by simpa only [Nat.zero_add] using h52)
  have h54Cell : ((C.headD 0%10+(C.headD 0+exitCarry C.tail.reverse 1)%10)+1)%10+
      (6+((C.headD 0%10+(C.headD 0+exitCarry C.tail.reverse 1)%10)+qC)/10)=D.headD 0 := by
    simpa only [Nat.add_zero] using
      padded_aligned_head C D [] 0 1 1 0 6 2 hCne hDne
        (by simpa only [List.append_nil] using h54)
  have h56Cell : ((D.headD 0%10+(D.headD 0+exitCarry D.tail.reverse 0)%10)+1)%10+
      (4+((D.headD 0%10+(D.headD 0+exitCarry D.tail.reverse 0)%10)+qD)/10)=E.headD 0 := by
    simpa only [Nat.add_zero] using
      padded_aligned_head D E [16] 0 0 1 0 4 8 hDne hEne h56
  have h58Cell : ((E.headD 0%10+(E.headD 0+exitCarry E.tail.reverse 1)%10)+1)%10+
      (8+((E.headD 0%10+(E.headD 0+exitCarry E.tail.reverse 1)%10)+qE)/10)=T.headD 0 := by
    simpa only [Nat.add_zero] using
      padded_aligned_head E T [10] 0 1 1 1 8 4 hEne hTne h58
  have hCChoice := phase52_first_rows (Y.headD 0) (exitCarry Y.tail.reverse 1) qY
    (C.headD 0) (exitCarry C.tail.reverse 1) hYLower hYbit hYq hCbit
      hYReverse hCReverse h52Cell
  rcases hCChoice with hNine|hTen
  · obtain ⟨hc,hcr⟩ := hNine
    have hFirst : D.headD 0=6+qC :=
      first_nine qC (D.headD 0) hCq
        (by simpa only [hc,hcr,Nat.reduceAdd,Nat.reduceMod] using h54Cell)
    rcases bit_cases qC hCq with hqZero|hqOne
    · have hd : D.headD 0=6 := by simpa only [hqZero,Nat.add_zero] using hFirst
      exact False.elim (six_following_impossible (exitCarry D.tail.reverse 0) qD
        (E.headD 0) (exitCarry E.tail.reverse 1) qE (T.headD 0)
        hDbit hDq hEbit hEq hEReverse hTLower hNotNine
        (by simpa only [hd] using h56Cell) h58Cell)
    · have hd : D.headD 0=7 := by simpa only [hqOne,Nat.reduceAdd] using hFirst
      have hTailImage : bounded (aligned C.tail 0 1) := by
        simpa only [hc,Nat.add_zero,Nat.reduceDiv] using hCIt
      have hTailImageOne : exitCarry (aligned C.tail 0 1).reverse 0=1 := by
        simpa only [qC,hc,Nat.add_zero,Nat.reduceDiv] using hqOne
      have hImageWord : aligned C 0 1=9::aligned C.tail 0 1 := by
        simpa only [hc,hcr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
          image_word C 0 1 hCne
      have hImageOne : exitCarry (aligned C 0 1).reverse 0=1 := by
        rw [hImageWord,List.reverse_cons,exit_append] <;>
          simp only [exitCarry,hTailImageOne,Nat.reduceAdd,Nat.reduceDiv]
      have hCut : paddedScan (aligned C.tail 0 1) 1 0 0 2=D.tail := by
        have hh := h54
        rw [hImageOne,hImageWord,padded_scan_cons,head_word D hDne] at hh
        simpa only [hTailImageOne,hd,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
          (List.cons.inj hh).2
      have hDZero := positive_source_image_zero_padding_reverse_zero C.tail D.tail
        hCt hTailImage hDt hcr hTailImageOne hCut
      have hRows := seven_following_rows (exitCarry D.tail.reverse 0) qD
        (E.headD 0) (exitCarry E.tail.reverse 1) qE (T.headD 0)
        hDbit hDq hEbit hEq hNotNine hNotTwelve
        (by simpa only [hd] using h56Cell) h58Cell
      rcases hRows with hLow|hHigh
      · exact Or.inl ⟨hc,hcr,hd,hLow.1,hLow.2.1,hLow.2.2.1,hLow.2.2.2⟩
      · exact False.elim ((by decide : ¬((0:Nat)=1)) (hDZero.symm.trans hHigh.1))

  · have hcr := state_zero_ten_tail_zero C hC hCne hTen hStateC
    have hd : D.headD 0=7 :=
      first_ten qC (D.headD 0) hCq
        (by simpa only [hTen,hcr,Nat.reduceAdd,Nat.reduceMod] using h54Cell)
    have hRows := seven_following_rows (exitCarry D.tail.reverse 0) qD
      (E.headD 0) (exitCarry E.tail.reverse 1) qE (T.headD 0)
      hDbit hDq hEbit hEq hNotNine hNotTwelve
      (by simpa only [hd] using h56Cell) h58Cell
    rcases hRows with hLow|hHigh
    · exact Or.inr (Or.inl ⟨hTen,hcr,hd,hLow.1,hLow.2.1,hLow.2.2.1,hLow.2.2.2⟩)
    · exact Or.inr (Or.inr ⟨hTen,hcr,hd,hHigh.1,hHigh.2.1,hHigh.2.2.1,hHigh.2.2.2⟩)

end PhaseFiftyTwoFourteenSevenHeads
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFiftyTwoFourteenSevenHeads.positive_source_image_zero_padding_reverse_zero
#print axioms UniformCapLeftTailDynamics.PhaseFiftyTwoFourteenSevenHeads.phase52_seven_complete_head_rows
