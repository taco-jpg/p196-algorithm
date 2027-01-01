import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Full60/62/64/66 coupling after the shared earlier tail has head11.
This retains complete maps and the literal terminal16 suffix.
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
namespace PhaseSixtySixtySixElevenNines

private theorem tail_bound (W : List Nat) (h : bounded W) : bounded W.tail := by
  cases W with
  | nil =>
    intro x hx
    change x∈([] : List Nat) at hx
    cases hx
  | cons x X =>
    intro y hy
    exact h y (List.mem_cons_of_mem x hy)

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem head_word (W : List Nat) (h : W≠[]) :
    W=W.headD 0::W.tail := by
  cases W with
  | nil => exact False.elim (h rfl)
  | cons x X => rfl

private theorem append_head (W S : List Nat) (h : W≠[]) :
    (W++S).headD 0=W.headD 0 := by
  cases W with
  | nil => exact False.elim (h rfl)
  | cons x X => simp only [List.cons_append,List.headD_cons]

private theorem reverse_eq (W : List Nat) (c : Nat) (h : W≠[]) :
    exitCarry W.reverse c=(W.headD 0+exitCarry W.tail.reverse c)/10 := by
  cases W with
  | nil => exact False.elim (h rfl)
  | cons x X =>
    simp only [List.headD_cons,List.tail_cons,List.reverse_cons,exit_append,exitCarry]

private theorem reverse_zero_head (W : List Nat) (c : Nat)
    (h : exitCarry W.reverse c=0) : W.headD 0≤9 := by
  cases W with
  | nil => simp only [List.headD_nil]; omega
  | cons x X =>
    have hh : (x+exitCarry X.reverse c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using h
    simp only [List.headD_cons]
    omega

private theorem image_tail_bound (W : List Nat) (a b : Nat)
    (hW : W≠[]) (hI : bounded (aligned W a b)) :
    bounded (aligned W.tail ((W.headD 0+a)/10) b) := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x X =>
    change bounded (aligned X ((x+a)/10) b)
    intro y hy
    exact hI y (by rw [aligned_cons]; exact List.mem_cons_of_mem _ hy)

private theorem image_reverse_eq (W : List Nat) (a b j : Nat) (hW : W≠[]) :
    exitCarry (aligned W a b).reverse j=
      ((W.headD 0+a)%10+(W.headD 0+exitCarry W.tail.reverse b)%10+
        exitCarry (aligned W.tail ((W.headD 0+a)/10) b).reverse j)/10 := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x X =>
    simp only [List.headD_cons,List.tail_cons,aligned_cons,
      List.reverse_cons,exit_append,exitCarry]

private theorem first_cell (W V : List Nat) (a b i j p t : Nat)
    (hW : W≠[])
    (h : paddedScan (aligned W a b) i j p t=V) :
    (((W.headD 0+a)%10+(W.headD 0+exitCarry W.tail.reverse b)%10)+i)%10+p=
      V.headD 0 := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x X =>
    have hh := congrArg (fun L : List Nat => L.headD 0) h
    simpa only [aligned_cons,padded_scan_cons,List.headD_cons,List.tail_cons] using hh

private theorem eleven_cell (s si u : Nat) (hs : s≤1) (hsi : si≤1)
    (h : ((11+1)%10+(11+s)%10)%10+5+
      (((11+1)%10+(11+s)%10+si)/10)=u) : u=8+s := by
  have hsC : s=0 ∨ s=1 := by omega
  have hiC : si=0 ∨ si=1 := by omega
  rcases hsC with rfl|rfl <;> rcases hiC with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at h ⊢ <;> omega

private theorem eight_nine_cells (u ur ui z : Nat)
    (hu : 8≤u ∧ u≤9) (hur : ur≤1) (hui : ui≤1)
    (hr : (u+ur)/10=0)
    (hc : ((u+1)%10+(u+ur)%10)%10+
      (((u+1)%10+(u+ur)%10+ui)/10)=z) : 8≤z ∧ z≤10 := by
  have huC : u=8 ∨ u=9 := by omega
  have hrC : ur=0 ∨ ur=1 := by omega
  have hiC : ui=0 ∨ ui=1 := by omega
  rcases huC with rfl|rfl <;> rcases hrC with rfl|rfl <;>
    rcases hiC with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr hc <;> constructor <;> omega

private theorem eight_forward_impossible (zr a ar ai b : Nat)
    (hzr : zr≤1) (har : ar≤1) (hai : ai≤1) (hb : b≤9)
    (hAr : (a+ar)/10=0)
    (h64 : (((8+1)%10+(8+zr)%10)+1)%10=a)
    (h66 : (a%10+(a+ar)%10)%10+3+
      ((a%10+(a+ar)%10+ai)/10)=b) : False := by
  have hzC : zr=0 ∨ zr=1 := by omega
  have haC : ar=0 ∨ ar=1 := by omega
  have hiC : ai=0 ∨ ai=1 := by omega
  rcases hzC with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at h64
  all_goals
    subst a
    rcases haC with rfl|rfl <;> rcases hiC with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hAr h66 <;> omega

private theorem peel_nine (W : List Nat)
    (hW : bounded W) (hI : bounded (aligned W 1 1))
    (hh : W.headD 0=9) (hr : exitCarry W.reverse 1=0)
    (hi : exitCarry (aligned W 1 1).reverse 1=1) :
    W=9::W.tail ∧ bounded W.tail ∧ bounded (aligned W.tail 1 1) ∧
    exitCarry W.tail.reverse 1=0 ∧ exitCarry (aligned W.tail 1 1).reverse 1=1 := by
  have hn : W≠[] := by
    intro he
    have hz : (0:Nat)=9 := by simpa only [he,List.headD_nil] using hh
    omega
  have hw : W=9::W.tail := by simpa only [hh] using head_word W hn
  have ht := tail_bound W hW
  have heq := reverse_eq W 1 hn
  rw [hh,hr] at heq
  have htr : exitCarry W.tail.reverse 1=0 := by omega
  have hti : bounded (aligned W.tail 1 1) := by
    simpa only [hh,Nat.reduceAdd,Nat.reduceDiv] using image_tail_bound W 1 1 hn hI
  have htb := reverse_bit (aligned W.tail 1 1) 1 hti (by decide)
  have heqi := image_reverse_eq W 1 1 1 hn
  rw [hh,htr,hi] at heqi
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at heqi
  have htip : exitCarry (aligned W.tail 1 1).reverse 1=1 := by omega
  exact ⟨hw,ht,hti,htr,htip⟩

theorem phase60_phase66_eleven_forces_nine
    (T U Z A B : List Nat)
    (hT : bounded T) (hU : bounded U) (hZ : bounded Z) (hA : bounded A)
    (hTI : bounded (aligned T 1 1)) (hUI : bounded (aligned U 1 0))
    (hZI : bounded (aligned Z 1 1)) (hAI : bounded (aligned A 0 1))
    (hT11 : T.headD 0=11)
    (hUr : exitCarry U.reverse 0=0) (hZr : exitCarry Z.reverse 1=0)
    (hAr : exitCarry A.reverse 1=0) (hBr : exitCarry B.reverse 0=0)
    (hZIpos : exitCarry (aligned Z 1 1).reverse 1=1)
    (hZS : Terminal16State (Z++[16,16]) 0)
    (h60 : paddedScan (aligned T 1 1) 0 0
      (5+exitCarry (aligned T 1 1).reverse 0) 2=U)
    (h62 : paddedScan (aligned U 1 0) 0 0
      (exitCarry (aligned U 1 0).reverse 0) 8=Z++[16])
    (h64 : paddedScan (aligned Z 1 1) 1 1 0 4=A++[10])
    (h66 : paddedScan (aligned A 0 1) 0 0
      (3+exitCarry (aligned A 0 1).reverse 0) 2=B++[4]) :
    Z=9::Z.tail ∧
    bounded Z.tail ∧ bounded (aligned Z.tail 1 1) ∧
    exitCarry Z.tail.reverse 1=0 ∧
    exitCarry (aligned Z.tail 1 1).reverse 1=1 ∧
    Terminal16State (Z.tail++[16,16]) 9 ∧
    (Z.tail.headD 0=8 ∨ Z.tail.headD 0=9) := by
  have hTne : T≠[] := by
    intro he
    have hz : (0:Nat)=11 := by simpa only [he,List.headD_nil] using hT11
    omega
  have hs := reverse_bit T.tail 1 (tail_bound T hT) (by decide)
  have hTIb := image_tail_bound T 1 1 hTne hTI
  have hsi := reverse_bit (aligned T.tail ((T.headD 0+1)/10) 1) 0 hTIb (by decide)
  have htPort := image_reverse_eq T 1 1 0 hTne
  have hc60 := first_cell T U 1 1 0 0
    (5+exitCarry (aligned T 1 1).reverse 0) 2 hTne h60
  rw [htPort] at hc60
  simp only [hT11,Nat.add_zero,Nat.add_assoc] at hc60
  have hUhead := eleven_cell (exitCarry T.tail.reverse 1)
    (exitCarry (aligned T.tail ((T.headD 0+1)/10) 1).reverse 0) (U.headD 0) hs hsi
    (by simpa only [hT11,Nat.reduceAdd,Nat.reduceDiv,Nat.add_assoc] using hc60)
  have hUrange : 8≤U.headD 0 ∧ U.headD 0≤9 := by constructor <;> omega
  have hUne : U≠[] := by
    intro he
    simp only [he,List.headD_nil] at hUrange
    omega
  have hur := reverse_bit U.tail 0 (tail_bound U hU) (by decide)
  have huib := image_tail_bound U 1 0 hUne hUI
  have hui := reverse_bit (aligned U.tail ((U.headD 0+1)/10) 0) 0 huib (by decide)
  have huRev := reverse_eq U 0 hUne
  rw [hUr] at huRev
  have huPort := image_reverse_eq U 1 0 0 hUne
  have hc62 := first_cell U (Z++[16]) 1 0 0 0
    (exitCarry (aligned U 1 0).reverse 0) 8 hUne h62
  rw [huPort] at hc62
  simp only [Nat.add_zero] at hc62
  have hzRange := eight_nine_cells (U.headD 0) (exitCarry U.tail.reverse 0)
    (exitCarry (aligned U.tail ((U.headD 0+1)/10) 0).reverse 0)
    ((Z++[16]).headD 0) hUrange hur hui huRev.symm hc62
  have hZne : Z≠[] := by
    intro he
    simp only [he,List.nil_append,List.headD_cons] at hzRange
    omega
  rw [append_head Z [16] hZne] at hzRange
  have hZsmall := reverse_zero_head Z 1 hZr
  have hZcases : Z.headD 0=8 ∨ Z.headD 0=9 := by omega
  have hc64 := first_cell Z (A++[10]) 1 1 1 1 0 4 hZne h64
  simp only [Nat.add_zero] at hc64
  have hAne : A≠[] := by
    intro he
    have hBound : (((Z.headD 0+1)%10+
        (Z.headD 0+exitCarry Z.tail.reverse 1)%10)+1)%10<10 := Nat.mod_lt _ (by decide)
    simp only [he,List.nil_append,List.headD_cons] at hc64
    omega
  rw [append_head A [10] hAne] at hc64
  have hZnine : Z.headD 0=9 := by
    rcases hZcases with hz8|hz9
    · exfalso
      have hzr := reverse_bit Z.tail 1 (tail_bound Z hZ) (by decide)
      have har := reverse_bit A.tail 1 (tail_bound A hA) (by decide)
      have haib := image_tail_bound A 0 1 hAne hAI
      have hai := reverse_bit (aligned A.tail ((A.headD 0+0)/10) 1) 0 haib (by decide)
      have haRev := reverse_eq A 1 hAne
      rw [hAr] at haRev
      have haPort := image_reverse_eq A 0 1 0 hAne
      have hc66 := first_cell A (B++[4]) 0 1 0 0
        (3+exitCarry (aligned A 0 1).reverse 0) 2 hAne h66
      rw [haPort] at hc66
      simp only [Nat.add_zero,Nat.add_assoc] at hc66
      have hBsmall : (B++[4]).headD 0≤9 := by
        cases B with
        | nil => decide
        | cons b Bs =>
          simpa only [List.cons_append,List.headD_cons] using
            reverse_zero_head (b::Bs) 0 hBr
      exact eight_forward_impossible (exitCarry Z.tail.reverse 1) (A.headD 0)
        (exitCarry A.tail.reverse 1)
        (exitCarry (aligned A.tail ((A.headD 0+0)/10) 1).reverse 0)
        ((B++[4]).headD 0) hzr har hai hBsmall haRev.symm
        (by simpa only [hz8] using hc64)
        (by simpa only [Nat.add_zero,Nat.add_assoc] using hc66)
    · exact hz9
  obtain ⟨hZw,hZt,hZti,hZtr,hZtip⟩ := peel_nine Z hZ hZI hZnine hZr hZIpos
  have hZtS : Terminal16State (Z.tail++[16,16]) 9 :=
    terminal16_normal_step (Z.tail++[16,16]) 0 9
      (by
        have hs := hZS
        rw [hZw] at hs
        simpa only [List.cons_append] using hs) (by decide) (by decide)
  have hZtne : Z.tail≠[] := by
    intro he
    have hz : (1:Nat)=0 := by
      simpa only [he,List.reverse_nil,exitCarry] using hZtr
    omega
  have hZtLower := (terminal16_head_bounds (Z.tail++[16,16]) 9 hZtS).1
  rw [List.append_assoc,append_head Z.tail ([16,16]++[16]) hZtne] at hZtLower
  have hZtSmall := reverse_zero_head Z.tail 1 hZtr
  have hZtCases : Z.tail.headD 0=8 ∨ Z.tail.headD 0=9 := by omega
  exact ⟨hZw,hZt,hZti,hZtr,hZtip,hZtS,hZtCases⟩

theorem state_nine_nine_tail (W : List Nat)
    (hW : bounded W) (hI : bounded (aligned W 1 1))
    (hHead : W.headD 0=9)
    (hR : exitCarry W.reverse 1=0)
    (hIP : exitCarry (aligned W 1 1).reverse 1=1)
    (hState : Terminal16State (W++[16,16]) 9) :
    W=9::W.tail ∧
    bounded W.tail ∧ bounded (aligned W.tail 1 1) ∧
    exitCarry W.tail.reverse 1=0 ∧
    exitCarry (aligned W.tail 1 1).reverse 1=1 ∧
    Terminal16State (W.tail++[16,16]) 0 := by
  obtain ⟨hw,ht,hti,htr,htip⟩ := peel_nine W hW hI hHead hR hIP
  have hs : Terminal16State (W.tail++[16,16]) 0 :=
    terminal16_normal_step (W.tail++[16,16]) 9 9
      (by
        have h := hState
        rw [hw] at h
        simpa only [List.cons_append] using h) (by decide) (by decide)
  exact ⟨hw,ht,hti,htr,htip,hs⟩

#print axioms phase60_phase66_eleven_forces_nine
#print axioms state_nine_nine_tail
end PhaseSixtySixtySixElevenNines
end UniformCapLeftTailDynamics
