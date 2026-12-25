import P196.NeutralNineCap.EightBulkClosingOddThird
import P196.NeutralNineCap.EightBulkClosingPrefix

/-! Eliminate fourth6 before[5,1,4] using the true final two edges.
The saturated predecessor has an exact zero-pad prefix window; its exit0
contradicts the same middle prefix exit1 required by the closing suffix. -/
namespace NeutralNineCap.EightBulkClosingSixFive
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingClosingSmallOddInverse" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingOddThird
    `NeutralNineCap.EightBulkClosingOddThird.odd_small_inverse))

macro "existingClosingEvenZeroMiddle" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingOddThird
    `NeutralNineCap.EightBulkClosingOddThird.even_zero_middle_le))

/- The arithmetic blocks below have deliberately small local contexts.
No statement or physical-window premise is weakened. -/
private theorem isolated_binary_carry (x y : Nat)
    (hx : x≤18) (hy : y≤1) : (x+y)/10≤1 := by
  omega

private theorem isolated_last_two (c d r : Nat)
    (hc : c≤18) (hd : d≤18) (hr : r≤1)
    (hC : (d+r)%10+(c+(d+1)/10)%10=0)
    (hD : (d+r)/10+(d+1)%10=2) : d=10 ∧ r=0 ∧ c=9 := by
  rcases existingClosingTerminalTwo d r hd hr hD with h1|h10
  · have hm : (d+r)%10=1+r := by
      rw [h1]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  · have hlow : (d+r)%10=r := by omega
    have hhigh : (d+1)/10=1 := by omega
    have hcz : r+(c+1)%10=0 := by simpa only [hlow,hhigh] using hC
    omega

private theorem isolated_nine_carry_zero (q : Nat)
    (h : (9+q)/10=0) : q=0 := by
  omega

private theorem isolated_carry_zero_bound (b p : Nat)
    (h : (b+p)/10=0) : b≤9 := by
  omega

private theorem isolated_twelve_middle (b : Nat)
    (hb : b≤9) (h : 9+(b+1)%10=12) : b=2 := by
  omega

private theorem isolated_two_mod (p : Nat) (hp : p≤1) :
    (2+p)%10=2+p := by
  exact Nat.mod_eq_of_lt (by omega)

private theorem isolated_first_twelve (a l p : Nat)
    (ha : a≤18) (hl : l≤1) (hp : p≤1)
    (he : p=(a+l)/10) (h : 2+p+a%10=12) :
    a=9 ∧ l=1 ∧ p=1 := by
  by_cases ha10 : a<10
  · have hamod : a%10=a := Nat.mod_eq_of_lt ha10
    rw [hamod] at h
    have ha9 : a=9 := by omega
    have hp1 : p=1 := by omega
    have hL : 1=(9+l)/10 := by simpa only [ha9,hp1] using he
    have hl1 : l=1 := by omega
    exact ⟨ha9,hl1,hp1⟩
  · have hdiv : a/10=1 := by omega
    have hmod : a%10≤8 := by omega
    omega

private theorem isolated_six_pair (A m : Nat)
    (_hA : A≤18) (hm : m≤1) (hcarry : (A+m)/10=1)
    (hx : 6=(A+m)%10+(A+1)%10) : A=12 ∧ m=1 := by
  omega

private theorem twelve_preimage
    (a b c d l : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (h : evenTail [a,b,c,d] l 1 0=[12,12,0,2]) :
    a=9 ∧ b=2 ∧ c=9 ∧ d=10 ∧ l=1 := by
  let p := (a+l)/10
  let q := (b+p)/10
  let r := (c+q)/10
  have hp : p≤1 := isolated_binary_carry a l ha hl
  have hq : q≤1 := isolated_binary_carry b p hb hp
  have hr : r≤1 := isolated_binary_carry c q hc hq
  rw [even_four_formula] at h
  change
    [(b+p)%10+(a+(b+(c+(d+1)/10)/10)/10)%10,
     (c+q)%10+(b+(c+(d+1)/10)/10)%10,
     (d+r)%10+(c+(d+1)/10)%10,
     (d+r)/10+(d+1)%10]=[12,12,0,2] at h
  simp only [List.cons.injEq,and_true] at h
  obtain ⟨hA,hB,hC,hD⟩ := h
  obtain ⟨hd10,hr0,hc9⟩ := isolated_last_two c d r hc hd hr hC hD
  have hhigh : (d+1)/10=1 := by
    simp only [hd10,Nat.reduceAdd,Nat.reduceDiv]
  have hqeq : (9+q)/10=0 := by
    simpa only [hc9] using (show (c+q)/10=0 from hr0)
  have hq0 : q=0 := isolated_nine_carry_zero q hqeq
  have hB' : 9+(b+1)%10=12 := by
    simpa only [hc9,hq0,hhigh,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hB
  have hb9 : b≤9 := isolated_carry_zero_bound b p hq0
  have hb2 : b=2 := isolated_twelve_middle b hb9 hB'
  have hbp : (2+p)%10=2+p := isolated_two_mod p hp
  have hA' : 2+p+a%10=12 := by
    simpa only [hc9,hhigh,hb2,Nat.reduceAdd,Nat.reduceDiv,
      Nat.add_zero,hbp] using hA
  obtain ⟨ha9,hl1,_⟩ := isolated_first_twelve a l p ha hl hp rfl hA'
  exact ⟨ha9,hb2,hc9,hd10,hl1⟩

private theorem six_five_saturation
    (a b c d l A B C m : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,B,C,2])
    (ho : oddTail [A,B,C] m 2=[6,5,1,4]) :
    a=9 ∧ b=2 ∧ c=9 ∧ d=10 ∧ l=1 ∧ A=12 ∧ B=12 ∧ C=0 ∧ m=1 := by
  obtain ⟨hC0,hBj,hcarry,hx⟩ :=
    existingClosingSmallOddInverse A B C m 6 2 hA hB hC hm (by decide) ho
  have hB12 : B=12 := hBj
  obtain ⟨hA12,hm1⟩ := isolated_six_pair A m hA hm hcarry hx
  obtain ⟨ha9,hb2,hc9,hd10,hl1⟩ :=
    twelve_preimage a b c d l ha hb hc hd hl
      (by simpa only [hA12,hB12,hC0] using he)
  exact ⟨ha9,hb2,hc9,hd10,hl1,hA12,hB12,hC0,hm1⟩

private theorem saturated_prefix_window (P : List Nat) (J : Nat)
    (hP : exitCarry P 1=1) :
    window (P++[9,2,9,10]) 1 1 [exitCarry (P++[9,2,9,10]) 1] [J] [] =
      window P 1 0 [0] [J] []++[12,12,0,2] := by
  have hlo : digits (P++[9,2,9,10]) 1=digits P 1++[0,3,9,0] := by
    simp [digits_append,hP,digits]
  have hhi : (digits (P++[9,2,9,10]).reverse 1).reverse=
      (digits P.reverse 0).reverse++[9,3,0,1] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  have hex : exitCarry (P++[9,2,9,10]) 1=1 := by
    simp [exit_append,hP,exitCarry]
  unfold window
  rw [hlo,hhi,hex]
  simp only [List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits P 1++[0]) (l₂ := [J]++(digits P.reverse 0).reverse)
    (l₁' := [3,9,0,1]) (l₂' := [9,3,0,1]) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd] using hz

/-- The same middle-prefix carry is forced both1 and0. The zero pad
and decimal left high pad are retained in the complete raw windows. -/
theorem closing_windows_six_five_impossible
    (X Y Z P0 : List Nat) (J crop : Nat)
    (hXb : bounded X) (hYb : bounded Y) (hJ : J≤9) (hlen : 4≤X.length)
    (he : window X 1 1 [exitCarry X 1] [J] []=Y++[2])
    (ho : window Y 0 0 [2+exitCarry Y 0] [] [2]=[crop]++Z)
    (hz : Z=P0++[6,5,1,4]) : False := by
  obtain ⟨P,W,a,b,c,d,A,B,C,hX,hY,heT,hoT⟩ :=
    existingClosingSuffixPair X Y Z P0 1 0 J crop 6 5 1 hlen he ho hz
  have ha : a≤18 := hXb a (by rw [hX]; simp)
  have hb : b≤18 := hXb b (by rw [hX]; simp)
  have hc : c≤18 := hXb c (by rw [hX]; simp)
  have hd : d≤18 := hXb d (by rw [hX]; simp)
  have hA : A≤18 := hYb A (by rw [hY]; simp)
  have hB : B≤18 := hYb B (by rw [hY]; simp)
  have hC : C≤18 := hYb C (by rw [hY]; simp)
  have hPb : bounded P := fun t ht => hXb t (by
    rw [hX]
    exact List.mem_append_left _ ht)
  have hWb : bounded W := fun t ht => hYb t (by
    rw [hY]
    exact List.mem_append_left _ ht)
  have hP : exitCarry P 1≤1 := exit_bound P 1 (by decide) hPb
  have hW : exitCarry W 0≤1 := exit_bound W 0 (by decide) hWb
  obtain ⟨ha9,hb2,hc9,hd10,hP1,hA12,hB12,hC0,hW1⟩ :=
    six_five_saturation a b c d (exitCarry P 1) A B C (exitCarry W 0)
      ha hb hc hd hP hA hB hC hW heT hoT
  have hXs : X=P++[9,2,9,10] := by
    simpa only [ha9,hb2,hc9,hd10] using hX
  have hYs : Y=W++[12,12,0] := by
    simpa only [hA12,hB12,hC0] using hY
  have hpw : window P 1 0 [0] [J] []=W := by
    have hh : window P 1 0 [0] [J] []++[12,12,0,2]=W++[12,12,0,2] := by
      calc
        window P 1 0 [0] [J] []++[12,12,0,2] =
            window (P++[9,2,9,10]) 1 1
              [exitCarry (P++[9,2,9,10]) 1] [J] [] :=
          (saturated_prefix_window P J hP1).symm
        _=Y++[2] := by simpa only [hXs] using he
        _=W++[12,12,0,2] := by
          simp only [hYs,List.append_assoc,List.cons_append,List.nil_append]
    exact List.append_cancel_right hh
  have hwbound : bounded (window P 1 0 [0] [J] []) := by
    rw [hpw]
    exact hWb
  have hzero := EightBulkClosingPrefix.one_prefix_zero_window_exit_zero
    P J hPb hP1 hJ hwbound
  rw [hpw] at hzero
  exact Nat.noConfusion (hW1.symm.trans hzero)

/-- The genuine final pair of the same positive304*k return excludes
full root[6,5,1,4], without a width restriction. -/
theorem returning_full_not_six_five_one_four_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[6,5,1,4]) : False := by
  obtain ⟨hX,hY,hlen,he,ho⟩ := existingClosingActualWindows k R hk h
  exact closing_windows_six_five_impossible
    (word (304*k-2)++R (304*k-2)) (word (304*k-1)++R (304*k-1))
    (word 0++R 0) P (highA 302) 9 hX hY (by decide) hlen he ho hroot

theorem returning_cap_not_six_five_one_four_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[6,5,1,4]) : False := by
  apply returning_full_not_six_five_one_four_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms closing_windows_six_five_impossible
#print axioms returning_full_not_six_five_one_four_tail
#print axioms returning_cap_not_six_five_one_four_tail
end NeutralNineCap.EightBulkClosingSixFive
