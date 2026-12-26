import Lean.PrivateName
import P196.NeutralNineCap.EightBulkEighteenTwelvePredecessors
import P196.NeutralNineCap.EightBulkClosingPrefix

/-! The original [5,18,12,1,4] suffix fixes the same final prefix twice.
Its odd closing image requires exit1, while its exact even zero-pad
prefix has exit0 by the existing reflected-prefix theorem. -/
namespace NeutralNineCap.EightBulkFiveEighteenTwelveExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingFiveEighteenEvenImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkEighteenTwelvePredecessors
    `NeutralNineCap.EightBulkEighteenTwelvePredecessors.extended_even_image))

macro "existingFiveEighteenMiddleBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkEighteenTwelvePredecessors
    `NeutralNineCap.EightBulkEighteenTwelvePredecessors.extended_middle_bound))

macro "existingFiveEighteenOddImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkEighteenTwelvePredecessors
    `NeutralNineCap.EightBulkEighteenTwelvePredecessors.extended_odd_image))

private theorem middle_five_selection (D n : Nat)
    (hD : D≤12) (hn : n≤1) (hcarry : (D+n)/10=1)
    (hs : 5=(D+n)%10+D%10) : D=12 ∧ n=1 := by
  have hlo : 9≤D := by omega
  by_cases h9 : D=9
  · have hn1 : n=1 := by omega
    have hv : (D+n)%10+D%10=9 := by
      rw [h9,hn1]
      rfl
    omega
  · have hm : D%10=D-10 := by omega
    have hmn : (D+n)%10=D+n-10 := by omega
    omega

private theorem source_twelve_selection (a z l : Nat)
    (ha : a=2 ∨ a=11) (hz : z≤18) (hl : l≤1)
    (he : 12=(a+(z+l)/10)%10+(z+a/10)%10) :
    a=2 ∧ z=9 ∧ l=1 := by
  have hq : (z+l)/10≤1 := by omega
  rcases ha with rfl|rfl
  · have hm : (2+(z+l)/10)%10=2+(z+l)/10 :=
      Nat.mod_eq_of_lt (by omega)
    have hr : z%10<10 := Nat.mod_lt _ (by decide)
    simp only [Nat.reduceDiv,Nat.add_zero,hm] at he
    have hq1 : (z+l)/10=1 := by omega
    have hzmod : z%10=9 := by omega
    have hz9 : z=9 := by omega
    exact ⟨rfl,hz9,by omega⟩
  · have hm : (11+(z+l)/10)%10=1+(z+l)/10 := by omega
    have hr : (z+1)%10<10 := Nat.mod_lt _ (by decide)
    simp only [Nat.reduceDiv,hm] at he
    omega

/-- The witness from the existing Bridge split, with its actual prefix
window retained explicitly. The zipWith proof is the same split identity. -/
private theorem even_window_exact_prefix (P A : List Nat) (a l h k j : Nat) :
    window (P++a::A) l h [k+exitCarry (P++a::A) l] [j] []=
      window P l (exitCarry (a::A).reverse h)
        [(a+exitCarry P l)%10] [j] []++
      evenTail (a::A) (exitCarry P l) h k := by
  let W := List.zipWith (· + ·)
    (digits P l ++ [(a+exitCarry P l)%10])
    ([j] ++ (digits P.reverse (exitCarry (a::A).reverse h)).reverse)
  have he : window (P++a::A) l h [k+exitCarry (P++a::A) l] [j] []=
      W++evenTail (a::A) (exitCarry P l) h k := by
    unfold window evenTail
    rw [digits_append, List.reverse_append, digits_append, List.reverse_append,
      exit_append]
    simp only [digits, List.drop_succ_cons, List.drop_zero, List.append_nil]
    have hz := List.zipWith_append (f := fun x y : Nat => x+y)
      (l₁ := digits P l ++ [(a+exitCarry P l)%10])
      (l₂ := [j] ++ (digits P.reverse (exitCarry (a::A).reverse h)).reverse)
      (l₁' := digits A ((a+exitCarry P l)/10) ++ [k+exitCarry (a::A) (exitCarry P l)])
      (l₂' := (digits (a::A).reverse h).reverse) (by simp [digits_length])
    simpa only [W, List.append_assoc, List.cons_append, List.nil_append] using hz
  simpa only [W,window,List.append_nil] using he

theorem returning_full_not_five_eighteen_twelve
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat)
    (hroot : word 0++R 0=P0++[5,18,12,1,4]) : False := by
  obtain ⟨hXb,hYb,_,he,ho⟩ := thirdTenClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  obtain ⟨P,W,a,hX,hY,haopts,hW1⟩ :=
    EightBulkEighteenTwelveClosing.returning_full_eighteen_twelve_closing_profile
      k R hk h (P0++[5]) (by
        simpa only [List.append_assoc,List.singleton_append] using hroot)
  change X=P++[a,6,9,10] at hX
  change Y=W++[8,16,0] at hY
  have hw : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
    have hm : (304*k-2)%304=302 := by omega
    simp only [word,shift,phase,hm] <;> rfl
  have hlen8 : 8≤X.length := by
    dsimp only [X]
    rw [hw]
    simp
  have hPb : bounded P := by
    intro t ht
    apply hXb t
    change t∈X
    rw [hX]
    exact List.mem_append_left _ ht
  have hPn : P≠[] := by
    intro hz
    have hh := congrArg List.length hX
    simp only [hz,List.nil_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨Q,z,hP⟩ : ∃ Q z, P=Q++[z] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,z,hP⟩
    · exact False.elim (hPn hz)
    · exact ⟨Q,z,by simpa only [List.concat_eq_append] using hP⟩
  have hQb : bounded Q := by
    intro t ht
    apply hPb t
    rw [hP]
    exact List.mem_append_left _ ht
  have hz : z≤18 := hPb z (by rw [hP]; simp)
  let l := exitCarry Q 1
  have hl : l≤1 := exit_bound Q 1 (by decide) hQb
  have hX5 : X=Q++[z,a,6,9,10] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hX
  let D := (a+(z+l)/10)%10+(z+a/10)%10
  have hD : D≤12 := existingFiveEighteenMiddleBound a z l D haopts hz hl rfl
  let V := window Q 1 (exitCarry [z,a,6,9,10].reverse 1)
    [(z+exitCarry Q 1)%10] [highA 302] []
  have hwE := even_window_exact_prefix Q [a,6,9,10] z 1 1 0 (highA 302)
  have hY4 : Y=V++[D,8,16,0] := by
    have hh := hwE.symm.trans (by simpa only [hX5,Nat.zero_add] using he)
    change V++evenTail [z,a,6,9,10] l 1 0=Y++[2] at hh
    rw [existingFiveEighteenEvenImage z a l hz hl haopts] at hh
    have hh' : (V++[D,8,16,0])++[2]=Y++[2] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hWV : W=V++[D] := by
    have hh : W++[8,16,0]=(V++[D])++[8,16,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hY.symm.trans hY4
    exact List.append_cancel_right hh
  have hVb : bounded V := by
    intro t ht
    apply hYb t
    change t∈Y
    rw [hY4]
    exact List.mem_append_left _ ht
  let n := exitCarry V 0
  have hn : n≤1 := exit_bound V 0 (by decide) hVb
  have hcarry : (D+n)/10=1 := by
    rw [hWV,exit_append] at hW1
    exact hW1
  obtain ⟨U,hwO⟩ := odd_window_split V [D,8,16,0] 0 2
  have hraw : U++[(D+n)%10+D%10,18,12,1,4]=[9]++(word 0++R 0) := by
    have hh := hwO.symm.trans (by simpa only [hY4] using ho)
    change U++oddTail [D,8,16,0] n 2=[9]++(word 0++R 0) at hh
    rw [existingFiveEighteenOddImage D n hcarry] at hh
    exact hh
  have hs : 5=(D+n)%10+D%10 := by
    have hh : (U++[(D+n)%10+D%10])++[18,12,1,4]=
        (([9]++P0)++[5])++[18,12,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw
    have hp := List.append_cancel_right hh
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hp
    simpa only [List.getLastD_concat] using hlast.symm
  obtain ⟨hD12,hn1⟩ := middle_five_selection D n hD hn hcarry hs
  have hDformula : 12=(a+(z+l)/10)%10+(z+a/10)%10 := by
    simpa only [D] using hD12.symm
  obtain ⟨ha2,hz9,hl1⟩ := source_twelve_selection a z l haopts hz hl hDformula
  have hQone : exitCarry Q 1=1 := hl1
  have hhigh : exitCarry [z,a,6,9,10].reverse 1=0 := by
    simp only [ha2,hz9]
    rfl
  have hpad : (z+exitCarry Q 1)%10=0 := by
    rw [hz9,hQone]
    rfl
  have hVexact : V=window Q 1 0 [0] [highA 302] [] := by
    dsimp only [V]
    rw [hhigh,hpad]
  have hzero := EightBulkClosingPrefix.one_prefix_zero_window_exit_zero
    Q (highA 302) hQb hQone (by decide) (by
      rw [←hVexact]
      exact hVb)
  have hn0 : n=0 := by
    change exitCarry V 0=0
    rw [hVexact]
    exact hzero
  exact Nat.zero_ne_one (hn0.symm.trans hn1)

theorem returning_cap_not_five_eighteen_twelve
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : R 0=P0++[5,18,12,1,4]) : False := by
  apply returning_full_not_five_eighteen_twelve k R hk h (word 0++P0)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_not_five_eighteen_twelve
#print axioms returning_cap_not_five_eighteen_twelve
end NeutralNineCap.EightBulkFiveEighteenTwelveExclusion
