import Lean.PrivateName
import P196.NeutralNineCap.EightBulkClosingSixFive
import P196.NeutralNineCap.EightBulkFiveFivePredecessors

/-! The two genuine closing rows of the general [5,5,1,4] root.
The exact middle prefix has exit0, in contrast with the excluded
[6,5,1,4] root. Its zero-pad image and final aligned image are retained.
The extended profile refers to the same positive304*k return. -/
namespace NeutralNineCap.EightBulkFiveFiveClosing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingFiveFiveClosingTwelvePreimage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingSixFive
    `NeutralNineCap.EightBulkClosingSixFive.twelve_preimage))
macro "existingFiveFiveClosingPrefixWindow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingSixFive
    `NeutralNineCap.EightBulkClosingSixFive.saturated_prefix_window))

/-- Both prefixes are extracted from the original final two rows. -/
def ClosingProfile (k : Nat) (R : Nat → List Nat) (P0 : List Nat) : Prop :=
  ∃ Q W : List Nat,
    word (304*k-2)++R (304*k-2)=Q++[9,2,9,10] ∧
    exitCarry Q 1=1 ∧
    word (304*k-1)++R (304*k-1)=W++[12,12,0] ∧
    exitCarry W 0=0 ∧
    W=window Q 1 0 [0] [highA 302] [] ∧
    aligned W 0 1=[9]++P0

private theorem five_pair (A m : Nat)
    (_hA : A≤18) (hm : m≤1) (hcarry : (A+m)/10=1)
    (hx : 5=(A+m)%10+(A+1)%10) : A=12 ∧ m=0 := by
  have hA9 : 9≤A := by omega
  by_cases h9 : A=9
  · have hm1 : m=1 := by omega
    have he : (A+m)%10+(A+1)%10=0 := by
      simp only [h9,hm1,Nat.reduceAdd,Nat.reduceMod]
    omega
  · have hlo : 10≤A := by omega
    have hmod : (A+m)%10=A+m-10 := by omega
    have hmod1 : (A+1)%10=A-9 := by omega
    omega

private theorem closing_scalar
    (a b c d l A B C m : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,B,C,2])
    (ho : oddTail [A,B,C] m 2=[5,5,1,4]) :
    a=9 ∧ b=2 ∧ c=9 ∧ d=10 ∧ l=1 ∧
      A=12 ∧ B=12 ∧ C=0 ∧ m=0 := by
  obtain ⟨hC0,hBj,hcarry,hx⟩ :=
    existingClosingSmallOddInverse A B C m 5 2 hA hB hC hm (by decide) ho
  have hB12 : B=12 := hBj
  obtain ⟨hA12,hm0⟩ := five_pair A m hA hm hcarry hx
  obtain ⟨ha9,hb2,hc9,hd10,hl1⟩ :=
    existingFiveFiveClosingTwelvePreimage a b c d l ha hb hc hd hl
      (by simpa only [hA12,hB12,hC0] using he)
  exact ⟨ha9,hb2,hc9,hd10,hl1,hA12,hB12,hC0,hm0⟩

private theorem closing_odd_image (W : List Nat) (hw : exitCarry W 0=0) :
    window (W++[12,12,0]) 0 0
      [2+exitCarry (W++[12,12,0]) 0] [] [2] =
      aligned W 0 1++[5,5,1,4] := by
  rw [odd_window,aligned_append,exit_append]
  simp [hw,NeutralRunInverse.aligned,digits,exitCarry,List.append_assoc]

private theorem closing_windows_profile
    (X Y Z P0 : List Nat) (J crop : Nat)
    (hXb : bounded X) (hYb : bounded Y) (hlen : 4≤X.length)
    (he : window X 1 1 [exitCarry X 1] [J] []=Y++[2])
    (ho : window Y 0 0 [2+exitCarry Y 0] [] [2]=[crop]++Z)
    (hz : Z=P0++[5,5,1,4]) :
    ∃ Q W : List Nat,
      X=Q++[9,2,9,10] ∧ exitCarry Q 1=1 ∧
      Y=W++[12,12,0] ∧ exitCarry W 0=0 ∧
      W=window Q 1 0 [0] [J] [] ∧ aligned W 0 1=[crop]++P0 := by
  obtain ⟨Q,W,a,b,c,d,A,B,C,hX,hY,heT,hoT⟩ :=
    existingClosingSuffixPair X Y Z P0 1 0 J crop 5 5 1 hlen he ho hz
  have ha : a≤18 := hXb a (by rw [hX]; simp)
  have hb : b≤18 := hXb b (by rw [hX]; simp)
  have hc : c≤18 := hXb c (by rw [hX]; simp)
  have hd : d≤18 := hXb d (by rw [hX]; simp)
  have hA : A≤18 := hYb A (by rw [hY]; simp)
  have hB : B≤18 := hYb B (by rw [hY]; simp)
  have hC : C≤18 := hYb C (by rw [hY]; simp)
  have hQb : bounded Q := fun t ht => hXb t (by
    rw [hX]
    exact List.mem_append_left _ ht)
  have hWb : bounded W := fun t ht => hYb t (by
    rw [hY]
    exact List.mem_append_left _ ht)
  have hQ : exitCarry Q 1≤1 := exit_bound Q 1 (by decide) hQb
  have hW : exitCarry W 0≤1 := exit_bound W 0 (by decide) hWb
  obtain ⟨ha9,hb2,hc9,hd10,hQ1,hA12,hB12,hC0,hW0⟩ :=
    closing_scalar a b c d (exitCarry Q 1) A B C (exitCarry W 0)
      ha hb hc hd hQ hA hB hC hW heT hoT
  have hXs : X=Q++[9,2,9,10] := by
    simpa only [ha9,hb2,hc9,hd10] using hX
  have hYs : Y=W++[12,12,0] := by
    simpa only [hA12,hB12,hC0] using hY
  have hprefix : window Q 1 0 [0] [J] []=W := by
    have hh : window Q 1 0 [0] [J] []++[12,12,0,2]=W++[12,12,0,2] := by
      calc
        window Q 1 0 [0] [J] []++[12,12,0,2] =
            window (Q++[9,2,9,10]) 1 1
              [exitCarry (Q++[9,2,9,10]) 1] [J] [] :=
          (existingFiveFiveClosingPrefixWindow Q J hQ1).symm
        _=Y++[2] := by simpa only [hXs] using he
        _=W++[12,12,0,2] := by
          simp only [hYs,List.append_assoc,List.cons_append,List.nil_append]
    exact List.append_cancel_right hh
  have hlast : aligned W 0 1=[crop]++P0 := by
    have hh : aligned W 0 1++[5,5,1,4]=([crop]++P0)++[5,5,1,4] := by
      calc
        aligned W 0 1++[5,5,1,4] =
            window (W++[12,12,0]) 0 0
              [2+exitCarry (W++[12,12,0]) 0] [] [2] :=
          (closing_odd_image W hW0).symm
        _=[crop]++Z := by simpa only [hYs] using ho
        _=([crop]++P0)++[5,5,1,4] := by
          simp only [hz,List.append_assoc]
    exact List.append_cancel_right hh
  exact ⟨Q,W,hXs,hQ1,hYs,hW0,hprefix.symm,hlast⟩

/-- The rows at304*k-2 and304*k-1 retain their exact original indices.
The final crop identifies the aligned image with the actual root prefix. -/
theorem returning_full_five_five_closing
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[5,5,1,4]) :
    ClosingProfile k R P0 := by
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  obtain ⟨hXb,hYb,hlen,he,ho⟩ := existingClosingActualWindows k R hk h
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  exact closing_windows_profile X Y (word 0++R 0) P0 (highA 302) 9
    hXb hYb hlen he ho hroot

theorem returning_cap_five_five_closing
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : R 0=P0++[5,5,1,4]) :
    ClosingProfile k R (word 0++P0) := by
  apply returning_full_five_five_closing k R hk h (word 0++P0)
  simp only [hroot,List.append_assoc]

/-- The closing source cell immediately before9,2,9,10 is correlated
with the original predecessor z and the actual middle-prefix carry. -/
def ClosingOptions (z a q n : Nat) : Prop :=
  (z=5 ∧ a=12 ∧ n=0) ∨
  (z=6 ∧ a=12 ∧ n=1) ∨
  (z=7 ∧ a=13 ∧ n=0) ∨
  (z=9 ∧ a=9 ∧ q=1 ∧ n=0) ∨
  (z=9 ∧ a=14 ∧ n=0) ∨
  (z=14 ∧ a=16 ∧ n=1) ∨
  (z=15 ∧ a=17 ∧ n=0) ∨
  (z=16 ∧ a=17 ∧ n=1) ∨
  (z=18 ∧ a=18 ∧ n=1)

private theorem closing_linear_inverse (a n z : Nat)
    (ha : 10≤a) (hn : n≤1) (hz : z=2*(a-10)+n+1) :
    a=(z-1)/2+10 ∧ n=(z-1)%2 := by
  have hnopts : n=0 ∨ n=1 := by omega
  rcases hnopts with rfl|rfl <;> constructor <;> omega

private theorem closing_options
    (z a q n : Nat) (ha : a≤18) (hq : q≤1) (hn : n≤1)
    (hcarry : (a+q)/10=1) (hreset : (a%10+n)/10=0)
    (hz : z=(a%10+n)%10+(a%10+1)%10)
    (hzopts : z∈[5,6,7,9,14,15,16,18]) : ClosingOptions z a q n := by
  have halo : 9≤a := by omega
  by_cases ha9 : a=9
  · have hq1 : q=1 := by omega
    have hn0 : n=0 := by
      simp only [ha9,Nat.reduceMod] at hreset
      omega
    have hz9 : z=9 := by
      simpa only [ha9,hn0,Nat.reduceMod,Nat.add_zero,
        Nat.reduceAdd] using hz
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz9,ha9,hq1,hn0⟩)))
  · have ha10 : 10≤a := by omega
    have ham : a%10=a-10 := by omega
    have ham8 : a%10≤8 := by omega
    have hm0 : (a%10+n)%10=a%10+n := Nat.mod_eq_of_lt (by omega)
    have hm1 : (a%10+1)%10=a%10+1 := Nat.mod_eq_of_lt (by omega)
    have hlinear : z=2*(a-10)+n+1 := by
      rw [hm0,hm1,ham] at hz
      omega
    obtain ⟨haform,hnform⟩ := closing_linear_inverse a n z ha10 hn hlinear
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hzopts
    rcases hzopts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [ClosingOptions,haform,hnform]

private theorem zero_pad_append (U : List Nat) (a J : Nat) :
    window (U++[a]) 1 0 [0] [J] [] =
      window U 1 (a/10) [(a+exitCarry U 1)%10] [J] []++[a%10] := by
  have hlo : digits (U++[a]) 1=digits U 1++[(a+exitCarry U 1)%10] := by
    simp [digits_append,digits]
  have hhi : (digits (U++[a]).reverse 0).reverse=
      (digits U.reverse (a/10)).reverse++[a%10] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  unfold window
  rw [hlo,hhi]
  simp only [List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits U 1++[(a+exitCarry U 1)%10])
    (l₂ := [J]++(digits U.reverse (a/10)).reverse)
    (l₁' := [0]) (l₂' := [a%10]) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left,Nat.zero_add] using hz

private theorem aligned_last (V : List Nat) (d : Nat) :
    aligned (V++[d]) 0 1 =
      aligned V 0 ((d+1)/10)++
        [(d+exitCarry V 0)%10+(d+1)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem closing_length_contradiction (r p w : Nat)
    (hroot : 8+r=p+4) (hw : w=1) (hp : w=1+p) : False := by
  omega

private theorem closing_prefix_nonempty (R0 P0 Q W : List Nat) (J : Nat)
    (hroot : word 0++R0=P0++[5,5,1,4])
    (hW : W=window Q 1 0 [0] [J] [])
    (hrootprefix : aligned W 0 1=[9]++P0) : Q≠[] := by
  intro hnil
  have hbulk : (word 0).length=8 := by rfl
  have hlen0 := congrArg List.length hroot
  simp only [List.length_append,hbulk,List.length_cons,List.length_nil] at hlen0
  have hWlen : W.length=1 := by
    rw [hW,hnil]
    simp [window,digits]
  have hlen : W.length=1+P0.length := by
    simpa [NeutralRunInverse.aligned,digits_length,Nat.add_comm] using
      congrArg List.length hrootprefix
  exact closing_length_contradiction R0.length P0.length W.length hlen0 hWlen hlen

/-- The opening predecessor restriction is intersected with the exact
closing prefixes. Both occurrences of the root prefix are the same list.
No carry or previous row is selected independently. -/
theorem returning_full_five_five_extended_closing
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z : Nat) (hroot : word 0++R 0=P++[z,5,5,1,4]) :
    ∃ U V : List Nat, ∃ a : Nat,
      word (304*k-2)++R (304*k-2)=U++[a,9,2,9,10] ∧
      (a+exitCarry U 1)/10=1 ∧
      word (304*k-1)++R (304*k-1)=V++[a%10,12,12,0] ∧
      exitCarry (V++[a%10]) 0=0 ∧
      V=window U 1 (a/10) [(a+exitCarry U 1)%10] [highA 302] [] ∧
      aligned V 0 ((a%10+1)/10)=[9]++P ∧
      ClosingOptions z a (exitCarry U 1) (exitCarry V 0) := by
  have hshort : word 0++R 0=(P++[z])++[5,5,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨Q,W,hX,hQ1,hY,hW0,hW,hrootprefix⟩ :=
    returning_full_five_five_closing k R hk h (P++[z]) hshort
  have hne : Q≠[] :=
    closing_prefix_nonempty (R 0) (P++[z]) Q W (highA 302) hshort hW hrootprefix
  rcases List.eq_nil_or_concat Q with hz|⟨U,a,hU⟩
  · exact False.elim (hne hz)
  · rw [List.concat_eq_append] at hU
    have hX' : word (304*k-2)++R (304*k-2)=U++[a,9,2,9,10] := by
      simpa only [hU,List.append_assoc,List.singleton_append] using hX
    obtain ⟨hXb,hYb,_,_,_⟩ := existingClosingActualWindows k R hk h
    have ha : a≤18 := hXb a (by rw [hX']; simp)
    have hUb : bounded U := fun t ht => hXb t (by
      rw [hX']
      exact List.mem_append_left _ ht)
    let q := exitCarry U 1
    have hq : q≤1 := exit_bound U 1 (by decide) hUb
    have hcarry : (a+q)/10=1 := by
      rw [hU,exit_append] at hQ1
      simpa only [exitCarry,q] using hQ1
    let V := window U 1 (a/10) [(a+q)%10] [highA 302] []
    have hWV : W=V++[a%10] := by
      calc
        W=window Q 1 0 [0] [highA 302] [] := hW
        _=window (U++[a]) 1 0 [0] [highA 302] [] := by rw [hU]
        _=V++[a%10] := zero_pad_append U a (highA 302)
    have hY' : word (304*k-1)++R (304*k-1)=V++[a%10,12,12,0] := by
      simpa only [hWV,List.append_assoc,List.singleton_append] using hY
    have hVb : bounded V := fun t ht => hYb t (by
      rw [hY']
      exact List.mem_append_left _ ht)
    let n := exitCarry V 0
    have hn : n≤1 := exit_bound V 0 (by decide) hVb
    have hreset : (a%10+n)/10=0 := by
      rw [hWV,exit_append] at hW0
      simpa only [exitCarry,n] using hW0
    have heq : aligned V 0 ((a%10+1)/10)++
        [(a%10+n)%10+(a%10+1)%10]=([9]++P)++[z] := by
      calc
        aligned V 0 ((a%10+1)/10)++
            [(a%10+n)%10+(a%10+1)%10] =
            aligned (V++[a%10]) 0 1 := (aligned_last V (a%10)).symm
        _=aligned W 0 1 := by rw [hWV]
        _=[9]++(P++[z]) := hrootprefix
        _=([9]++P)++[z] := by rw [List.append_assoc]
    have hzvalue : z=(a%10+n)%10+(a%10+1)%10 := by
      have hh := congrArg (fun L : List Nat => L.getLastD 0) heq
      simpa only [List.getLastD_concat] using hh.symm
    have hprefix : aligned V 0 ((a%10+1)/10)=[9]++P := by
      rw [←hzvalue] at heq
      exact List.append_cancel_right heq
    have hzopts :=
      (EightBulkFiveFivePredecessors.returning_full_five_five_predecessor_options
        k R hk h P z hroot).1
    have hopts := closing_options z a q n ha hq hn hcarry hreset hzvalue hzopts
    have hWV0 : exitCarry (V++[a%10]) 0=0 := by
      rw [←hWV]
      exact hW0
    exact ⟨U,V,a,hX',hcarry,hY',hWV0,rfl,hprefix,hopts⟩

#print axioms returning_full_five_five_closing
#print axioms returning_cap_five_five_closing
#print axioms returning_full_five_five_extended_closing
end NeutralNineCap.EightBulkFiveFiveClosing
