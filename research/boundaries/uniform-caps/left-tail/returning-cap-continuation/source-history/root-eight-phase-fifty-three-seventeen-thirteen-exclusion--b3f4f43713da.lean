import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenThirteenPositiveSixty
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFutureRows

/-! The SAME head17/C53-head13 branch is impossible.
Full58 and its literal state7 force the following F59 head3,4 or9.
The positive following phase60 image then gives K61-tail prefix17
with following head9 or0. The existing excess-cell endpoint and full62
contradict the SAME future row at R63 head12.
All original records, complete maps, carries and terminal markers remain.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiftyThreeSeventeenHeadSeventeenCollar
open PhaseFiftyThreeSeventeenThirteenNine
open PhaseFiftyThreeSeventeenThirteenPositiveSixty
open PhaseFiftyThreeSeventeenFutureRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenThirteenExclusion

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem following58_scalar
    (w v q u : Nat) (hw6 : 6≤w) (hw9 : w≤9)
    (hv : v≤1) (hq : q≤1) (hu : u≤9)
    (hPort : (w+v)/10=0) (hNot : ¬(w=6 ∧ v=0))
    (hHead : (((w+1)%10+(w+v)%10)+1)%10+3+
      (((w+1)%10+(w+v)%10)+q)/10=u) :
    u=3 ∨ u=4 ∨ u=9 := by
  have hwCases : w=6 ∨ w=7 ∨ w=8 ∨ w=9 := by omega
  have hvCases : v=0 ∨ v=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hwCases with rfl|rfl|rfl|rfl <;>
    rcases hvCases with rfl|rfl <;>
    rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort hHead <;>
    omega

private theorem following59_heads
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenThirteenNineData Q C D E F K R A B) :
    F.tail.headD 0=3 ∨ F.tail.headD 0=4 ∨ F.tail.headD 0=9 := by
  have hBase := h.earlier.earlier.earlier
  let W := E.tail
  let U := F.tail
  have hW : bounded W := fun x hx => hBase.second_bounded x
    (by rw [h.word57_tail]; exact List.mem_cons_of_mem 16 hx)
  have hU : bounded U := fun x hx => hBase.third_bounded x
    (by rw [h.word59_tail]; exact List.mem_cons_of_mem 9 hx)
  have hWr : exitCarry W.reverse 1=0 := h.reverse57_following
  have hUr : exitCarry U.reverse 1=0 := h.reverse59_following
  have hWne : W≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hWr
    omega
  have hUne : U≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hUr
    omega
  obtain ⟨w,V,hWWord⟩ := List.exists_cons_of_ne_nil hWne
  obtain ⟨u,Z,hUWord⟩ := List.exists_cons_of_ne_nil hUne
  have hV : bounded V := fun x hx => hW x
    (by rw [hWWord]; exact List.mem_cons_of_mem w hx)
  let v := exitCarry V.reverse 1
  have hv : v≤1 := reverse_bit V 1 hV (by decide)
  have hPort : (w+v)/10=0 := by
    simpa only [hWWord,List.reverse_cons,exit_append,exitCarry,v] using hWr
  have hw9 : w≤9 := by omega
  have hw6 : 6≤w := by
    have hState : Terminal16State (W++[16,16]) 7 := h.state57_following
    have hh := (terminal16_head_bounds (W++[16,16]) 7 hState).1
    simp only [hWWord,List.cons_append,List.headD_cons] at hh
    omega
  have hNot : ¬(w=6 ∧ v=0) := by
    rintro ⟨hw,hv0⟩
    have hLiteral : exitCarry (V++[16,16]).reverse 1=0 := by
      have hh : exitCarry V.reverse 1=0 := hv0
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exit_append,exitCarry,
        Nat.reduceAdd,Nat.reduceDiv] using hh
    have hState : Terminal16State (W++[16,16]) 7 := h.state57_following
    exact terminal16_deficit_reverse_zero_impossible (V++[16,16]) 7
      (by decide)
      (by simpa only [hWWord,hw,List.cons_append,Nat.reduceSub] using hState)
      hLiteral
  have hu9 : u≤9 := by
    have hh : (u+exitCarry Z.reverse 1)/10=0 := by
      simpa only [hUWord,List.reverse_cons,exit_append,exitCarry] using hUr
    omega
  let g := (w+1)%10+(w+v)%10
  let H := aligned V ((w+1)/10) 1
  have hImageWord : aligned W 1 1=g::H := by
    rw [hWWord,aligned_cons] <;> rfl
  have hImageE : aligned E 1 1=13::aligned W 1 1 := h.image58
  have hImageBound : bounded (aligned W 1 1) := fun x hx =>
    hBase.image58_bounded x
      (by rw [hImageE]; exact List.mem_cons_of_mem 13 hx)
  have hH : bounded H := fun x hx => hImageBound x
    (by rw [hImageWord]; exact List.mem_cons_of_mem g hx)
  let q := exitCarry H.reverse 1
  have hq : q≤1 := reverse_bit H 1 hH (by decide)
  have hHead : (g+1)%10+3+(g+q)/10=u := by
    have hMap : paddedScan (aligned W 1 1) 1 1
        (3+exitCarry (aligned W 1 1).reverse 1) 4=U++[10] :=
      h.residual58
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap
    rw [hImageWord,padded_scan_cons] at hh
    simpa only [hUWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,q,Nat.add_assoc] using hh
  have hCases : u=3 ∨ u=4 ∨ u=9 :=
    following58_scalar w v q u hw6 hw9 hv hq hu9 hPort hNot hHead
  change U.headD 0=3 ∨ U.headD 0=4 ∨ U.headD 0=9
  simpa only [hUWord,List.headD_cons] using hCases

private theorem positive_image_scalar
    (u v q : Nat) (hu : u=3 ∨ u=4 ∨ u=9)
    (hv : v≤1) (hq : q≤1)
    (hSource : (u+v)/10=0)
    (hImage : ((u+1)%10+(u+v)%10+q)/10=1) :
    (u+1)%10+(u+v)%10=9 ∨ (u+1)%10+(u+v)%10=10 := by
  have hvCases : v=0 ∨ v=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hu with rfl|rfl|rfl <;>
    rcases hvCases with rfl|rfl <;>
    rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hSource hImage ⊢ <;>
    omega

private theorem positive_following_image_heads
    (U : List Nat) (hU : bounded U)
    (hImageBound : bounded (aligned U 1 1))
    (hUr : exitCarry U.reverse 1=0)
    (hHead : U.headD 0=3 ∨ U.headD 0=4 ∨ U.headD 0=9)
    (hPositive : exitCarry (aligned U 1 1).reverse 0=1) :
    (aligned U 1 1).headD 0=9 ∨ (aligned U 1 1).headD 0=10 := by
  have hUne : U≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hUr
    omega
  obtain ⟨u,V,hUWord⟩ := List.exists_cons_of_ne_nil hUne
  have hu : u=3 ∨ u=4 ∨ u=9 := by
    simpa only [hUWord,List.headD_cons] using hHead
  have hV : bounded V := fun x hx => hU x
    (by rw [hUWord]; exact List.mem_cons_of_mem u hx)
  let v := exitCarry V.reverse 1
  have hv : v≤1 := reverse_bit V 1 hV (by decide)
  have hSource : (u+v)/10=0 := by
    simpa only [hUWord,List.reverse_cons,exit_append,exitCarry,v] using hUr
  let g := (u+1)%10+(u+v)%10
  let H := aligned V ((u+1)/10) 1
  have hImageWord : aligned U 1 1=g::H := by
    rw [hUWord,aligned_cons] <;> rfl
  have hH : bounded H := fun x hx => hImageBound x
    (by rw [hImageWord]; exact List.mem_cons_of_mem g hx)
  let q := exitCarry H.reverse 0
  have hq : q≤1 := reverse_bit H 0 hH (by decide)
  have hImage : (g+q)/10=1 := by
    simpa only [hImageWord,List.reverse_cons,exit_append,exitCarry,q]
      using hPositive
  have hCases : g=9 ∨ g=10 :=
    positive_image_scalar u v q hu hv hq hSource hImage
  simpa only [hImageWord,List.headD_cons] using hCases

private theorem following62_small_head
    (b t s : Nat) (hb : b=9 ∨ b=0) (ht : t≤1) (hs : s≤1)
    (hPort : (b+t)/10=0) :
    (((b+1)%10+(b+t)%10)+1)%10+5+
      (((b+1)%10+(b+t)%10)+s)/10≤8 := by
  have htCases : t=0 ∨ t=1 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  rcases hb with rfl|rfl <;>
    rcases htCases with rfl|rfl <;>
    rcases hsCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort ⊢ <;>
    omega

theorem phase53_head17_thirteen_impossible
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenThirteenNineData Q C D E F K R A B) : False := by
  have hBase := h.earlier.earlier.earlier
  have hCollar := h.earlier.earlier
  have hFuture := phase53_seventeen_future_six_rows Q C D E F K R A B hCollar
  have hPositive :=
    phase53_head17_thirteen_phase60_image_positive Q C D E F K R A B h
  have hUHeads := following59_heads Q C D E F K R A B h
  let I := aligned F.tail 1 1
  have hIPositive : exitCarry I.reverse 0=1 := hPositive
  have hImageF : aligned F 1 1=9::I := by
    calc
      aligned F 1 1=aligned (9::F.tail) 1 1 :=
        congrArg (fun W : List Nat => aligned W 1 1) h.word59_tail
      _=9::I := by
        rw [aligned_cons,h.reverse59_following] <;> rfl
  have hU : bounded F.tail := fun x hx => hBase.third_bounded x
    (by rw [h.word59_tail]; exact List.mem_cons_of_mem 9 hx)
  have hI : bounded I := fun x hx => hBase.image60_bounded x
    (by rw [hImageF]; exact List.mem_cons_of_mem 9 hx)
  have hIHeads : I.headD 0=9 ∨ I.headD 0=10 :=
    positive_following_image_heads F.tail hU hI h.reverse59_following
      hUHeads hIPositive
  have hIne : I≠[] := by
    intro hn
    simp only [hn,List.headD_nil] at hIHeads
    omega
  obtain ⟨g,H,hIWord⟩ := List.exists_cons_of_ne_nil hIne
  have hg : g=9 ∨ g=10 := by
    simpa only [hIWord,List.headD_cons] using hIHeads
  have hExitF : exitCarry (aligned F 1 1).reverse 0=1 := by
    rw [hImageF,List.reverse_cons,exit_append,hIPositive] <;> rfl
  let J := paddedScan I 0 0 0 2
  have hKWord : K=17::J := by
    have hh := hBase.residual60
    change paddedScan (aligned F 1 1) 0 0
      (7+exitCarry (aligned F 1 1).reverse 0) 2=K at hh
    rw [hExitF,hImageF,padded_scan_cons,hIPositive] at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh.symm
  have hHeadK : K.headD 0=17 := by
    simp only [hKWord,List.headD_cons]
  have hExcess := hFuture.excess61_tail_zero hHeadK
  have hJZero : exitCarry J.reverse 0=0 := by
    simpa only [hKWord,List.tail_cons] using hExcess.2
  have hJ : bounded J := fun x hx => hBase.final_bounded x
    (by rw [hKWord]; exact List.mem_cons_of_mem 17 hx)
  have hJne : J≠[] := by
    intro hn
    have hh := padded_scan_length I 0 0 0 2
    change J.length=I.length+1 at hh
    simp only [hn,List.length_nil] at hh
    omega
  obtain ⟨b,V,hJWord⟩ := List.exists_cons_of_ne_nil hJne
  have hV : bounded V := fun x hx => hJ x
    (by rw [hJWord]; exact List.mem_cons_of_mem b hx)
  have hb : b=g%10 := by
    have hh : J.headD 0=(paddedScan I 0 0 0 2).headD 0 := rfl
    rw [hJWord,hIWord,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero] using hh
  have hbCases : b=9 ∨ b=0 := by
    rcases hg with rfl|rfl <;>
      simp only [Nat.reduceMod] at hb <;> omega
  let t := exitCarry V.reverse 0
  have ht : t≤1 := reverse_bit V 0 hV (by decide)
  have hJPort : (b+t)/10=0 := by
    simpa only [hJWord,List.reverse_cons,exit_append,exitCarry,t] using hJZero
  let I2 := aligned J 1 0
  have hKImage : aligned K 1 0=15::I2 := by
    rw [hKWord,aligned_cons,hJZero] <;> rfl
  have hI2 : bounded I2 := fun x hx => hCollar.bounded61_image x
    (by rw [hKImage]; exact List.mem_cons_of_mem 15 hx)
  let z := (b+1)%10+(b+t)%10
  let H2 := aligned V ((b+1)/10) 0
  have hI2Word : I2=z::H2 := by
    simp only [I2,hJWord,aligned_cons,z,H2,t]
  have hH2 : bounded H2 := fun x hx => hI2 x
    (by rw [hI2Word]; exact List.mem_cons_of_mem z hx)
  let s := exitCarry H2.reverse 0
  have hs : s≤1 := reverse_bit H2 0 hH2 (by decide)
  let q := exitCarry I2.reverse 0
  have hq : q≤1 := reverse_bit I2 0 hI2 (by decide)
  have hqEq : q=(z+s)/10 := by
    change exitCarry I2.reverse 0=(z+exitCarry H2.reverse 0)/10
    rw [hI2Word,List.reverse_cons,exit_append] <;> rfl
  have hSmall : (z+1)%10+5+q≤8 := by
    rw [hqEq]
    exact following62_small_head b t s hbCases ht hs hJPort
  have hKImageReverse : exitCarry (aligned K 1 0).reverse 0=1 := by
    rw [hKImage,List.reverse_cons,exit_append]
    change (15+q)/10=1
    omega
  have hPad : (15+exitCarry I2.reverse 0)%10=5+q := by
    change (15+q)%10=5+q
    have hqCases : q=0 ∨ q=1 := by omega
    rcases hqCases with rfl|rfl <;> decide
  have hCut : 12::paddedScan I2 1 0 (5+q) 8=R++[16] := by
    have hh := hCollar.residual62
    rw [hKImageReverse,hKImage,padded_scan_cons] at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hPad] using hh
  obtain ⟨r,T,hRWord⟩ := List.exists_cons_of_ne_nil hCollar.nonempty63_tail
  have hr : r=12 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut
    simpa only [hRWord,List.cons_append,List.headD_cons] using hh.symm
  subst r
  have hT : bounded T := fun x hx => hCollar.bounded63_tail x
    (by rw [hRWord]; exact List.mem_cons_of_mem 12 hx)
  have hTOne : exitCarry T.reverse 1=1 := by
    have hh := hFuture.rows63_65_67
    simp only [hRWord,List.headD_cons,List.tail_cons] at hh
    rcases hh with h1|h2|h3|h4|h5|h6 <;> omega
  have hRest : paddedScan I2 1 0 (5+q) 8=T++[16] := by
    have hh := congrArg (fun W : List Nat => W.tail) hCut
    simpa only [hRWord,List.cons_append,List.tail_cons] using hh
  have hTne : T≠[] := by
    intro hn
    have hh := congrArg List.length hRest
    simp only [padded_scan_length,hI2Word,List.length_cons,List.length_append,
      hn,List.length_nil] at hh
    omega
  obtain ⟨w,S,hTWord⟩ := List.exists_cons_of_ne_nil hTne
  have hS : bounded S := fun x hx => hT x
    (by rw [hTWord]; exact List.mem_cons_of_mem w hx)
  have hSBit : exitCarry S.reverse 1≤1 := reverse_bit S 1 hS (by decide)
  have hw9 : 9≤w := by
    have hh : (w+exitCarry S.reverse 1)/10=1 := by
      simpa only [hTWord,List.reverse_cons,exit_append,exitCarry] using hTOne
    omega
  have hCell : (z+1)%10+(5+q)=w := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hRest
    rw [hI2Word,padded_scan_cons] at hh
    simpa only [hTWord,List.cons_append,List.headD_cons] using hh
  omega

theorem phase53_head17_source_thirteen_excluded
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenHeadSeventeenData Q C D E F K R A B) :
    C.headD 0≠13 := by
  intro hThirteen
  exact phase53_head17_thirteen_impossible Q C D E F K R A B
    (phase53_head17_thirteen_forces_fiftynine_nine Q C D E F K R A B h hThirteen)

#print axioms phase53_head17_thirteen_impossible
#print axioms phase53_head17_source_thirteen_excluded
end PhaseFiftyThreeSeventeenThirteenExclusion
end UniformCapLeftTailDynamics
