import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The phase35 fourteen/following-one arm has a zero phase40 tail-image port.
The literal state8 suffix, complete phase36 map, and complete phase38 scan remain.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHighZeroZeroFollowing

private theorem image_eighteen_source (x b : Nat)
    (hx : x≤18) (hb : b≤1) (hReverse : (x+b)/10=1)
    (hImage : (x+1)%10+(x+b)%10=18) : x=18 ∧ b=1 := by
  have hx9 : 9≤x := by clear hImage; omega
  by_cases hNine : x=9
  · have hb1 : b=1 := by clear hImage; omega
    have hh : (0 : Nat)=18 := by
      simpa only [hNine,hb1,Nat.reduceAdd,Nat.reduceMod] using hImage
    omega
  · have hx10 : 10≤x := by clear hImage; omega
    have hFirst : (x+1)%10=x-9 := by omega
    have hSecond : (x+b)%10=x+b-10 := by omega
    rw [hFirst,hSecond] at hImage
    constructor <;> omega

private theorem output_head_at_most_nine (g u : Nat)
    (hg : g≤17) (hu : u≤1) :
    (g+1)%10+(g+u)/10≤9 := by
  by_cases hSmall : g≤8
  · have hQ : (g+u)/10=0 := by omega
    have hR : (g+1)%10=g+1 := by omega
    rw [hQ,hR]
    omega
  · by_cases hNine : g=9
    · have hR : (g+1)%10=0 := by simpa only [hNine,Nat.reduceAdd,Nat.reduceMod]
      rw [hR]
      omega
    · have hg10 : 10≤g := by omega
      have hQ : (g+u)/10=1 := by omega
      have hR : (g+1)%10=g-9 := by omega
      rw [hQ,hR]
      omega

private theorem bounded_ten_thirteen (E : List Nat) (hE : bounded E) :
    bounded (E++[10,13]) := by
  intro n hn
  rcases List.mem_append.mp hn with hOld | hPad
  · exact hE n hOld
  · have hCases : n=10 ∨ n=13 := by
      simpa only [List.mem_cons,List.mem_singleton] using hPad
    rcases hCases with hTen | hThirteen
    · simpa only [hTen] using (by decide : (10 : Nat)≤18)
    · simpa only [hThirteen] using (by decide : (13 : Nat)≤18)

/-- The complete phase36 target has head at most9. The excess18 image case
is excluded by the literal state8 source border, including arbitrary tails. -/
theorem state_eight_phase36_target_head_upper
    (C D : List Nat)
    (hC : bounded C) (hImage : bounded (aligned C 1 1))
    (hState : Terminal16State (C++[10,13]) 8)
    (hReverse : exitCarry C.reverse 1=1)
    (hMap : paddedScan (aligned C 1 1) 1 0
      (exitCarry (aligned C 1 1).reverse 0) 2=D++[4]) :
    D.headD 0≤9 := by
  by_cases hDNil : D=[]
  · simpa only [hDNil,List.headD_nil] using (by decide : (0 : Nat)≤9)
  · have hLength : C.length=D.length := by
      have hh := congrArg List.length hMap
      simp only [padded_scan_length,aligned_length,List.length_append,
        List.length_cons,List.length_nil] at hh
      omega
    have hCNe : C≠[] := by
      intro hNil
      have hh : D.length=0 := by
        simpa only [hNil,List.length_nil] using hLength.symm
      exact hDNil (List.length_eq_zero_iff.mp hh)
    obtain ⟨x,E,hCWord⟩ := List.exists_cons_of_ne_nil hCNe
    obtain ⟨y,F,hDWord⟩ := List.exists_cons_of_ne_nil hDNil
    have hx : x≤18 := hC x (by rw [hCWord]; exact List.mem_cons_self)
    have hE : bounded E := fun n hn =>
      hC n (by rw [hCWord]; exact List.mem_cons_of_mem x hn)
    let b := exitCarry E.reverse 1
    have hb : b≤1 := exit_bound E.reverse 1 (by decide)
      (fun n hn => hE n (List.mem_reverse.mp hn))
    have hQuot : (x+b)/10=1 := by
      simpa only [hCWord,List.reverse_cons,exit_append,exitCarry,b] using hReverse
    let g := (x+1)%10+(x+b)%10
    let J := aligned E ((x+1)/10) 1
    have hImageWord : aligned C 1 1=g::J :=
      (congrArg (fun X : List Nat => aligned X 1 1) hCWord).trans
        (aligned_cons x E 1 1)
    have hg18 : g≤18 := hImage g
      (by rw [hImageWord]; exact List.mem_cons_self)
    have hJ : bounded J := fun n hn =>
      hImage n (by rw [hImageWord]; exact List.mem_cons_of_mem g hn)
    let u := exitCarry J.reverse 0
    have hu : u≤1 := exit_bound J.reverse 0 (by decide)
      (fun n hn => hJ n (List.mem_reverse.mp hn))
    have hgNot : g≠18 := by
      intro hEighteen
      obtain ⟨hx18,hb1⟩ := image_eighteen_source x b hx hb hQuot hEighteen
      have hState18 : Terminal16State ((8+10)::(E++[10,13])) 8 := by
        simpa only [hCWord,hx18,List.cons_append,Nat.reduceAdd] using hState
      have hPadOne : exitCarry (E++[10,13]).reverse 1=1 := by
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,exit_append,exitCarry,
          Nat.reduceAdd,Nat.reduceDiv,b] using hb1
      exact terminal16_excess_reverse_impossible (E++[10,13]) 8 hState18
        (bounded_ten_thirteen E hE) hPadOne
    have hg17 : g≤17 := by omega
    have hImageReverse : exitCarry (aligned C 1 1).reverse 0=(g+u)/10 := by
      rw [hImageWord,List.reverse_cons,exit_append]
    have hHead : y=(g+1)%10+(g+u)/10 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hMap
      rw [hImageReverse,hImageWord,padded_scan_cons,hDWord] at hh
      simpa only [List.cons_append,List.headD_cons] using hh.symm
    have hy9 : y≤9 := by
      rw [hHead]
      exact output_head_at_most_nine g u hg17 hu
    simpa only [hDWord,List.headD_cons] using hy9

private theorem eleven_decimal (e v : Nat) (he : e≤1) (hv : v≤1) :
    (11+e+v)/10=1 ∧ (11+e)/10=1 ∧
    (11+e)%10=1+e ∧ (11+e+v)%10=1+e+v ∧
    (11+e)%10+2=3+e := by
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

private theorem small_positive_head (x r : Nat)
    (hx : x≤9) (hr : r≤1) (h : (x+r)/10=1) :
    x=9 ∧ r=1 := by
  constructor <;> omega

private theorem small_following_zero (v r : Nat) (hv : v≤1) (hr : r≤1) :
    (2+v+r)/10=0 := by omega

private theorem image_small_pair (e f w : Nat)
    (he : e≤1) (hf : f≤1) (hw : w≤1) (hef : e+f≤1) :
    (3+e+f)/10=0 ∧
    (3+e)%10+(3+e+f)%10=6+2*e+f ∧
    (3+e)/10=0 ∧ (6+2*e+f+w)/10=0 := by
  exact ⟨by omega,by omega,by omega,by omega⟩

/-- The fourteen/following-one residual map forces the next phase40 image
reverse-inlet1 value0. Both source and image zero ports are derived.
The complete phase38 following word is retained with independent e,f,v. -/
theorem phase36_phase38_five_zero_image
    (C D H : List Nat)
    (hC : bounded C) (hD : bounded D) (hH : bounded H)
    (hImageC : bounded (aligned C 1 1))
    (hImageFive : bounded (aligned (5::D) 1 0))
    (hImageH : bounded (aligned H 0 1))
    (hState : Terminal16State (C++[10,13]) 8)
    (hCReverse : exitCarry C.reverse 1=1)
    (hMap36 : paddedScan (aligned C 1 1) 1 0
      (exitCarry (aligned C 1 1).reverse 0) 2=D++[4])
    (hMap38 : phase38Scan (aligned (5::D) 1 0) 0
      (1+exitCarry (aligned (5::D) 1 0).reverse 0)=H) :
    exitCarry H.reverse 1=0 ∧ exitCarry (aligned H 0 1).reverse 1=0 ∧
    ∃ e f v F, e=exitCarry D.reverse 0 ∧ f=exitCarry F.reverse 1 ∧
      v=exitCarry (aligned D 0 0).reverse 0 ∧
      e≤1 ∧ f≤1 ∧ v≤1 ∧ e+f≤1 ∧
      H=(3+e)::F ∧ F=phase38Scan (aligned D 0 0) 1 (1+e+v) := by
  have hDUpper := state_eight_phase36_target_head_upper C D hC hImageC
    hState hCReverse hMap36
  let e := exitCarry D.reverse 0
  have he : e≤1 := exit_bound D.reverse 0 (by decide)
    (fun n hn => hD n (List.mem_reverse.mp hn))
  let J := aligned D 0 0
  have hMod : (5+e)%10=5+e := by omega
  have hAdd : 6+(5+e)=11+e := by omega
  have hImageWord : aligned (5::D) 1 0=(11+e)::J := by
    have hh := aligned_cons 5 D 1 0
    change aligned (5::D) 1 0=(6+(5+e)%10)::aligned D 0 0 at hh
    simpa only [hMod,hAdd,J] using hh
  have hJ : bounded J := fun n hn =>
    hImageFive n (by rw [hImageWord]; exact List.mem_cons_of_mem (11+e) hn)
  let v := exitCarry J.reverse 0
  have hv : v≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  obtain ⟨hWhole,hForward,hRem,hBack,hHead⟩ := eleven_decimal e v he hv
  have hImageReverse : exitCarry (aligned (5::D) 1 0).reverse 0=1 := by
    simpa only [hImageWord,List.reverse_cons,exit_append,exitCarry,v] using hWhole
  let F := phase38Scan J 1 (1+e+v)
  have hHWord : H=(3+e)::F := by
    have hh := hMap38
    rw [hImageReverse,hImageWord,phase38_scan_cons] at hh
    change ((11+e)%10+2)::phase38Scan J ((11+e)/10)
      ((11+e+v)%10)=H at hh
    simpa only [hHead,hForward,hBack,F] using hh.symm
  have hF : bounded F := fun n hn =>
    hH n (by rw [hHWord]; exact List.mem_cons_of_mem (3+e) hn)
  let f := exitCarry F.reverse 1
  have hf : f≤1 := exit_bound F.reverse 1 (by decide)
    (fun n hn => hF n (List.mem_reverse.mp hn))
  have hPositive : e=1 → f=0 := by
    intro heOne
    have hDOne : exitCarry D.reverse 0=1 := heOne
    have hDNe : D≠[] := by
      intro hNil
      have hh : (0 : Nat)=1 := by
        simpa only [hNil,List.reverse_nil,exitCarry] using hDOne
      omega
    obtain ⟨x,R,hDWord⟩ := List.exists_cons_of_ne_nil hDNe
    have hx9 : x≤9 := by
      simpa only [hDWord,List.headD_cons] using hDUpper
    have hR : bounded R := fun n hn =>
      hD n (by rw [hDWord]; exact List.mem_cons_of_mem x hn)
    have hr : exitCarry R.reverse 0≤1 :=
      exit_bound R.reverse 0 (by decide)
        (fun n hn => hR n (List.mem_reverse.mp hn))
    have hQuot : (x+exitCarry R.reverse 0)/10=1 := by
      simpa only [hDWord,List.reverse_cons,exit_append,exitCarry] using hDOne
    obtain ⟨hxNine,hROne⟩ := small_positive_head x (exitCarry R.reverse 0) hx9 hr hQuot
    let N := aligned R 0 0
    have hJWord : J=9::N := by
      have hh := (congrArg (fun X : List Nat => aligned X 0 0) hDWord).trans
        (aligned_cons x R 0 0)
      change J=(x%10+(x+exitCarry R.reverse 0)%10)::aligned R (x/10) 0 at hh
      simpa only [N,hxNine,hROne,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
    let K := phase38Scan N 1 ((9+exitCarry N.reverse 0)%10)
    have hFWord : F=(2+v)::K := by
      have hh := phase38_scan_cons 9 N 1 (1+e+v)
      simpa only [F,hJWord,heOne,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv,Nat.zero_add,K] using hh
    have hK : bounded K := fun n hn =>
      hF n (by rw [hFWord]; exact List.mem_cons_of_mem (2+v) hn)
    have hk : exitCarry K.reverse 1≤1 :=
      exit_bound K.reverse 1 (by decide)
        (fun n hn => hK n (List.mem_reverse.mp hn))
    have hFZero : exitCarry F.reverse 1=0 := by
      simpa only [hFWord,List.reverse_cons,exit_append,exitCarry] using
        (small_following_zero v (exitCarry K.reverse 1) hv hk)
    exact hFZero
  have hef : e+f≤1 := by
    by_cases heZero : e=0
    · omega
    · have heOne : e=1 := by omega
      have hfZero := hPositive heOne
      omega
  have hImageHWord : aligned H 0 1=(6+2*e+f)::aligned F 0 1 := by
    have hSmall := image_small_pair e f 0 he hf (by decide) hef
    have hh := (congrArg (fun X : List Nat => aligned X 0 1) hHWord).trans
      (aligned_cons (3+e) F 0 1)
    change aligned H 0 1=((3+e)%10+(3+e+f)%10)::aligned F ((3+e)/10) 1 at hh
    simpa only [hSmall.2.1,hSmall.2.2.1] using hh
  have hTailImage : bounded (aligned F 0 1) := fun n hn =>
    hImageH n (by rw [hImageHWord]; exact List.mem_cons_of_mem (6+2*e+f) hn)
  have hw : exitCarry (aligned F 0 1).reverse 1≤1 :=
    exit_bound (aligned F 0 1).reverse 1 (by decide)
      (fun n hn => hTailImage n (List.mem_reverse.mp hn))
  have hSmall := image_small_pair e f (exitCarry (aligned F 0 1).reverse 1)
    he hf hw hef
  have hHReverse : exitCarry H.reverse 1=0 := by
    simpa only [hHWord,List.reverse_cons,exit_append,exitCarry,f] using hSmall.1
  have hImageHReverse : exitCarry (aligned H 0 1).reverse 1=0 := by
    simpa only [hImageHWord,List.reverse_cons,exit_append,exitCarry] using hSmall.2.2.2
  exact ⟨hHReverse,hImageHReverse,e,f,v,F,rfl,rfl,rfl,he,hf,hv,hef,hHWord,rfl⟩

end B581DHighZeroZeroFollowing
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DHighZeroZeroFollowing.state_eight_phase36_target_head_upper
#print axioms UniformCapLeftTailDynamics.B581DHighZeroZeroFollowing.phase36_phase38_five_zero_image
