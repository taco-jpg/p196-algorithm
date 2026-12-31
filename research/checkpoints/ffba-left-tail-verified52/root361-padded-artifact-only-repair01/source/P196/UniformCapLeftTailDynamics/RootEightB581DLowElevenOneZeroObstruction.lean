import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The low-eleven row with reflected ports0/0/1/0 is impossible.
All complete residual maps and the literal state suffixes are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DLowElevenOneZeroObstruction

private theorem first_zero_head
    (x b u y c : Nat) (hx : 7≤x) (hb : b≤1) (hu : u≤1)
    (hX : (x+b)/10=0) (hY : (y+c)/10=0)
    (hHead : y=(((x+1)%10+(x+b)%10)+1)%10+
      (3+(((x+1)%10+(x+b)%10)+u)/10)) :
    x=9 ∧ b=0 ∧ y=3+u := by
  have hx9 : x≤9 := by clear hHead; omega
  have hy9 : y≤9 := by clear hHead; omega
  have hxNine : x=9 := by
    by_cases hNine : x=9
    · exact hNine
    · have hx8 : x≤8 := by omega
      have hFirst : (x+1)%10=x+1 := by omega
      have hSecond : (x+b)%10=x+b := by omega
      have hQuot : (x+1+(x+b)+u)/10=1 := by omega
      have hRem : (x+1+(x+b)+1)%10=2*x+b-8 := by omega
      rw [hFirst,hSecond,hQuot,hRem] at hHead
      omega
  have hbZero : b=0 := by clear hHead; omega
  have hQuot : (9+u)/10=u := by omega
  have hy : y=3+u := by
    simpa only [hxNine,hbZero,Nat.add_zero,Nat.zero_add,
      Nat.reduceAdd,Nat.reduceMod,hQuot] using hHead
  exact ⟨hxNine,hbZero,hy⟩

private theorem first_three_heads
    (x b u y c v p d w z e : Nat)
    (hx : 7≤x) (hb : b≤1) (hu : u≤1) (hc : c≤1)
    (hv : v≤1) (hd : d≤1) (hw : w≤1)
    (hX : (x+b)/10=0) (hY : (y+c)/10=0)
    (hP : (p+d)/10=1) (hZ : (z+e)/10=0)
    (hDeficit : y=3 → c=1)
    (hHead32 : y=(((x+1)%10+(x+b)%10)+1)%10+
      (3+(((x+1)%10+(x+b)%10)+u)/10))
    (hHead34 : p=((y%10+(y+c)%10)+1)%10+
      (4+((y%10+(y+c)%10)+v)/10))
    (hHead36 : z=((p+1)%10+(p+d)%10)%10+
      (4+(((p+1)%10+(p+d)%10)+w)/10)) :
    x=9 ∧ b=0 ∧ u=0 ∧ y=3 ∧ c=1 ∧ p=12 ∧ d=0 ∧ z=9 ∧ e=0 := by
  obtain ⟨hxNine,hbZero,hy⟩ :=
    first_zero_head x b u y c hx hb hu hX hY hHead32
  by_cases huZero : u=0
  · have hyThree : y=3 := by omega
    have hcOne : c=1 := hDeficit hyThree
    have hQ7 : (7+v)/10=0 := by omega
    have hpTwelve : p=12 := by
      simpa only [hyThree,hcOne,Nat.reduceAdd,Nat.reduceMod,hQ7]
        using hHead34
    have hSecond : (12+d)%10=2+d := by omega
    have hQ5 : (3+(2+d)+w)/10=0 := by omega
    have hR5 : (3+(2+d))%10=3+(2+d) := by omega
    have hz : z=9+d := by
      have hh := hHead36
      simp only [hpTwelve,Nat.reduceAdd,Nat.reduceMod,hSecond] at hh
      rw [hQ5,hR5] at hh
      omega
    exact ⟨hxNine,hbZero,huZero,hyThree,hcOne,hpTwelve,
      by omega,by omega,by omega⟩
  · have huOne : u=1 := by omega
    have hyFour : y=4 := by omega
    by_cases hcZero : c=0
    · have hQ8 : (8+v)/10=0 := by omega
      have hpThirteen : p=13 := by
        simpa only [hyFour,hcZero,Nat.add_zero,Nat.reduceAdd,
          Nat.reduceMod,hQ8] using hHead34
      have hSecond : (13+d)%10=3+d := by omega
      have hQ7 : (4+(3+d)+w)/10=0 := by omega
      have hR7 : (4+(3+d))%10=4+(3+d) := by omega
      have hh := hHead36
      simp only [hpThirteen,Nat.reduceAdd,Nat.reduceMod,hSecond] at hh
      rw [hQ7,hR7] at hh
      omega
    · have hcOne : c=1 := by omega
      have hQ9 : (9+v)/10=v := by omega
      have hp : p=4+v := by
        simpa only [hyFour,hcOne,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add,hQ9]
          using hHead34
      omega

private theorem last_tail_impossible
    (g r w h s : Nat) (hg : 7≤g) (hr : r≤1) (hw : w≤1)
    (hG : (g+r)/10=0) (hH : (h+s)/10=0)
    (hHead : h=((g+1)%10+(g+r)%10)%10+
      (5+(((g+1)%10+(g+r)%10)+w)/10)) : False := by
  have hg9 : g≤9 := by clear hHead; omega
  have hh9 : h≤9 := by clear hHead; omega
  by_cases hgNine : g=9
  · have hrZero : r=0 := by clear hHead; omega
    have hh : h=9+(5+(9+w)/10) := by
      simpa only [hgNine,hrZero,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceMod] using hHead
    omega
  · have hg8 : g≤8 := by clear hHead; omega
    have hFirst : (g+1)%10=g+1 := by omega
    have hSecond : (g+r)%10=g+r := by omega
    have hQuot : (g+1+(g+r)+w)/10=1 := by omega
    have hRem : (g+1+(g+r))%10=2*g+r-9 := by omega
    rw [hFirst,hSecond,hQuot,hRem] at hHead
    omega

/-- The low-eleven three-map pattern with terminal ports0/0/1/0 is empty.
The two actual terminal-state suffixes are [10] and [16,16]. -/
theorem phase32_phase34_phase36_eleven_one_zero_impossible
    (A B C D : List Nat)
    (hA : bounded A) (hB : bounded B) (hC : bounded C) (hD : bounded D)
    (hImageA : bounded (aligned A 1 0))
    (hImageB : bounded (aligned B 0 1))
    (hImageC : bounded (aligned C 1 1))
    (hStateA : Terminal16State (A++[10]) 8)
    (hStateB : Terminal16State (B++[16,16]) 4)
    (hAReverse : exitCarry A.reverse 0=0)
    (hBReverse : exitCarry B.reverse 1=0)
    (hCReverse : exitCarry C.reverse 1=1)
    (hDReverse : exitCarry D.reverse 0=0)
    (hMap32 : paddedScan (aligned A 1 0) 1 0
      (3+exitCarry (aligned A 1 0).reverse 0) 8=B++[16])
    (hMap34 : paddedScan (aligned B 0 1) 1 1
      (4+exitCarry (aligned B 0 1).reverse 1) 4=C++[10])
    (hMap36 : paddedScan (aligned C 1 1) 0 0
      (4+exitCarry (aligned C 1 1).reverse 0) 2=D++[4]) : False := by
  have hLength32 : A.length=B.length := by
    have hh := congrArg List.length hMap32
    simp only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil] at hh
    omega
  have hLength34 : B.length=C.length := by
    have hh := congrArg List.length hMap34
    simp only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil] at hh
    omega
  have hLength36 : C.length=D.length := by
    have hh := congrArg List.length hMap36
    simp only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil] at hh
    omega
  have hBNe : B≠[] := by
    intro hNil
    have hh : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hBReverse
    omega
  have hANe : A≠[] := by
    intro hNil
    have hZero : B.length=0 := by
      simpa only [hNil,List.length_nil] using hLength32.symm
    exact hBNe (List.length_eq_zero_iff.mp hZero)
  have hCNe : C≠[] := by
    intro hNil
    have hZero : B.length=0 := by
      simpa only [hNil,List.length_nil] using hLength34
    exact hBNe (List.length_eq_zero_iff.mp hZero)
  have hDNe : D≠[] := by
    intro hNil
    have hZero : C.length=0 := by
      simpa only [hNil,List.length_nil] using hLength36
    exact hCNe (List.length_eq_zero_iff.mp hZero)
  obtain ⟨x,E,hAWord⟩ := List.exists_cons_of_ne_nil hANe
  obtain ⟨y,F,hBWord⟩ := List.exists_cons_of_ne_nil hBNe
  obtain ⟨p,G,hCWord⟩ := List.exists_cons_of_ne_nil hCNe
  obtain ⟨z,H,hDWord⟩ := List.exists_cons_of_ne_nil hDNe
  have hE : bounded E := fun n hn =>
    hA n (by rw [hAWord]; exact List.mem_cons_of_mem x hn)
  have hF : bounded F := fun n hn =>
    hB n (by rw [hBWord]; exact List.mem_cons_of_mem y hn)
  have hG : bounded G := fun n hn =>
    hC n (by rw [hCWord]; exact List.mem_cons_of_mem p hn)
  have hH : bounded H := fun n hn =>
    hD n (by rw [hDWord]; exact List.mem_cons_of_mem z hn)
  let b := exitCarry E.reverse 0
  let c := exitCarry F.reverse 1
  let d := exitCarry G.reverse 1
  let e := exitCarry H.reverse 0
  have hb : b≤1 := exit_bound E.reverse 0 (by decide)
    (fun n hn => hE n (List.mem_reverse.mp hn))
  have hc : c≤1 := exit_bound F.reverse 1 (by decide)
    (fun n hn => hF n (List.mem_reverse.mp hn))
  have hd : d≤1 := exit_bound G.reverse 1 (by decide)
    (fun n hn => hG n (List.mem_reverse.mp hn))
  have hX : (x+b)/10=0 := by
    simpa only [hAWord,List.reverse_cons,exit_append,exitCarry,b] using hAReverse
  have hY : (y+c)/10=0 := by
    simpa only [hBWord,List.reverse_cons,exit_append,exitCarry,c] using hBReverse
  have hP : (p+d)/10=1 := by
    simpa only [hCWord,List.reverse_cons,exit_append,exitCarry,d] using hCReverse
  have hZ : (z+e)/10=0 := by
    simpa only [hDWord,List.reverse_cons,exit_append,exitCarry,e] using hDReverse
  have hx7 : 7≤x := by
    have hh := (terminal16_head_bounds (A++[10]) 8 hStateA).1
    simp only [hAWord,List.cons_append,List.headD_cons] at hh
    omega
  have hDeficit : y=3 → c=1 := by
    intro hyThree
    by_cases hcZero : c=0
    · have hState : Terminal16State ((4-1)::(F++[16,16])) 4 := by
        simpa only [hBWord,hyThree,List.cons_append,Nat.reduceSub] using hStateB
      have hFZero : exitCarry F.reverse 1=0 := hcZero
      have hPadZero : exitCarry (F++[16,16]).reverse 1=0 := by
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,exit_append,exitCarry,
          Nat.reduceAdd,Nat.reduceDiv] using hFZero
      exact False.elim (terminal16_deficit_reverse_zero_impossible
        (F++[16,16]) 4 (by decide) hState hPadZero)
    · omega

  let g32 := (x+1)%10+(x+b)%10
  let J := aligned E ((x+1)/10) 0
  have hImageAWord : aligned A 1 0=g32::J :=
    (congrArg (fun X : List Nat => aligned X 1 0) hAWord).trans
      (aligned_cons x E 1 0)
  have hJ : bounded J := fun n hn =>
    hImageA n (by rw [hImageAWord]; exact List.mem_cons_of_mem g32 hn)
  let u := exitCarry J.reverse 0
  have hu : u≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hImageAReverse : exitCarry (aligned A 1 0).reverse 0=(g32+u)/10 := by
    rw [hImageAWord,List.reverse_cons,exit_append]
    rfl
  have hHead32 : y=(g32+1)%10+(3+(g32+u)/10) := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap32
    rw [hImageAReverse,hImageAWord,padded_scan_cons,hBWord] at hh
    simpa only [List.cons_append,List.headD_cons] using hh.symm
  let g34 := y%10+(y+c)%10
  let K := aligned F (y/10) 1
  have hImageBWord : aligned B 0 1=g34::K := by
    simpa only [Nat.add_zero,g34,K,c] using
      (congrArg (fun X : List Nat => aligned X 0 1) hBWord).trans
        (aligned_cons y F 0 1)
  have hK : bounded K := fun n hn =>
    hImageB n (by rw [hImageBWord]; exact List.mem_cons_of_mem g34 hn)
  let v := exitCarry K.reverse 1
  have hv : v≤1 := exit_bound K.reverse 1 (by decide)
    (fun n hn => hK n (List.mem_reverse.mp hn))
  have hImageBReverse : exitCarry (aligned B 0 1).reverse 1=(g34+v)/10 := by
    rw [hImageBWord,List.reverse_cons,exit_append]
    rfl
  have hHead34 : p=(g34+1)%10+(4+(g34+v)/10) := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap34
    rw [hImageBReverse,hImageBWord,padded_scan_cons,hCWord] at hh
    simpa only [List.cons_append,List.headD_cons] using hh.symm
  let g36 := (p+1)%10+(p+d)%10
  let M := aligned G ((p+1)/10) 1
  have hImageCWord : aligned C 1 1=g36::M :=
    (congrArg (fun X : List Nat => aligned X 1 1) hCWord).trans
      (aligned_cons p G 1 1)
  have hM : bounded M := fun n hn =>
    hImageC n (by rw [hImageCWord]; exact List.mem_cons_of_mem g36 hn)
  let w := exitCarry M.reverse 0
  have hw : w≤1 := exit_bound M.reverse 0 (by decide)
    (fun n hn => hM n (List.mem_reverse.mp hn))
  have hImageCReverse : exitCarry (aligned C 1 1).reverse 0=(g36+w)/10 := by
    rw [hImageCWord,List.reverse_cons,exit_append]
    rfl
  have hHead36 : z=g36%10+(4+(g36+w)/10) := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap36
    rw [hImageCReverse,hImageCWord,padded_scan_cons,hDWord] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero] using hh.symm
  obtain ⟨hxNine,hbZero,huZero,hyThree,hcOne,hpTwelve,hdZero,hzNine,heZero⟩ :=
    first_three_heads x b u y c v p d w z e hx7 hb hu hc hv hd hw
      hX hY hP hZ hDeficit hHead32 hHead34 hHead36
  have hGReverse : exitCarry G.reverse 1=0 := hdZero
  have hHReverse : exitCarry H.reverse 0=0 := heZero
  have hGNe : G≠[] := by
    intro hNil
    have hh : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hGReverse
    omega
  have hGHLength : G.length=H.length := by
    have hh := hLength36
    simp only [hCWord,hDWord,List.length_cons] at hh
    omega
  have hHNe : H≠[] := by
    intro hNil
    have hZero : G.length=0 := by
      simpa only [hNil,List.length_nil] using hGHLength
    exact hGNe (List.length_eq_zero_iff.mp hZero)
  have hg34 : g34=7 := by
    simp only [g34,hyThree,hcOne,Nat.reduceAdd,Nat.reduceMod]
  have hR7 : (7+v)%10=7+v := by omega
  have hTail34 : paddedScan K 0 1 (7+v) 4=G++[10] := by
    have hh := congrArg List.tail hMap34
    rw [hImageBReverse,hImageBWord,padded_scan_cons,hCWord] at hh
    change paddedScan K ((g34+1)/10) 1 ((g34+v)%10) 4=G++[10] at hh
    simpa only [hg34,Nat.reduceAdd,Nat.reduceDiv,hR7] using hh
  have hg36 : g36=5 := by
    simp only [g36,hpTwelve,hdZero,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
  have hR5 : (5+w)%10=5+w := by omega
  have hTail36 : paddedScan (aligned G 1 1) 0 0 (5+w) 2=H++[4] := by
    have hh := congrArg List.tail hMap36
    rw [hImageCReverse,hImageCWord,padded_scan_cons,hDWord] at hh
    change paddedScan M (g36/10) 0 ((g36+w)%10) 2=H++[4] at hh
    simpa only [hg36,Nat.reduceDiv,hR5,M,hpTwelve,Nat.reduceAdd] using hh
  have hwDef : w=exitCarry (aligned G 1 1).reverse 0 := by
    simp only [w,M,hpTwelve,Nat.reduceAdd,Nat.reduceDiv]
  obtain ⟨g,R,hGWord⟩ := List.exists_cons_of_ne_nil hGNe
  obtain ⟨h,S,hHWord⟩ := List.exists_cons_of_ne_nil hHNe
  have hR : bounded R := fun n hn =>
    hG n (by rw [hGWord]; exact List.mem_cons_of_mem g hn)
  let r := exitCarry R.reverse 1
  have hr : r≤1 := exit_bound R.reverse 1 (by decide)
    (fun n hn => hR n (List.mem_reverse.mp hn))
  have hGPort : (g+r)/10=0 := by
    simpa only [hGWord,List.reverse_cons,exit_append,exitCarry,r] using hGReverse
  have hHPort : (h+exitCarry S.reverse 0)/10=0 := by
    simpa only [hHWord,List.reverse_cons,exit_append,exitCarry] using hHReverse
  have hgLower : 7≤g := by
    have hh := (scan4_head_bounds K 0 1 (7+v) (by decide)).1
    rw [hTail34,hGWord] at hh
    simp only [List.cons_append,List.headD_cons] at hh
    omega
  let a := (g+1)%10+(g+r)%10
  let N := aligned R ((g+1)/10) 1
  have hImageGWord : aligned G 1 1=a::N :=
    (congrArg (fun X : List Nat => aligned X 1 1) hGWord).trans
      (aligned_cons g R 1 1)
  have hImageG : bounded (aligned G 1 1) := by
    simpa only [M,hpTwelve,Nat.reduceAdd,Nat.reduceDiv] using hM
  have hN : bounded N := fun n hn =>
    hImageG n (by rw [hImageGWord]; exact List.mem_cons_of_mem a hn)
  let q := exitCarry N.reverse 0
  have hq : q≤1 := exit_bound N.reverse 0 (by decide)
    (fun n hn => hN n (List.mem_reverse.mp hn))
  have hwEq : w=(a+q)/10 := by
    rw [hwDef,hImageGWord,List.reverse_cons,exit_append]
    rfl
  have hLastHead : h=a%10+(5+(a+q)/10) := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hTail36
    rw [hwEq,hImageGWord,padded_scan_cons,hHWord] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero] using hh.symm
  exact last_tail_impossible g r q h (exitCarry S.reverse 0)
    hgLower hr hq hGPort hHPort hLastHead

end B581DLowElevenOneZeroObstruction
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DLowElevenOneZeroObstruction.phase32_phase34_phase36_eleven_one_zero_impossible
