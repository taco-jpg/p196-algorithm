import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! An arbitrary-tail obstruction for the remaining zero/positive twelve row.
All three complete padded maps and their distinct reflected inlets are retained.
SOURCE_ONLY_NOT_COMPILED. -/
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
namespace B581DZeroPositiveTwelveThreeMapObstruction

private theorem first_head_cases (x b u y c : Nat)
    (hx : 7≤x) (hb : b≤1) (hu : u≤1) (hc : c≤1)
    (hSource : (x+b)/10=0) (hTarget : (y+c)/10=1)
    (hHead : y=(((x+1)%10+(x+b)%10)+1)%10+
      (3+(((x+1)%10+(x+b)%10)+u)/10)) :
    (x=7 ∧ y=10+b) ∨ (x=8 ∧ y=12+b) := by
  have hx9 : x≤9 := by clear hHead hTarget; omega
  by_cases hNine : x=9
  · have hb0 : b=0 := by clear hHead hTarget; omega
    have hy : y=3+(9+u)/10 := by
      simpa only [hNine,hb0,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceMod]
        using hHead
    have hy4 : y≤4 := by clear hHead; omega
    have hZero : (y+c)/10=0 := by omega
    exact False.elim ((by decide : (0 : Nat)≠1) (hZero.symm.trans hTarget))
  · have hx8 : x≤8 := by clear hHead hTarget; omega
    have hFirst : (x+1)%10=x+1 := by omega
    have hSecond : (x+b)%10=x+b := by omega
    have hQuot : (x+1+(x+b)+u)/10=1 := by omega
    have hRem : (x+1+(x+b)+1)%10=2*x+b-8 := by omega
    rw [hFirst,hSecond,hQuot,hRem] at hHead
    have hCases : x=7 ∨ x=8 := by omega
    rcases hCases with hSeven | hEight
    · exact Or.inl ⟨hSeven,by omega⟩
    · exact Or.inr ⟨hEight,by omega⟩

private theorem second_head_range (y c v p d : Nat)
    (hy10 : 10≤y) (hy13 : y≤13)
    (hc : c≤1) (hv : v≤1) (hd : d≤1)
    (hTarget : (p+d)/10=0)
    (hHead : p=((y%10+(y+c)%10)+1)%10+
      (5+((y%10+(y+c)%10)+v)/10)) :
    6≤p ∧ p≤9 ∧ p=2*(y-10)+c+6 := by
  have hFirst : y%10=y-10 := by omega
  have hSecond : (y+c)%10=y+c-10 := by omega
  have hQuot : (y-10+(y+c-10)+v)/10=0 := by omega
  have hRem : (y-10+(y+c-10)+1)%10=y-10+(y+c-10)+1 := by omega
  rw [hFirst,hSecond,hQuot,hRem] at hHead
  constructor
  · omega
  · constructor <;> omega

private theorem third_head_six (p d w z e : Nat)
    (hp6 : 6≤p) (hp9 : p≤9)
    (hd : d≤1) (hw : w≤1) (he : e≤1)
    (hSource : (p+d)/10=0) (hTarget : (z+e)/10=0)
    (hHead : z=((p+1)%10+(p+d)%10)%10+
      (5+(((p+1)%10+(p+d)%10)+w)/10)) :
    p=6 ∧ d=0 ∧ z=9 ∧ e=0 := by
  have hz9 : z≤9 := by clear hHead; omega
  by_cases hNine : p=9
  · have hd0 : d=0 := by clear hHead; omega
    have hz : z=9+(5+(9+w)/10) := by
      simpa only [hNine,hd0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
        using hHead
    omega
  · have hp8 : p≤8 := by clear hHead; omega
    have hFirst : (p+1)%10=p+1 := by omega
    have hSecond : (p+d)%10=p+d := by omega
    have hQuot : (p+1+(p+d)+w)/10=1 := by omega
    have hRem : (p+1+(p+d))%10=2*p+d-9 := by omega
    rw [hFirst,hSecond,hQuot,hRem] at hHead
    exact ⟨by omega,by omega,by omega,by omega⟩

private theorem complete_head_forcing
    (x b u y c v p d w z e : Nat)
    (hx : 7≤x) (hb : b≤1) (hu : u≤1) (hc : c≤1)
    (hv : v≤1) (hd : d≤1) (hw : w≤1) (he : e≤1)
    (hX : (x+b)/10=0) (hY : (y+c)/10=1)
    (hP : (p+d)/10=0) (hZ : (z+e)/10=0)
    (hHead32 : y=(((x+1)%10+(x+b)%10)+1)%10+
      (3+(((x+1)%10+(x+b)%10)+u)/10))
    (hHead34 : p=((y%10+(y+c)%10)+1)%10+
      (5+((y%10+(y+c)%10)+v)/10))
    (hHead36 : z=((p+1)%10+(p+d)%10)%10+
      (5+(((p+1)%10+(p+d)%10)+w)/10)) :
    x=7 ∧ b=0 ∧ y=10 ∧ c=0 := by
  have hFirst := first_head_cases x b u y c hx hb hu hc hX hY hHead32
  have hy10 : 10≤y := by
    clear hHead32 hHead34 hHead36 hX hY hP hZ
    rcases hFirst with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
  have hy13 : y≤13 := by
    clear hHead32 hHead34 hHead36 hX hY hP hZ
    rcases hFirst with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
  obtain ⟨hp6,hp9,hFormula⟩ :=
    second_head_range y c v p d hy10 hy13 hc hv hd hP hHead34
  obtain ⟨hpSix,_,_,_⟩ :=
    third_head_six p d w z e hp6 hp9 hd hw he hP hZ hHead36
  clear hHead32 hHead34 hHead36 hX hY hP hZ
  have hyTen : y=10 := by omega
  have hcZero : c=0 := by omega
  rcases hFirst with ⟨hxSeven,hy⟩ | ⟨hxEight,hy⟩
  · exact ⟨hxSeven,by omega,hyTen,hcZero⟩
  · omega

private theorem opposite_inlet_head (n b c : Nat)
    (hb : b≤1) (hc : c≤1)
    (hZero : (n+b)/10=0) (hOne : (n+c)/10=1) :
    n=9 ∧ b=0 := by
  constructor <;> omega

private theorem eighteen_quotient (r : Nat) (hr : r≤1) :
    (18+r)/10=1 := by omega

private theorem fifteen_zero_impossible (r : Nat)
    (h : (15+r)/10=0) : False := by omega

/-- Complete phase32/34/36 residual maps cannot realize this four-port pattern.
The state8 suffix is literal [10]; no nonempty tail is assumed. -/
theorem phase32_phase34_phase36_twelve_tail_impossible
    (A B C D : List Nat)
    (hA : bounded A) (hB : bounded B) (hC : bounded C) (hD : bounded D)
    (hImageA : bounded (aligned A 1 0))
    (hImageB : bounded (aligned B 0 1))
    (hImageC : bounded (aligned C 1 1))
    (hState : Terminal16State (A++[10]) 8)
    (hAReverse : exitCarry A.reverse 0=0)
    (hBReverse : exitCarry B.reverse 1=1)
    (hCReverse : exitCarry C.reverse 1=0)
    (hDReverse : exitCarry D.reverse 0=0)
    (hMap32 : paddedScan (aligned A 1 0) 1 0
      (3+exitCarry (aligned A 1 0).reverse 0) 8=B++[16])
    (hMap34 : paddedScan (aligned B 0 1) 1 1
      (5+exitCarry (aligned B 0 1).reverse 1) 4=C++[10])
    (hMap36 : paddedScan (aligned C 1 1) 0 0
      (5+exitCarry (aligned C 1 1).reverse 0) 2=D++[4]) : False := by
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
  have hCNe : C≠[] := by
    intro hNil
    have hh : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hCReverse
    omega
  have hBNe : B≠[] := by
    intro hNil
    have hZero : C.length=0 := by
      simpa only [hNil,List.length_nil] using hLength34.symm
    exact hCNe (List.length_eq_zero_iff.mp hZero)
  have hANe : A≠[] := by
    intro hNil
    have hZero : B.length=0 := by
      simpa only [hNil,List.length_nil] using hLength32.symm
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
  have he : e≤1 := exit_bound H.reverse 0 (by decide)
    (fun n hn => hH n (List.mem_reverse.mp hn))
  have hX : (x+b)/10=0 := by
    simpa only [hAWord,List.reverse_cons,exit_append,exitCarry,b] using hAReverse
  have hY : (y+c)/10=1 := by
    simpa only [hBWord,List.reverse_cons,exit_append,exitCarry,c] using hBReverse
  have hP : (p+d)/10=0 := by
    simpa only [hCWord,List.reverse_cons,exit_append,exitCarry,d] using hCReverse
  have hZ : (z+e)/10=0 := by
    simpa only [hDWord,List.reverse_cons,exit_append,exitCarry,e] using hDReverse
  have hx7 : 7≤x := by
    have hh := (terminal16_head_bounds (A++[10]) 8 hState).1
    simp only [hAWord,List.cons_append,List.headD_cons] at hh
    omega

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
    simp only [exitCarry,u]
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
    simp only [exitCarry,v]
  have hHead34 : p=(g34+1)%10+(5+(g34+v)/10) := by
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
    simp only [exitCarry,w]
  have hHead36 : z=g36%10+(5+(g36+w)/10) := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap36
    rw [hImageCReverse,hImageCWord,padded_scan_cons,hDWord] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero] using hh.symm
  obtain ⟨hxSeven,hbZero,hyTen,hcZero⟩ :=
    complete_head_forcing x b u y c v p d w z e hx7 hb hu hc hv hd hw he
      hX hY hP hZ hHead32 hHead34 hHead36

  have hStateSeven : Terminal16State ((8-1)::(E++[10])) 8 := by
    simpa only [hAWord,hxSeven,List.cons_append,Nat.reduceSub] using hState
  have hEOneBit : exitCarry E.reverse 1≤1 :=
    exit_bound E.reverse 1 (by decide)
      (fun n hn => hE n (List.mem_reverse.mp hn))
  have hEOne : exitCarry E.reverse 1=1 := by
    by_cases hZero : exitCarry E.reverse 1=0
    · have hPadZero : exitCarry (E++[10]).reverse 1=0 := by
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
          using hZero
      exact False.elim (terminal16_deficit_reverse_zero_impossible
        (E++[10]) 8 (by decide) hStateSeven hPadZero)
    · omega
  have hFZero : exitCarry F.reverse 1=0 := hcZero
  have hFNe : F≠[] := by
    intro hNil
    have hh : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hFZero
    omega
  have hEFLength : E.length=F.length := by
    have hh := hLength32
    simp only [hAWord,hBWord,List.length_cons] at hh
    omega
  have hENe : E≠[] := by
    intro hNil
    have hZero : F.length=0 := by
      simpa only [hNil,List.length_nil] using hEFLength.symm
    exact hFNe (List.length_eq_zero_iff.mp hZero)
  obtain ⟨n,R,hEWord⟩ := List.exists_cons_of_ne_nil hENe
  have hR : bounded R := fun k hk =>
    hE k (by rw [hEWord]; exact List.mem_cons_of_mem n hk)
  have hRZeroBit : exitCarry R.reverse 0≤1 :=
    exit_bound R.reverse 0 (by decide)
      (fun k hk => hR k (List.mem_reverse.mp hk))
  have hROneBit : exitCarry R.reverse 1≤1 :=
    exit_bound R.reverse 1 (by decide)
      (fun k hk => hR k (List.mem_reverse.mp hk))
  have hEZero : exitCarry E.reverse 0=0 := hbZero
  have hEqZero : (n+exitCarry R.reverse 0)/10=0 := by
    simpa only [hEWord,List.reverse_cons,exit_append,exitCarry] using hEZero
  have hEqOne : (n+exitCarry R.reverse 1)/10=1 := by
    simpa only [hEWord,List.reverse_cons,exit_append,exitCarry] using hEOne
  obtain ⟨hnNine,hRZero⟩ :=
    opposite_inlet_head n (exitCarry R.reverse 0) (exitCarry R.reverse 1)
      hRZeroBit hROneBit hEqZero hEqOne
  have hJWord : J=18::aligned R 0 0 := by
    simpa only [J,hxSeven,Nat.reduceAdd,Nat.reduceDiv,hnNine,hRZero,
      Nat.add_zero,Nat.reduceMod] using
      (congrArg (fun X : List Nat => aligned X 0 0) hEWord).trans
        (aligned_cons n R 0 0)
  have hImageR : bounded (aligned R 0 0) := fun k hk =>
    hJ k (by rw [hJWord]; exact List.mem_cons_of_mem 18 hk)
  have hImageRBit : exitCarry (aligned R 0 0).reverse 0≤1 :=
    exit_bound (aligned R 0 0).reverse 0 (by decide)
      (fun k hk => hImageR k (List.mem_reverse.mp hk))
  have huOne : u=1 := by
    have hh : u=(18+exitCarry (aligned R 0 0).reverse 0)/10 := by
      change exitCarry J.reverse 0=(18+exitCarry (aligned R 0 0).reverse 0)/10
      rw [hJWord,List.reverse_cons,exit_append]
      simp only [exitCarry]
    exact hh.trans (eighteen_quotient _ hImageRBit)
  have hgFifteen : g32=15 := by
    simp only [g32,hxSeven,hbZero,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
  have hTail32 : paddedScan J 1 0 6 8=F++[16] := by
    have hh := congrArg List.tail hMap32
    rw [hImageAReverse,hImageAWord,padded_scan_cons,hBWord] at hh
    change paddedScan J ((g32+1)/10) 0 ((g32+u)%10) 8=F++[16] at hh
    simpa only [hgFifteen,huOne,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  obtain ⟨f,N,hFWord⟩ := List.exists_cons_of_ne_nil hFNe
  have hFHead : f=15 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hTail32
    rw [hJWord,padded_scan_cons,hFWord] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd,Nat.reduceMod]
      using hh.symm
  have hFinalZero : (f+exitCarry N.reverse 1)/10=0 := by
    simpa only [hFWord,List.reverse_cons,exit_append,exitCarry] using hFZero
  exact fifteen_zero_impossible (exitCarry N.reverse 1)
    (by simpa only [hFHead] using hFinalZero)

end B581DZeroPositiveTwelveThreeMapObstruction
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DZeroPositiveTwelveThreeMapObstruction.phase32_phase34_phase36_twelve_tail_impossible
