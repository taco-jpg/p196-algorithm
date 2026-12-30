import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exclude the positive following phase17 port in the original head7
source-port1 arm. All five complete maps retain their actual inlets,
independent image ports and literal target borders.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537SevenHeadPositiveFollowingExclusion

private theorem low_zero_positive_own_pad_scalar
    (a s u : Nat) (ha : a≤18) (hs : s≤1) (hu : u≤1)
    (hReverse : (a+s)/10=1) :
    ((a%10+(a+s)%10)+1)%10+((a%10+(a+s)%10)+u)/10≤9 := by
  omega

theorem b537_first_late_phase21_seven_impossible
    (T P X : List Nat)
    (hT : bounded T) (hP : bounded P) (hX : bounded X)
    (hImage24 : bounded (aligned P 0 1))
    (hTHead : T.headD 0=7)
    (hXReverse : exitCarry X.reverse 0=1)
    (h22 : paddedScan (aligned T 1 1) 1 1 0 4=P)
    (h24 : paddedScan (aligned P 0 1) 1 0
      (1+exitCarry (aligned P 0 1).reverse 0) 2=X++[4]) : False := by
  obtain ⟨C,hTWord⟩ : ∃ C : List Nat, T=7::C := by
    cases T with
    | nil =>
        simp only [List.headD_nil] at hTHead
        omega
    | cons t C =>
        have ht : t=7 := by simpa only [List.headD_cons] using hTHead
        subst t
        exact ⟨C,rfl⟩
  have hPNe : P≠[] := by
    intro hn
    have hh := congrArg List.length h22
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,List.length_nil] at hh
    omega
  have hXNe : X≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hXReverse
    omega
  obtain ⟨p,D,hPWord⟩ : ∃ p D, P=p::D := by
    cases P with
    | nil => exact False.elim (hPNe rfl)
    | cons p D => exact ⟨p,D,rfl⟩
  obtain ⟨x,L,hXWord⟩ : ∃ x L, X=x::L := by
    cases X with
    | nil => exact False.elim (hXNe rfl)
    | cons x L => exact ⟨x,L,rfl⟩
  have hC : bounded C := fun a ha => hT a
    (by rw [hTWord]; exact List.mem_cons_of_mem 7 ha)
  have hD : bounded D := fun a ha => hP a
    (by rw [hPWord]; exact List.mem_cons_of_mem p ha)
  have hL : bounded L := fun a ha => hX a
    (by rw [hXWord]; exact List.mem_cons_of_mem x ha)
  let s := exitCarry C.reverse 1
  have hs : s≤1 := exit_bound C.reverse 1 (by decide)
    (fun a ha => hC a (List.mem_reverse.mp ha))
  let g := (7+1)%10+(7+s)%10
  have hg : g=15+s := by dsimp only [g]; omega
  have hAlign22 : aligned T 1 1=g::aligned C 0 1 := by
    simp only [hTWord,aligned_cons,Nat.reduceAdd,Nat.reduceDiv,g,s]
  have hCell22 : (g+1)%10=p := by
    have hh := congrArg (fun A : List Nat => A.headD 0) h22
    rw [hAlign22,padded_scan_cons] at hh
    simpa only [hPWord,List.headD_cons,Nat.add_zero] using hh
  have hpLo : 6≤p := by omega
  have hpHi : p≤7 := by omega
  let v := exitCarry D.reverse 1
  have hv : v≤1 := exit_bound D.reverse 1 (by decide)
    (fun a ha => hD a (List.mem_reverse.mp ha))
  let k := p%10+(p+v)%10
  let K := aligned D 0 1
  have hpDiv : p/10=0 := by omega
  have hAlign24 : aligned P 0 1=k::K := by
    simp only [hPWord,aligned_cons,Nat.add_zero,hpDiv,k,K,v]
  have hK : bounded K := fun a ha => hImage24 a
    (by rw [hAlign24]; exact List.mem_cons_of_mem k ha)
  let u := exitCarry K.reverse 0
  have hu : u≤1 := exit_bound K.reverse 0 (by decide)
    (fun a ha => hK a (List.mem_reverse.mp ha))
  have hkLo : 12≤k := by dsimp only [k]; omega
  have hkHi : k≤15 := by dsimp only [k]; omega
  have hCell24 : (k+1)%10+(1+(k+u)/10)=x := by
    have hh := congrArg (fun A : List Nat => A.headD 0) h24
    rw [hAlign24,padded_scan_cons] at hh
    simpa only [hXWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,u] using hh
  have hxHi : x≤8 := by omega
  have hLBit : exitCarry L.reverse 0≤1 := exit_bound L.reverse 0 (by decide)
    (fun a ha => hL a (List.mem_reverse.mp ha))
  have hXCell : (x+exitCarry L.reverse 0)/10=1 := by
    simpa only [hXWord,List.reverse_cons,exit_append,exitCarry] using hXReverse
  omega

theorem b537_seven_head_positive_following_impossible
    (B E R T P X : List Nat)
    (hB : bounded B) (hE : bounded E) (hR : bounded R)
    (hT : bounded T) (hP : bounded P) (hX : bounded X)
    (hImage16 : bounded (aligned B 1 1))
    (hImage18 : bounded (aligned E 0 1))
    (hImage20 : bounded (aligned R 0 0))
    (hImage24 : bounded (aligned P 0 1))
    (hBHead : B.headD 0=4)
    (hBFollowing : exitCarry B.tail.reverse 1=1)
    (hEHead : E.headD 0=6)
    (hEFollowing : exitCarry E.tail.reverse 1=1)
    (hXReverse : exitCarry X.reverse 0=1)
    (h16 : paddedScan (aligned B 1 1) 0 1
      (5+exitCarry (aligned B 1 1).reverse 1) 4=E)
    (h18 : paddedScan (aligned E 0 1) 1 0
      (exitCarry (aligned E 0 1).reverse 0) 2=R++[4])
    (h20 : paddedScan (aligned R 0 0) 1 0
      (5+exitCarry (aligned R 0 0).reverse 0) 8=T++[16])
    (h22 : paddedScan (aligned T 1 1) 1 1 0 4=P)
    (h24 : paddedScan (aligned P 0 1) 1 0
      (1+exitCarry (aligned P 0 1).reverse 0) 2=X++[4]) : False := by
  obtain ⟨H,hBWord⟩ : ∃ H : List Nat, B=4::H := by
    cases B with
    | nil =>
        simp only [List.headD_nil] at hBHead
        omega
    | cons b H =>
        have hb : b=4 := by simpa only [List.headD_cons] using hBHead
        subst b
        exact ⟨H,rfl⟩
  obtain ⟨W,hEWord⟩ : ∃ W : List Nat, E=6::W := by
    cases E with
    | nil =>
        simp only [List.headD_nil] at hEHead
        omega
    | cons e W =>
        have he : e=6 := by simpa only [List.headD_cons] using hEHead
        subst e
        exact ⟨W,rfl⟩
  have hH : bounded H := fun a ha => hB a
    (by rw [hBWord]; exact List.mem_cons_of_mem 4 ha)
  have hW : bounded W := fun a ha => hE a
    (by rw [hEWord]; exact List.mem_cons_of_mem 6 ha)
  have hHReverse : exitCarry H.reverse 1=1 := by
    simpa only [hBWord,List.tail_cons] using hBFollowing
  have hWReverse : exitCarry W.reverse 1=1 := by
    simpa only [hEWord,List.tail_cons] using hEFollowing
  let G := aligned H 0 1
  have hAlign16 : aligned B 1 1=10::G := by
    simp only [hBWord,aligned_cons,hHReverse,G,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hG : bounded G := fun a ha => hImage16 a
    (by rw [hAlign16]; exact List.mem_cons_of_mem 10 ha)
  let u := exitCarry G.reverse 1
  have hu : u≤1 := exit_bound G.reverse 1 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hTenDiv : (10+u)/10=1 := by omega
  have hTenMod : (10+u)%10=u := by omega
  have hTail16 : paddedScan G 1 1 u 4=W := by
    have hh := h16
    rw [hAlign16,padded_scan_cons,hEWord] at hh
    have hCons : 6::paddedScan G 1 1 u 4=6::W := by
      simpa only [List.reverse_cons,exit_append,exitCarry,u,
        hTenDiv,hTenMod,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
    exact (List.cons.inj hCons).2
  have hHNe : H≠[] := by
    intro hn
    have hGNil : G=[] := by
      simpa only [hn,G] using (rfl : aligned ([] : List Nat) 0 1=[])
    have hScanNil : paddedScan G 1 1 u 4=[6] := by
      simpa only [u,hGNil,List.reverse_nil,exitCarry] using
        (rfl : paddedScan [] 1 1 1 4=[6])
    have hWFixed : W=[6] := hTail16.symm.trans hScanNil
    have hBad : (0 : Nat)=1 := by
      simpa only [hWFixed,List.reverse_cons,List.reverse_nil,List.nil_append,
        exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hWReverse
    omega
  have hWNe : W≠[] := by
    intro hn
    have hh := congrArg List.length hTail16
    rw [padded_scan_length] at hh
    simp only [hn,List.length_nil] at hh
    omega
  obtain ⟨a,A,hHWord⟩ : ∃ a A, H=a::A := by
    cases H with
    | nil => exact False.elim (hHNe rfl)
    | cons a A => exact ⟨a,A,rfl⟩
  obtain ⟨w,U,hWWord⟩ : ∃ w U, W=w::U := by
    cases W with
    | nil => exact False.elim (hWNe rfl)
    | cons w U => exact ⟨w,U,rfl⟩
  have ha : a≤18 := hH a (by rw [hHWord]; exact List.mem_cons_self)
  have hA : bounded A := fun x hx => hH x
    (by rw [hHWord]; exact List.mem_cons_of_mem a hx)
  have hU : bounded U := fun x hx => hW x
    (by rw [hWWord]; exact List.mem_cons_of_mem w hx)
  let s := exitCarry A.reverse 1
  have hs : s≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hASource : (a+s)/10=1 := by
    simpa only [hHWord,List.reverse_cons,exit_append,exitCarry,s] using hHReverse
  let g := a%10+(a+s)%10
  let K := aligned A (a/10) 1
  have hGForm : G=g::K := by
    simp only [G,hHWord,aligned_cons,Nat.add_zero,g,K,s]
  have hK : bounded K := fun x hx => hG x
    (by rw [hGForm]; exact List.mem_cons_of_mem g hx)
  let v := exitCarry K.reverse 1
  have hv : v≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hCell16 : (g+1)%10+(g+v)/10=w := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hTail16
    rw [hGForm,padded_scan_cons] at hh
    simpa only [u,hGForm,hWWord,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,v] using hh
  have hwHi : w≤9 := by
    have hh := low_zero_positive_own_pad_scalar a s v ha hs hv hASource
    simpa only [←hCell16,g] using hh
  have hUBit : exitCarry U.reverse 1≤1 := exit_bound U.reverse 1 (by decide)
    (fun x hx => hU x (List.mem_reverse.mp hx))
  have hWSource : (w+exitCarry U.reverse 1)/10=1 := by
    simpa only [hWWord,List.reverse_cons,exit_append,exitCarry] using hWReverse
  have hwNine : w=9 := by omega
  have hUReverse : exitCarry U.reverse 1=1 := by omega
  have hEFull : E=6::9::U := by
    simpa only [hWWord,hwNine] using hEWord
  let I := aligned U 0 1
  have hAlign18 : aligned E 0 1=13::9::I := by
    simp only [hEFull,aligned_cons,List.reverse_cons,exit_append,exitCarry,
      hUReverse,I,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
  have hI : bounded I := fun x hx => hImage18 x
    (by rw [hAlign18]; exact List.mem_cons_of_mem 13 (List.mem_cons_of_mem 9 hx))
  let j := exitCarry I.reverse 0
  have hj : j≤1 := exit_bound I.reverse 0 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  let q := (9+j)/10
  have hq : q≤1 := by dsimp only [q]; omega
  have hThirteenDiv : (13+q)/10=1 := by omega
  have hThirteenMod : (13+q)%10=3+q := by omega
  have h18Fixed : paddedScan (aligned E 0 1) 1 0
      (exitCarry (aligned E 0 1).reverse 0) 2=
      5::(3+q)::paddedScan I 1 0 ((9+j)%10) 2 := by
    rw [hAlign18]
    simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,j,
      hThirteenDiv,hThirteenMod,q,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add]
  have hRLength : 2≤R.length := by
    have hh := congrArg List.length h18
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hEFull,List.length_cons,List.length_append,List.length_nil] at hh
    omega
  obtain ⟨r,b,F,hRWord⟩ : ∃ r b F, R=r::b::F := by
    cases R with
    | nil =>
        simp only [List.length_nil] at hRLength
        omega
    | cons r A =>
        cases A with
        | nil =>
            simp only [List.length_cons,List.length_nil] at hRLength
            omega
        | cons b F => exact ⟨r,b,F,rfl⟩
  have hRFirst : r=5 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) (h18Fixed.symm.trans h18)
    simpa only [hRWord,List.cons_append,List.headD_cons] using hh.symm
  have hRSecond : b=3+q := by
    have hh := congrArg (fun L : List Nat => (L.drop 1).headD 0)
      (h18Fixed.symm.trans h18)
    simpa only [hRWord,List.cons_append,List.drop_succ_cons,List.drop_zero,
      List.headD_cons] using hh.symm
  have hF : bounded F := fun x hx => hR x
    (by rw [hRWord]; exact List.mem_cons_of_mem r (List.mem_cons_of_mem b hx))
  have hFBit : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hBReverse : exitCarry (b::F).reverse 0=0 := by
    have hh : (b+exitCarry F.reverse 0)/10=0 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry] using hh
  let J := aligned (b::F) 0 0
  have hAlign20 : aligned R 0 0=10::J := by
    simp only [hRWord,hRFirst,aligned_cons,hBReverse,J,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hJ : bounded J := fun x hx => hImage20 x
    (by rw [hAlign20]; exact List.mem_cons_of_mem 10 hx)
  have hJBit : exitCarry J.reverse 0≤1 := exit_bound J.reverse 0 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hWhole20 : (10+exitCarry J.reverse 0)/10=1 := by omega
  have hTNe : T≠[] := by
    intro hn
    have hh := congrArg List.length h20
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,List.length_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨t,L,hTWord⟩ : ∃ t L, T=t::L := by
    cases T with
    | nil => exact False.elim (hTNe rfl)
    | cons t L => exact ⟨t,L,rfl⟩
  have htSeven : t=7 := by
    have hh := congrArg (fun Z : List Nat => Z.headD 0) h20
    rw [hAlign20,padded_scan_cons] at hh
    simpa only [hTWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,hWhole20,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using hh.symm
  have hTSeven : T.headD 0=7 := by
    simpa only [hTWord,List.headD_cons] using htSeven
  exact b537_first_late_phase21_seven_impossible
    T P X hT hP hX hImage24 hTSeven hXReverse h22 h24

theorem b537_phase18_six_zero_following_head_four
    (E R : List Nat)
    (hImage : bounded (aligned E 0 1))
    (hEHead : E.headD 0=6)
    (hFollowing : exitCarry E.tail.reverse 1=0)
    (h18 : paddedScan (aligned E 0 1) 1 0
      (exitCarry (aligned E 0 1).reverse 0) 2=R++[4]) :
    R.headD 0=4 := by
  obtain ⟨W,hEWord⟩ : ∃ W : List Nat, E=6::W := by
    cases E with
    | nil =>
        simp only [List.headD_nil] at hEHead
        omega
    | cons e W =>
        have he : e=6 := by simpa only [List.headD_cons] using hEHead
        subst e
        exact ⟨W,rfl⟩
  have hWReverse : exitCarry W.reverse 1=0 := by
    simpa only [hEWord,List.tail_cons] using hFollowing
  let G := aligned W 0 1
  have hForm : aligned E 0 1=12::G := by
    simp only [hEWord,aligned_cons,hWReverse,G,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hG : bounded G := fun x hx => hImage x
    (by rw [hForm]; exact List.mem_cons_of_mem 12 hx)
  have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hWhole : (12+exitCarry G.reverse 0)/10=1 := by omega
  have hRNe : R≠[] := by
    intro hn
    have hh := congrArg List.length h18
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hEWord,hn,List.length_cons,List.length_append,List.length_nil] at hh
    omega
  obtain ⟨r,A,hRWord⟩ : ∃ r A, R=r::A := by
    cases R with
    | nil => exact False.elim (hRNe rfl)
    | cons r A => exact ⟨r,A,rfl⟩
  have hr : r=4 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h18
    rw [hForm,padded_scan_cons] at hh
    simpa only [hRWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,hWhole,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using hh.symm
  simpa only [hRWord,List.headD_cons] using hr

#print axioms low_zero_positive_own_pad_scalar
#print axioms b537_first_late_phase21_seven_impossible
#print axioms b537_seven_head_positive_following_impossible
#print axioms b537_phase18_six_zero_following_head_four
end B537SevenHeadPositiveFollowingExclusion
end UniformCapLeftTailDynamics
