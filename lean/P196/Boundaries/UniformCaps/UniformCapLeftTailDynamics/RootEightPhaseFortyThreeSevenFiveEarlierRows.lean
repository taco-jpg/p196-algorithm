import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenFiveSameJ
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenPhaseFortyTwoLower

/-! The actual head-five suffix through the same complete phase48, phase46
and phase44 words. The earlier phase42 bound removes the small source heads. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenFiveSameJ
open PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyThreeSevenFiveEarlierRows

def EarlierFiveRows (l t m w q n z r y v : Nat) : Prop :=
  (l=7 ∧ t=1 ∧ m=15 ∧ w=11 ∧ q=1 ∧ n=3 ∧
    z=11 ∧ r=0 ∧ y=3 ∧ v=0) ∨
  (l=8 ∧ t=1 ∧ m=17 ∧ w=13 ∧ q=1 ∧ n=7 ∧
    z=15 ∧ r=1 ∧ y=12 ∧ v=1)

private theorem phase48_five_scalar (z t y d v : Nat)
    (hz : z≤18) (ht : t≤1) (hy : y≤18) (hd : d≤1) (hv : v≤1)
    (hzr : (z+t)/10=1)
    (hydef : y=(z+1)%10+(z+t)%10)
    (hvdef : v=(y+d)/10)
    (hhead : (y+1)%10+2+v=6) :
    (z=11 ∧ t=0 ∧ y=3 ∧ v=0) ∨
      (z=15 ∧ t=1 ∧ y=12 ∧ v=1) := by
  have hz9 : 9≤z := by omega
  by_cases hzEq : z=9
  · have ht1 : t=1 := by omega
    have hy0 : y=0 := by
      simpa only [hzEq,ht1,Nat.reduceAdd,Nat.reduceMod] using hydef
    omega
  · have hz10 : 10≤z := by omega
    have hzm : (z+1)%10+10=z+1 := by omega
    have hztm : (z+t)%10+10=z+t := by omega
    have hlinear : y+19=z+z+t := by omega
    by_cases hv0 : v=0
    · have hy3 : y=3 := by omega
      have hz11 : z=11 := by omega
      have ht0 : t=0 := by omega
      exact Or.inl ⟨hz11,ht0,hy3,hv0⟩
    · have hv1 : v=1 := by omega
      have hy12 : y=12 := by omega
      have hz15 : z=15 := by omega
      have ht1 : t=1 := by omega
      exact Or.inr ⟨hz15,ht1,hy12,hv1⟩

private theorem phase46_five_scalar (w t n d z : Nat)
    (hw : w≤14) (ht : t≤1) (hd : d≤1)
    (hwr : (w+t)/10=1)
    (hndef : n=w%10+(w+t)%10)
    (hzdef : z=(n+1)%10+7+(n+d)/10)
    (hz : z=11 ∨ z=15) :
    (w=11 ∧ t=1 ∧ n=3 ∧ z=11) ∨
      (w=13 ∧ t=1 ∧ n=7 ∧ z=15) := by
  have hw9 : 9≤w := by omega
  by_cases hwEq : w=9
  · have ht1 : t=1 := by omega
    have hn9 : n=9 := by
      simpa only [hwEq,ht1,Nat.reduceAdd,Nat.reduceMod] using hndef
    omega
  · have hw10 : 10≤w := by omega
    have hwm : w%10+10=w := by omega
    have hwtm : (w+t)%10+10=w+t := by omega
    have hlinear : n+20=w+w+t := by omega
    have hn9 : n≤9 := by omega
    have hn8 : n≤8 := by omega
    have hnd : (n+d)/10=0 := by omega
    have hnm : (n+1)%10=n+1 := by omega
    rcases hz with hz11 | hz15
    · have hn3 : n=3 := by omega
      have hw11 : w=11 := by omega
      have ht1 : t=1 := by omega
      exact Or.inl ⟨hw11,ht1,hn3,hz11⟩
    · have hn7 : n=7 := by omega
      have hw13 : w=13 := by omega
      have ht1 : t=1 := by omega
      exact Or.inr ⟨hw13,ht1,hn7,hz15⟩

private theorem phase44_five_scalar (l t m d w : Nat)
    (hl : 5≤l) (ht : t≤1) (hd : d≤1)
    (hlr : (l+t)/10=0)
    (hm : m=l%10+(l+t)%10)
    (hw : w=(m+1)%10+4+(m+d)/10)
    (hwset : w=11 ∨ w=13) :
    (l=7 ∧ t=1 ∧ m=15 ∧ w=11) ∨
      (l=8 ∧ t=1 ∧ m=17 ∧ w=13) := by
  have hl9 : l≤9 := by omega
  have hlm : l%10=l := by omega
  have hltm : (l+t)%10=l+t := by omega
  have hlinear : m=l+l+t := by omega
  have hm10 : 10≤m := by omega
  have hm18 : m≤18 := by omega
  have hmd : (m+d)/10=1 := by omega
  have hmm : (m+1)%10+10=m+1 := by omega
  rcases hwset with hw11 | hw13
  · have hm15 : m=15 := by omega
    have hl7 : l=7 := by omega
    have ht1 : t=1 := by omega
    exact Or.inl ⟨hl7,ht1,hm15,hw11⟩
  · have hm17 : m=17 := by omega
    have hl8 : l=8 := by omega
    have ht1 : t=1 := by omega
    exact Or.inr ⟨hl8,ht1,hm17,hw13⟩

private theorem phase44_head_formula (M W : List Nat)
    (hM : bounded M) (hMne : M≠[]) (hWne : W≠[])
    (hres : sevenFollowingResidual M 0=W++[16]) :
    (M.headD 0+1)%10+4+exitCarry M.reverse 0=W.headD 0 ∧
      W.headD 0≤14 := by
  have hr : exitCarry M.reverse 0≤1 :=
    exit_bound M.reverse 0 (by decide)
      (fun x hx => hM x (List.mem_reverse.mp hx))
  have heq :
      (M.headD 0+1)%10+4+exitCarry M.reverse 0=W.headD 0 := by
    cases M with
    | nil => exact False.elim (hMne rfl)
    | cons m T =>
      cases W with
      | nil => exact False.elim (hWne rfl)
      | cons w R =>
        have hh := congrArg (fun A : List Nat => A.headD 0) hres
        have hh' : (m+1)%10+(4+exitCarry (m::T).reverse 0)=w := by
          simpa only [sevenFollowingResidual,digits,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons,Nat.add_zero] using hh
        simpa only [List.headD_cons,Nat.add_assoc] using hh'
  refine ⟨heq,?_⟩
  have hm : (M.headD 0+1)%10<10 := Nat.mod_lt _ (by decide)
  omega

/-- The whole terminal4 equation fixes both actual head alternatives. -/
theorem phase48_five_complete (Z Y H : List Nat)
    (hZ : bounded Z) (hY : bounded Y) (hZne : Z≠[])
    (hZr : exitCarry Z.reverse 1=1)
    (hYdef : Y=aligned Z 1 1)
    (hres : sevenPhase48Residual Y 12=H++[4])
    (hH : H.headD 0=6) :
    (Z.headD 0=11 ∧ exitCarry Z.tail.reverse 1=0 ∧
      Y.headD 0=3 ∧ exitCarry Y.reverse 0=0) ∨
    (Z.headD 0=15 ∧ exitCarry Z.tail.reverse 1=1 ∧
      Y.headD 0=12 ∧ exitCarry Y.reverse 0=1) := by
  cases Z with
  | nil => exact False.elim (hZne rfl)
  | cons z P =>
    have hP : bounded P := by
      intro x hx
      exact hZ x (List.mem_cons_of_mem z hx)
    have hz : z≤18 := hZ z List.mem_cons_self
    have ht : exitCarry P.reverse 1≤1 :=
      exit_bound P.reverse 1 (by decide)
        (fun x hx => hP x (List.mem_reverse.mp hx))
    let y := (z+1)%10+(z+exitCarry P.reverse 1)%10
    let B := aligned P ((z+1)/10) 1
    have hYword : Y=y::B := by
      simpa only [y,B] using hYdef.trans (aligned_cons z P 1 1)
    have hyhead : Y.headD 0=y := by simp only [hYword,List.headD_cons]
    have hy : y≤18 := hY y (by rw [hYword]; simp)
    have hB : bounded B := by
      intro x hx
      apply hY x
      rw [hYword]
      exact List.mem_cons_of_mem y hx
    have hd : exitCarry B.reverse 0≤1 :=
      exit_bound B.reverse 0 (by decide)
        (fun x hx => hB x (List.mem_reverse.mp hx))
    have hv : exitCarry Y.reverse 0≤1 :=
      exit_bound Y.reverse 0 (by decide)
        (fun x hx => hY x (List.mem_reverse.mp hx))
    have hzr : (z+exitCarry P.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hZr
    have hvdef : exitCarry Y.reverse 0=
        (y+exitCarry B.reverse 0)/10 := by
      simp only [hYword,List.reverse_cons,exit_append,exitCarry]
    have hpad : (12+exitCarry Y.reverse 0)%10=
        2+exitCarry Y.reverse 0 := by omega
    have hh : (y+1)%10+((12+exitCarry Y.reverse 0)%10)=H.headD 0 := by
      cases H with
      | nil =>
        have hz0 : (0:Nat)=6 := by simpa only [List.headD_nil] using hH
        omega
      | cons h R =>
        have he := congrArg (fun A : List Nat => A.headD 0) hres
        simpa only [sevenPhase48Residual,hYword,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons] using he
    have hhead : (y+1)%10+2+exitCarry Y.reverse 0=6 := by
      rw [hpad] at hh
      omega
    have hrows := phase48_five_scalar z (exitCarry P.reverse 1)
      y (exitCarry B.reverse 0) (exitCarry Y.reverse 0)
      hz ht hy hd hv hzr rfl hvdef hhead
    simpa only [List.headD_cons,List.tail_cons,hyhead] using hrows

/-- The actual phase44 upper bound rules out the larger phase46 preimages. -/
theorem phase46_five_complete (W N Z : List Nat)
    (hW : bounded W) (hN : bounded N) (hWne : W≠[])
    (hWr : exitCarry W.reverse 1=1) (hW14 : W.headD 0≤14)
    (hNdef : N=aligned W 0 1)
    (hZdef : Z=sevenPhase46Residual N 0 1)
    (hZheads : Z.headD 0=11 ∨ Z.headD 0=15) :
    (W.headD 0=11 ∧ exitCarry W.tail.reverse 1=1 ∧
      N.headD 0=3 ∧ Z.headD 0=11) ∨
    (W.headD 0=13 ∧ exitCarry W.tail.reverse 1=1 ∧
      N.headD 0=7 ∧ Z.headD 0=15) := by
  cases W with
  | nil => exact False.elim (hWne rfl)
  | cons w P =>
    have hP : bounded P := by
      intro x hx
      exact hW x (List.mem_cons_of_mem w hx)
    have ht : exitCarry P.reverse 1≤1 :=
      exit_bound P.reverse 1 (by decide)
        (fun x hx => hP x (List.mem_reverse.mp hx))
    let n := w%10+(w+exitCarry P.reverse 1)%10
    let B := aligned P (w/10) 1
    have hNword : N=n::B := by
      simpa only [Nat.add_zero,n,B] using hNdef.trans (aligned_cons w P 0 1)
    have hnhead : N.headD 0=n := by simp only [hNword,List.headD_cons]
    have hB : bounded B := by
      intro x hx
      apply hN x
      rw [hNword]
      exact List.mem_cons_of_mem n hx
    have hd : exitCarry B.reverse 1≤1 :=
      exit_bound B.reverse 1 (by decide)
        (fun x hx => hB x (List.mem_reverse.mp hx))
    have hwr : (w+exitCarry P.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hWr
    have hzdef : Z.headD 0=
        (n+1)%10+7+(n+exitCarry B.reverse 1)/10 := by
      have hh := congrArg (fun A : List Nat => A.headD 0) hZdef
      simpa only [sevenPhase46Residual,hNword,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,exit_append,
        exitCarry,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero,Nat.add_assoc] using hh
    have hrows := phase46_five_scalar w (exitCarry P.reverse 1)
      n (exitCarry B.reverse 1) (Z.headD 0)
      hW14 ht hd hwr rfl hzdef hZheads
    simpa only [List.headD_cons,List.tail_cons,hnhead] using hrows

/-- The earlier full phase42 lower bound removes the two smaller source rows. -/
theorem phase44_five_complete (L M W : List Nat)
    (hL : bounded L) (hM : bounded M) (hWne : W≠[])
    (hL5 : 5≤L.headD 0) (hLr : exitCarry L.reverse 0=0)
    (hMdef : M=aligned L 0 0)
    (hres : sevenFollowingResidual M 0=W++[16])
    (hWheads : W.headD 0=11 ∨ W.headD 0=13) :
    exitCarry M.reverse 0=1 ∧
      ((L.headD 0=7 ∧ exitCarry L.tail.reverse 0=1 ∧
          M.headD 0=15 ∧ W.headD 0=11) ∨
       (L.headD 0=8 ∧ exitCarry L.tail.reverse 0=1 ∧
          M.headD 0=17 ∧ W.headD 0=13)) := by
  cases L with
  | nil => simp only [List.headD_nil] at hL5; omega
  | cons l P =>
    have hP : bounded P := by
      intro x hx
      exact hL x (List.mem_cons_of_mem l hx)
    have ht : exitCarry P.reverse 0≤1 :=
      exit_bound P.reverse 0 (by decide)
        (fun x hx => hP x (List.mem_reverse.mp hx))
    let m := l%10+(l+exitCarry P.reverse 0)%10
    let B := aligned P (l/10) 0
    have hMword : M=m::B := by
      simpa only [Nat.add_zero,m,B] using hMdef.trans (aligned_cons l P 0 0)
    have hmhead : M.headD 0=m := by simp only [hMword,List.headD_cons]
    have hMne : M≠[] := by
      intro hn
      have hb : m::B=[] := hMword.symm.trans hn
      cases hb
    have hB : bounded B := by
      intro x hx
      apply hM x
      rw [hMword]
      exact List.mem_cons_of_mem m hx
    have hd : exitCarry B.reverse 0≤1 :=
      exit_bound B.reverse 0 (by decide)
        (fun x hx => hB x (List.mem_reverse.mp hx))
    have hlr : (l+exitCarry P.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hLr
    have hmreverse : exitCarry M.reverse 0=
        (m+exitCarry B.reverse 0)/10 := by
      simp only [hMword,List.reverse_cons,exit_append,exitCarry]
    have hformula := phase44_head_formula M W hM hMne hWne hres
    have hw : W.headD 0=(m+1)%10+4+(m+exitCarry B.reverse 0)/10 := by
      simpa only [hmhead,hmreverse] using hformula.1.symm
    have hrows := phase44_five_scalar l (exitCarry P.reverse 0)
      m (exitCarry B.reverse 0) (W.headD 0)
      hL5 ht hd hlr rfl hw hWheads
    have hmset : m=15 ∨ m=17 := by
      rcases hrows with ⟨_,_,hm,_⟩ | ⟨_,_,hm,_⟩
      · exact Or.inl hm
      · exact Or.inr hm
    have hmout : (m+exitCarry B.reverse 0)/10=1 := by omega
    refine ⟨hmreverse.trans hmout,?_⟩
    simpa only [List.headD_cons,List.tail_cons,hmhead] using hrows

/-- All three complete residuals concern the same actual word chain. -/
theorem seven_five_complete_rows (L M W N Z Y H : List Nat)
    (hL : bounded L) (hM : bounded M) (hW : bounded W)
    (hN : bounded N) (hZ : bounded Z) (hY : bounded Y)
    (hMne : M≠[]) (hWne : W≠[]) (hZne : Z≠[])
    (hL5 : 5≤L.headD 0) (hLr : exitCarry L.reverse 0=0)
    (hWr : exitCarry W.reverse 1=1) (hZr : exitCarry Z.reverse 1=1)
    (hMdef : M=aligned L 0 0) (hNdef : N=aligned W 0 1)
    (hYdef : Y=aligned Z 1 1)
    (h44 : sevenFollowingResidual M 0=W++[16])
    (h46 : Z=sevenPhase46Residual N 0 1)
    (h48 : sevenPhase48Residual Y 12=H++[4]) (hH6 : H.headD 0=6) :
    exitCarry M.reverse 0=1 ∧
      EarlierFiveRows (L.headD 0) (exitCarry L.tail.reverse 0)
        (M.headD 0) (W.headD 0) (exitCarry W.tail.reverse 1)
        (N.headD 0) (Z.headD 0) (exitCarry Z.tail.reverse 1)
        (Y.headD 0) (exitCarry Y.reverse 0) := by
  have h48rows := phase48_five_complete Z Y H hZ hY hZne hZr hYdef h48 hH6
  have hZheads : Z.headD 0=11 ∨ Z.headD 0=15 := by
    rcases h48rows with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hW14 := (phase44_head_formula M W hM hMne hWne h44).2
  have h46rows := phase46_five_complete W N Z hW hN hWne hWr hW14 hNdef h46 hZheads
  have hWheads : W.headD 0=11 ∨ W.headD 0=13 := by
    rcases h46rows with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have h44rows := phase44_five_complete L M W hL hM hWne hL5 hLr hMdef h44 hWheads
  refine ⟨h44rows.1,?_⟩
  rcases h48rows with h48a | h48a <;>
    rcases h46rows with h46a | h46a <;>
    rcases h44rows.2 with h44a | h44a <;>
    simp only [EarlierFiveRows] <;> omega

abbrev SevenFiveEarlierTrace (Q : Nat → List Nat) : Prop :=
  ∃ L M W N Z Y H : List Nat,
    Q 43=6::7::L ∧ Q 45=8::8::W ∧ Q 46=(17::N)++[14] ∧
    Q 47=15::Z ∧ Q 48=12::Y ∧ Q 49=5::H ∧
    M=aligned L 0 0 ∧ N=aligned W 0 1 ∧ Y=aligned Z 1 1 ∧
    sevenFollowingResidual M 0=W++[16] ∧
    Z=sevenPhase46Residual N 0 1 ∧
    sevenPhase48Residual Y 12=H++[4] ∧ exitCarry M.reverse 0=1 ∧
    EarlierFiveRows (L.headD 0) (exitCarry L.tail.reverse 0)
      (M.headD 0) (W.headD 0) (exitCarry W.tail.reverse 1)
      (N.headD 0) (Z.headD 0) (exitCarry Z.tail.reverse 1)
      (Y.headD 0) (exitCarry Y.reverse 0)

abbrev SevenFiveEarlierCompleteTrace (Q : Nat → List Nat) : Prop :=
  (SevenContinuationTrace Q ∧ FiveHeadCompleteTrace Q ∧ SevenFiveHeadTrace Q) ∧
    SevenPhase42LowerTrace Q ∧ SevenFiveEarlierTrace Q

private theorem seven_head_five_row (c q r a b v z k : Nat)
    (hrows : SevenLaterRows c q r a b v z k) (hz : z=5) :
    c=0 ∧ q=1 ∧ r=1 := by
  unfold SevenLaterRows at hrows
  rcases hrows with h | h | h
  · rcases h with ⟨_,_,_,_,_,_,hz2,_⟩
    omega
  · exact ⟨h.1,h.2.1,h.2.2.1⟩
  · rcases h with ⟨_,_,_,_,_,hz7,_⟩
    omega

private theorem seven_five_earlier_sources
    (Q : Nat → List Nat) (hPrior : SevenContinuationTrace Q)
    (hHead : SevenFiveHeadTrace Q) (hLower : SevenPhase42LowerTrace Q)
    (h5 : (Q 49).headD 0=5) : SevenFiveEarlierTrace Q := by
  obtain ⟨hHead12,hSix,hRows,h50,h47,h5153,h4952,hActual⟩ := hPrior
  obtain ⟨h39,h39r,h41seven,h41r,L,U,W,V,c,hQ43,hL,hLne,hcdef,hcb,
    hQ44,hQ45,hU,hUne,hUf,hUr,hUword,hW,hWne,hWf,hWrb,hCimp,
    hVword,hV,hQ46,hFull46,hQ47inner,hQ48,hFull48,
    hFollowing,h46,h48,hLater⟩ := hActual
  have hrow := seven_head_five_row c (exitCarry W.reverse 1)
    (exitCarry (Q 47).tail.reverse 1) ((Q 47).headD 0)
    ((Q 48).headD 0) (exitCarry (Q 48).tail.reverse 0)
    ((Q 49).headD 0) (exitCarry (Q 49).tail.reverse 0) hLater h5
  have hc0 : c=0 := hrow.1
  have hWr : exitCarry W.reverse 1=1 := hrow.2.1
  have hZrActual : exitCarry (Q 47).tail.reverse 1=1 := hrow.2.2
  have hLr : exitCarry L.reverse 0=0 := hcdef.symm.trans hc0
  obtain ⟨C42,N42,L42,h41word,hC42,hC42ne,hC42f,hC42r,hN42,
    hN42b,hN42ne,h42word,h43word,hL42,hL42ne,
    hMap42,hRes42,hNC,hLN,hLowL,hLowQ⟩ := hLower
  have hL5 : 5≤L.headD 0 := by
    simpa only [hQ43,List.tail_cons] using hLowQ
  obtain ⟨hSixTail,Li,M,ci,Wi,hKinner,hLi,hLine,hLif,hLir,hcib,
    hMdef,hM,hMne,hKAligned,hUinner,hWi,hWine,hWif,hWir,hciImp,
    h44res,hMW,hLW⟩ := hFollowing
  have hLiSame : Li=L := (List.cons.inj hKinner).2.symm
  have hci0 : ci=0 := by
    have hh := hLir
    rw [hLiSame,hLr] at hh
    exact hh.symm
  have hUactual : U=8::W := by
    simpa only [hc0,Nat.add_zero] using hUword
  have hUinner0 : U=8::Wi := by
    simpa only [hci0,Nat.add_zero] using hUinner
  have hWiSame : Wi=W := (List.cons.inj (hUinner0.symm.trans hUactual)).2
  have hMactual : M=aligned L 0 0 := by
    simpa only [hLiSame] using hMdef
  have h44actual : sevenFollowingResidual M 0=W++[16] := by
    simpa only [hci0,hWiSame] using h44res
  have h45actual : Q 45=8::8::W :=
    hQ45.trans (congrArg (List.cons 8) hUactual)
  have h46actual : SevenPhase46Sources W V (Q 47) 0 1 := by
    simpa only [hc0,hWr] using h46
  obtain ⟨N,Z,hNdef,hN,hNne,hNW,hVinner,h47inner,hZdef,hZ,
    hZlen,hZW,hZf⟩ := h46actual
  have hVactual : V=17::N := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hVinner
  have h46word : Q 46=(17::N)++[14] := by
    simpa only [hVactual] using hQ46
  have h47word : Q 47=15::Z := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using h47inner
  have hZr : exitCarry Z.reverse 1=1 := by
    simpa only [h47word,List.tail_cons] using hZrActual
  have h48actual : SevenPhase48Sources Z (Q 48) (Q 49) 0 1 := by
    simpa only [h47word,List.tail_cons,hc0,hWr] using h48
  obtain ⟨h48Aligned,h48Full,r,b,z,Y,H,hrdef,hrb,hbdef,hbmin,hbmax,
    hYdef,hY,hYZ,h48word,h49word,hH,hHlen,hHZ,hHf,hHrb,
    h48res,h48rows⟩ := h48actual
  have hr1 : r=1 := hrdef.trans hZr
  have hb12 : b=12 := by
    simpa only [hr1,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hbdef
  have hz5 : z=5 := by
    have hh : (Q 49).headD 0=z := by
      simpa only [List.headD_cons] using
        congrArg (fun A : List Nat => A.headD 0) h49word
    exact hh.symm.trans h5
  have h48word12 : Q 48=12::Y := by
    simpa only [hb12] using h48word
  have h49word5 : Q 49=5::H := by
    simpa only [hz5] using h49word
  have hH6 : H.headD 0=6 := by
    simpa only [h49word5,List.tail_cons] using hHead.1
  have h48res12 : sevenPhase48Residual Y 12=H++[4] := by
    simpa only [hb12] using h48res
  have hZne : Z≠[] := by
    intro hn
    have hh := hZlen
    rw [hn,List.length_nil] at hh
    omega
  have hnew := seven_five_complete_rows L M W N Z Y H
    hL hM hW hN hZ hY hMne hWne hZne hL5 hLr hWr hZr
    hMactual hNdef hYdef h44actual hZdef h48res12 hH6
  exact ⟨L,M,W,N,Z,Y,H,hQ43,h45actual,h46word,h47word,h48word12,
    h49word5,hMactual,hNdef,hYdef,h44actual,hZdef,h48res12,hnew.1,hnew.2⟩

/-- The two rows retain every prior predicate and all three complete maps. -/
theorem returning_phase43_seven_five_earlier_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) (h5 : (Q 49).headD 0=5) :
    SevenFiveEarlierCompleteTrace Q := by
  have hkeep := returning_phase43_seven_five_same_j Q h hsix hp hk7 h5
  have hlow := (returning_phase43_seven_phase42_lower Q h hsix hp hk7).2
  exact ⟨hkeep,hlow,seven_five_earlier_sources Q hkeep.1 hkeep.2.2 hlow h5⟩

/-- The original terminal2 and second9 premises remain explicit. -/
theorem returning_phase12_two_second9_seven_five_earlier_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) (h5 : (Q 49).headD 0=5) :
    SecondNineContinuationTrace Q ∧ SevenFiveEarlierCompleteTrace Q := by
  have hkeep := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  have hsix : (Q 37).tail.headD 0=6 := hkeep.1.2.1.2.2.1
  have hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6 := hkeep.2.2.2.2.1
  exact ⟨hkeep,returning_phase43_seven_five_earlier_rows Q h hsix hp hk7 h5⟩

end PhaseFortyThreeSevenFiveEarlierRows
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenFiveEarlierRows.phase48_five_complete
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenFiveEarlierRows.phase46_five_complete
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenFiveEarlierRows.phase44_five_complete
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenFiveEarlierRows.seven_five_complete_rows
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenFiveEarlierRows.returning_phase43_seven_five_earlier_rows
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenFiveEarlierRows.returning_phase12_two_second9_seven_five_earlier_rows
