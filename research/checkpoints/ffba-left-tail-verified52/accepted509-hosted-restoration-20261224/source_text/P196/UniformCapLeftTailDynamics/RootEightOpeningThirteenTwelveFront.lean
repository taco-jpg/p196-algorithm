import P196.UniformCapLeftTailDynamics.RootEightPhaseZeroOneTwoComplete
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveSevenNonneutralUpper

/-! A complete opening-side peel in the phase7 thirteen/twelve arm.
Every inverse call uses the actual forward inlet and reverse tail carry.
The phase6 terminal4 and all earlier opening words remain explicit. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace OpeningThirteenTwelve
open PhaseSixSevenComplete

abbrev SixFronts (a b m n t p c : Nat) : Prop :=
  (a=7 ∧ b=3 ∧ m=6 ∧ n=6 ∧ t=3 ∧ p=3 ∧ c=0) ∨
  (a=7 ∧ b=3 ∧ m=6 ∧ n=15 ∧ t=3 ∧ p=7 ∧ c=1) ∨
  (a=7 ∧ b=3 ∧ m=15 ∧ n=6 ∧ t=7 ∧ p=13 ∧ c=0) ∨
  (a=7 ∧ b=3 ∧ m=15 ∧ n=15 ∧ t=7 ∧ p=17 ∧ c=1) ∨
  (a=16 ∧ b=7 ∧ m=6 ∧ n=6 ∧ t=13 ∧ p=2 ∧ c=1) ∨
  (a=16 ∧ b=7 ∧ m=6 ∧ n=15 ∧ t=13 ∧ p=7 ∧ c=0)

private theorem residual_six_fifteen_head_bound
    (K : List Nat) (n : Nat) (hK : bounded K) (hn : n=6 ∨ n=15) :
    (phase6Residual K n).headD 0≤16 ∧
      (n=15 → (phase6Residual K n).headD 0≤15) := by
  cases K with
  | nil =>
    rcases hn with rfl|rfl <;>
      simp [phase6Residual,digits,exitCarry]
  | cons r L =>
    have hc : exitCarry (r::L).reverse 0≤1 :=
      exit_bound (r::L).reverse 0 (by decide)
        (fun x hx => hK x (List.mem_reverse.mp hx))
    have hdigit : (r+n/10)%10<10 := Nat.mod_lt _ (by decide)
    have hpad : (n+exitCarry (r::L).reverse 0)%10≤7 := by
      rcases hn with rfl|rfl <;> omega
    have hpad15 : n=15 → (n+exitCarry (r::L).reverse 0)%10≤6 := by
      intro he
      subst n
      omega
    constructor
    · change (r+n/10)%10+(n+exitCarry (r::L).reverse 0)%10≤16
      omega
    · intro he
      change (r+n/10)%10+(n+exitCarry (r::L).reverse 0)%10≤15
      have hp := hpad15 he
      omega

/-- The actual quotient, rather than an independently chosen carry,
recovers the next source cell and peels the entire terminal4 equation. -/
theorem phase6_six_fifteen_residual_twelve
    (G F : List Nat) (m : Nat) (hG : bounded G) (hm : m=6 ∨ m=15)
    (hfull : phase6Residual G m=(12::F)++[4]) :
    ∃ n K, bounded K ∧ K≠[] ∧ F≠[] ∧ G=n::K ∧
      (n=6 ∨ n=15) ∧ (n+m/10)/10=n/10 ∧
      phase6Residual K n=F++[4] ∧
      exitCarry G.reverse 0=(n+exitCarry K.reverse 0)/10 ∧
      F.headD 0≤16 ∧ (n=15 → F.headD 0≤15) := by
  cases G with
  | nil =>
    have he := congrArg (fun W : List Nat => W.headD 0) hfull
    rcases hm with rfl|rfl <;>
      simp [phase6Residual,digits,exitCarry] at he
  | cons n K =>
    have hn18 : n≤18 := hG n List.mem_cons_self
    have hK : bounded K := by
      intro x hx
      exact hG x (List.mem_cons_of_mem n hx)
    let c := exitCarry K.reverse 0
    have hc : c≤1 := exit_bound K.reverse 0 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
    have hrev : exitCarry (n::K).reverse 0=(n+c)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,c]
    have hcell : (n+m/10)%10+(m+(n+c)/10)%10=12 := by
      have he := congrArg (fun W : List Nat => W.headD 0) hfull
      have he' : (phase6Residual (n::K) m).headD 0=12 := by
        simpa only [List.cons_append,List.headD_cons] using he
      change (n+m/10)%10+(m+exitCarry (n::K).reverse 0)%10=12 at he'
      simpa only [hrev] using he'
    have hq : (n+c)/10≤1 := by omega
    have hn : n=6 ∨ n=15 := by
      apply ffba_phase6_digit_preimage n c 6 hn18 hc (by decide)
      rcases hm with rfl|rfl
      · have hmod : (6+(n+c)/10)%10=6+(n+c)/10 :=
          Nat.mod_eq_of_lt (by omega)
        simp only [Nat.reduceDiv,Nat.add_zero,hmod] at hcell
        exact Or.inl (by omega)
      · have hmod : (15+(n+c)/10)%10=5+(n+c)/10 := by omega
        simp only [Nat.reduceDiv,hmod] at hcell
        exact Or.inr (by omega)
    have hk : (n+m/10)/10=n/10 := by
      rcases hm with rfl|rfl <;> rcases hn with rfl|rfl <;> decide
    have hraw := ffba_next_head_residual_cons K n m hk
    have htail : phase6Residual K n=F++[4] := by
      have he := congrArg List.tail hfull
      simpa only [hraw,List.cons_append,List.tail_cons] using he
    have hKne : K≠[] := by
      intro he
      have hlast := congrArg (fun W : List Nat => W.getLastD 0) htail
      rw [he] at hlast
      rcases hn with rfl|rfl <;>
        simp [phase6Residual,digits,exitCarry,List.getLastD_concat] at hlast
    have hFne : F≠[] := by
      intro he
      have hlen := congrArg List.length htail
      rw [he] at hlen
      have hsize : (phase6Residual K n).length=K.length+1 := by
        simp [phase6Residual,List.length_zipWith,digits_length,Nat.add_comm]
      rw [hsize] at hlen
      cases K with
      | nil => exact hKne rfl
      | cons k L =>
        have hlen' : L.length+1+1=1 := by
          simpa only [List.nil_append,List.length_singleton,List.length_cons,
            List.length_nil] using hlen
        omega
    have hb := residual_six_fifteen_head_bound K n hK hn
    have hFb : F.headD 0≤16 ∧ (n=15 → F.headD 0≤15) := by
      rw [htail] at hb
      cases F with
      | nil => exact False.elim (hFne rfl)
      | cons f L =>
        simpa only [List.cons_append,List.headD_cons] using hb
    exact ⟨n,K,hK,hKne,hFne,rfl,hn,hk,htail,hrev,hFb.1,hFb.2⟩

private theorem aligned_head_with_ports
    (H K : List Nat) (l r n p c : Nat) (hH : bounded H) (hl : l≤1)
    (hf : exitCarry H l=1) (hr : exitCarry H.reverse 1=r)
    (hp : p≤18) (hc : c≤1) (hout : (p+c)/10=r)
    (hcell : (p+l)%10+(p+c)%10=n) (hne : n≠9)
    (hmap : N152CarrySeparation.NeutralRunInverse.aligned H l 1=n::K) :
    ∃ J, bounded J ∧ H=p::J ∧ exitCarry J.reverse 1=c ∧
      exitCarry J ((p+l)/10)=1 ∧
      K=N152CarrySeparation.NeutralRunInverse.aligned J ((p+l)/10) 1 := by
  cases H with
  | nil =>
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits] at hmap
  | cons x J =>
    have hx : x≤18 := hH x List.mem_cons_self
    have hJ : bounded J := by
      intro y hy
      exact hH y (List.mem_cons_of_mem x hy)
    let q := exitCarry J.reverse 1
    have hq : q≤1 := exit_bound J.reverse 1 (by decide)
      (fun y hy => hJ y (List.mem_reverse.mp hy))
    have hqr : (x+q)/10=r := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hr
    have hfirst : (x+l)%10+(x+q)%10=n := by
      have he := congrArg (fun W : List Nat => W.headD 0) hmap
      simpa only [aligned_cons,List.headD_cons,q] using he
    obtain ⟨hxp,hqc⟩ := nonnine_cell_unique x p l q c hx hp hl hq hc
      (hqr.trans hout.symm) (hfirst.trans hcell.symm)
      (by simpa only [hfirst] using hne)
    subst x
    have hJr : exitCarry J.reverse 1=c := by simpa only [q] using hqc
    have hJf : exitCarry J ((p+l)/10)=1 := by
      simpa only [exitCarry] using hf
    have hrest : K=N152CarrySeparation.NeutralRunInverse.aligned J ((p+l)/10) 1 := by
      have he := congrArg (fun W : List Nat => W.tail) hmap
      have he' : N152CarrySeparation.NeutralRunInverse.aligned J ((p+l)/10) 1=K := by
        simpa only [aligned_cons,List.tail_cons] using he
      exact he'.symm
    exact ⟨J,hJ,rfl,hJr,hJf,hrest⟩

/-- The six rows retain both true low inlets and the actual reverse
carry of the next phase5 tail. The excluded t=17 row uses the supplied
same-word upper bound; it is not removed by a free scalar choice. -/
theorem phase5_thirteen_twelve_two_cell_preimage
    (H K : List Nat) (a b m t n : Nat) (hH : bounded H)
    (hf : exitCarry H (t/10)=1)
    (hrow : PhaseFiveSevenNonneutralFront.EightFronts
      a b 6 m t (exitCarry H.reverse 1))
    (hupper : b=7 → t≤16) (hn : n=6 ∨ n=15)
    (hmap : N152CarrySeparation.NeutralRunInverse.aligned H (t/10) 1=n::K) :
    ∃ p J, bounded J ∧ H=p::J ∧
      SixFronts a b m n t p (exitCarry J.reverse 1) ∧
      exitCarry J ((p+t/10)/10)=1 ∧
      K=N152CarrySeparation.NeutralRunInverse.aligned J ((p+t/10)/10) 1 := by
  rcases hrow with
    ⟨_,_,hd,_,_,_⟩|⟨_,_,hd,_,_,_⟩|
    ⟨rfl,rfl,_,rfl,rfl,hHr⟩|⟨rfl,rfl,_,rfl,rfl,hHr⟩|
    ⟨_,_,hd,_,_,_⟩|⟨_,_,hd,_,_,_⟩|
    ⟨rfl,rfl,_,rfl,rfl,hHr⟩|⟨rfl,rfl,_,rfl,rfl,hHr⟩
  · omega
  · omega
  · rcases hn with rfl|rfl
    · obtain ⟨J,hJ,hword,hJr,hJf,hrest⟩ :=
        aligned_head_with_ports H K 0 0 6 3 0 hH (by decide) hf hHr
          (by decide) (by decide) (by decide) (by decide) (by decide) hmap
      have hs : SixFronts 7 3 6 6 3 3 (exitCarry J.reverse 1) := by
        simpa only [hJr] using (show SixFronts 7 3 6 6 3 3 0 from by decide)
      exact ⟨3,J,hJ,hword,hs,hJf,hrest⟩
    · obtain ⟨J,hJ,hword,hJr,hJf,hrest⟩ :=
        aligned_head_with_ports H K 0 0 15 7 1 hH (by decide) hf hHr
          (by decide) (by decide) (by decide) (by decide) (by decide) hmap
      have hs : SixFronts 7 3 6 15 3 7 (exitCarry J.reverse 1) := by
        simpa only [hJr] using (show SixFronts 7 3 6 15 3 7 1 from by decide)
      exact ⟨7,J,hJ,hword,hs,hJf,hrest⟩
  · rcases hn with rfl|rfl
    · obtain ⟨J,hJ,hword,hJr,hJf,hrest⟩ :=
        aligned_head_with_ports H K 0 1 6 13 0 hH (by decide) hf hHr
          (by decide) (by decide) (by decide) (by decide) (by decide) hmap
      have hs : SixFronts 7 3 15 6 7 13 (exitCarry J.reverse 1) := by
        simpa only [hJr] using (show SixFronts 7 3 15 6 7 13 0 from by decide)
      exact ⟨13,J,hJ,hword,hs,hJf,hrest⟩
    · obtain ⟨J,hJ,hword,hJr,hJf,hrest⟩ :=
        aligned_head_with_ports H K 0 1 15 17 1 hH (by decide) hf hHr
          (by decide) (by decide) (by decide) (by decide) (by decide) hmap
      have hs : SixFronts 7 3 15 15 7 17 (exitCarry J.reverse 1) := by
        simpa only [hJr] using (show SixFronts 7 3 15 15 7 17 1 from by decide)
      exact ⟨17,J,hJ,hword,hs,hJf,hrest⟩
  · omega
  · omega
  · rcases hn with rfl|rfl
    · obtain ⟨J,hJ,hword,hJr,hJf,hrest⟩ :=
        aligned_head_with_ports H K 1 0 6 2 1 hH (by decide) hf hHr
          (by decide) (by decide) (by decide) (by decide) (by decide) hmap
      have hs : SixFronts 16 7 6 6 13 2 (exitCarry J.reverse 1) := by
        simpa only [hJr] using (show SixFronts 16 7 6 6 13 2 1 from by decide)
      exact ⟨2,J,hJ,hword,hs,hJf,hrest⟩
    · obtain ⟨J,hJ,hword,hJr,hJf,hrest⟩ :=
        aligned_head_with_ports H K 1 0 15 7 0 hH (by decide) hf hHr
          (by decide) (by decide) (by decide) (by decide) (by decide) hmap
      have hs : SixFronts 16 7 6 15 13 7 (exitCarry J.reverse 1) := by
        simpa only [hJr] using (show SixFronts 16 7 6 15 13 7 0 from by decide)
      exact ⟨7,J,hJ,hword,hs,hJf,hrest⟩
  · have hbad : 17≤16 := hupper rfl
    omega

end OpeningThirteenTwelve

/-- One original opening witness is retained through every phase0--8
equation before the correlated phase5/6 second-cell information is added. -/
theorem returning_phase0_seven_thirteen_twelve_complete_front
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (F7 : List Nat)
    (hrow7 : Q 7=8::13::12::F7) :
    ∃ U a A b B v C u D x E q G y F, bounded U ∧ U≠[] ∧ Q 7=8::U ∧
      exitCarry U.reverse 0=1 ∧ exitCarry U 0=0 ∧
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
      exitCarry (Q 8) 1=0 ∧
      bounded A ∧ A≠[] ∧ Q 6=a::A ∧ (a=7 ∨ a=16) ∧
      PhaseSixSevenComplete.phase6Prefix (Q 6)=Q 7++[4] ∧
      PhaseSixSevenComplete.phase6Residual A a=U++[4] ∧
      exitCarry (Q 6) 0=exitCarry A (a/10) ∧
      exitCarry (Q 6).reverse 0=(a+exitCarry A.reverse 0)/10 ∧
      Q 6=N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1 ∧
      exitCarry (Q 5) 1=1 ∧ exitCarry (Q 5).reverse 1=0 ∧
      bounded B ∧ B≠[] ∧ Q 5=b::B ∧
      ((a=7 ∧ b=3 ∧ exitCarry B.reverse 1=0) ∨
       (a=16 ∧ b=7 ∧ exitCarry B.reverse 1=1)) ∧
      exitCarry B 0=1 ∧
      A=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 ∧
      bounded C ∧ C≠[] ∧ Q 4=v::C ∧
      ((b=3 ∧ (v=2 ∨ v=11)) ∨ (b=7 ∧ (v=6 ∨ v=15))) ∧
      PhaseFourFiveComplete.phase4Prefix (Q 4)=Q 5++[10] ∧
      PhaseFourFiveComplete.phase4Residual C v=B++[10] ∧
      exitCarry (Q 4) 0=exitCarry C (v/10) ∧
      exitCarry (Q 4).reverse 1=(v+exitCarry C.reverse 1)/10 ∧
      Q 4=N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1 ∧
      exitCarry (Q 3) 1=1 ∧ exitCarry (Q 3).reverse 1=1 ∧
      bounded D ∧ D≠[] ∧ Q 3=u::D ∧
      ((v=2 ∧ u=10 ∧ exitCarry D.reverse 1=1) ∨
       (v=11 ∧ u=15 ∧ exitCarry D.reverse 1=0) ∨
       (v=6 ∧ u=12 ∧ exitCarry D.reverse 1=1) ∨
       (v=15 ∧ u=17 ∧ exitCarry D.reverse 1=0)) ∧
      exitCarry D 1=1 ∧
      C=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 ∧
      bounded E ∧ E≠[] ∧ Q 2=x::E ∧
      ((u=10 ∧ v=2 ∧ b=3 ∧ a=7 ∧ (x=6 ∨ x=15)) ∨
       (u=12 ∧ v=6 ∧ b=7 ∧ a=16 ∧ (x=8 ∨ x=17))) ∧
      exitCarry D.reverse 1=1 ∧
      PhaseTwoThreeComplete.phase2Prefix (Q 2)=Q 3++[16] ∧
      PhaseTwoThreeComplete.phase2Residual E x=D++[16] ∧
      exitCarry (Q 2) 0=exitCarry E (x/10) ∧
      exitCarry (Q 2).reverse 0=(x+exitCarry E.reverse 0)/10 ∧
      bounded G ∧ G≠[] ∧ Q 0=q::G ∧ (q=8 ∨ q=17 ∨ q=18) ∧
      bounded F ∧ F≠[] ∧ Q 1=y::F ∧
      (((q=8 ∨ q=17) ∧ y=12 ∧ x=6 ∧ u=10 ∧ v=2 ∧ b=3 ∧ a=7) ∨
       (q=18 ∧ y=13 ∧ x=8 ∧ u=12 ∧ v=6 ∧ b=7 ∧ a=16)) ∧
      PhaseZeroOneTwoComplete.phase0Prefix (Q 0)=Q 1++[4] ∧
      PhaseZeroOneTwoComplete.phase0Residual G q=F++[4] ∧
      Q 2=N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0 ∧
      exitCarry (Q 1) 1=0 ∧ exitCarry (Q 1).reverse 0=1 ∧
      exitCarry F.reverse 0=1 ∧ exitCarry F 1=0 ∧
      E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0 ∧
      exitCarry (Q 0) 1=exitCarry G ((q+1)/10) ∧
      exitCarry (Q 0).reverse 0=(q+exitCarry G.reverse 0)/10 ∧
      exitCarry (Q 2).reverse 0=0 ∧ exitCarry (Q 2) 0=exitCarry E 0 ∧
      U=13::12::F7 ∧ bounded F7 ∧
      ∃ m G0 t H n K p J,
        bounded G0 ∧ bounded H ∧ bounded K ∧ bounded J ∧
        K≠[] ∧ J≠[] ∧ F7≠[] ∧
        A=m::G0 ∧ B=t::H ∧ G0=n::K ∧ H=p::J ∧
        (m=6 ∨ m=15) ∧ (n=6 ∨ n=15) ∧
        PhaseFiveSevenNonneutralFront.EightFronts
          a b 6 m t (exitCarry H.reverse 1) ∧
        OpeningThirteenTwelve.SixFronts a b m n t p (exitCarry J.reverse 1) ∧
        exitCarry H (t/10)=1 ∧ exitCarry J ((p+t/10)/10)=1 ∧
        G0=N152CarrySeparation.NeutralRunInverse.aligned H (t/10) 1 ∧
        K=N152CarrySeparation.NeutralRunInverse.aligned J ((p+t/10)/10) 1 ∧
        PhaseSixSevenComplete.phase6Residual G0 m=(12::F7)++[4] ∧
        PhaseSixSevenComplete.phase6Residual K n=F7++[4] ∧
        (n+m/10)/10=n/10 ∧
        exitCarry G0.reverse 0=(n+exitCarry K.reverse 0)/10 ∧
        Q 6=a::m::n::K ∧ Q 5=b::t::p::J ∧
        exitCarry F7 1=0 ∧ F7.headD 0≤16 ∧ (n=15 → F7.headD 0≤15) := by
  obtain ⟨U,a,A,b,B,v,C,u,D,x,E,q,G,y,F,hU,hUne,h7,hUr,hUf,h8,h8f,
      hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
      hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,
      hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,
      hmap3,h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3,
      hE,hEne,h2word,hjoined,hDr,hmap2,hfull2,h2f,h2r,
      hG,hGne,h0word,hq,hF,hFne,h1word,hjoined0,hmap0,hfull0,
      hmap1,h1f,h1r,hFr,hFf,hFalign,h0f',h0r',h2r0,h2f0⟩ :=
    returning_phase0_one_two_three_four_five_six_seven_complete_cut Q h
  have hUword : U=13::12::F7 := (List.cons.inj (h7.symm.trans hrow7)).2
  have hF7 : bounded F7 := by
    intro j hj
    apply hU j
    rw [hUword]
    exact List.mem_cons_of_mem 13 (List.mem_cons_of_mem 12 hj)
  have hUhead : U.headD 0=6+7 := by
    rw [hUword]
    rfl
  obtain ⟨m,G0,hG0,hAword,hm,hpeel,_⟩ :=
    PhaseSevenNextHeadBounds.phase6_head_pair_complete_next_bound
      A U a 6 hA hAne hfront (by decide) (by decide) hfull6 hUhead
  have hm6 : m=6 ∨ m=15 := by simpa only [Nat.reduceAdd] using hm
  have hAmap : N152CarrySeparation.NeutralRunInverse.aligned B 0 1=m::G0 :=
    hrest.symm.trans hAword
  obtain ⟨t,H,hH,hBword,hfronts,hHf,hGimage⟩ :=
    PhaseFiveSevenNonneutralFront.phase5_nonneutral_complete_preimage
      B G0 a b 6 m hB hBf hfront5 (Or.inr rfl) hm hAmap
  have hupper : b=7 → t≤16 := by
    intro hb
    have hs : (Q 5).headD 0=7 := by
      simpa only [h5word,List.headD_cons] using hb
    have hup := (returning_phase5_seven_second_upper Q h hs).1
    simpa only [h5word,hBword,List.tail_cons,List.headD_cons] using hup
  have hpeel12 : PhaseSixSevenComplete.phase6Residual G0 m=(12::F7)++[4] := by
    simpa only [hUword,List.tail_cons] using hpeel
  obtain ⟨n,K,hK,hKne,hF7ne,hGword,hn,hkin,hnext,hGrev,hFbound,hFbound15⟩ :=
    OpeningThirteenTwelve.phase6_six_fifteen_residual_twelve
      G0 F7 m hG0 hm6 hpeel12
  have hHmap : N152CarrySeparation.NeutralRunInverse.aligned H (t/10) 1=n::K :=
    hGimage.symm.trans hGword
  obtain ⟨p,J,hJ,hHword,hsix,hJf,hKimage⟩ :=
    OpeningThirteenTwelve.phase5_thirteen_twelve_two_cell_preimage
      H K a b m t n hH hHf hfronts hupper hn hHmap
  have hJne : J≠[] := by
    intro he
    have hKn : K=[] := by
      simpa [he,N152CarrySeparation.NeutralRunInverse.aligned,digits] using hKimage
    exact hKne hKn
  have hQ6 : Q 6=a::m::n::K := by
    rw [h6word,hAword,hGword]
  have hQ5 : Q 5=b::t::p::J := by
    rw [h5word,hBword,hHword]
  have hF7f : exitCarry F7 1=0 := by
    simpa only [hUword,exitCarry,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hUf
  exact ⟨U,a,A,b,B,v,C,u,D,x,E,q,G,y,F,hU,hUne,h7,hUr,hUf,h8,h8f,
    hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
    hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,
    hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,
    hmap3,h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3,
    hE,hEne,h2word,hjoined,hDr,hmap2,hfull2,h2f,h2r,
    hG,hGne,h0word,hq,hF,hFne,h1word,hjoined0,hmap0,hfull0,
    hmap1,h1f,h1r,hFr,hFf,hFalign,h0f',h0r',h2r0,h2f0,
    hUword,hF7,m,G0,t,H,n,K,p,J,hG0,hH,hK,hJ,hKne,hJne,hF7ne,
    hAword,hBword,hGword,hHword,hm6,hn,hfronts,hsix,hHf,hJf,hGimage,
    hKimage,hpeel12,hnext,hkin,hGrev,hQ6,hQ5,hF7f,hFbound,hFbound15⟩

#print axioms OpeningThirteenTwelve.phase6_six_fifteen_residual_twelve
#print axioms OpeningThirteenTwelve.phase5_thirteen_twelve_two_cell_preimage
#print axioms returning_phase0_seven_thirteen_twelve_complete_front
end UniformCapLeftTailDynamics
