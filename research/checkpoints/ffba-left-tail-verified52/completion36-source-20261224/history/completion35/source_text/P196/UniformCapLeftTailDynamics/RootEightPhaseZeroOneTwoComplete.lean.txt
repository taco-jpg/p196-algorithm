import P196.UniformCapLeftTailDynamics.RootEightPhaseTwoThreeComplete
import P196.UniformCapLeftTailDynamics.OpeningHeads

/-! The complete opening edges retain the actual inlet-zero reverse scans,
the phase0 terminal4 and phase1 terminal8. The accepted root-head domain
is used as 8/17/18, without choosing a root head independently of Q. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseZeroOneTwoComplete

def phase0Prefix (L : List Nat) : List Nat :=
  List.zipWith (·+·) (digits L 1++[2+exitCarry L 1])
    ((3+exitCarry L.reverse 0)::(digits L.reverse 0).reverse)

def phase0Residual (G : List Nat) (q : Nat) : List Nat :=
  List.zipWith (·+·) (digits G ((q+1)/10)++[2+exitCarry G ((q+1)/10)])
    ((q+exitCarry G.reverse 0)%10::(digits G.reverse 0).reverse)

/-- Both actual2 collars reset the reverse scan to zero. The physical
pad3/4 is selected by that same reverse exit, and the full terminal4 remains. -/
theorem phase0_four_complete_prefix
    (L Z : List Nat)
    (h : Accept (leftFrame (tableFrame 0) 0 2 4)
      (L++[2,2]) (Z++[4,4])) :
    phase0Prefix L=Z++[4] := by
  have hL : bounded L := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry L 1≤1 := exit_bound L 1 (by decide) hL
  have hr : exitCarry L.reverse 0≤1 :=
    exit_bound L.reverse 0 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
  have hq : (2+exitCarry L 1)/10=0 := by omega
  have hm : (2+exitCarry L 1)%10=2+exitCarry L 1 := by omega
  have hlo : digits (L++[2,2]) 1=
      digits L 1++[2+exitCarry L 1,2] := by
    simp [digits_append,digits,hq,hm]
  have hhi : (digits (L++[2,2]).reverse 0).reverse=
      (digits L.reverse 0).reverse++[2,2] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (L++[2,2]).reverse 0=exitCarry L.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 0).lowIn=1 := rfl
  have hH0 : (tableFrame 0).highLeft0=[3] := rfl
  have hH1 : (tableFrame 0).highLeft1=[4] := rfl
  have hR : (tableFrame 0).highRight0=[] := rfl
  have hTL : (tableFrame 0).targetLeft=[] := rfl
  have hTR : (tableFrame 0).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (L++[2,2]).reverse 0=0 then
        (tableFrame 0).highLeft0 else (tableFrame 0).highLeft1)=
      [3+exitCarry L.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry L.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry L.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (L++[2,2]) 1 0 [2]
      [3+exitCarry L.reverse 0] []=Z++[4,4,4] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits L 1++[2+exitCarry L 1]).length=
      ((3+exitCarry L.reverse 0)::(digits L.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [2,2]) (l₂' := [2,2]) hlen
  have hraw : window (L++[2,2]) 1 0 [2]
      [3+exitCarry L.reverse 0] []=phase0Prefix L++[4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase0Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase0Prefix L++[4,4]=(Z++[4])++[4,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

/-- The same phase1 source has forward inlet-one exit zero and reverse
inlet-zero exit one. Its whole aligned image is the actual next word. -/
theorem phase1_complete_alignment
    (L Z : List Nat)
    (h : Accept (leftFrame (tableFrame 1) 0 4 8)
      (L++[4,4]) (Z++[8,8])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned L 1 0 ∧
      exitCarry L 1=0 ∧ exitCarry L.reverse 0=1 := by
  have hL : bounded L := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry L 1≤1 := exit_bound L 1 (by decide) hL
  have hr : exitCarry L.reverse 0≤1 := exit_bound L.reverse 0 (by decide)
    (fun x hx => hL x (List.mem_reverse.mp hx))
  have hq : (4+exitCarry L 1)/10=0 := by omega
  have hm : (4+exitCarry L 1)%10=4+exitCarry L 1 := by omega
  have hl : (tableFrame 1).lowIn=1 := rfl
  have hH0 : (tableFrame 1).highLeft0=[] := rfl
  have hH1 : (tableFrame 1).highLeft1=[] := rfl
  have hR : (tableFrame 1).highRight0.length=1 := rfl
  have hTL : (tableFrame 1).targetLeft=[] := rfl
  have hTR : (tableFrame 1).targetRight.length=1 := rfl
  have hp0 : (tableFrame 1).prefix0=false := rfl
  have hp1 : (tableFrame 1).prefix1=true := rfl
  have hex : exitCarry (L++[4,4]).reverse 0=exitCarry L.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hwnd : window (L++[4,4]) 1 0 [4] [] [4]=Z++[8,8,8] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (L++[4,4]) 1 0 [4] [] [4]=
      N152CarrySeparation.NeutralRunInverse.aligned L 1 0++
        [4+exitCarry L 1+4,8,8] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,hq,hm]
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned L 1 0++
        [4+exitCarry L 1+4])++[8,8]=(Z++[8])++[8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have htrim := List.append_cancel_right he
  have hlast := congrArg (fun W : List Nat => W.getLastD 0) htrim
  simp only [List.getLastD_concat] at hlast
  have hf0 : exitCarry L 1=0 := by omega
  have halign : Z=N152CarrySeparation.NeutralRunInverse.aligned L 1 0 := by
    rw [hf0] at htrim
    exact (List.append_cancel_right htrim).symm
  have hr1 : exitCarry L.reverse 0=1 := by
    have hg : (if exitCarry L.reverse 0=0 then false else true)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    have hn : exitCarry L.reverse 0≠0 := by
      intro hz
      simp [hz] at hg
    exact Nat.le_antisymm hr (Nat.pos_of_ne_zero hn)
  exact ⟨halign,hf0,hr1⟩

/-- Both complete opening maps retain one actual source and target.
The phase2 head alternatives force the true phase1 reverse-tail exit to one;
the two complete tails and their original forward inlets remain visible. -/
theorem opening_three_head_complete_predecessor
    (q x : Nat) (G E L : List Nat)
    (hq : q=8 ∨ q=17 ∨ q=18) (hG : bounded G) (hL : bounded L)
    (hEne : E≠[]) (hx : x=6 ∨ x=15 ∨ x=8 ∨ x=17)
    (hmap0 : phase0Prefix (q::G)=L++[4])
    (hmap1 : N152CarrySeparation.NeutralRunInverse.aligned L 1 0=x::E)
    (hf : exitCarry L 1=0) :
    ∃ y F, bounded F ∧ F≠[] ∧ G≠[] ∧ L=y::F ∧
      (((q=8 ∨ q=17) ∧ y=12 ∧ x=6) ∨ (q=18 ∧ y=13 ∧ x=8)) ∧
      phase0Residual G q=F++[4] ∧
      exitCarry F.reverse 0=1 ∧ exitCarry F 1=0 ∧
      E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0 ∧
      exitCarry (q::G) 1=exitCarry G ((q+1)/10) ∧
      exitCarry (q::G).reverse 0=(q+exitCarry G.reverse 0)/10 := by
  let c := exitCarry G.reverse 0
  have hc : c≤1 := exit_bound G.reverse 0 (by decide)
    (fun y hy => hG y (List.mem_reverse.mp hy))
  have hrev : exitCarry (q::G).reverse 0=(q+c)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry,c]
  have hhi : (digits (q::G).reverse 0).reverse=
      (q+c)%10::(digits G.reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_nil,List.nil_append,List.singleton_append,c]
  have hraw : phase0Prefix (q::G)=
      ((q+1)%10+(3+(q+c)/10))::phase0Residual G q := by
    simp only [phase0Prefix,hrev,hhi,digits,exitCarry,List.cons_append,
      List.zipWith_cons_cons,phase0Residual,c]
  cases L with
  | nil =>
    have he := congrArg (fun W : List Nat => W.headD 0) hmap0
    simp only [hraw,List.nil_append,List.headD_cons] at he
    rcases hq with rfl|rfl|rfl <;> omega
  | cons y F =>
    have hF : bounded F := by
      intro b hb
      exact hL b (List.mem_cons_of_mem y hb)
    have hfirst : (q+1)%10+(3+(q+c)/10)=y := by
      have he := congrArg (fun W : List Nat => W.headD 0) hmap0
      simpa only [hraw,List.cons_append,List.headD_cons] using he
    have hfront0 :
        ((q=8 ∨ q=17) ∧ y=12) ∨ (q=18 ∧ y=13) := by
      rcases hq with rfl|rfl|rfl
      · have hquot : (8+c)/10=0 := by omega
        simp only [hquot,Nat.reduceAdd,Nat.reduceMod] at hfirst
        exact Or.inl ⟨Or.inl rfl,hfirst.symm⟩
      · have hquot : (17+c)/10=1 := by omega
        simp only [hquot,Nat.reduceAdd,Nat.reduceMod] at hfirst
        exact Or.inl ⟨Or.inr rfl,hfirst.symm⟩
      · have hquot : (18+c)/10=1 := by omega
        simp only [hquot,Nat.reduceAdd,Nat.reduceMod] at hfirst
        exact Or.inr ⟨rfl,hfirst.symm⟩
    let d := exitCarry F.reverse 0
    have hd : d≤1 := exit_bound F.reverse 0 (by decide)
      (fun b hb => hF b (List.mem_reverse.mp hb))
    have hcell : (y+1)%10+(y+d)%10=x := by
      have he := congrArg (fun W : List Nat => W.headD 0) hmap1
      simpa only [aligned_cons,List.headD_cons,d] using he
    have hpaired :
        ((((q=8 ∨ q=17) ∧ y=12 ∧ x=6) ∨ (q=18 ∧ y=13 ∧ x=8)) ∧ d=1) := by
      rcases hfront0 with ⟨hq12,hy12⟩|⟨hq18,hy13⟩
      · have hm : (12+d)%10=2+d := by omega
        simp only [hy12,Nat.reduceAdd,Nat.reduceMod,hm] at hcell
        have hx6 : x=6 := by
          rcases hx with he|he|he|he <;> omega
        have hd1 : d=1 := by omega
        exact ⟨Or.inl ⟨hq12,hy12,hx6⟩,hd1⟩
      · have hm : (13+d)%10=3+d := by omega
        simp only [hy13,Nat.reduceAdd,Nat.reduceMod,hm] at hcell
        have hx8 : x=8 := by
          rcases hx with he|he|he|he <;> omega
        have hd1 : d=1 := by omega
        exact ⟨Or.inr ⟨hq18,hy13,hx8⟩,hd1⟩
    have hin : (y+1)/10=1 := by
      rcases hfront0 with ⟨_,hy⟩|⟨_,hy⟩ <;> simp [hy]
    have hFf : exitCarry F 1=0 := by
      simpa only [exitCarry,hin] using hf
    have hrest : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0 := by
      have he := congrArg List.tail hmap1
      simpa only [aligned_cons,hin,List.tail_cons] using he.symm
    have hFne : F≠[] := by
      intro hnil
      have hEnil : E=[] := by
        simpa only [hnil,N152CarrySeparation.NeutralRunInverse.aligned,
          digits,List.reverse_nil,List.zipWith_nil_left] using hrest
      exact hEne hEnil
    have hfull : phase0Residual G q=F++[4] := by
      have he := hmap0
      rw [hraw,hfirst] at he
      have he' : y::phase0Residual G q=y::(F++[4]) := by
        simpa only [List.cons_append] using he
      exact (List.cons.inj he').2
    have hGne : G≠[] := by
      intro hnil
      have he := congrArg List.length hfull
      rw [hnil] at he
      simp only [phase0Residual,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.length_cons,List.length_nil,List.length_append,Nat.zero_add] at he
      exact hFne (List.length_eq_zero_iff.mp (by omega))
    exact ⟨y,F,hF,hFne,hGne,rfl,hpaired.1,hfull,hpaired.2,hFf,hrest,rfl,hrev⟩

end PhaseZeroOneTwoComplete

/-- The original phase2-to8 witness is extended through the two complete
opening edges. Every word and port belongs to the same returning family. -/
theorem returning_phase0_one_two_three_four_five_six_seven_complete_cut
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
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
      exitCarry (Q 2).reverse 0=0 ∧ exitCarry (Q 2) 0=exitCarry E 0 := by
  obtain ⟨U,a,A,b,B,v,C,u,D,x,E,hU,hUne,h7,hUr,hUf,h8,h8f,
      hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
      hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,
      hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,
      hmap3,h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3,
      hE,hEne,h2word,hjoined,hDr,hmap2,hfull2,h2f,h2r⟩ :=
    returning_phase2_three_four_five_six_seven_complete_cut Q h
  have h0 := h 0 (by decide)
  change Accept (leftFrame (tableFrame 0) 0 2 4)
    (Q 0++[2,2]) (Q 1++[4,4]) at h0
  have h1 := h 1 (by decide)
  change Accept (leftFrame (tableFrame 1) 0 4 8)
    (Q 1++[4,4]) (Q 2++[8,8]) at h1
  have hQ0 : bounded (Q 0) := by
    intro t ht
    exact h0.1 t (List.mem_append_left _ ht)
  have hQ1 : bounded (Q 1) := by
    intro t ht
    exact h1.1 t (List.mem_append_left _ ht)
  have hmap0 := PhaseZeroOneTwoComplete.phase0_four_complete_prefix
    (Q 0) (Q 1) h0
  obtain ⟨hmap1,h1f,h1r⟩ :=
    PhaseZeroOneTwoComplete.phase1_complete_alignment (Q 1) (Q 2) h1
  have hx : x=6 ∨ x=15 ∨ x=8 ∨ x=17 := by
    rcases hjoined with ⟨_,_,_,_,he⟩|⟨_,_,_,_,he⟩ <;>
      rcases he with he|he <;> omega
  cases h0word : Q 0 with
  | nil =>
    have he := congrArg (fun W : List Nat => W.getLastD 0) hmap0
    rw [h0word] at he
    change 6=(Q 1++[4]).getLastD 0 at he
    rw [List.getLastD_concat] at he
    omega
  | cons q G =>
    have hG : bounded G := by
      intro t ht
      apply hQ0 t
      rw [h0word]
      exact List.mem_cons_of_mem q ht
    have hq : q=8 ∨ q=17 ∨ q=18 :=
      UniformCapOpeningHeads.returning_left_root_head 0 Q h ⟨0,by decide⟩
        q G (by simpa only [Nat.mul_zero] using h0word)
    have hmap0' : PhaseZeroOneTwoComplete.phase0Prefix (q::G)=Q 1++[4] := by
      simpa only [h0word] using hmap0
    have hmap1' :
        N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0=x::E :=
      hmap1.symm.trans h2word
    obtain ⟨y,F,hF,hFne,hGne,h1word,hpair,hfull0,hFr,hFf,hFalign,h0f,h0r⟩ :=
      PhaseZeroOneTwoComplete.opening_three_head_complete_predecessor
        q x G E (Q 1) hq hG hQ1 hEne hx hmap0' hmap1' h1f
    have hjoined0 :
        (((q=8 ∨ q=17) ∧ y=12 ∧ x=6 ∧ u=10 ∧ v=2 ∧ b=3 ∧ a=7) ∨
         (q=18 ∧ y=13 ∧ x=8 ∧ u=12 ∧ v=6 ∧ b=7 ∧ a=16)) := by
      rcases hpair with ⟨hq12,hy12,hx6⟩|⟨hq18,hy13,hx8⟩
      · rcases hjoined with ⟨hu,hv,hb,ha,he⟩|⟨hu,hv,hb,ha,he⟩
        · exact Or.inl ⟨hq12,hy12,hx6,hu,hv,hb,ha⟩
        · rcases he with he|he <;> omega
      · rcases hjoined with ⟨hu,hv,hb,ha,he⟩|⟨hu,hv,hb,ha,he⟩
        · rcases he with he|he <;> omega
        · exact Or.inr ⟨hq18,hy13,hx8,hu,hv,hb,ha⟩
    have h0f' : exitCarry (Q 0) 1=exitCarry G ((q+1)/10) := by
      simpa only [h0word] using h0f
    have h0r' : exitCarry (Q 0).reverse 0=(q+exitCarry G.reverse 0)/10 := by
      simpa only [h0word] using h0r
    have hxsmall : x=6 ∨ x=8 := by
      rcases hpair with ⟨_,_,hx6⟩|⟨_,_,hx8⟩
      · exact Or.inl hx6
      · exact Or.inr hx8
    have hEr : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
      (fun t ht => hE t (List.mem_reverse.mp ht))
    have h2r0 : exitCarry (Q 2).reverse 0=0 := by
      rw [h2word]
      simp only [List.reverse_cons,exit_append,exitCarry]
      rcases hxsmall with rfl|rfl <;> omega
    have hxin : x/10=0 := by
      rcases hxsmall with rfl|rfl <;> decide
    have h2f0 : exitCarry (Q 2) 0=exitCarry E 0 := by
      simpa only [hxin] using h2f
    exact ⟨U,a,A,b,B,v,C,u,D,x,E,q,G,y,F,hU,hUne,h7,hUr,hUf,h8,h8f,
      hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
      hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,
      hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,
      hmap3,h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3,
      hE,hEne,h2word,hjoined,hDr,hmap2,hfull2,h2f,h2r,
      hG,hGne,h0word,hq,hF,hFne,h1word,hjoined0,hmap0,hfull0,
      hmap1,h1f,h1r,hFr,hFf,hFalign,h0f',h0r',h2r0,h2f0⟩

#print axioms PhaseZeroOneTwoComplete.phase0_four_complete_prefix
#print axioms PhaseZeroOneTwoComplete.phase1_complete_alignment
#print axioms PhaseZeroOneTwoComplete.opening_three_head_complete_predecessor
#print axioms returning_phase0_one_two_three_four_five_six_seven_complete_cut
end UniformCapLeftTailDynamics
