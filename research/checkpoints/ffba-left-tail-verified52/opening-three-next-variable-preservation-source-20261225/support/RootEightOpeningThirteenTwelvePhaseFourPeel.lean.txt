import P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelvePhaseFour

/-! Complete same-word phase4/3/2 tail restrictions, source-only.
The terminal10/16 equations and the neutral9 actual low inlet remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace OpeningThirteenTwelvePhaseFourPeel
open PhaseFourFiveComplete PhaseTwoThreeComplete

def phase4Tail (C : List Nat) (v l : Nat) : List Nat :=
  List.zipWith (·+·) (digits C l++[4+exitCarry C l])
    ((v+exitCarry C.reverse 1)%10::(digits C.reverse 1).reverse)

private theorem phase4_tail_cons (C : List Nat) (k v l : Nat) :
    phase4Tail (k::C) v l=
      ((k+l)%10+(v+(k+exitCarry C.reverse 1)/10)%10)::
        phase4Tail C k ((k+l)/10) := by
  have hrev : exitCarry (k::C).reverse 1=
      (k+exitCarry C.reverse 1)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
  have hhi : (digits (k::C).reverse 1).reverse=
      (k+exitCarry C.reverse 1)%10::(digits C.reverse 1).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_nil,List.nil_append,List.singleton_append]
  simp only [phase4Tail,hrev,hhi,digits,exitCarry,List.cons_append,
    List.zipWith_cons_cons]

private theorem phase4_cons_stable (C : List Nat) (k v : Nat)
    (hlow : (k+v/10)/10=k/10) :
    phase4Residual (k::C) v=
      ((k+v/10)%10+(v+(k+exitCarry C.reverse 1)/10)%10)::
        phase4Residual C k := by
  simpa only [phase4Residual,phase4Tail,hlow] using
    phase4_tail_cons C k v (v/10)

private theorem phase2_cons_stable (E : List Nat) (k s : Nat)
    (hlow : (k+s/10)/10=k/10) :
    phase2Residual (k::E) s=
      ((k+s/10)%10+(s+(k+exitCarry E.reverse 0)/10)%10)::
        phase2Residual E k := by
  have hrev : exitCarry (k::E).reverse 0=
      (k+exitCarry E.reverse 0)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
  have hhi : (digits (k::E).reverse 0).reverse=
      (k+exitCarry E.reverse 0)%10::(digits E.reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_nil,List.nil_append,List.singleton_append]
  simp only [phase2Residual,hrev,hhi,digits,exitCarry,List.cons_append,
    List.zipWith_cons_cons,hlow]

private theorem phase2_six_fifteen_head_lower (E : List Nat) (s : Nat)
    (hE : bounded E) (hs : s=6 ∨ s=15) :
    5≤(phase2Residual E s).headD 0 := by
  cases E with
  | nil =>
    rcases hs with rfl|rfl <;> simp [phase2Residual,digits,exitCarry]
  | cons k L =>
    have hq : exitCarry (k::L).reverse 0≤1 :=
      exit_bound (k::L).reverse 0 (by decide)
        (fun x hx => hE x (List.mem_reverse.mp hx))
    have hpad : 5≤(s+exitCarry (k::L).reverse 0)%10 := by
      rcases hs with rfl|rfl <;> omega
    change 5≤(k+s/10)%10+(s+exitCarry (k::L).reverse 0)%10
    omega

private theorem phase2_nine_one_head_upper (E : List Nat)
    (hrev : exitCarry E.reverse 0=1) :
    (phase2Residual E 9).headD 0≤9 := by
  cases E with
  | nil => simp [exitCarry] at hrev
  | cons k L =>
    have hd : k%10≤9 := by
      have hb := Nat.mod_lt k (by decide : 0<10)
      omega
    change (k+9/10)%10+(9+exitCarry (k::L).reverse 0)%10≤9
    simpa only [hrev,Nat.reduceDiv,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
      using hd

private theorem phase4_seventeen_head_lower (C : List Nat) (hC : bounded C) :
    7≤(phase4Residual C 17).headD 0 := by
  cases C with
  | nil => simp [phase4Residual,digits,exitCarry]
  | cons k L =>
    have hq : exitCarry (k::L).reverse 1≤1 :=
      exit_bound (k::L).reverse 1 (by decide)
        (fun x hx => hC x (List.mem_reverse.mp hx))
    have hpad : 7≤(17+exitCarry (k::L).reverse 1)%10 := by omega
    change 7≤(k+17/10)%10+(17+exitCarry (k::L).reverse 1)%10
    omega

private theorem reverse_one_zero_head_upper (J : List Nat)
    (hrev : exitCarry J.reverse 1=0) : J.headD 0≤9 := by
  cases J with
  | nil => simp
  | cons j L =>
    have hdiv : (j+exitCarry L.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hrev
    change j≤9
    omega

private theorem phase4_thirteen_next_eight_seventeen
    (C2 : List Nat) (k w : Nat) (hC2 : bounded C2) (hk : k≤18)
    (hw : w=5 ∨ w=14)
    (hcell : (k+w/10)%10+(w+(k+exitCarry C2.reverse 1)/10)%10=13) :
    k=8 ∨ k=17 := by
  let c := exitCarry C2.reverse 1
  have hc : c≤1 := exit_bound C2.reverse 1 (by decide)
    (fun x hx => hC2 x (List.mem_reverse.mp hx))
  have hq : (k+c)/10≤1 := by omega
  change (k+w/10)%10+(w+(k+c)/10)%10=13 at hcell
  rcases hw with rfl|rfl
  · have hp : (5+(k+c)/10)%10=5+(k+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [Nat.reduceDiv,Nat.add_zero,hp] at hcell
    exact ffba_opening_phase4_preimage k c 8 hk hc (by decide)
      (Or.inl (by omega))
  · have hp : (14+(k+c)/10)%10=4+(k+c)/10 := by omega
    simp only [Nat.reduceDiv,hp] at hcell
    exact ffba_opening_phase4_preimage k c 8 hk hc (by decide)
      (Or.inr (by omega))

private theorem phase2_eight_next_two_eleven
    (E2 : List Nat) (k s : Nat) (hE2 : bounded E2) (hk : k≤18)
    (hs : s=6 ∨ s=15)
    (hcell : (k+s/10)%10+(s+(k+exitCarry E2.reverse 0)/10)%10=8) :
    k=2 ∨ k=11 := by
  let c := exitCarry E2.reverse 0
  have hc : c≤1 := exit_bound E2.reverse 0 (by decide)
    (fun x hx => hE2 x (List.mem_reverse.mp hx))
  have hq : (k+c)/10≤1 := by omega
  change (k+s/10)%10+(s+(k+c)/10)%10=8 at hcell
  rcases hs with rfl|rfl
  · have hp : (6+(k+c)/10)%10=6+(k+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [Nat.reduceDiv,Nat.add_zero,hp] at hcell
    exact ffba_opening_phase4_preimage k c 2 hk hc (by decide)
      (Or.inl (by omega))
  · have hp : (15+(k+c)/10)%10=5+(k+c)/10 := by omega
    simp only [Nat.reduceDiv,hp] at hcell
    exact ffba_opening_phase4_preimage k c 2 hk hc (by decide)
      (Or.inr (by omega))

abbrev SevenThirteenPeel (C1 D1 E1 J : List Nat) (w s : Nat) : Prop :=
  w=5 ∧ (s=6 ∨ s=15) ∧
    ∃ C2 D2 k E2, bounded C2 ∧ C2≠[] ∧ bounded D2 ∧ D2≠[] ∧
      bounded E2 ∧ E2≠[] ∧ C1=17::C2 ∧ D1=8::D2 ∧ E1=k::E2 ∧
      (k=2 ∨ k=11) ∧
      phase4Residual C2 17=J++[10] ∧
      C2=N152CarrySeparation.NeutralRunInverse.aligned D2 0 1 ∧
      phase2Residual E2 k=D2++[16] ∧
      exitCarry D2.reverse 1=0 ∧ exitCarry D2 0=1 ∧
      7≤J.headD 0 ∧ J.headD 0≤9

/-- The t7,p13 row forces the same Q4/Q3 next cells17/8 and the
Q2 next cell2 or11. Both residual terminals and the aligned low inlet0
are retained. The actual remaining Q5 head is between7 and9. -/
theorem seven_thirteen_complete_peel
    (C1 D1 E1 J : List Nat) (w s : Nat)
    (hC1 : bounded C1) (hC1ne : C1≠[]) (hD1 : bounded D1)
    (hE1 : bounded E1) (hE1ne : E1≠[]) (hJne : J≠[])
    (hDf : exitCarry D1 1=1) (hJr : exitCarry J.reverse 1=0)
    (hfront :
      (w=5 ∧ exitCarry D1.reverse 1=0 ∧ (s=6 ∨ s=15)) ∨
      (w=14 ∧ exitCarry D1.reverse 1=1 ∧ s=9 ∧ exitCarry E1.reverse 0=1))
    (h4 : phase4Residual C1 w=(13::J)++[10])
    (h3 : C1=N152CarrySeparation.NeutralRunInverse.aligned D1 1 1)
    (h2 : phase2Residual E1 s=D1++[16]) :
    SevenThirteenPeel C1 D1 E1 J w s := by
  cases C1 with
  | nil => exact False.elim (hC1ne rfl)
  | cons k C2 =>
    have hk18 : k≤18 := hC1 k List.mem_cons_self
    have hC2 : bounded C2 := by
      intro x hx
      exact hC1 x (List.mem_cons_of_mem k hx)
    have hw : w=5 ∨ w=14 := by
      rcases hfront with h|h
      · exact Or.inl h.1
      · exact Or.inr h.1
    have hcell : (k+w/10)%10+
        (w+(k+exitCarry C2.reverse 1)/10)%10=13 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) h4
      simpa only [phase4Residual,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,List.reverse_cons,exit_append,exitCarry] using hh
    have hk := phase4_thirteen_next_eight_seventeen C2 k w hC2 hk18 hw hcell
    have hlow : (k+w/10)/10=k/10 := by
      rcases hw with rfl|rfl <;> rcases hk with rfl|rfl <;> decide
    have hraw := phase4_cons_stable C2 k w hlow
    have h4rest : phase4Residual C2 k=J++[10] := by
      have ht := congrArg List.tail h4
      simpa only [hraw,List.cons_append,List.tail_cons] using ht
    have hC2ne : C2≠[] := by
      intro he
      have hlen := congrArg List.length h4rest
      rw [he] at hlen
      cases J with
      | nil => exact hJne rfl
      | cons j L =>
        simp only [phase4Residual,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          List.length_cons,List.length_nil,List.length_append] at hlen
        omega
    have hmap : N152CarrySeparation.NeutralRunInverse.aligned D1 1 1=k::C2 :=
      h3.symm
    rcases hfront with ⟨rfl,hDr,hs⟩|⟨rfl,hDr,rfl,hEr⟩
    · rcases hk with rfl|rfl
      · obtain ⟨D2,hD2,hword,hDr2,hDf2,hrest⟩ :=
          ffba_opening_phase3_aligned_head D1 C2 1 0 8 3 1 hD1 (by decide)
            hDf hDr (by decide) (by decide) (by decide) (by decide)
            (by decide) hmap
        have hb := phase2_six_fifteen_head_lower E1 s hE1 hs
        have hbad : 5≤3 := by
          simpa only [h2,hword,List.cons_append,List.headD_cons] using hb
        omega
      · obtain ⟨D2,hD2,hDword,hDr2,hDf2,hrest⟩ :=
          ffba_opening_phase3_aligned_head D1 C2 1 0 17 8 0 hD1 (by decide)
            hDf hDr (by decide) (by decide) (by decide) (by decide)
            (by decide) hmap
        have hD2f : exitCarry D2 0=1 := by
          simpa only [Nat.reduceAdd,Nat.reduceDiv] using hDf2
        have hC2map : C2=N152CarrySeparation.NeutralRunInverse.aligned D2 0 1 := by
          simpa only [Nat.reduceAdd,Nat.reduceDiv] using hrest
        have hD2ne : D2≠[] := by
          intro he
          apply hC2ne
          simpa only [he,N152CarrySeparation.NeutralRunInverse.aligned,digits,
            List.reverse_nil,List.zipWith_nil_left] using hC2map
        have h7 : 7≤J.headD 0 := by
          have hb := phase4_seventeen_head_lower C2 hC2
          cases J with
          | nil => exact False.elim (hJne rfl)
          | cons j L =>
            simpa only [h4rest,List.cons_append,List.headD_cons] using hb
        have h9 := reverse_one_zero_head_upper J hJr
        cases E1 with
        | nil => exact False.elim (hE1ne rfl)
        | cons e E2 =>
          have he18 : e≤18 := hE1 e List.mem_cons_self
          have hE2 : bounded E2 := by
            intro x hx
            exact hE1 x (List.mem_cons_of_mem e hx)
          have hcell2 : (e+s/10)%10+
              (s+(e+exitCarry E2.reverse 0)/10)%10=8 := by
            have hh := congrArg (fun L : List Nat => L.headD 0) h2
            simpa only [hDword,phase2Residual,digits,List.cons_append,
              List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
              exit_append,exitCarry] using hh
          have he := phase2_eight_next_two_eleven E2 e s hE2 he18 hs hcell2
          have helow : (e+s/10)/10=e/10 := by
            rcases hs with rfl|rfl <;> rcases he with rfl|rfl <;> decide
          have hraw2 := phase2_cons_stable E2 e s helow
          have h2rest : phase2Residual E2 e=D2++[16] := by
            have ht := congrArg List.tail h2
            simpa only [hraw2,hDword,List.cons_append,List.tail_cons] using ht
          have hE2ne : E2≠[] := by
            intro hn
            have hlen := congrArg List.length h2rest
            rw [hn] at hlen
            cases D2 with
            | nil => exact hD2ne rfl
            | cons d L =>
              simp only [phase2Residual,digits,exitCarry,List.reverse_nil,
                List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
                List.length_cons,List.length_nil,List.length_append] at hlen
              omega
          exact ⟨rfl,hs,C2,D2,e,E2,hC2,hC2ne,hD2,hD2ne,hE2,hE2ne,
            rfl,hDword,rfl,he,h4rest,hC2map,h2rest,hDr2,hD2f,h7,h9⟩
    · have hb := phase2_nine_one_head_upper E1 hEr
      rcases hk with rfl|rfl
      · obtain ⟨D2,hD2,hword,hDr2,hDf2,hrest⟩ :=
          ffba_opening_phase3_aligned_head D1 C2 1 1 8 13 1 hD1 (by decide)
            hDf hDr (by decide) (by decide) (by decide) (by decide)
            (by decide) hmap
        have hbad : 13≤9 := by
          simpa only [h2,hword,List.cons_append,List.headD_cons] using hb
        omega
      · obtain ⟨D2,hD2,hword,hDr2,hDf2,hrest⟩ :=
          ffba_opening_phase3_aligned_head D1 C2 1 1 17 18 0 hD1 (by decide)
            hDf hDr (by decide) (by decide) (by decide) (by decide)
            (by decide) hmap
        have hbad : 18≤9 := by
          simpa only [h2,hword,List.cons_append,List.headD_cons] using hb
        omega

private theorem aligned_one_head_zero_reverse_zero_impossible
    (D C : List Nat) (hD : bounded D)
    (hDr : exitCarry D.reverse 1=0)
    (hmap : N152CarrySeparation.NeutralRunInverse.aligned D 1 1=0::C) : False := by
  cases D with
  | nil =>
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits] at hmap
  | cons d L =>
    have hL : bounded L := by
      intro x hx
      exact hD x (List.mem_cons_of_mem d hx)
    let c := exitCarry L.reverse 1
    have hc : c≤1 := exit_bound L.reverse 1 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
    have hout : (d+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hDr
    have hcell : (d+1)%10+(d+c)%10=0 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hmap
      simpa only [aligned_cons,List.headD_cons,c] using hh
    have hsmall : d+c<10 := by omega
    have hd0 : d=0 := by
      rw [Nat.mod_eq_of_lt hsmall] at hcell
      omega
    have hc0 : c=0 := by
      rw [Nat.mod_eq_of_lt hsmall] at hcell
      omega
    simp only [hd0,hc0,Nat.reduceAdd,Nat.reduceMod] at hcell
    omega

abbrev ThirteenSevenPeel (C1 D1 J : List Nat) (w : Nat) : Prop :=
  w=16 ∧ ∃ C2 D2 k d l,
    bounded C2 ∧ C2≠[] ∧ bounded D2 ∧ D2≠[] ∧
    C1=k::C2 ∧ D1=d::D2 ∧
    ((k=0 ∧ d=9 ∧ l=0 ∧ exitCarry D2.reverse 1=1) ∨
     (k=9 ∧ d=14 ∧ l=1 ∧ exitCarry D2.reverse 1=0 ∧
       exitCarry C2.reverse 1=1)) ∧
    C2=N152CarrySeparation.NeutralRunInverse.aligned D2 1 1 ∧
    exitCarry D2 1=1 ∧ phase4Tail C2 k l=J++[10]

/-- The t13,p7 row has actual Q4 next cell16. Its following neutral9
alternative uses low inlet1; the entire target J++[10] is preserved. -/
theorem thirteen_seven_complete_peel
    (C1 D1 J : List Nat) (w : Nat)
    (hC1 : bounded C1) (hC1ne : C1≠[]) (hD1 : bounded D1) (hJne : J≠[])
    (hDf : exitCarry D1 1=1)
    (hfront : (w=7 ∧ exitCarry D1.reverse 1=0) ∨
      (w=16 ∧ exitCarry D1.reverse 1=1))
    (h4 : phase4Residual C1 w=(7::J)++[10])
    (h3 : C1=N152CarrySeparation.NeutralRunInverse.aligned D1 1 1) :
    ThirteenSevenPeel C1 D1 J w := by
  cases C1 with
  | nil => exact False.elim (hC1ne rfl)
  | cons k C2 =>
    have hk18 : k≤18 := hC1 k List.mem_cons_self
    have hC2 : bounded C2 := by
      intro x hx
      exact hC1 x (List.mem_cons_of_mem k hx)
    have hc : exitCarry C2.reverse 1≤1 := exit_bound C2.reverse 1 (by decide)
      (fun x hx => hC2 x (List.mem_reverse.mp hx))
    have hq : (k+exitCarry C2.reverse 1)/10≤1 := by omega
    have h4full : phase4Tail (k::C2) w (w/10)=(7::J)++[10] := h4
    have hraw := phase4_tail_cons C2 k w (w/10)
    have hcell : (k+w/10)%10+
        (w+(k+exitCarry C2.reverse 1)/10)%10=7 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) h4full
      simpa only [hraw,List.cons_append,List.headD_cons] using hh
    have htail : phase4Tail C2 k ((k+w/10)/10)=J++[10] := by
      have ht := congrArg List.tail h4full
      simpa only [hraw,List.cons_append,List.tail_cons] using ht
    have hC2ne : C2≠[] := by
      intro he
      have hlen := congrArg List.length htail
      rw [he] at hlen
      cases J with
      | nil => exact hJne rfl
      | cons j L =>
        simp only [phase4Tail,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          List.length_cons,List.length_nil,List.length_append] at hlen
        omega
    have hmap : N152CarrySeparation.NeutralRunInverse.aligned D1 1 1=k::C2 :=
      h3.symm
    rcases hfront with ⟨rfl,hDr⟩|⟨rfl,hDr⟩
    · have hp : (7+(k+exitCarry C2.reverse 1)/10)%10=
          7+(k+exitCarry C2.reverse 1)/10 :=
        Nat.mod_eq_of_lt (by omega)
      simp only [Nat.reduceDiv,Nat.add_zero,hp] at hcell
      have hk0 : k=0 := by
        have hqnonneg : 0≤(k+exitCarry C2.reverse 1)/10 := Nat.zero_le _
        have hqzero : (k+exitCarry C2.reverse 1)/10=0 := by omega
        have hsmall : k<10 := by omega
        have hmod : k%10=k := Nat.mod_eq_of_lt hsmall
        rw [hmod,hqzero] at hcell
        omega
      subst k
      exact False.elim (aligned_one_head_zero_reverse_zero_impossible
        D1 C2 hD1 hDr hmap)
    · have hp : (16+(k+exitCarry C2.reverse 1)/10)%10=
          6+(k+exitCarry C2.reverse 1)/10 := by omega
      simp only [Nat.reduceDiv,hp] at hcell
      have hk : k=0 ∨ k=9 :=
        ffba_opening_phase4_preimage k (exitCarry C2.reverse 1) 0 hk18 hc
          (by decide) (Or.inr (by omega))
      rcases hk with rfl|rfl
      · obtain ⟨D2,hD2,hDword,hD2r,hD2f,hrest⟩ :=
          ffba_opening_phase3_aligned_head D1 C2 1 1 0 9 1 hD1 (by decide)
            hDf hDr (by decide) (by decide) (by decide) (by decide)
            (by decide) hmap
        have hf : exitCarry D2 1=1 := by
          simpa only [Nat.reduceAdd,Nat.reduceDiv] using hD2f
        have hm : C2=N152CarrySeparation.NeutralRunInverse.aligned D2 1 1 := by
          simpa only [Nat.reduceAdd,Nat.reduceDiv] using hrest
        have hD2ne : D2≠[] := by
          intro he
          apply hC2ne
          simpa only [he,N152CarrySeparation.NeutralRunInverse.aligned,digits,
            List.reverse_nil,List.zipWith_nil_left] using hm
        have ht : phase4Tail C2 0 0=J++[10] := by
          simpa only [Nat.reduceDiv,Nat.reduceAdd] using htail
        exact ⟨rfl,C2,D2,0,9,0,hC2,hC2ne,hD2,hD2ne,rfl,hDword,
          Or.inl ⟨rfl,rfl,rfl,hD2r⟩,hm,hf,ht⟩
      · have hC2r : exitCarry C2.reverse 1=1 := by
          simp only [Nat.reduceAdd,Nat.reduceMod] at hcell
          omega
        cases D1 with
        | nil =>
          simp [N152CarrySeparation.NeutralRunInverse.aligned,digits] at hmap
        | cons d D2 =>
          have hd18 : d≤18 := hD1 d List.mem_cons_self
          have hD2 : bounded D2 := by
            intro x hx
            exact hD1 x (List.mem_cons_of_mem d hx)
          let c := exitCarry D2.reverse 1
          have hdc : c≤1 := exit_bound D2.reverse 1 (by decide)
            (fun x hx => hD2 x (List.mem_reverse.mp hx))
          have hout : (d+c)/10=1 := by
            simpa only [List.reverse_cons,exit_append,exitCarry,c] using hDr
          have hneutral : (d+1)%10+(d+c)%10=9 := by
            have hh := congrArg (fun W : List Nat => W.headD 0) hmap
            simpa only [aligned_cons,List.headD_cons,c] using hh
          have hd9 : d≠9 := by
            intro he
            subst d
            have hc1 : c=1 := by omega
            simp only [hc1,Nat.reduceAdd,Nat.reduceMod] at hneutral
            omega
          have hd10 : 10≤d := by omega
          have hlow : (d+1)%10=d-9 := by omega
          have hhigh : (d+c)%10=d+c-10 := by omega
          rw [hlow,hhigh] at hneutral
          have hd14 : d=14 := by omega
          have hc0 : c=0 := by omega
          subst d
          have hD2r : exitCarry D2.reverse 1=0 := hc0
          have hf : exitCarry D2 1=1 := by
            simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hDf
          have hm : C2=N152CarrySeparation.NeutralRunInverse.aligned D2 1 1 := by
            have ht := congrArg List.tail h3
            simpa only [aligned_cons,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv]
              using ht
          have hD2ne : D2≠[] := by
            intro he
            apply hC2ne
            simpa only [he,N152CarrySeparation.NeutralRunInverse.aligned,digits,
              List.reverse_nil,List.zipWith_nil_left] using hm
          have ht : phase4Tail C2 9 1=J++[10] := by
            simpa only [Nat.reduceDiv,Nat.reduceAdd] using htail
          exact ⟨rfl,C2,D2,9,14,1,hC2,hC2ne,hD2,hD2ne,rfl,rfl,
            Or.inr ⟨rfl,rfl,rfl,hD2r,hC2r⟩,hm,hf,ht⟩

end OpeningThirteenTwelvePhaseFourPeel
/-- Every field of the prior complete Q4/Q3/Q2 producer is retained.
The two strengthened tails use the identical original witnesses. -/
theorem returning_phase0_seven_thirteen_twelve_phase4_peel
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
        exitCarry F7 1=0 ∧ F7.headD 0≤16 ∧ (n=15 → F7.headD 0≤15) ∧
        OpeningThirteenTwelvePhaseFour.FourOpeningRows
          a b m n t p (exitCarry J.reverse 1) ∧
        ∃ w C1 r D1 s E1,
          bounded C1 ∧ C1≠[] ∧ bounded D1 ∧ D1≠[] ∧
          bounded E1 ∧ E1≠[] ∧
          C=w::C1 ∧ D=r::D1 ∧ E=s::E1 ∧
          OpeningThirteenTwelvePhaseFour.PhaseFourCellRows v t w ∧
          OpeningThirteenTwelvePhaseFour.PhaseThreeCellRows
            v t w r (exitCarry D1.reverse 1) ∧
          OpeningThirteenTwelvePhaseFour.PhaseTwoCellRows
            x r s (exitCarry E1.reverse 0) ∧
          PhaseFourFiveComplete.phase4Residual C1 w=(p::J)++[10] ∧
          C1=N152CarrySeparation.NeutralRunInverse.aligned D1 1 1 ∧
          PhaseTwoThreeComplete.phase2Residual E1 s=D1++[16] ∧
          exitCarry D1 1=1 ∧
          exitCarry C 0=exitCarry C1 (w/10) ∧
          exitCarry C.reverse 1=(w+exitCarry C1.reverse 1)/10 ∧
          exitCarry E 0=exitCarry E1 (s/10) ∧
          exitCarry E.reverse 0=(s+exitCarry E1.reverse 0)/10 ∧
          Q 4=v::w::C1 ∧ Q 3=u::r::D1 ∧ Q 2=x::s::E1 ∧
          (t=7 → OpeningThirteenTwelvePhaseFourPeel.SevenThirteenPeel
            C1 D1 E1 J w s) ∧
          (t=13 → OpeningThirteenTwelvePhaseFourPeel.ThirteenSevenPeel
            C1 D1 J w) := by
  obtain ⟨U,a,A,b,B,v,C,u,D,x,
    E,q,G,y,F,hU,hUne,h7,hUr,hUf,
    h8,h8f,hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
    hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,hC,
    hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,hmap3,h3f,h3r,
    hD,hDne,h3word,hfront3,hDf,hrest3,hE,hEne,h2word,hjoined,
    hDr,hmap2,hfull2,h2f,h2r,hG,hGne,h0word,hq,hF,
    hFne,h1word,hjoined0,hmap0,hfull0,hmap1,h1f,h1r,hFr,hFf,
    hFalign,h0f',h0r',h2r0,h2f0,hUword,hF7,m,G0,t,
    H,n,K,p,J,hG0,hH,hK,hJ,hKne,
    hJne,hF7ne,hAword,hBword,hGword,hHword,hm6,hn,hfronts,hsix,
    hHf,hJf,hGimage,hKimage,hpeel12,hnext,hkin,hGrev,hQ6,hQ5,
    hF7f,hFbound,hFbound15,hfourOpen,w,C1,r,D1,s,E1,
    hC1,hC1ne,hD1,hD1ne,hE1,hE1ne,hCword,hDword,hEword,hfour,
    hthree,htwo,h4rest,hC1map,h2rest,hD1f,hCf,hCr,hEf,hEr,
    hQ4,hQ3,hQ2⟩ :=
    returning_phase0_seven_thirteen_twelve_phase4_front Q h F7 hrow7

  have hseven : t=7 →
      OpeningThirteenTwelvePhaseFourPeel.SevenThirteenPeel C1 D1 E1 J w s := by
    intro ht
    have hpc : p=13 ∧ exitCarry J.reverse 1=0 := by
      rcases hfourOpen with h|h|h|h <;> omega
    have hcases : (w=5 ∧ r=12 ∧ exitCarry D1.reverse 1=0) ∨
        (w=14 ∧ r=16 ∧ exitCarry D1.reverse 1=1) := by
      rcases hthree with h|h|h|h|h|h <;> omega
    have hfront :
        (w=5 ∧ exitCarry D1.reverse 1=0 ∧ (s=6 ∨ s=15)) ∨
        (w=14 ∧ exitCarry D1.reverse 1=1 ∧ s=9 ∧ exitCarry E1.reverse 0=1) := by
      rcases hcases with ⟨hw,hr,hcarry⟩|⟨hw,hr,hcarry⟩
      · have hs : s=6 ∨ s=15 := by
          rcases htwo with h|h|h|h|h|h <;> omega
        exact Or.inl ⟨hw,hcarry,hs⟩
      · have hs : s=9 ∧ exitCarry E1.reverse 0=1 := by
          rcases htwo with h|h|h|h|h|h <;> omega
        exact Or.inr ⟨hw,hcarry,hs.1,hs.2⟩
    have h4 : PhaseFourFiveComplete.phase4Residual C1 w=(13::J)++[10] := by
      simpa only [hpc.1] using h4rest
    exact OpeningThirteenTwelvePhaseFourPeel.seven_thirteen_complete_peel
      C1 D1 E1 J w s hC1 hC1ne hD1 hE1 hE1ne hJne hD1f hpc.2
        hfront h4 hC1map h2rest
  have hthirteen : t=13 →
      OpeningThirteenTwelvePhaseFourPeel.ThirteenSevenPeel C1 D1 J w := by
    intro ht
    have hp : p=7 := by
      rcases hfourOpen with h|h|h|h <;> omega
    have hfront : (w=7 ∧ exitCarry D1.reverse 1=0) ∨
        (w=16 ∧ exitCarry D1.reverse 1=1) := by
      rcases hthree with h|h|h|h|h|h <;> omega
    have h4 : PhaseFourFiveComplete.phase4Residual C1 w=(7::J)++[10] := by
      simpa only [hp] using h4rest
    exact OpeningThirteenTwelvePhaseFourPeel.thirteen_seven_complete_peel
      C1 D1 J w hC1 hC1ne hD1 hJne hD1f hfront h4 hC1map
  exact ⟨U,a,A,b,B,v,C,u,D,x,
    E,q,G,y,F,hU,hUne,h7,hUr,hUf,
    h8,h8f,hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
    hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,hC,
    hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,hmap3,h3f,h3r,
    hD,hDne,h3word,hfront3,hDf,hrest3,hE,hEne,h2word,hjoined,
    hDr,hmap2,hfull2,h2f,h2r,hG,hGne,h0word,hq,hF,
    hFne,h1word,hjoined0,hmap0,hfull0,hmap1,h1f,h1r,hFr,hFf,
    hFalign,h0f',h0r',h2r0,h2f0,hUword,hF7,m,G0,t,
    H,n,K,p,J,hG0,hH,hK,hJ,hKne,
    hJne,hF7ne,hAword,hBword,hGword,hHword,hm6,hn,hfronts,hsix,
    hHf,hJf,hGimage,hKimage,hpeel12,hnext,hkin,hGrev,hQ6,hQ5,
    hF7f,hFbound,hFbound15,hfourOpen,w,C1,r,D1,s,E1,
    hC1,hC1ne,hD1,hD1ne,hE1,hE1ne,hCword,hDword,hEword,hfour,
    hthree,htwo,h4rest,hC1map,h2rest,hD1f,hCf,hCr,hEf,hEr,
    hQ4,hQ3,hQ2,hseven,hthirteen⟩

#print axioms OpeningThirteenTwelvePhaseFourPeel.seven_thirteen_complete_peel
#print axioms OpeningThirteenTwelvePhaseFourPeel.thirteen_seven_complete_peel
#print axioms returning_phase0_seven_thirteen_twelve_phase4_peel
end UniformCapLeftTailDynamics
