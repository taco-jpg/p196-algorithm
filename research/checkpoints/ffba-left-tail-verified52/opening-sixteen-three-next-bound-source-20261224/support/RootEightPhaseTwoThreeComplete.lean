import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFourComplete

/-! The complete phase2 shifted word retains its actual inlet-zero scans,
selected pad4/5, both source8 collars and terminal16. The same phase3
head classification then removes head15/17 without replacing any row. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwoThreeComplete

def phase2Prefix (L : List Nat) : List Nat :=
  List.zipWith (·+·) (digits L 0++[8+exitCarry L 0])
    ((4+exitCarry L.reverse 0)::(digits L.reverse 0).reverse)

def phase2Residual (E : List Nat) (x : Nat) : List Nat :=
  List.zipWith (·+·) (digits E (x/10)++[8+exitCarry E (x/10)])
    ((x+exitCarry E.reverse 0)%10::(digits E.reverse 0).reverse)

/-- The two actual8 collars have zero low and high outgoing carries.
The complete target16 is retained after cancelling only the final two cells. -/
theorem phase2_sixteen_complete_prefix
    (L Z : List Nat)
    (h : Accept (leftFrame (tableFrame 2) 0 8 16)
      (L++[8,8]) (Z++[16,16])) :
    phase2Prefix L=Z++[16] := by
  have hL : bounded L := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry L 0≤1 := exit_bound L 0 (by decide) hL
  have hr : exitCarry L.reverse 0≤1 :=
    exit_bound L.reverse 0 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
  have hq : (8+exitCarry L 0)/10=0 := by omega
  have hm : (8+exitCarry L 0)%10=8+exitCarry L 0 := by omega
  have hlo : digits (L++[8,8]) 0=
      digits L 0++[8+exitCarry L 0,8] := by
    simp [digits_append,digits,hq,hm]
  have hhi : (digits (L++[8,8]).reverse 0).reverse=
      (digits L.reverse 0).reverse++[8,8] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (L++[8,8]).reverse 0=exitCarry L.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 2).lowIn=0 := rfl
  have hH0 : (tableFrame 2).highLeft0=[4] := rfl
  have hH1 : (tableFrame 2).highLeft1=[5] := rfl
  have hR : (tableFrame 2).highRight0=[] := rfl
  have hTL : (tableFrame 2).targetLeft=[] := rfl
  have hTR : (tableFrame 2).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (L++[8,8]).reverse 0=0 then
        (tableFrame 2).highLeft0 else (tableFrame 2).highLeft1)=
      [4+exitCarry L.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry L.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry L.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (L++[8,8]) 0 0 [8]
      [4+exitCarry L.reverse 0] []=Z++[16,16,16] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits L 0++[8+exitCarry L 0]).length=
      ((4+exitCarry L.reverse 0)::(digits L.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8,8]) (l₂' := [8,8]) hlen
  have hraw : window (L++[8,8]) 0 0 [8]
      [4+exitCarry L.reverse 0] []=phase2Prefix L++[16,16] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase2Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase2Prefix L++[16,16]=(Z++[16])++[16,16] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

/-- The empty source gives the complete word[12], contradicting the actual
terminal16. For a nonempty source the head is at most14; the accepted
phase3 alternatives therefore leave only head10/12 and their exact preimages. -/
theorem phase2_ten_twelve_complete_predecessor
    (L D : List Nat) (u : Nat) (hL : bounded L) (hDne : D≠[])
    (hu : u=10 ∨ u=15 ∨ u=12 ∨ u=17)
    (hmap : phase2Prefix L=(u::D)++[16]) :
    ∃ x E, bounded E ∧ E≠[] ∧ L=x::E ∧
      ((u=10 ∧ (x=6 ∨ x=15)) ∨ (u=12 ∧ (x=8 ∨ x=17))) ∧
      phase2Residual E x=D++[16] ∧
      exitCarry L 0=exitCarry E (x/10) ∧
      exitCarry L.reverse 0=(x+exitCarry E.reverse 0)/10 := by
  cases L with
  | nil =>
    have he := congrArg (fun W : List Nat => W.getLastD 0) hmap
    change 12=((u::D)++[16]).getLastD 0 at he
    rw [List.getLastD_concat] at he
    omega
  | cons x E =>
    have hx : x≤18 := hL x List.mem_cons_self
    have hE : bounded E := by
      intro y hy
      exact hL y (List.mem_cons_of_mem x hy)
    let c := exitCarry E.reverse 0
    have hc : c≤1 := exit_bound E.reverse 0 (by decide)
      (fun y hy => hE y (List.mem_reverse.mp hy))
    have hrev : exitCarry (x::E).reverse 0=(x+c)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,c]
    have hhi : (digits (x::E).reverse 0).reverse=
        (x+c)%10::(digits E.reverse 0).reverse := by
      simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
        List.reverse_nil,List.nil_append,List.singleton_append,c]
    have hraw : phase2Prefix (x::E)=
        (x%10+(4+(x+c)/10))::phase2Residual E x := by
      simp only [phase2Prefix,hrev,hhi,digits,exitCarry,List.cons_append,
        List.zipWith_cons_cons,phase2Residual,c,Nat.add_zero]
    have hfirst : x%10+(4+(x+c)/10)=u := by
      have he := congrArg (fun W : List Nat => W.headD 0) hmap
      simpa only [hraw,List.cons_append,List.headD_cons] using he
    have hmod : x%10<10 := Nat.mod_lt x (by decide)
    have hquot : (x+c)/10≤1 := by omega
    have hu14 : u≤14 := by omega
    have hu' : u=10 ∨ u=12 := by
      rcases hu with he|he|he|he <;> omega
    have hfront :
        (u=10 ∧ (x=6 ∨ x=15)) ∨ (u=12 ∧ (x=8 ∨ x=17)) := by
      rcases hu' with rfl|rfl
      · have hx6 : x=6 ∨ x=15 :=
          ffba_phase4_digit_preimage x c 6 hx hc (by decide)
            (Or.inl (by omega))
        exact Or.inl ⟨rfl,hx6⟩
      · have hx8 : x=8 ∨ x=17 :=
          ffba_phase4_digit_preimage x c 8 hx hc (by decide)
            (Or.inl (by omega))
        exact Or.inr ⟨rfl,hx8⟩
    have hfull : phase2Residual E x=D++[16] := by
      have he := hmap
      rw [hraw,hfirst] at he
      have he' : u::phase2Residual E x=u::(D++[16]) := by
        simpa only [List.cons_append] using he
      exact (List.cons.inj he').2
    have hEne : E≠[] := by
      intro hnil
      have he := congrArg List.length hfull
      rw [hnil] at he
      simp only [phase2Residual,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.length_cons,List.length_nil,List.length_append,Nat.zero_add] at he
      exact hDne (List.length_eq_zero_iff.mp (by omega))
    exact ⟨x,E,hE,hEne,rfl,hfront,hfull,
      by simp only [exitCarry,Nat.add_zero],hrev⟩

end PhaseTwoThreeComplete

/-- The same original family and every prior phase3-to8 witness are retained.
The actual Q2 word supplies the two remaining correlated head chains. -/
theorem returning_phase2_three_four_five_six_seven_complete_cut
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    ∃ U a A b B v C u D x E, bounded U ∧ U≠[] ∧ Q 7=8::U ∧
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
      exitCarry (Q 2).reverse 0=(x+exitCarry E.reverse 0)/10 := by
  obtain ⟨U,a,A,b,B,v,C,u,D,hU,hUne,h7,hUr,hUf,h8,h8f,
      hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
      hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,
      hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,
      hmap3,h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3⟩ :=
    returning_phase3_four_five_six_seven_complete_cut Q h
  have h2 := h 2 (by decide)
  change Accept (leftFrame (tableFrame 2) 0 8 16)
    (Q 2++[8,8]) (Q 3++[16,16]) at h2
  have hQ2 : bounded (Q 2) := by
    intro y hy
    exact h2.1 y (List.mem_append_left _ hy)
  have hmap2 := PhaseTwoThreeComplete.phase2_sixteen_complete_prefix
    (Q 2) (Q 3) h2
  have hu : u=10 ∨ u=15 ∨ u=12 ∨ u=17 := by
    rcases hfront3 with he|he|he|he <;> omega
  have hmap2' : PhaseTwoThreeComplete.phase2Prefix (Q 2)=(u::D)++[16] := by
    simpa only [h3word] using hmap2
  obtain ⟨x,E,hE,hEne,h2word,hfront2,hfull2,h2f,h2r⟩ :=
    PhaseTwoThreeComplete.phase2_ten_twelve_complete_predecessor
      (Q 2) D u hQ2 hDne hu hmap2'
  have hjoined :
      (u=10 ∧ v=2 ∧ b=3 ∧ a=7 ∧ (x=6 ∨ x=15)) ∨
      (u=12 ∧ v=6 ∧ b=7 ∧ a=16 ∧ (x=8 ∨ x=17)) := by
    rcases hfront2 with ⟨hu10,hx⟩|⟨hu12,hx⟩
    · have hv2 : v=2 := by
        rcases hfront3 with he|he|he|he <;> omega
      have hb3 : b=3 := by
        rcases hfront4 with he|he <;> omega
      have ha7 : a=7 := by
        rcases hfront5 with he|he <;> omega
      exact Or.inl ⟨hu10,hv2,hb3,ha7,hx⟩
    · have hv6 : v=6 := by
        rcases hfront3 with he|he|he|he <;> omega
      have hb7 : b=7 := by
        rcases hfront4 with he|he <;> omega
      have ha16 : a=16 := by
        rcases hfront5 with he|he <;> omega
      exact Or.inr ⟨hu12,hv6,hb7,ha16,hx⟩
  have hDr : exitCarry D.reverse 1=1 := by
    rcases hfront3 with he|he|he|he
    · exact he.2.2
    · rcases hjoined with hj|hj <;> omega
    · exact he.2.2
    · rcases hjoined with hj|hj <;> omega
  exact ⟨U,a,A,b,B,v,C,u,D,x,E,hU,hUne,h7,hUr,hUf,h8,h8f,
    hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
    hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,
    hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,
    hmap3,h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3,
    hE,hEne,h2word,hjoined,hDr,hmap2,hfull2,h2f,h2r⟩

#print axioms PhaseTwoThreeComplete.phase2_sixteen_complete_prefix
#print axioms PhaseTwoThreeComplete.phase2_ten_twelve_complete_predecessor
#print axioms returning_phase2_three_four_five_six_seven_complete_cut
end UniformCapLeftTailDynamics
