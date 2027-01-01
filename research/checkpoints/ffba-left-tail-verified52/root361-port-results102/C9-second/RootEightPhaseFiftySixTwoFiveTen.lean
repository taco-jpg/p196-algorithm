import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtySixtyTwoNineImageObstruction

/-! Complete phase56--62 reduction at the literal terminal states two and five.
The phase58 forward inlet is one. The state-five/head-fifteen boundary is
an excess cell and is never passed through a normal subtraction step.
The existing complete-map T9 obstruction is reused.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixtySixtyTwoNineImageObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseFiftySixTwoFiveTen

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem carry_mono (W : List Nat) (i j : Nat) (h : i≤j) :
    exitCarry W i≤exitCarry W j := by
  induction W generalizing i j with
  | nil => exact h
  | cons x X ih =>
    simp only [exitCarry]
    exact ih _ _ (by omega)

private theorem reverse_zero_head (W : List Nat) (c : Nat)
    (h : exitCarry W.reverse c=0) : W.headD 0≤9 := by
  cases W with
  | nil => simp only [List.headD_nil]; omega
  | cons x X =>
    have hh : (x+exitCarry X.reverse c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using h
    simp only [List.headD_cons]
    omega

private theorem scalar_heads (d dr di e er ei t tr ti u : Nat)
    (hd : d≤12) (he : e≤15)
    (hdr : dr≤1) (hdi : di≤1) (her : er≤1)
    (hei : ei≤1) (htr : tr≤1) (hti : ti≤1)
    (hDQ : (d+dr)/10=1)
    (hEQ : (e+er)/10=1)
    (hTQ : (t+tr)/10=1)
    (hU : u≤9)
    (h56 : (d%10+(d+dr)%10)%10+5+
      ((d%10+(d+dr)%10+di)/10)=e)
    (h58 : (e%10+(e+er)%10+1)%10+8+
      ((e%10+(e+er)%10+ei)/10)=t)
    (h60 : ((t+1)%10+(t+tr)%10)%10+5+
      (((t+1)%10+(t+tr)%10+ti)/10)=u)
    (hNoD : ¬(d=12 ∧ dr=1))
    (hNoE : ¬(e=15 ∧ er=1))
    (hNotNine : t≠9) :
    d=9 ∧ dr=1 ∧ di=1 ∧ e=15 ∧ er=0 ∧ t=10 ∧ u=6+tr := by
  have hdCases : d=9 ∨ d=10 ∨ d=11 ∨ d=12 := by omega
  have hdrCases : dr=0 ∨ dr=1 := by omega
  have hdiCases : di=0 ∨ di=1 := by omega
  have herCases : er=0 ∨ er=1 := by omega
  have heiCases : ei=0 ∨ ei=1 := by omega
  have htrCases : tr=0 ∨ tr=1 := by omega
  have htiCases : ti=0 ∨ ti=1 := by omega
  rcases hdCases with rfl|rfl|rfl|rfl <;>
    rcases hdrCases with rfl|rfl <;>
    rcases hdiCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hDQ h56
  all_goals
    subst e
    rcases herCases with rfl|rfl <;>
      rcases heiCases with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hEQ h58
  all_goals
    subst t
    rcases htrCases with rfl|rfl <;>
      rcases htiCases with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hTQ h60
  all_goals
    subst u
    first
    | exact False.elim (hNoD ⟨rfl,rfl⟩)
    | exact False.elim (hNoE ⟨rfl,rfl⟩)
    | exact False.elim (hNotNine rfl)
    | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | omega

theorem phase56_phase62_two_five_forces_ten
    (D E T U Z : List Nat)
    (hD : bounded D) (hE : bounded E) (hT : bounded T)
    (hU : bounded U) (hZ : bounded Z)
    (hDI : bounded (aligned D 0 0))
    (hEI : bounded (aligned E 0 1))
    (hTI : bounded (aligned T 1 1))
    (hUI : bounded (aligned U 1 0))
    (hZI : bounded (aligned Z 1 1))
    (hDS : Terminal16State (D++[10]) 2)
    (hES : Terminal16State (E++[16,16]) 5)
    (hTS : Terminal16State (T++[10,13]) 9)
    (hDr : exitCarry D.reverse 0=1)
    (hEr : exitCarry E.reverse 1=1)
    (hTr : exitCarry T.reverse 1=1)
    (hUr : exitCarry U.reverse 0=0)
    (hZr : exitCarry Z.reverse 1=0)
    (hZIP : exitCarry (aligned Z 1 1).reverse 1=1)
    (h56 : paddedScan (aligned D 0 0) 0 0
      (5+exitCarry (aligned D 0 0).reverse 0) 8=E++[16])
    (h58 : paddedScan (aligned E 0 1) 1 1
      (8+exitCarry (aligned E 0 1).reverse 1) 4=T++[10])
    (h60 : paddedScan (aligned T 1 1) 0 0
      (5+exitCarry (aligned T 1 1).reverse 0) 2=U)
    (h62 : paddedScan (aligned U 1 0) 0 0
      (exitCarry (aligned U 1 0).reverse 0) 8=Z++[16]) :
    D.headD 0=9 ∧ exitCarry D.tail.reverse 0=1 ∧
      exitCarry (aligned D.tail 0 0).reverse 0=1 ∧
      E.headD 0=15 ∧ exitCarry E.tail.reverse 1=0 ∧
      T.headD 0=10 ∧ U.headD 0=6+exitCarry T.tail.reverse 1 := by
  have hDne : D≠[] := by
    intro hn
    have hh : (0:Nat)=1 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hDr
    omega
  have hEne : E≠[] := by
    intro hn
    have hh := (terminal16_head_bounds (E++[16,16]) 5 hES).2
    simp only [hn,List.nil_append,List.cons_append,List.headD_cons,
      Nat.reduceAdd] at hh
    omega
  have hTne : T≠[] := by
    intro hn
    have hs : Terminal16State (10::[13]) 9 := by
      simpa only [hn,List.nil_append] using hTS
    have hs1 : Terminal16State [13] 1 :=
      terminal16_normal_step [13] 9 10 hs (by decide) (by decide)
    have hh := (terminal16_head_bounds [13] 1 hs1).2
    simp only [List.cons_append,List.headD_cons,Nat.reduceAdd] at hh
    omega
  obtain ⟨d,D3,hDW⟩ := List.exists_cons_of_ne_nil hDne
  obtain ⟨e,E3,hEW⟩ := List.exists_cons_of_ne_nil hEne
  obtain ⟨t,T3,hTW⟩ := List.exists_cons_of_ne_nil hTne
  have hD3 : bounded D3 := fun x hx => hD x
    (by rw [hDW]; exact List.mem_cons_of_mem d hx)
  have hE3 : bounded E3 := fun x hx => hE x
    (by rw [hEW]; exact List.mem_cons_of_mem e hx)
  have hT3 : bounded T3 := fun x hx => hT x
    (by rw [hTW]; exact List.mem_cons_of_mem t hx)
  have hdr := reverse_bit D3 0 hD3 (by decide)
  have her := reverse_bit E3 1 hE3 (by decide)
  have htr := reverse_bit T3 1 hT3 (by decide)
  have hd12 : d≤12 := by
    simpa only [hDW,List.cons_append,List.headD_cons,Nat.reduceAdd] using
      (terminal16_head_bounds (D++[10]) 2 hDS).2
  have he15 : e≤15 := by
    simpa only [hEW,List.cons_append,List.headD_cons,Nat.reduceAdd] using
      (terminal16_head_bounds (E++[16,16]) 5 hES).2
  have hDQ : (d+exitCarry D3.reverse 0)/10=1 := by
    simpa only [hDW,List.reverse_cons,exit_append,exitCarry] using hDr
  have hEQ : (e+exitCarry E3.reverse 1)/10=1 := by
    simpa only [hEW,List.reverse_cons,exit_append,exitCarry] using hEr
  have hTQ : (t+exitCarry T3.reverse 1)/10=1 := by
    simpa only [hTW,List.reverse_cons,exit_append,exitCarry] using hTr
  let gd := d%10+(d+exitCarry D3.reverse 0)%10
  let Gd := aligned D3 (d/10) 0
  let ge := e%10+(e+exitCarry E3.reverse 1)%10
  let Ge := aligned E3 (e/10) 1
  let gt := (t+1)%10+(t+exitCarry T3.reverse 1)%10
  let Gt := aligned T3 ((t+1)/10) 1
  have hDIWord : aligned D 0 0=gd::Gd := by
    simp only [hDW,aligned_cons,Nat.add_zero,gd,Gd]
  have hEIWord : aligned E 0 1=ge::Ge := by
    simp only [hEW,aligned_cons,Nat.add_zero,ge,Ge]
  have hTIWord : aligned T 1 1=gt::Gt := by
    simp only [hTW,aligned_cons,gt,Gt]
  have hGd : bounded Gd := fun x hx => hDI x
    (by rw [hDIWord]; exact List.mem_cons_of_mem gd hx)
  have hGe : bounded Ge := fun x hx => hEI x
    (by rw [hEIWord]; exact List.mem_cons_of_mem ge hx)
  have hGt : bounded Gt := fun x hx => hTI x
    (by rw [hTIWord]; exact List.mem_cons_of_mem gt hx)
  have hdi := reverse_bit Gd 0 hGd (by decide)
  have hei := reverse_bit Ge 1 hGe (by decide)
  have hti := reverse_bit Gt 0 hGt (by decide)
  have hDPort : exitCarry (aligned D 0 0).reverse 0=
      (gd+exitCarry Gd.reverse 0)/10 := by
    rw [hDIWord,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hEPort : exitCarry (aligned E 0 1).reverse 1=
      (ge+exitCarry Ge.reverse 1)/10 := by
    rw [hEIWord,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hTPort : exitCarry (aligned T 1 1).reverse 0=
      (gt+exitCarry Gt.reverse 0)/10 := by
    rw [hTIWord,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hCell56 : gd%10+5+(gd+exitCarry Gd.reverse 0)/10=e := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h56
    change (paddedScan (aligned D 0 0) 0 0
      (5+exitCarry (aligned D 0 0).reverse 0) 8).headD 0=
      (E++[16]).headD 0 at hh
    rw [hDPort,hDIWord,padded_scan_cons] at hh
    simpa only [hEW,List.cons_append,List.headD_cons,Nat.add_zero,
      Nat.add_assoc] using hh
  have hCell58 : (ge+1)%10+8+(ge+exitCarry Ge.reverse 1)/10=t := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h58
    change (paddedScan (aligned E 0 1) 1 1
      (8+exitCarry (aligned E 0 1).reverse 1) 4).headD 0=
      (T++[10]).headD 0 at hh
    rw [hEPort,hEIWord,padded_scan_cons] at hh
    simpa only [hTW,List.cons_append,List.headD_cons,Nat.add_assoc] using hh
  have hCell60 : gt%10+5+(gt+exitCarry Gt.reverse 0)/10=U.headD 0 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h60
    change (paddedScan (aligned T 1 1) 0 0
      (5+exitCarry (aligned T 1 1).reverse 0) 2).headD 0=U.headD 0 at hh
    rw [hTPort,hTIWord,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
  have hNoD : ¬(d=12 ∧ exitCarry D3.reverse 0=1) := by
    rintro ⟨hd,hdr1⟩
    have hdrOneBound := reverse_bit D3 1 hD3 (by decide)
    have hm := carry_mono D3.reverse 0 1 (by decide)
    have hdrOne : exitCarry D3.reverse 1=1 := by omega
    have hPad : bounded (D3++[10]) := by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hD3 x hx
      · have hx10 : x=10 := List.mem_singleton.mp hx
        rw [hx10]
        decide
    have hPadR : exitCarry (D3++[10]).reverse 1=1 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exitCarry,Nat.reduceAdd,
        Nat.reduceDiv] using hdrOne
    have hs : Terminal16State (12::(D3++[10])) 2 := by
      simpa only [hDW,hd,List.cons_append] using hDS
    exact terminal16_excess_reverse_impossible (D3++[10]) 2 hs hPad hPadR
  have hNoE : ¬(e=15 ∧ exitCarry E3.reverse 1=1) := by
    rintro ⟨he,her1⟩
    have hPad : bounded (E3++[16,16]) := by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hE3 x hx
      · have hx16 : x=16 := by
          simpa only [List.mem_cons,List.mem_singleton,or_self] using hx
        rw [hx16]
        decide
    have hPadR : exitCarry (E3++[16,16]).reverse 1=1 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exitCarry,Nat.reduceAdd,
        Nat.reduceDiv] using her1
    have hs : Terminal16State (15::(E3++[16,16])) 5 := by
      simpa only [hEW,he,List.cons_append] using hES
    exact terminal16_excess_reverse_impossible (E3++[16,16]) 5 hs hPad hPadR
  have hNotNine : t≠9 := by
    intro ht
    have hHead : T.headD 0=9 := by
      simpa only [hTW,List.headD_cons] using ht
    exact phase60_phase62_nine_image_positive_impossible T U Z
      hT hTI hU hUI hZ hZI hHead hTr hZr hZIP h60 h62
  obtain ⟨hd9,hdr1,hdi1,he15',her0,ht10,hu⟩ :=
    scalar_heads d (exitCarry D3.reverse 0) (exitCarry Gd.reverse 0)
      e (exitCarry E3.reverse 1) (exitCarry Ge.reverse 1)
      t (exitCarry T3.reverse 1) (exitCarry Gt.reverse 0) (U.headD 0)
      hd12 he15 hdr hdi her hei htr hti hDQ hEQ hTQ
      (reverse_zero_head U 0 hUr)
      (by simpa only [gd] using hCell56)
      (by simpa only [ge] using hCell58)
      (by simpa only [gt] using hCell60) hNoD hNoE hNotNine
  exact ⟨by simpa only [hDW,List.headD_cons] using hd9,
    by simpa only [hDW,List.tail_cons] using hdr1,
    by simpa only [hDW,List.tail_cons,Gd,hd9,Nat.reduceDiv] using hdi1,
    by simpa only [hEW,List.headD_cons] using he15',
    by simpa only [hEW,List.tail_cons] using her0,
    by simpa only [hTW,List.headD_cons] using ht10,
    by simpa only [hTW,List.tail_cons] using hu⟩

#print axioms phase56_phase62_two_five_forces_ten
end PhaseFiftySixTwoFiveTen
end UniformCapLeftTailDynamics
