import P196.UniformCapLeftTailDynamics.RootEightB537SevenPositiveHeadScalar
import P196.UniformCapLeftTailDynamics.RootEightB537CFourNinePositivePorts
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! Complete-list lift of the head7 positive following-port scalar.
The four original scans keep their distinct reflected inlets and borders.
The literal terminal suffix [10,13] excludes the excess13 positive-tail arm.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open B537SevenPositiveHeadScalar B537CFourNinePositivePorts
open BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537SevenPositiveThirteenCut

private theorem seven_positive_first_maps
    (A D F W Y : List Nat)
    (hImage12 : bounded (aligned (7::A) 1 1))
    (hImage14 : bounded (aligned (6::D) 1 0))
    (hImage16 : bounded (aligned (4::F) 1 1))
    (hImage18 : bounded (aligned (6::W) 0 1))
    (hAReverse : exitCarry A.reverse 1=1)
    (hDReverse : exitCarry D.reverse 0=1)
    (hFReverse : exitCarry F.reverse 1=1)
    (hWReverse : exitCarry W.reverse 1=0)
    (h12 : paddedScan (aligned (7::A) 1 1) 0 0 0 2=(6::D)++[4])
    (h14 : paddedScan (aligned (6::D) 1 0) 0 0 0 8=(4::F)++[16])
    (h16 : paddedScan (aligned (4::F) 1 1) 0 1
      (5+exitCarry (aligned (4::F) 1 1).reverse 1) 4=6::W)
    (h18 : paddedScan (aligned (6::W) 0 1) 1 0
      (exitCarry (aligned (6::W) 0 1).reverse 0) 2=(4::Y)++[4]) :
    bounded (aligned A 0 1) ∧ bounded (aligned D 0 0) ∧
      bounded (aligned F 0 1) ∧ bounded (aligned W 0 1) ∧
      paddedScan (aligned A 0 1) 1 0
        (6+exitCarry (aligned A 0 1).reverse 0) 2=D++[4] ∧
      paddedScan (aligned D 0 0) 1 0
        (4+exitCarry (aligned D 0 0).reverse 0) 8=F++[16] ∧
      paddedScan (aligned F 0 1) 1 1
        (exitCarry (aligned F 0 1).reverse 1) 4=W ∧
      paddedScan (aligned W 0 1) 1 0
        (2+exitCarry (aligned W 0 1).reverse 0) 2=Y++[4] := by
  have hI12 : aligned (7::A) 1 1=16::aligned A 0 1 := by
    simp only [aligned_cons,hAReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hI14 : aligned (6::D) 1 0=14::aligned D 0 0 := by
    simp only [aligned_cons,hDReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hI16 : aligned (4::F) 1 1=10::aligned F 0 1 := by
    simp only [aligned_cons,hFReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hI18 : aligned (6::W) 0 1=12::aligned W 0 1 := by
    simp only [aligned_cons,hWReverse,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hIA : bounded (aligned A 0 1) := fun x hx => hImage12 x
    (by rw [hI12]; exact List.mem_cons_of_mem 16 hx)
  have hID : bounded (aligned D 0 0) := fun x hx => hImage14 x
    (by rw [hI14]; exact List.mem_cons_of_mem 14 hx)
  have hIF : bounded (aligned F 0 1) := fun x hx => hImage16 x
    (by rw [hI16]; exact List.mem_cons_of_mem 10 hx)
  have hIW : bounded (aligned W 0 1) := fun x hx => hImage18 x
    (by rw [hI18]; exact List.mem_cons_of_mem 12 hx)
  let u := exitCarry (aligned A 0 1).reverse 0
  let v := exitCarry (aligned D 0 0).reverse 0
  let z := exitCarry (aligned F 0 1).reverse 1
  let j := exitCarry (aligned W 0 1).reverse 0
  have hu : u≤1 := exit_bound _ 0 (by decide)
    (fun x hx => hIA x (List.mem_reverse.mp hx))
  have hv : v≤1 := exit_bound _ 0 (by decide)
    (fun x hx => hID x (List.mem_reverse.mp hx))
  have hz : z≤1 := exit_bound _ 1 (by decide)
    (fun x hx => hIF x (List.mem_reverse.mp hx))
  have hj : j≤1 := exit_bound _ 0 (by decide)
    (fun x hx => hIW x (List.mem_reverse.mp hx))
  have h16Mod : (16+u)%10=6+u := by omega
  have h14Mod : (14+v)%10=4+v := by omega
  have h10Mod : (10+z)%10=z := by omega
  have h10Div : (10+z)/10=1 := by omega
  have h12Mod : (12+j)%10=2+j := by omega
  have h12Div : (12+j)/10=1 := by omega
  have hCut12 : paddedScan (aligned A 0 1) 1 0 (6+u) 2=D++[4] := by
    have hh := h12
    rw [hI12,padded_scan_cons] at hh
    have hc : 6::paddedScan (aligned A 0 1) 1 0 (6+u) 2=6::(D++[4]) := by
      simpa only [List.cons_append,u,h16Mod,
        Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero] using hh
    exact (List.cons.inj hc).2
  have hCut14 : paddedScan (aligned D 0 0) 1 0 (4+v) 8=F++[16] := by
    have hh := h14
    rw [hI14,padded_scan_cons] at hh
    have hc : 4::paddedScan (aligned D 0 0) 1 0 (4+v) 8=4::(F++[16]) := by
      simpa only [List.cons_append,v,h14Mod,
        Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero] using hh
    exact (List.cons.inj hc).2
  have hCut16 : paddedScan (aligned F 0 1) 1 1 z 4=W := by
    have hh := h16
    rw [hI16,padded_scan_cons] at hh
    have hc : 6::paddedScan (aligned F 0 1) 1 1 z 4=6::W := by
      simpa only [hI16,List.reverse_cons,exit_append,exitCarry,z,h10Div,h10Mod,
        Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add] using hh
    exact (List.cons.inj hc).2
  have hCut18 : paddedScan (aligned W 0 1) 1 0 (2+j) 2=Y++[4] := by
    have hh := h18
    rw [hI18,padded_scan_cons] at hh
    have hc : 4::paddedScan (aligned W 0 1) 1 0 (2+j) 2=4::(Y++[4]) := by
      simpa only [hI18,List.cons_append,List.reverse_cons,exit_append,exitCarry,j,
        h12Div,h12Mod,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
    exact (List.cons.inj hc).2
  exact ⟨hIA,hID,hIF,hIW,hCut12,hCut14,hCut16,hCut18⟩

theorem b537_seven_positive_thirteen_complete_cut
    (A D F W Y : List Nat)
    (hA : bounded A) (hD : bounded D) (hF : bounded F)
    (hW : bounded W) (hY : bounded Y)
    (hImage12 : bounded (aligned (7::A) 1 1))
    (hImage14 : bounded (aligned (6::D) 1 0))
    (hImage16 : bounded (aligned (4::F) 1 1))
    (hImage18 : bounded (aligned (6::W) 0 1))
    (hYImage : bounded (aligned Y 0 0))
    (hAReverse : exitCarry A.reverse 1=1)
    (hDReverse : exitCarry D.reverse 0=1)
    (hFReverse : exitCarry F.reverse 1=1)
    (hWReverse : exitCarry W.reverse 1=0)
    (hYReverse : exitCarry Y.reverse 0=1)
    (hYImageReverse : exitCarry (aligned Y 0 0).reverse 0=1)
    (hState : Terminal16State (A++[10,13]) 3)
    (h12 : paddedScan (aligned (7::A) 1 1) 0 0 0 2=(6::D)++[4])
    (h14 : paddedScan (aligned (6::D) 1 0) 0 0 0 8=(4::F)++[16])
    (h16 : paddedScan (aligned (4::F) 1 1) 0 1
      (5+exitCarry (aligned (4::F) 1 1).reverse 1) 4=6::W)
    (h18 : paddedScan (aligned (6::W) 0 1) 1 0
      (exitCarry (aligned (6::W) 0 1).reverse 0) 2=(4::Y)++[4]) :
    ∃ U V L Z : List Nat,
      A=13::U ∧ D=13::V ∧ F=11::L ∧ W=3::Z ∧
      bounded U ∧ bounded V ∧ bounded L ∧ bounded Z ∧
      bounded (aligned U 1 1) ∧ bounded (aligned V 1 0) ∧
      exitCarry U.reverse 1=0 ∧ exitCarry V.reverse 0=0 ∧
      exitCarry L.reverse 1=0 ∧ exitCarry Z.reverse 1=0 ∧
      paddedScan (aligned U 1 1) 0 0
        (6+exitCarry (aligned U 1 1).reverse 0) 2=V++[4] ∧
      paddedScan (aligned V 1 0) 0 0
        (6+exitCarry (aligned V 1 0).reverse 0) 8=L++[16] := by
  obtain ⟨hIA,hID,hIF,hIW,hCut12,hCut14,hCut16,hCut18⟩ :=
    seven_positive_first_maps A D F W Y hImage12 hImage14 hImage16 hImage18
      hAReverse hDReverse hFReverse hWReverse h12 h14 h16 h18
  have hANe : A≠[] := by
    intro hn
    have hNil : aligned A 0 1=[] := by
      simpa only [hn] using (rfl : aligned ([] : List Nat) 0 1=[])
    have hEmpty : paddedScan (aligned A 0 1) 1 0
        (6+exitCarry (aligned A 0 1).reverse 0) 2=[9] := by
      simpa only [hNil,List.reverse_nil,exitCarry,Nat.add_zero] using
        (rfl : paddedScan [] 1 0 6 2=[9])
    have hLength := congrArg List.length (hEmpty.symm.trans hCut12)
    have hDLength : D.length=0 := by
      simp only [List.length_append,List.length_cons,List.length_nil] at hLength
      omega
    have hDNil : D=[] := List.length_eq_zero_iff.mp hDLength
    have hHead := congrArg (fun X : List Nat => X.headD 0)
      (hEmpty.symm.trans hCut12)
    simp only [hDNil,List.nil_append,List.headD_cons] at hHead
    omega
  have hDNe : D≠[] := by
    intro hn
    have hh := congrArg List.length hCut12
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,List.length_append,List.length_cons,List.length_nil] at hh
    have hLength : A.length=0 := by omega
    exact hANe (List.length_eq_zero_iff.mp hLength)
  have hFNe : F≠[] := by
    intro hn
    have hh := congrArg List.length hCut14
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,List.length_append,List.length_cons,List.length_nil] at hh
    have hLength : D.length=0 := by omega
    exact hDNe (List.length_eq_zero_iff.mp hLength)
  have hWNe : W≠[] := by
    intro hn
    have hh := congrArg List.length hCut16
    rw [padded_scan_length] at hh
    simp only [hn,List.length_nil] at hh
    omega
  have hYNe : Y≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hYReverse
    omega
  obtain ⟨a,U,hAWord⟩ : ∃ a U, A=a::U := by
    cases A with
    | nil => exact False.elim (hANe rfl)
    | cons a U => exact ⟨a,U,rfl⟩
  have hU : bounded U := fun x hx => hA x
    (by rw [hAWord]; exact List.mem_cons_of_mem a hx)
  obtain ⟨b,V,hDWord⟩ : ∃ b V, D=b::V := by
    cases D with
    | nil => exact False.elim (hDNe rfl)
    | cons b V => exact ⟨b,V,rfl⟩
  have hV : bounded V := fun x hx => hD x
    (by rw [hDWord]; exact List.mem_cons_of_mem b hx)
  obtain ⟨c,L,hFWord⟩ : ∃ c L, F=c::L := by
    cases F with
    | nil => exact False.elim (hFNe rfl)
    | cons c L => exact ⟨c,L,rfl⟩
  have hL : bounded L := fun x hx => hF x
    (by rw [hFWord]; exact List.mem_cons_of_mem c hx)
  obtain ⟨d,Z,hWWord⟩ : ∃ d Z, W=d::Z := by
    cases W with
    | nil => exact False.elim (hWNe rfl)
    | cons d Z => exact ⟨d,Z,rfl⟩
  have hZ : bounded Z := fun x hx => hW x
    (by rw [hWWord]; exact List.mem_cons_of_mem d hx)
  obtain ⟨e,Y1,hYWord⟩ : ∃ e Y1, Y=e::Y1 := by
    cases Y with
    | nil => exact False.elim (hYNe rfl)
    | cons e Y1 => exact ⟨e,Y1,rfl⟩
  have hY1 : bounded Y1 := fun x hx => hY x
    (by rw [hYWord]; exact List.mem_cons_of_mem e hx)
  have ha : a≤13 := by
    have hh := (terminal16_head_bounds (A++[10,13]) 3 hState).2
    simpa only [hAWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  let sa := exitCarry U.reverse 1
  let sb := exitCarry V.reverse 0
  let sc := exitCarry L.reverse 1
  let sd := exitCarry Z.reverse 1
  let se := exitCarry Y1.reverse 0
  have hsa : sa≤1 := exit_bound U.reverse 1 (by decide)
    (fun x hx => hU x (List.mem_reverse.mp hx))
  have hsb : sb≤1 := exit_bound V.reverse 0 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hsc : sc≤1 := exit_bound L.reverse 1 (by decide)
    (fun x hx => hL x (List.mem_reverse.mp hx))
  have hsd : sd≤1 := exit_bound Z.reverse 1 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hse : se≤1 := exit_bound Y1.reverse 0 (by decide)
    (fun x hx => hY1 x (List.mem_reverse.mp hx))
  have hASource : (a+sa)/10=1 := by
    simpa only [hAWord,List.reverse_cons,exit_append,exitCarry,sa]
      using hAReverse
  have hDSource : (b+sb)/10=1 := by
    simpa only [hDWord,List.reverse_cons,exit_append,exitCarry,sb]
      using hDReverse
  have hFSource : (c+sc)/10=1 := by
    simpa only [hFWord,List.reverse_cons,exit_append,exitCarry,sc]
      using hFReverse
  have hWSource : (d+sd)/10=0 := by
    simpa only [hWWord,List.reverse_cons,exit_append,exitCarry,sd]
      using hWReverse
  have hYSource : (e+se)/10=1 := by
    simpa only [hYWord,List.reverse_cons,exit_append,exitCarry,se]
      using hYReverse
  let ga := a%10+(a+sa)%10
  let Ia := aligned U (a/10) 1
  have hAAlign : aligned A 0 1=ga::Ia := by
    simp only [hAWord,aligned_cons,Nat.add_zero,ga,Ia,sa]
  have hIa : bounded Ia := fun x hx => hIA x
    (by rw [hAAlign]; exact List.mem_cons_of_mem ga hx)
  let ua := exitCarry Ia.reverse 0
  have hua : ua≤1 := exit_bound Ia.reverse 0 (by decide)
    (fun x hx => hIa x (List.mem_reverse.mp hx))
  let gb := b%10+(b+sb)%10
  let Ib := aligned V (b/10) 0
  have hDAlign : aligned D 0 0=gb::Ib := by
    simp only [hDWord,aligned_cons,Nat.add_zero,gb,Ib,sb]
  have hIb : bounded Ib := fun x hx => hID x
    (by rw [hDAlign]; exact List.mem_cons_of_mem gb hx)
  let ub := exitCarry Ib.reverse 0
  have hub : ub≤1 := exit_bound Ib.reverse 0 (by decide)
    (fun x hx => hIb x (List.mem_reverse.mp hx))
  let gc := c%10+(c+sc)%10
  let Ic := aligned L (c/10) 1
  have hFAlign : aligned F 0 1=gc::Ic := by
    simp only [hFWord,aligned_cons,Nat.add_zero,gc,Ic,sc]
  have hIc : bounded Ic := fun x hx => hIF x
    (by rw [hFAlign]; exact List.mem_cons_of_mem gc hx)
  let uc := exitCarry Ic.reverse 1
  have huc : uc≤1 := exit_bound Ic.reverse 1 (by decide)
    (fun x hx => hIc x (List.mem_reverse.mp hx))
  let gd := d%10+(d+sd)%10
  let Id := aligned Z (d/10) 1
  have hWAlign : aligned W 0 1=gd::Id := by
    simp only [hWWord,aligned_cons,Nat.add_zero,gd,Id,sd]
  have hId : bounded Id := fun x hx => hIW x
    (by rw [hWAlign]; exact List.mem_cons_of_mem gd hx)
  let ud := exitCarry Id.reverse 0
  have hud : ud≤1 := exit_bound Id.reverse 0 (by decide)
    (fun x hx => hId x (List.mem_reverse.mp hx))
  have hExcess : ¬(a=13 ∧ sa=1) := by
    intro hh
    obtain ⟨haThirteen,hsOne⟩ := hh
    have hPadBound : bounded (U++[10,13]) := by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hU x hx
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl <;> decide
    have hPadReverse : exitCarry (U++[10,13]).reverse 1=1 := by
      exact (terminal_ten_thirteen_reverse_one U).trans
        (by simpa only [sa] using hsOne)
    have hExcessState : Terminal16State ((3+10)::(U++[10,13])) 3 := by
      simpa only [hAWord,haThirteen,List.cons_append,Nat.reduceAdd] using hState
    exact terminal16_excess_reverse_impossible (U++[10,13]) 3
      hExcessState hPadBound hPadReverse
  have hHead12 :
      b=((a%10+(a+sa)%10)+1)%10+
        (6+((a%10+(a+sa)%10)+ua)/10) := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hCut12
    rw [hAAlign,padded_scan_cons] at hh
    simpa only [hAAlign,hDWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,ga,ua] using hh.symm
  have hHead14 :
      c=((b%10+(b+sb)%10)+1)%10+
        (4+((b%10+(b+sb)%10)+ub)/10) := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hCut14
    rw [hDAlign,padded_scan_cons] at hh
    simpa only [hDAlign,hFWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,gb,ub] using hh.symm
  have hHead16 :
      d=((c%10+(c+sc)%10)+1)%10+
        ((c%10+(c+sc)%10)+uc)/10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hCut16
    rw [hFAlign,padded_scan_cons] at hh
    simpa only [hFAlign,hWWord,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,gc,uc] using hh.symm
  have hHead18 :
      e=((d%10+(d+sd)%10)+1)%10+
        (2+((d%10+(d+sd)%10)+ud)/10) := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hCut18
    rw [hWAlign,padded_scan_cons] at hh
    simpa only [hWAlign,hYWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,gd,ud] using hh.symm
  obtain ⟨haThirteen,hsaZero,hbThirteen,hsbZero,hcEleven,hdForm,hdLo,hdHi⟩ :=
    seven_positive_heads_before_phase18_image a b c d e sa sb sc sd se ua ub uc ud
      ha hsa hsb hsc hsd hse hua hub huc hud
      hASource hDSource hFSource hWSource hYSource hExcess
      hHead12 hHead14 hHead16 hHead18
  have hImage18Word : bounded (aligned (6::d::Z) 0 1) := by
    simpa only [hWWord] using hImage18
  have h18Word : paddedScan (aligned (6::d::Z) 0 1) 1 0
      (exitCarry (aligned (6::d::Z) 0 1).reverse 0) 2=(4::Y)++[4] := by
    simpa only [hWWord] using h18
  obtain ⟨hdThree,hZReverse,Y2,hYNine,hY2,hY2Image,hY2Reverse,hY2ImageReverse⟩ :=
    phase18_six_small_second_positive_cut Z Y d
      (by omega) hdHi hZ hY hImage18Word hYImage hYReverse hYImageReverse h18Word
  have hscZero : sc=0 := by omega
  have hUReverse : exitCarry U.reverse 1=0 := by simpa only [sa] using hsaZero
  have hVReverse : exitCarry V.reverse 0=0 := by simpa only [sb] using hsbZero
  have hLReverse : exitCarry L.reverse 1=0 := by simpa only [sc] using hscZero
  have hUImage : bounded (aligned U 1 1) := by
    simpa only [Ia,haThirteen,Nat.reduceDiv] using hIa
  have hVImage : bounded (aligned V 1 0) := by
    simpa only [Ib,hbThirteen,Nat.reduceDiv] using hIb
  have hADeep : A=13::U := by simpa only [haThirteen] using hAWord
  have hDDeep : D=13::V := by simpa only [hbThirteen] using hDWord
  have hFDeep : F=11::L := by simpa only [hcEleven] using hFWord
  have hWDeep : W=3::Z := by simpa only [hdThree] using hWWord
  have hADeepAlign : aligned A 0 1=6::aligned U 1 1 := by
    simp only [hADeep,aligned_cons,hUReverse,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hDDeepAlign : aligned D 0 0=6::aligned V 1 0 := by
    simp only [hDDeep,aligned_cons,hVReverse,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  let j := exitCarry (aligned U 1 1).reverse 0
  let k := exitCarry (aligned V 1 0).reverse 0
  have hj : j≤1 := exit_bound _ 0 (by decide)
    (fun x hx => hUImage x (List.mem_reverse.mp hx))
  have hk : k≤1 := exit_bound _ 0 (by decide)
    (fun x hx => hVImage x (List.mem_reverse.mp hx))
  have hjDiv : (6+j)/10=0 := by omega
  have hjMod : (6+j)%10=6+j := by omega
  have hkDiv : (6+k)/10=0 := by omega
  have hkMod : (6+k)%10=6+k := by omega
  have hNext12 : paddedScan (aligned U 1 1) 0 0 (6+j) 2=V++[4] := by
    have hh := hCut12
    rw [hADeepAlign,padded_scan_cons] at hh
    have hc : 13::paddedScan (aligned U 1 1) 0 0 (6+j) 2=13::(V++[4]) := by
      simpa only [hADeepAlign,hDDeep,List.cons_append,List.reverse_cons,exit_append,exitCarry,
        j,hjDiv,hjMod,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
    exact (List.cons.inj hc).2
  have hNext14 : paddedScan (aligned V 1 0) 0 0 (6+k) 8=L++[16] := by
    have hh := hCut14
    rw [hDDeepAlign,padded_scan_cons] at hh
    have hc : 11::paddedScan (aligned V 1 0) 0 0 (6+k) 8=11::(L++[16]) := by
      simpa only [hDDeepAlign,hFDeep,List.cons_append,List.reverse_cons,exit_append,exitCarry,
        k,hkDiv,hkMod,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
    exact (List.cons.inj hc).2
  exact ⟨U,V,L,Z,hADeep,hDDeep,hFDeep,hWDeep,hU,hV,hL,hZ,hUImage,hVImage,
    hUReverse,hVReverse,hLReverse,hZReverse,hNext12,hNext14⟩

#print axioms seven_positive_first_maps
#print axioms b537_seven_positive_thirteen_complete_cut
end B537SevenPositiveThirteenCut
end UniformCapLeftTailDynamics
