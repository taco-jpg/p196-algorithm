import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightTenThirteenSuffix

/-! The SAME ten-thirteen phase25 suffix is peeled through the complete
phase26 and phase28 maps. All original equations and exact residual
inlets/pads remain in the returns. No finite census or branch exclusion.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightTenThirteenHighTailSources

abbrev TenThirteenFirstSuffixRows (z r y n : Nat) : Prop :=
  (z=0 ∧ r=0 ∧ y=8 ∧ n=1) ∨
  (z=0 ∧ r=1 ∧ y=9 ∧ n=2) ∨
  (z=4 ∧ r=1 ∧ y=8 ∧ n=10) ∨
  (z=5 ∧ r=0 ∧ y=9 ∧ n=11)

theorem phase26_ten_thirteen_eight_nine_suffix
    (W Y : List Nat) (hW : bounded W) (hY : bounded Y)
    (hN : bounded (aligned W 1 0))
    (hWr : exitCarry W.reverse 0=0) (hYr : exitCarry Y.reverse 1=0)
    (hmap : Y++[16]=phase38Scan (aligned W 1 0) 0
      (7+exitCarry (aligned W 1 0).reverse 0))
    (hWne : W≠[]) (hWh : W.headD 0=0 ∨ W.headD 0=4 ∨ W.headD 0=5) :
    (Y++[16]=phase38Scan (aligned W 1 0) 0
      (7+exitCarry (aligned W 1 0).reverse 0)) ∧
    exitCarry W.reverse 0=0 ∧ exitCarry Y.reverse 1=0 ∧
    (Y.headD 0=8 ∨ Y.headD 0=9) ∧
    (W.headD 0=5 → Y.headD 0=9) ∧
    ∃ z Z y T M n, bounded Z ∧ bounded T ∧ bounded M ∧
      W=z::Z ∧ Y=y::T ∧ M=aligned Z 0 0 ∧
      aligned W 1 0=n::M ∧ n=2*z+1+exitCarry Z.reverse 0 ∧
      TenThirteenFirstSuffixRows z (exitCarry Z.reverse 0) y n ∧
      T++[16]=phase38Scan M (n/10) ((n+exitCarry M.reverse 0)%10) := by
  refine ⟨hmap,hWr,hYr,?_⟩
  cases W with
  | nil => exact False.elim (hWne rfl)
  | cons z Z =>
    have hZ : bounded Z := fun a ha => hW a (List.mem_cons_of_mem z ha)
    have hz : z=0 ∨ z=4 ∨ z=5 := by
      simpa only [List.headD_cons] using hWh
    have hz5 : z≤5 := by omega
    let r := exitCarry Z.reverse 0
    have hr : r≤1 := exit_bound Z.reverse 0 (by decide)
      (fun a ha => hZ a (List.mem_reverse.mp ha))
    let M := aligned Z 0 0
    let n := 2*z+1+r
    have hqlo : (z+1)/10=0 := Nat.div_eq_of_lt (by omega)
    have hmlo : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    have hmhi : (z+r)%10=z+r := Nat.mod_eq_of_lt (by omega)
    have hadd : (z+1)+(z+r)=2*z+1+r := by omega
    have hNword : aligned (z::Z) 1 0=n::M := by
      simpa only [aligned_cons,hqlo,hmlo,hmhi,hadd,n,r,M]
    have hM : bounded M := by
      intro a ha
      apply hN a
      rw [hNword]
      exact List.mem_cons_of_mem n ha
    let s := exitCarry M.reverse 0
    have hs : s≤1 := exit_bound M.reverse 0 (by decide)
      (fun a ha => hM a (List.mem_reverse.mp ha))
    cases Y with
    | nil =>
      have hbad : (1:Nat)=0 := by
        simpa only [List.reverse_nil,exitCarry] using hYr
      exact False.elim ((by decide : (1:Nat)≠0) hbad)
    | cons y T =>
      have hT : bounded T := fun a ha => hY a (List.mem_cons_of_mem y ha)
      have ht : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
        (fun a ha => hT a (List.mem_reverse.mp ha))
      have hyq : (y+exitCarry T.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hYr
      have hy9 : y≤9 := by omega
      have hCells : y::(T++[16])=
          (n%10+(7+(n+s)/10))::
            paddedScan M (n/10) 0 ((n+s)%10) 8 := by
        change (y::T)++[16]=paddedScan (aligned (z::Z) 1 0) 0 0
          (7+exitCarry (aligned (z::Z) 1 0).reverse 0) 8 at hmap
        simpa only [hNword,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,Nat.add_zero,List.cons_append,s] using hmap
      have hHead : y=n%10+(7+(n+s)/10) := (List.cons.inj hCells).1
      have hn : n=2*z+1+r := rfl
      have hrCases : r=0 ∨ r=1 := by omega
      have hRows : TenThirteenFirstSuffixRows z r y n := by
        rcases hz with hz0|hz4|hz5
        · rcases hrCases with hr0|hr1
          · exact Or.inl ⟨hz0,hr0,by omega,by omega⟩
          · exact Or.inr (Or.inl ⟨hz0,hr1,by omega,by omega⟩)
        · rcases hrCases with hr0|hr1
          · omega
          · exact Or.inr (Or.inr (Or.inl ⟨hz4,hr1,by omega,by omega⟩))
        · rcases hrCases with hr0|hr1
          · exact Or.inr (Or.inr (Or.inr ⟨hz5,hr0,by omega,by omega⟩))
          · omega
      have hYhead : y=8 ∨ y=9 := by
        rcases hRows with h0|h1|h4|h5
        · exact Or.inl h0.2.2.1
        · exact Or.inr h1.2.2.1
        · exact Or.inl h4.2.2.1
        · exact Or.inr h5.2.2.1
      have hFive : z=5 → y=9 := by
        intro hzFive
        rcases hRows with h0|h1|h4|h5
        · omega
        · omega
        · omega
        · exact h5.2.2.1
      refine ⟨by simpa only [List.headD_cons] using hYhead,
        by simpa only [List.headD_cons] using hFive,
        z,Z,y,T,M,n,hZ,hT,hM,rfl,rfl,rfl,hNword,hn,hRows,?_⟩
      change T++[16]=paddedScan M (n/10) 0 ((n+s)%10) 8
      exact (List.cons.inj hCells).2

abbrev EightNinePhase28HeadRows (y q k : Nat) : Prop :=
  (y=8 ∧ q=0 ∧ k=16) ∨
  (y=8 ∧ q=1 ∧ k=17) ∨
  (y=9 ∧ q=0 ∧ k=18)

theorem phase28_eight_nine_high_suffix
    (Y R : List Nat) (hY : bounded Y) (hR : bounded R)
    (hK : bounded (aligned Y 0 1))
    (hYr : exitCarry Y.reverse 1=0)
    (hYh : Y.headD 0=8 ∨ Y.headD 0=9)
    (hmap : R++[10]=paddedScan (aligned Y 0 1) 1 1
      (8+exitCarry (aligned Y 0 1).reverse 1) 4) :
    (R++[10]=paddedScan (aligned Y 0 1) 1 1
      (8+exitCarry (aligned Y 0 1).reverse 1) 4) ∧
    exitCarry Y.reverse 1=0 ∧ R≠[] ∧ exitCarry R.reverse 1=1 ∧
    (R.headD 0=16 ∨ R.headD 0=17 ∨ R.headD 0=18) ∧
    (Y.headD 0=9 → R.headD 0=18) ∧
    ∃ y T L k E, bounded T ∧ bounded L ∧ bounded E ∧
      Y=y::T ∧ L=aligned T 0 1 ∧ aligned Y 0 1=k::L ∧ R=k::E ∧
      k=2*y+exitCarry T.reverse 1 ∧
      EightNinePhase28HeadRows y (exitCarry T.reverse 1) k ∧
      E++[10]=paddedScan L 1 1 (k-10+exitCarry L.reverse 1) 4 := by
  refine ⟨hmap,hYr,?_⟩
  cases Y with
  | nil =>
    have hbad : (1:Nat)=0 := by
      simpa only [List.reverse_nil,exitCarry] using hYr
    exact False.elim ((by decide : (1:Nat)≠0) hbad)
  | cons y T =>
    have hT : bounded T := fun a ha => hY a (List.mem_cons_of_mem y ha)
    have hy : y=8 ∨ y=9 := by simpa only [List.headD_cons] using hYh
    let q := exitCarry T.reverse 1
    have hq : q≤1 := exit_bound T.reverse 1 (by decide)
      (fun a ha => hT a (List.mem_reverse.mp ha))
    have hyq : (y+q)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hYr
    let L := aligned T 0 1
    let k := 2*y+q
    have hqlo : y/10=0 := Nat.div_eq_of_lt (by omega)
    have hmlo : y%10=y := Nat.mod_eq_of_lt (by omega)
    have hmhi : (y+q)%10=y+q := Nat.mod_eq_of_lt (by omega)
    have hadd : y+(y+q)=2*y+q := by omega
    have hKword : aligned (y::T) 0 1=k::L := by
      simpa only [aligned_cons,Nat.add_zero,hqlo,hmlo,hmhi,hadd,k,q,L]
    have hL : bounded L := by
      intro a ha
      apply hK a
      rw [hKword]
      exact List.mem_cons_of_mem k ha
    have hk : k=2*y+q := rfl
    have hRows : EightNinePhase28HeadRows y q k := by
      rcases hy with hy8|hy9
      · have hqCases : q=0 ∨ q=1 := by omega
        rcases hqCases with hq0|hq1
        · exact Or.inl ⟨hy8,hq0,by omega⟩
        · exact Or.inr (Or.inl ⟨hy8,hq1,by omega⟩)
      · exact Or.inr (Or.inr ⟨hy9,by omega,by omega⟩)
    have hkBounds : 16≤k ∧ k≤18 := by
      rcases hRows with h16|h17|h18
      · omega
      · omega
      · omega
    have hl : exitCarry L.reverse 1≤1 := exit_bound L.reverse 1 (by decide)
      (fun a ha => hL a (List.mem_reverse.mp ha))
    have hqr : (k+exitCarry L.reverse 1)/10=1 := by omega
    have hmr : (k+exitCarry L.reverse 1)%10=k-10+exitCarry L.reverse 1 := by omega
    have hqf : (k+1)/10=1 := by omega
    have hmf : (k+1)%10=k-9 := by omega
    have hout : (k-9)+9=k := by omega
    have hCells : R++[10]=k::
        paddedScan L 1 1 (k-10+exitCarry L.reverse 1) 4 := by
      simpa only [hKword,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,hqr,hmr,hqf,hmf,Nat.reduceAdd,hout] using hmap
    cases R with
    | nil =>
      have hbad : (10:Nat)=k := by
        simpa only [List.nil_append,List.headD_cons] using
          congrArg (fun X : List Nat => X.headD 0) hCells
      omega
    | cons a E =>
      have hE : bounded E := fun b hb => hR b (List.mem_cons_of_mem a hb)
      have hParts : a=k ∧ E++[10]=
          paddedScan L 1 1 (k-10+exitCarry L.reverse 1) 4 := by
        exact List.cons.inj (by simpa only [List.cons_append] using hCells)
      have he : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
        (fun b hb => hE b (List.mem_reverse.mp hb))
      have hqa : (a+exitCarry E.reverse 1)/10=1 := by omega
      have hRr : exitCarry (a::E).reverse 1=1 := by
        simp only [List.reverse_cons,exit_append,exitCarry,hqa]
      have hHead : a=16 ∨ a=17 ∨ a=18 := by
        rcases hRows with h16|h17|h18
        · exact Or.inl (hParts.1.trans h16.2.2)
        · exact Or.inr (Or.inl (hParts.1.trans h17.2.2))
        · exact Or.inr (Or.inr (hParts.1.trans h18.2.2))
      have hNine : y=9 → a=18 := by
        intro hy9
        rcases hRows with h16|h17|h18
        · omega
        · omega
        · exact hParts.1.trans h18.2.2
      exact ⟨by intro he; cases he,hRr,
        by simpa only [List.headD_cons] using hHead,
        by simpa only [List.headD_cons] using hNine,
        y,T,L,k,E,hT,hL,hE,rfl,rfl,hKword,
        by simpa only [hParts.1],hk,hRows,hParts.2⟩

#print axioms phase26_ten_thirteen_eight_nine_suffix
#print axioms phase28_eight_nine_high_suffix
end PhaseTwentySixTwentyEightTenThirteenHighTailSources
end UniformCapLeftTailDynamics
