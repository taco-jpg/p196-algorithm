import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtySixTenSixWordPropagation
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFourCellSources

/-! The actual Q29 word is propagated through all complete phase30/32/34/36
maps on the SAME Q. Every suffix and terminal equation is retained, along
with the accepted complete head12 and four-cell physical parents.
No Q39 next1/next6 premise is asserted. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseEighteenPrefix PhaseTwentyEightPrefix PhaseThirtyTwoPrefix
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyThreeTwelveCoupledTrace PhaseThirtyFourThirtySixFourCellSources
open PhaseThirtyThirtySixTenSixWordPropagation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyThirtySixTenSixWordPropagationActual

private theorem split_before_terminal (P : List Nat) (z : Nat) :
    ∀ A B : List Nat, z∉P → A++[z]=P++B →
      ∃ T, A=P++T ∧ T++[z]=B := by
  induction P with
  | nil =>
    intro A B _ he
    exact ⟨A,rfl,by simpa only [List.nil_append] using he⟩
  | cons p P ih =>
    intro A B hn he
    cases A with
    | nil =>
      have hh := congrArg (fun X : List Nat => X.headD 0) he
      have hp : z=p := by
        simpa only [List.nil_append,List.cons_append,List.headD_cons] using hh
      exact False.elim (hn (by rw [hp]; exact List.mem_cons_self))
    | cons a A =>
      have hp : a=p ∧ A++[z]=P++B :=
        List.cons.inj (by simpa only [List.cons_append] using he)
      have hnP : z∉P := fun hz => hn (List.mem_cons_of_mem p hz)
      obtain ⟨T,hA,hT⟩ := ih A B hnP hp.2
      refine ⟨T, ?_, hT⟩
      simpa only [List.cons_append,hp.1] using
        (congrArg (fun X : List Nat => p::X) hA)

abbrev TenSixForwardWords (Q : Nat → List Nat) (R : List Nat) : Prop :=
  ∃ r M Z d a N V g L T t U E,
    r=exitCarry R.reverse 1 ∧ r≤1 ∧ bounded R ∧
    M=aligned R 1 1 ∧ bounded M ∧
    Q 30=0::13::10::8::10::12::13::(4+r)::M ∧
    Z=paddedScan M 0 0 (4+r+exitCarry M.reverse 0) 2 ∧ bounded Z ∧
    Q 31=4::5::9::9::4::7::(8+r)::Z ∧
    d=(8+r+exitCarry Z.reverse 0)/10 ∧ d≤1 ∧
    a=(8+r)+(8+r+exitCarry Z.reverse 0)%10 ∧ a≤18 ∧
    N=aligned Z 0 0 ∧ bounded N ∧
    Q 32=8::10::18::18::8::(14+d)::a::N ∧ bounded V ∧
    Q 33=12::9::10::18::17::(13+d)::V ∧
    V++[16]=((a+1)%10+(4+d+(a+exitCarry N.reverse 0)/10))::
      paddedScan N ((a+1)/10) 0 ((a+exitCarry N.reverse 0)%10) 8 ∧
    g=7+2*d+exitCarry V.reverse 1 ∧ g≤10 ∧
    L=aligned V 1 1 ∧ bounded L ∧ Q 34=5::0::2::18::16::g::L ∧
    bounded T ∧ Q 35=7::5::2::11::16::T ∧
    T++[10]=((g+1)%10+(6+(g+exitCarry L.reverse 1)/10))::
      paddedScan L ((g+1)/10) 1 ((g+exitCarry L.reverse 1)%10) 4 ∧
    t=exitCarry T.reverse 1 ∧ t≤1 ∧
    U=aligned T 1 1 ∧ bounded U ∧ Q 36=14::10::5::3::(13+t)::U ∧
    bounded E ∧ Q 37=8::6::6::8::(7+t)::E ∧
    E++[4]=paddedScan U 1 0 (3+t+exitCarry U.reverse 0) 2 ∧
    Head12CompleteTrace Q ∧ Phase37FourCellOpeningTrace Q ((7+t)::E)

theorem returning_ten_six_complete_word_propagation
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (R : List Nat)
    (h29 : Q 29=10::6::5::4::5::6::6::12::R) :
    (Q 29=10::6::5::4::5::6::6::12::R) ∧
      PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧ TenSixForwardWords Q R := by
  have hTrace28 := returning_phase27_thirty_one_prefix Q h (Q 27) rfl
  have hTrace31 := returning_phase31_thirty_eight_trace Q h
  have hSaved28 := hTrace28
  have hSaved31 := hTrace31
  rcases hTrace28 with ⟨_,_,_,_,_,_,_,hQ29,hQ30word,_,_,hQ30,hm30,_⟩
  rcases hTrace31 with
    ⟨hQ31,_,_,hQ32word,hQ32,hm32,hQ33,hQ34word,_,_,hQ34,hm34,
      hQ35,hQ36word,_,_,hQ36,hm36,hQ37,_⟩
  have hR : bounded R := by
    intro x hx
    apply hQ29 x
    rw [h29]
    simp [hx]
  let r := exitCarry R.reverse 1
  have hr : r≤1 := exit_bound R.reverse 1 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  let M := aligned R 1 1
  have h30 : Q 30=0::13::10::8::10::12::13::(4+r)::M := by
    simpa only [h29,phase30_ten_six_aligned_prefix R hR,r,M] using hQ30word
  have hM : bounded M := by
    intro x hx
    apply hQ30 x
    rw [h30]
    simp [hx]
  let Z := paddedScan M 0 0 (4+r+exitCarry M.reverse 0) 2
  have h31 : Q 31=4::5::9::9::4::7::(8+r)::Z := by
    have he := hm30
    change paddedScan (Q 30) 1 0 (5+exitCarry (Q 30).reverse 0) 2=6::Q 31 at he
    rw [h30,phase30_ten_six_scan_prefix M r hM hr] at he
    have ht := congrArg List.tail he
    simpa only [List.tail_cons,Z] using ht.symm
  have hZ : bounded Z := by
    intro x hx
    apply hQ31 x
    rw [h31]
    simp [hx]
  have hz : exitCarry Z.reverse 0≤1 := exit_bound Z.reverse 0 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  let d := (8+r+exitCarry Z.reverse 0)/10
  have hd : d≤1 := by dsimp only [d]; omega
  let a := (8+r)+(8+r+exitCarry Z.reverse 0)%10
  have ha : a≤18 := by
    have hm := Nat.mod_lt (8+r+exitCarry Z.reverse 0) (by decide : 0<10)
    dsimp only [a]
    omega
  let N := aligned Z 0 0
  have h32 : Q 32=8::10::18::18::8::(14+d)::a::N := by
    simpa only [h31,phase32_four_five_aligned_prefix Z r hZ hr,d,a,N] using hQ32word
  have hN : bounded N := by
    intro x hx
    apply hQ32 x
    rw [h32]
    simp [hx]
  have he32 : Q 33++[16]=
      [12,9,10,18,17,13+d]++
        (((a+1)%10+(4+d+(a+exitCarry N.reverse 0)/10))::
          paddedScan N ((a+1)/10) 0 ((a+exitCarry N.reverse 0)%10) 8) := by
    have he := hm32
    change paddedScan (Q 32) 1 0 (3+exitCarry (Q 32).reverse 0) 8=Q 33++[16] at he
    rw [h32,phase32_four_five_scan_prefix N a d hN ha hd] at he
    simpa only [List.cons_append,List.nil_append] using he.symm
  have hn32 : (16 : Nat)∉[12,9,10,18,17,13+d] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  obtain ⟨V,h33append,hVscan⟩ :=
    split_before_terminal [12,9,10,18,17,13+d] 16 (Q 33) _ hn32 he32
  have h33 : Q 33=12::9::10::18::17::(13+d)::V := by
    simpa only [List.cons_append,List.nil_append] using h33append
  have hV : bounded V := by
    intro x hx
    apply hQ33 x
    rw [h33]
    simp [hx]
  have hv : exitCarry V.reverse 1≤1 := exit_bound V.reverse 1 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  let g := 7+2*d+exitCarry V.reverse 1
  have hg : g≤10 := by dsimp only [g]; omega
  let L := aligned V 1 1
  have h34 : Q 34=5::0::2::18::16::g::L := by
    simpa only [h33,phase34_twelve_nine_aligned_prefix V d hV hd,g,L] using hQ34word
  have hL : bounded L := by
    intro x hx
    apply hQ34 x
    rw [h34]
    simp [hx]
  have he34 : Q 35++[10]=[7,5,2,11,16]++
      (((g+1)%10+(6+(g+exitCarry L.reverse 1)/10))::
        paddedScan L ((g+1)/10) 1 ((g+exitCarry L.reverse 1)%10) 4) := by
    have he := hm34
    change paddedScan (Q 34) 1 1 (1+exitCarry (Q 34).reverse 1) 4=Q 35++[10] at he
    rw [h34,phase34_twelve_nine_scan_prefix L g hL hg] at he
    simpa only [List.cons_append,List.nil_append] using he.symm
  obtain ⟨T,h35append,hTscan⟩ :=
    split_before_terminal [7,5,2,11,16] 10 (Q 35) _ (by decide) he34
  have h35 : Q 35=7::5::2::11::16::T := by
    simpa only [List.cons_append,List.nil_append] using h35append
  have hT : bounded T := by
    intro x hx
    apply hQ35 x
    rw [h35]
    simp [hx]
  let t := exitCarry T.reverse 1
  have ht : t≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  let U := aligned T 1 1
  have h36 : Q 36=14::10::5::3::(13+t)::U := by
    simpa only [h35,phase36_seven_five_aligned_prefix T hT,t,U] using hQ36word
  have hU : bounded U := by
    intro x hx
    apply hQ36 x
    rw [h36]
    simp [hx]
  have he36 : Q 37++[4]=[8,6,6,8,7+t]++
      paddedScan U 1 0 (3+t+exitCarry U.reverse 0) 2 := by
    have he := hm36
    change paddedScan (Q 36) 0 0 (3+exitCarry (Q 36).reverse 0) 2=Q 37++[4] at he
    rw [h36,phase36_seven_five_scan_prefix U t hU ht] at he
    simpa only [List.cons_append,List.nil_append] using he.symm
  have hn36 : (4 : Nat)∉[8,6,6,8,7+t] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  obtain ⟨E,h37append,hEscan⟩ :=
    split_before_terminal [8,6,6,8,7+t] 4 (Q 37) _ hn36 he36
  have h37 : Q 37=8::6::6::8::(7+t)::E := by
    simpa only [List.cons_append,List.nil_append] using h37append
  have hE : bounded E := by
    intro x hx
    apply hQ37 x
    rw [h37]
    simp [hx]
  have hFour := returning_phase37_eight_six_six_eight_sources Q h ((7+t)::E) h37
  refine ⟨h29,hSaved28,hSaved31,?_⟩
  exact ⟨r,M,Z,d,a,N,V,g,L,T,t,U,E,rfl,hr,hR,rfl,hM,h30,
    rfl,hZ,h31,rfl,hd,rfl,ha,rfl,hN,h32,hV,h33,hVscan,rfl,hg,rfl,
    hL,h34,hT,h35,hTscan,rfl,ht,rfl,hU,h36,hE,h37,hEscan,hFour.1,hFour.2⟩

#print axioms split_before_terminal
#print axioms returning_ten_six_complete_word_propagation
end PhaseThirtyThirtySixTenSixWordPropagationActual
end UniformCapLeftTailDynamics
