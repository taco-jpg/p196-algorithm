import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenFiveDeficit

/-! Couple the three original phase46 inverse modes to the SAME full48
map and terminal state. Both exact residual maps are retained. The
surviving rows are necessary conditions, not an exclusion theorem.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseTwentySevenTenFiveDeficit
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseFortySixFortyEightZeroCoupling

def imageHead (x l r : Nat) : Nat := (x+l)%10+(x+r)%10

abbrev Phase46Mode (b l i p r : Nat) : Prop :=
  (b=3 ∧ l=0 ∧ i=1 ∧ p=0 ∧ r=1) ∨
  (b=5 ∧ l=1 ∧ i=0 ∧ p=1 ∧ r=0) ∨
  (b=9 ∧ l=1 ∧ i=1 ∧ p=0 ∧ r=1)

abbrev TargetRows (t s z : Nat) : Prop :=
  (t=0 ∧ s=1 ∧ z=7) ∨
  (t=1 ∧ z=8+s) ∨
  (t=5 ∧ z=7+s) ∨
  (t=6 ∧ s=0 ∧ z=9)

abbrev SourceRows (b v a c t : Nat) : Prop :=
  (b=3 ∧
    ((v=9 ∧ a=1 ∧ t=c) ∨
     (v=10 ∧ a=0 ∧ t=1) ∨
     (v=12 ∧ t=5+a))) ∨
  (b=5 ∧ v=6 ∧ t=5+a) ∨
  (b=9 ∧
    ((v=9 ∧ a=1 ∧ t=1) ∨
     (v=11 ∧ a=1 ∧ t=5) ∨
     (v=12 ∧ a=0 ∧ t=6) ∨
     (v=14 ∧ a=0 ∧ t=c) ∨
     (v=16 ∧ t=5+a)))

private theorem bit_nonzero_one (s : Nat) (hs : s≤1) (hn : s≠0) :
    s=1 := by omega

private theorem target_normal_bounds (t s z : Nat)
    (h : TargetRows t s z) (hn : t≠0) : 1≤t ∧ t≤10 := by
  rcases h with ⟨h0,_,_⟩|⟨h1,_⟩|⟨h5,_⟩|⟨h6,_,_⟩ <;> omega

private theorem zero_head_state_one (B : List Nat)
    (h : Terminal16State (0::B) 1) :
    Terminal16State B 10 := by
  obtain ⟨F,i,p,hF,hi,hs,hm⟩ := h
  have hMap : phase38Scan F i p=0::(B++[16]) := by
    simpa only [List.cons_append] using hm.symm
  have hNe : B++[16]≠[] := by
    intro hn
    have hl := congrArg List.length hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨A,hWord,hA,hiOne,hpZero,hAr,hCut⟩ :=
    scan_deficit_one_step F (B++[16]) i p 1 hF hi
      hNe (by decide) hs hMap
  exact ⟨A,1,9,hA,by decide,by rw [hAr],hCut⟩

private theorem coupled_scalar
    (b l i p r v a c t s d z : Nat)
    (hMode : Phase46Mode b l i p r)
    (hv : v≤18) (ha : a≤1) (hc : c≤1) (hs : s≤1) (hd : d≤1)
    (hLow : b≤v+1) (hHigh : v≤b+10)
    (hPort : (v+a)/10=r)
    (hFirst : t=(imageHead v l a+i)%10+p+(imageHead v l a+c)/10)
    (hTargetPort : (t+s)/10=0)
    (hSecond : (imageHead t 0 s)%10+6+(imageHead t 0 s+d)/10=z)
    (hz : z≤9) (hZero : t=0 → s=1) :
    b≤v ∧ v≤b+9 ∧ 7≤z ∧
      TargetRows t s z ∧ SourceRows b v a c t := by
  have hvc : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨
      v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨
      v=13 ∨ v=14 ∨ v=15 ∨ v=16 ∨ v=17 ∨ v=18 := by omega
  have hac : a=0 ∨ a=1 := by omega
  have hcc : c=0 ∨ c=1 := by omega
  have hsc : s=0 ∨ s=1 := by omega
  have hdc : d=0 ∨ d=1 := by omega
  unfold TargetRows SourceRows
  rcases hMode with ⟨rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;>
    rcases hvc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hac with rfl|rfl <;> rcases hcc with rfl|rfl <;>
    rcases hsc with rfl|rfl <;> rcases hdc with rfl|rfl <;>
    simp_all only [imageHead,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  all_goals (first | decide | omega)

structure CoupledZeroTailCut
    (V T C : List Nat) (z b l i p v t : Nat) (A B : List Nat) : Prop where
  source_word : V=v::A
  target_word : T=t::B
  bounded_source_tail : bounded A
  bounded_target_tail : bounded B
  image_source_tail_bounded : bounded (aligned A ((v+l)/10) 1)
  image_target_tail_bounded : bounded (aligned B (t/10) 1)
  source_tail_state : Terminal16State (A++[16,16]) (v-b)
  target_tail_state : Terminal16State (B++[10,13]) (if t=0 then 10 else t-1)
  target_lower : 7≤z
  target_rows : TargetRows t (exitCarry B.reverse 1) z
  source_rows : SourceRows b v (exitCarry A.reverse 1)
    (exitCarry (aligned A ((v+l)/10) 1).reverse 1) t
  residual46 : paddedScan (aligned A ((v+l)/10) 1)
    ((imageHead v l (exitCarry A.reverse 1)+i)/10) 1
    ((imageHead v l (exitCarry A.reverse 1)+
      exitCarry (aligned A ((v+l)/10) 1).reverse 1)%10) 4=B
  residual48 : paddedScan (aligned B (t/10) 1)
    ((imageHead t 0 (exitCarry B.reverse 1))/10) 0
    ((imageHead t 0 (exitCarry B.reverse 1)+
      exitCarry (aligned B (t/10) 1).reverse 0)%10) 2=C++[4]

/-- Complete two-map cut for all three retained original inverse modes. -/
theorem phase46_phase48_zero_following_coupled
    (V T C : List Nat) (z b l i p r : Nat)
    (hMode : Phase46Mode b l i p r)
    (hV : bounded V) (hI : bounded (aligned V l 1))
    (hVr : exitCarry V.reverse 1=r)
    (hVState : Terminal16State (V++[16,16]) b)
    (hT : bounded T) (hJ : bounded (aligned T 0 1))
    (hTr : exitCarry T.reverse 1=0)
    (hTState : Terminal16State (T++[10,13]) 1)
    (hz : z≤9)
    (h46 : paddedScan (aligned V l 1) i 1
      (p+exitCarry (aligned V l 1).reverse 1) 4=T)
    (h48 : paddedScan (aligned T 0 1) 0 0
      (6+exitCarry (aligned T 0 1).reverse 0) 2=(z::C)++[4]) :
    ∃ v A t B, CoupledZeroTailCut V T C z b l i p v t A B := by
  have hTne : T≠[] := by
    intro hn
    have hb : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hTr
    exact (by decide : (1:Nat)≠0) hb
  have hVne : V≠[] := by
    intro hn
    have hTword : T=[6] := by
      rcases hMode with ⟨rfl,rfl,rfl,rfl,rfl⟩|
        ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;>
        simpa [hn,N152CarrySeparation.NeutralRunInverse.aligned,
          paddedScan,digits,exitCarry] using h46.symm
    have hzTen : z=10 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) h48.symm
      simpa [hTword,N152CarrySeparation.NeutralRunInverse.aligned,
        paddedScan,digits,exitCarry] using hh
    omega
  obtain ⟨v,A,hVword⟩ := List.exists_cons_of_ne_nil hVne
  obtain ⟨t,B,hTword⟩ := List.exists_cons_of_ne_nil hTne
  have hv : v≤18 := hV v (by rw [hVword]; exact List.mem_cons_self)
  have hA : bounded A := fun x hx => hV x
    (by rw [hVword]; exact List.mem_cons_of_mem v hx)
  have hB : bounded B := fun x hx => hT x
    (by rw [hTword]; exact List.mem_cons_of_mem t hx)
  let a := exitCarry A.reverse 1
  let M := aligned A ((v+l)/10) 1
  let g := imageHead v l a
  have ha : a≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hIword : aligned V l 1=g::M := by
    simp only [hVword,aligned_cons,g,imageHead,M,a]
  have hM : bounded M := fun x hx => hI x
    (by rw [hIword]; exact List.mem_cons_of_mem g hx)
  let c := exitCarry M.reverse 1
  have hc : c≤1 := exit_bound M.reverse 1 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
  have hSourcePort : (v+a)/10=r := by
    simpa only [hVword,List.reverse_cons,exit_append,exitCarry,a] using hVr
  have hIport : exitCarry (aligned V l 1).reverse 1=(g+c)/10 := by
    simp only [hIword,List.reverse_cons,exit_append,exitCarry,c]
  have hCut46 := h46
  rw [hIport,hIword,padded_scan_cons] at hCut46
  have hFirst : t=(g+i)%10+p+(g+c)/10 := by
    simpa only [hTword,List.headD_cons,Nat.add_assoc] using
      (congrArg (fun L : List Nat => L.headD 0) hCut46).symm
  have hRest46 : paddedScan M ((g+i)/10) 1 ((g+c)%10) 4=B := by
    simpa only [hTword,List.tail_cons,c] using congrArg List.tail hCut46
  let s := exitCarry B.reverse 1
  let J := aligned B (t/10) 1
  let h := imageHead t 0 s
  have hs : s≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hJword : aligned T 0 1=h::J := by
    simp only [hTword,aligned_cons,Nat.add_zero,h,imageHead,J,s]
  have hJb : bounded J := fun x hx => hJ x
    (by rw [hJword]; exact List.mem_cons_of_mem h hx)
  let d := exitCarry J.reverse 0
  have hd : d≤1 := exit_bound J.reverse 0 (by decide)
    (fun x hx => hJb x (List.mem_reverse.mp hx))
  have hTargetPort : (t+s)/10=0 := by
    simpa only [hTword,List.reverse_cons,exit_append,exitCarry,s] using hTr
  have hJport : exitCarry (aligned T 0 1).reverse 0=(h+d)/10 := by
    simp only [hJword,List.reverse_cons,exit_append,exitCarry,d]
  have hCut48 := h48
  rw [hJport,hJword,padded_scan_cons] at hCut48
  have hSecond : h%10+6+(h+d)/10=z := by
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero,Nat.add_assoc] using
      congrArg (fun L : List Nat => L.headD 0) hCut48
  have hRest48 : paddedScan J (h/10) 0 ((h+d)%10) 2=C++[4] := by
    simpa only [List.cons_append,List.tail_cons,Nat.add_zero,d] using
      congrArg List.tail hCut48
  have hZero : t=0 → s=1 := by
    intro htZero
    by_cases hsZero : s=0
    · have hBport : exitCarry B.reverse 1=0 := hsZero
      have hPaddedPort : exitCarry (B++[10,13]).reverse 1=0 := by
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,exit_append,exitCarry,
          Nat.reduceAdd,Nat.reduceDiv] using hBport
      have hDeficit : Terminal16State (0::(B++[10,13])) 1 := by
        simpa only [hTword,htZero,List.cons_append] using hTState
      exact False.elim (terminal16_deficit_reverse_zero_impossible
        (B++[10,13]) 1 (by decide) hDeficit hPaddedPort)
    · exact bit_nonzero_one s hs hsZero
  have hVBounds := terminal16_head_bounds (V++[16,16]) b hVState
  have hLow : b≤v+1 := by
    simpa only [hVword,List.cons_append,List.headD_cons] using hVBounds.1
  have hHigh : v≤b+10 := by
    simpa only [hVword,List.cons_append,List.headD_cons] using hVBounds.2
  have hRows := coupled_scalar b l i p r v a c t s d z
    hMode hv ha hc hs hd hLow hHigh hSourcePort hFirst hTargetPort
    hSecond hz hZero
  have hAState : Terminal16State (A++[16,16]) (v-b) :=
    terminal16_normal_step (A++[16,16]) b v
      (by simpa only [hVword,List.cons_append] using hVState)
      hRows.1 hRows.2.1
  have hBState : Terminal16State (B++[10,13]) (if t=0 then 10 else t-1) := by
    by_cases htZero : t=0
    · have hDeficit : Terminal16State (0::(B++[10,13])) 1 := by
        simpa only [hTword,htZero,List.cons_append] using hTState
      have hn := zero_head_state_one (B++[10,13]) hDeficit
      simpa only [if_pos htZero] using hn
    · have hb := target_normal_bounds t s z hRows.2.2.2.1 htZero
      have hn := terminal16_normal_step (B++[10,13]) 1 t
        (by simpa only [hTword,List.cons_append] using hTState) hb.1 hb.2
      simpa only [if_neg htZero] using hn
  exact ⟨v,A,t,B,
    { source_word := hVword
      target_word := hTword
      bounded_source_tail := hA
      bounded_target_tail := hB
      image_source_tail_bounded := hM
      image_target_tail_bounded := hJb
      source_tail_state := hAState
      target_tail_state := hBState
      target_lower := hRows.2.2.1
      target_rows := hRows.2.2.2.1
      source_rows := hRows.2.2.2.2
      residual46 := hRest46
      residual48 := hRest48 }⟩

#print axioms phase46_phase48_zero_following_coupled
end PhaseFortySixFortyEightZeroCoupling
end UniformCapLeftTailDynamics
