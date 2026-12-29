import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourPrefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! The next actual phase24 output11 after5,9,10, for source6,7,7.
The same terminal4 map forces the next source3 or7 and retains its
complete residual scan, true low inlet and reflected inlet0.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyFourPrefix PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyFourSixSevenSevenElevenSources

private theorem fourth_eleven_cell
    (a d : Nat) (ha : a≤18) (hd : d≤1)
    (h : (a+1)%10+(4+(a+d)/10)=11) :
    a=6 ∨ a=15 := by
  have hbits : (a+d)/10=0 ∨ (a+d)/10=1 := by omega
  rcases hbits with h0|h1
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem phase24_six_seven_seven_eleven_sources
    (J E R : List Nat) (hJ : bounded J) (hE : bounded E)
    (hJr : exitCarry J.reverse 1=0)
    (hEword : E=aligned (6::7::7::J) 1 1)
    (h24 : phase24Prefix E=(5::9::10::11::R)++[4]) :
    E=aligned (6::7::7::J) 1 1 ∧
    phase24Prefix E=(5::9::10::11::R)++[4] ∧
      ∃ z K L, J=z::K ∧ bounded K ∧ bounded L ∧ L=aligned K 0 1 ∧
        ((z=3 ∧ exitCarry K.reverse 1=0 ∧
          R++[4]=paddedScan L 0 0 (6+exitCarry L.reverse 0) 2) ∨
         (z=7 ∧ exitCarry K.reverse 1=1 ∧
          R++[4]=paddedScan L 1 0 (5+exitCarry L.reverse 0) 2)) := by
  have h7J : exitCarry (7::J).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hJr,
      Nat.reduceAdd,Nat.reduceDiv]
  have h77J : exitCarry (7::7::J).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (7+exitCarry (7::J).reverse 1)/10=0
    rw [h7J]
  let A := aligned J 0 1
  have hEshape : E=13::14::14::A := by
    simpa only [aligned_cons,h77J,h7J,hJr,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,A] using hEword
  have hA : bounded A := by
    intro x hx
    apply hE x
    rw [hEshape]
    exact List.mem_cons_of_mem 13
      (List.mem_cons_of_mem 14 (List.mem_cons_of_mem 14 hx))
  let f := exitCarry A.reverse 0
  have hf : f≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have h14A : exitCarry (14::A).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (14+f)/10=1
    omega
  have h1414A : exitCarry (14::14::A).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (14+exitCarry (14::A).reverse 0)/10=1
    rw [h14A]
  have hEr : exitCarry E.reverse 0=1 := by
    rw [hEshape,List.reverse_cons,exit_append]
    change (13+exitCarry (14::14::A).reverse 0)/10=1
    rw [h1414A]
  have h24scan : paddedScan (13::14::14::A) 0 0 2 2=
      (5::9::10::11::R)++[4] := by
    change paddedScan E 0 0 (1+exitCarry E.reverse 0) 2=
      (5::9::10::11::R)++[4] at h24
    rw [hEr,hEshape] at h24
    exact h24
  have hAtail : paddedScan A 1 0 ((14+exitCarry A.reverse 0)%10) 2=
      11::(R++[4]) := by
    have hh := congrArg (fun X : List Nat => X.tail.tail.tail) h24scan
    simpa only [padded_scan_cons,h1414A,h14A,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,List.cons_append,List.tail_cons] using hh
  have hfmod : (14+exitCarry A.reverse 0)%10=4+f := by
    change (14+f)%10=4+f
    omega
  have hAmap : paddedScan A 1 0 (4+f) 2=11::(R++[4]) := by
    simpa only [hfmod] using hAtail
  have hJne : J≠[] := by
    intro hz
    have hh := congrArg (fun X : List Nat => X.headD 0) hAmap
    have hbad : (7:Nat)=11 := by
      simpa only [f,A,hz,N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.headD_cons,Nat.reduceAdd] using hh
    exact (by decide : (7:Nat)≠11) hbad
  obtain ⟨z,K,hJshape⟩ : ∃ z K, J=z::K := by
    cases J with
    | nil => exact False.elim (hJne rfl)
    | cons z K => exact ⟨z,K,rfl⟩
  subst J
  have hz : z≤18 := hJ z List.mem_cons_self
  have hK : bounded K := fun x hx => hJ x (List.mem_cons_of_mem z hx)
  let q := exitCarry K.reverse 1
  have hq : q≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hquot : (z+q)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,q] using hJr
  let a := z%10+(z+q)%10
  let L := aligned K (z/10) 1
  have hAshape : A=a::L := by
    simpa only [A,a,L,q,Nat.add_zero] using aligned_cons z K 0 1
  have ha : a≤18 := hA a (by rw [hAshape]; exact List.mem_cons_self)
  have hL : bounded L := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem a hx
  let d := exitCarry L.reverse 0
  have hd : d≤1 := exit_bound L.reverse 0 (by decide)
    (fun x hx => hL x (List.mem_reverse.mp hx))
  have hfr : f=(a+d)/10 := by
    simp only [f,hAshape,List.reverse_cons,exit_append,exitCarry,d]
  have hAcells : ((a+1)%10+(4+f))::
      paddedScan L ((a+1)/10) 0 ((a+d)%10) 2=11::(R++[4]) := by
    have hh := hAmap
    rw [hAshape,padded_scan_cons] at hh
    exact hh
  have hhead : (a+1)%10+(4+(a+d)/10)=11 := by
    have hh := (List.cons.inj hAcells).1
    simpa only [hfr] using hh
  have hcut : paddedScan L ((a+1)/10) 0 ((a+d)%10) 2=R++[4] :=
    (List.cons.inj hAcells).2
  have hchoices := fourth_eleven_cell a d ha hd hhead
  rcases hchoices with ha6|ha15
  · have hn : a≠9 := by rw [ha6]; decide
    have hsource := nonnine_cell_unique z 3 0 q 0 hz (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using ha6) hn
    have hLword : L=aligned K 0 1 := by
      simp only [L,hsource.1,Nat.reduceDiv]
    have hmod : (6+d)%10=6+d := Nat.mod_eq_of_lt (by omega)
    have hRmap : R++[4]=paddedScan L 0 0 (6+d) 2 := by
      simpa only [ha6,Nat.reduceAdd,Nat.reduceDiv,hmod] using hcut.symm
    exact ⟨hEword,h24,z,K,L,rfl,hK,hL,hLword,Or.inl ⟨hsource.1,hsource.2,hRmap⟩⟩
  · have hn : a≠9 := by rw [ha15]; decide
    have hsource := nonnine_cell_unique z 7 0 q 1 hz (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using ha15) hn
    have hLword : L=aligned K 0 1 := by
      simp only [L,hsource.1,Nat.reduceDiv]
    have hmod : (15+d)%10=5+d := by omega
    have hRmap : R++[4]=paddedScan L 1 0 (5+d) 2 := by
      simpa only [ha15,Nat.reduceAdd,Nat.reduceDiv,hmod] using hcut.symm
    exact ⟨hEword,h24,z,K,L,rfl,hK,hL,hLword,Or.inr ⟨hsource.1,hsource.2,hRmap⟩⟩

#print axioms fourth_eleven_cell
#print axioms phase24_six_seven_seven_eleven_sources
end PhaseTwentyFourSixSevenSevenElevenSources
end UniformCapLeftTailDynamics
