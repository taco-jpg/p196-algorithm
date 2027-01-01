import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Complete phase60/62 exclusion of a leading9 against the actual positive
aligned remaining image. No terminal-state or independent realization premise.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtySixtyTwoNineImageObstruction

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem bit_cases (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem nine_positive (c : Nat) (hc : c≤1)
    (h : (9+c)/10=1) : c=1 := by omega

private theorem zero_pair (q : Nat) (hq : q≤1) :
    q/10=0 ∧ q%10=q := by
  rcases bit_cases q hq with rfl|rfl <;> exact ⟨by decide,by decide⟩

private theorem five_image (b : Nat) (hb : b≤1) :
    (5+1)%10+(5+b)%10=11+b := by
  rcases bit_cases b hb with rfl|rfl <;> decide

private theorem eleven_pair (b r : Nat) (hb : b≤1) (hr : r≤1) :
    (11+b+r)/10=1 ∧ (11+b)%10+1=2+b := by
  rcases bit_cases b hb with rfl|rfl <;>
    rcases bit_cases r hr with rfl|rfl <;> exact ⟨by decide,by decide⟩

private theorem tiny_image_impossible (b c k : Nat)
    (hb : b≤1) (hc : c≤1) (hk : k≤1)
    (h : (((2+b+1)%10+(2+b+c)%10)+k)/10=1) : False := by
  have hz : (((2+b+1)%10+(2+b+c)%10)+k)/10=0 := by
    rcases bit_cases b hb with rfl|rfl <;>
      rcases bit_cases c hc with rfl|rfl <;>
      rcases bit_cases k hk with rfl|rfl <;> decide
  exact (by decide : ¬((0:Nat)=1)) (hz.symm.trans h)

theorem phase60_phase62_nine_image_positive_impossible (T U Z : List Nat)
    (hT : bounded T) (hTI : bounded (aligned T 1 1))
    (hU : bounded U) (hUI : bounded (aligned U 1 0))
    (hZ : bounded Z) (hZI : bounded (aligned Z 1 1))
    (hNine : T.headD 0=9)
    (hTOne : exitCarry T.reverse 1=1)
    (hZZero : exitCarry Z.reverse 1=0)
    (hZImageOne : exitCarry (aligned Z 1 1).reverse 1=1)
    (h60 : paddedScan (aligned T 1 1) 0 0
      (5+exitCarry (aligned T 1 1).reverse 0) 2=U)
    (h62 : paddedScan (aligned U 1 0) 0 0
      (exitCarry (aligned U 1 0).reverse 0) 8=Z++[16]) : False := by
  have hTne : T≠[] := by
    intro hn
    have hh : (0:Nat)=9 := by simpa only [hn,List.headD_nil] using hNine
    exact (by decide : ¬((0:Nat)=9)) hh
  obtain ⟨t,T1,hTWord⟩ := List.exists_cons_of_ne_nil hTne
  have ht : t=9 := by simpa only [hTWord,List.headD_cons] using hNine
  have hT9 : T=9::T1 := by simpa only [ht] using hTWord
  have hT1 : bounded T1 := fun x hx => hT x
    (by rw [hT9]; exact List.mem_cons_of_mem 9 hx)
  have hT1bit := reverse_bit T1 1 hT1 (by decide)
  have hT1One : exitCarry T1.reverse 1=1 :=
    nine_positive (exitCarry T1.reverse 1) hT1bit
      (by simpa only [hT9,List.reverse_cons,exit_append,exitCarry] using hTOne)
  let J := aligned T1 1 1
  have hImageT : aligned T 1 1=0::J := by
    rw [hT9,aligned_cons,hT1One] <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,J]
  have hJ : bounded J := fun x hx => hTI x
    (by rw [hImageT]; exact List.mem_cons_of_mem 0 hx)
  let q := exitCarry J.reverse 0
  have hq := reverse_bit J 0 hJ (by decide)
  have hQPair := zero_pair q hq
  have hTImageZero : exitCarry (aligned T 1 1).reverse 0=0 := by
    rw [hImageT,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry,Nat.zero_add] using hQPair.1
  let U1 := paddedScan J 0 0 q 2
  have hUWord : U=5::U1 := by
    have hh := h60
    rw [hTImageZero,hImageT,padded_scan_cons] at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add,
      hQPair.2,U1,q] using hh.symm
  have hU1 : bounded U1 := fun x hx => hU x
    (by rw [hUWord]; exact List.mem_cons_of_mem 5 hx)
  let b := exitCarry U1.reverse 0
  have hb := reverse_bit U1 0 hU1 (by decide)
  let G := aligned U1 0 0
  have hFive := five_image b hb
  have hImageU : aligned U 1 0=(11+b)::G := by
    rw [hUWord,aligned_cons,hFive] <;> rfl
  have hG : bounded G := fun x hx => hUI x
    (by rw [hImageU]; exact List.mem_cons_of_mem (11+b) hx)
  have hr := reverse_bit G 0 hG (by decide)
  have hPair := eleven_pair b (exitCarry G.reverse 0) hb hr
  have hUImageOne : exitCarry (aligned U 1 0).reverse 0=1 := by
    rw [hImageU,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using hPair.1
  have hZne : Z≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hZZero
    exact (by decide : ¬((1:Nat)=0)) hh
  obtain ⟨z,Z1,hZWord⟩ := List.exists_cons_of_ne_nil hZne
  have hZFirst : z=2+b := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h62
    rw [hUImageOne,hImageU,padded_scan_cons] at hh
    simpa only [hZWord,List.cons_append,List.headD_cons,Nat.add_zero,hPair.2]
      using hh.symm
  have hZ1 : bounded Z1 := fun x hx => hZ x
    (by rw [hZWord]; exact List.mem_cons_of_mem z hx)
  have hc := reverse_bit Z1 1 hZ1 (by decide)
  let g := (z+1)%10+(z+exitCarry Z1.reverse 1)%10
  let M := aligned Z1 ((z+1)/10) 1
  have hImageZ : aligned Z 1 1=g::M := by
    simp only [hZWord,aligned_cons,g,M]
  have hM : bounded M := fun x hx => hZI x
    (by rw [hImageZ]; exact List.mem_cons_of_mem g hx)
  have hk := reverse_bit M 1 hM (by decide)
  have hQuot : (g+exitCarry M.reverse 1)/10=1 := by
    simpa only [hImageZ,List.reverse_cons,exit_append,exitCarry] using hZImageOne
  exact tiny_image_impossible b (exitCarry Z1.reverse 1) (exitCarry M.reverse 1)
    hb hc hk (by simpa only [g,hZFirst] using hQuot)

#print axioms phase60_phase62_nine_image_positive_impossible
end PhaseSixtySixtyTwoNineImageObstruction
end UniformCapLeftTailDynamics
