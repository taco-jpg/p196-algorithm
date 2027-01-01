import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The exact following maps of the SAME F6/K8/phase63-next9 history
force the phase59 following prefix12. If its remaining reverse port is0,
the literal state9 and the same phase60/62 maps force the phase63 remaining
head0. This contradicts the positive image port supplied by the later trace.
All three input lists and all padded suffixes are retained.
SOURCE_ONLY_NOT_COMPILED. This is one conditional carry elimination. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyThreeFifteenNineEarlierCarry

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem reverse_zero_nonempty (W : List Nat)
    (h : exitCarry W.reverse 1=0) : W≠[] := by
  intro hn
  have hh : (1:Nat)=0 := by
    simpa only [hn,List.reverse_nil,exitCarry] using h
  omega

private theorem reverse_one_nonempty (W : List Nat)
    (h : exitCarry W.reverse 0=1) : W≠[] := by
  intro hn
  have hh : (0:Nat)=1 := by
    simpa only [hn,List.reverse_nil,exitCarry] using h
  omega

private theorem six_eight_nine_rows (v a b w c d : Nat)
    (hv : v≤13) (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (hVr : (v+a)/10=1)
    (hW : w=((v%10+(v+a)%10)+1)%10+4+
      ((v%10+(v+a)%10+b)/10))
    (hWr : (w+c)/10=1)
    (hR : ((w%10+(w+c)%10)+1)%10+8+
      ((w%10+(w+c)%10+d)/10)=9) :
    (v=12 ∧ a=0 ∧ w=9 ∧ c=1 ∧ d=1) ∨
    (v=12 ∧ a=1 ∧ w=10 ∧ c=0) := by
  have hvCases : v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 := by omega
  have haCases : a=0 ∨ a=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  have hcCases : c=0 ∨ c=1 := by omega
  have hdCases : d=0 ∨ d=1 := by omega
  rcases hvCases with rfl|rfl|rfl|rfl|rfl <;>
    rcases haCases with rfl|rfl <;> rcases hbCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hVr hW
  all_goals
    subst w
    rcases hcCases with rfl|rfl <;> rcases hdCases with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hWr hR <;>
      omega

private theorem state_nine_to_image_one_rows (t a b u c d : Nat)
    (ht : 8≤t) (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (hTr : (t+a)/10=0)
    (hU : u=((t+1)%10+(t+a)%10)%10+4+
      (((t+1)%10+(t+a)%10+b)/10))
    (hH : (u%10+(u+c)%10+d)/10=1) :
    u=14 ∧ c=1 ∧ d=1 := by
  have htCases : t=8 ∨ t=9 := by omega
  have haCases : a=0 ∨ a=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  have hcCases : c=0 ∨ c=1 := by omega
  have hdCases : d=0 ∨ d=1 := by omega
  rcases htCases with rfl|rfl <;> rcases haCases with rfl|rfl <;>
    rcases hbCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hTr hU
  all_goals
    subst u
    rcases hcCases with rfl|rfl <;> rcases hdCases with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hH <;>
      omega

private theorem zero_head_image_not_one (Z : List Nat)
    (hZ : bounded Z) (hZI : bounded (aligned Z 1 1))
    (hHead : (Z++[16]).headD 0=0)
    (hImage : exitCarry (aligned Z 1 1).reverse 1=1) : False := by
  have hZne : Z≠[] := by
    intro hn
    have hh : (16:Nat)=0 := by
      simpa only [hn,List.nil_append,List.headD_cons] using hHead
    omega
  obtain ⟨z,L,hZword⟩ := List.exists_cons_of_ne_nil hZne
  have hz : z=0 := by
    simpa only [hZword,List.cons_append,List.headD_cons] using hHead
  have hZero : Z=0::L := by simpa only [hz] using hZword
  have hL : bounded L := fun a ha => hZ a
    (by rw [hZero]; exact List.mem_cons_of_mem 0 ha)
  have hr := reverse_bit L 1 hL (by decide)
  have hMod : exitCarry L.reverse 1%10=exitCarry L.reverse 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hIword : aligned Z 1 1=
      (1+exitCarry L.reverse 1)::aligned L 0 1 := by
    rw [hZero,aligned_cons]
    simp only [Nat.zero_add,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hMod]
  have hJ : bounded (aligned L 0 1) := fun a ha => hZI a
    (by rw [hIword]; exact List.mem_cons_of_mem _ ha)
  have hs := reverse_bit (aligned L 0 1) 1 hJ (by decide)
  have hh := hImage
  rw [hIword,List.reverse_cons,exit_append] at hh
  simp only [exitCarry] at hh
  omega

private theorem zero_following_carry_impossible
    (T U Z : List Nat)
    (hT : bounded T) (hU : bounded U) (hZ : bounded Z)
    (hM : bounded (aligned T 1 1))
    (hH : bounded (aligned U 0 0))
    (hZI : bounded (aligned Z 1 1))
    (hState : Terminal16State (T++[10,13]) 9)
    (hTr : exitCarry T.reverse 1=0)
    (hUr : exitCarry U.reverse 0=1)
    (hHr : exitCarry (aligned U 0 0).reverse 0=1)
    (h60 : paddedScan (aligned T 1 1) 0 0
      (4+exitCarry (aligned T 1 1).reverse 0) 2=U)
    (h62 : paddedScan (aligned U 0 0) 1 0 0 8=Z++[16])
    (hImage : exitCarry (aligned Z 1 1).reverse 1=1) : False := by
  obtain ⟨t,A,hTword⟩ :=
    List.exists_cons_of_ne_nil (reverse_zero_nonempty T hTr)
  obtain ⟨u,B,hUword⟩ :=
    List.exists_cons_of_ne_nil (reverse_one_nonempty U hUr)
  have hA : bounded A := fun x hx => hT x
    (by rw [hTword]; exact List.mem_cons_of_mem t hx)
  have hB : bounded B := fun x hx => hU x
    (by rw [hUword]; exact List.mem_cons_of_mem u hx)
  have ha := reverse_bit A 1 hA (by decide)
  have hc := reverse_bit B 0 hB (by decide)
  have ht : 8≤t := by
    have hh := (terminal16_head_bounds (T++[10,13]) 9 hState).1
    have hh1 : 9≤t+1 := by
      simpa only [hTword,List.cons_append,List.headD_cons] using hh
    omega
  have hTport : (t+exitCarry A.reverse 1)/10=0 := by
    simpa only [hTword,List.reverse_cons,exit_append,exitCarry] using hTr
  let m := (t+1)%10+(t+exitCarry A.reverse 1)%10
  let M := aligned A ((t+1)/10) 1
  have hMword : aligned T 1 1=m::M := by
    simp only [hTword,aligned_cons,m,M]
  have hMt : bounded M := fun x hx => hM x
    (by rw [hMword]; exact List.mem_cons_of_mem m hx)
  have hb := reverse_bit M 0 hMt (by decide)
  have hMport : exitCarry (aligned T 1 1).reverse 0=
      (m+exitCarry M.reverse 0)/10 := by
    rw [hMword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hUfirst : u=m%10+4+(m+exitCarry M.reverse 0)/10 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h60
    rw [hMport,hMword,padded_scan_cons,hUword] at hh
    simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh.symm
  let n := u%10+(u+exitCarry B.reverse 0)%10
  let N := aligned B (u/10) 0
  have hHword : aligned U 0 0=n::N := by
    simp only [hUword,aligned_cons,Nat.add_zero,n,N]
  have hN : bounded N := fun x hx => hH x
    (by rw [hHword]; exact List.mem_cons_of_mem n hx)
  have hd := reverse_bit N 0 hN (by decide)
  have hHport : (n+exitCarry N.reverse 0)/10=1 := by
    simpa only [hHword,List.reverse_cons,exit_append,exitCarry] using hHr
  obtain ⟨hu14,hBr,_⟩ := state_nine_to_image_one_rows
    t (exitCarry A.reverse 1) (exitCarry M.reverse 0)
    u (exitCarry B.reverse 0) (exitCarry N.reverse 0)
    ht ha hb hc hd hTport
    (by simpa only [m] using hUfirst)
    (by simpa only [n] using hHport)
  have hUfourteen : U=14::B := by simpa only [hu14] using hUword
  have hHnine : aligned U 0 0=9::aligned B 1 0 := by
    rw [hUfourteen,aligned_cons,hBr] <;>
    simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hZero : (Z++[16]).headD 0=0 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h62
    rw [hHnine,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hh.symm
  exact zero_head_image_not_one Z hZ hZI hZero hImage

theorem phase60_phase62_nine_positive_earlier_carry
    (V W Z : List Nat)
    (hV : bounded V) (hW : bounded W) (hZ : bounded Z)
    (hVI : bounded (aligned V 0 1))
    (hWI : bounded (aligned W 0 0))
    (hZI : bounded (aligned Z 1 1))
    (hState : Terminal16State (V++[10,13]) 3)
    (hVr : exitCarry V.reverse 1=1)
    (hWr : exitCarry W.reverse 0=1)
    (h60 : paddedScan (aligned V 0 1) 1 0
      (4+exitCarry (aligned V 0 1).reverse 0) 2=W)
    (h62 : paddedScan (aligned W 0 0) 1 0
      (8+exitCarry (aligned W 0 0).reverse 0) 8=9::(Z++[16]))
    (hImage : exitCarry (aligned Z 1 1).reverse 1=1) :
    ∃ T, V=12::T ∧ exitCarry T.reverse 1=1 := by
  have hVne : V≠[] := by
    intro hn
    have hm := h60
    rw [hn] at hm
    change [7]=W at hm
    have hr := hWr
    rw [←hm] at hr
    change (0:Nat)=1 at hr
    omega
  obtain ⟨v,T,hVword⟩ := List.exists_cons_of_ne_nil hVne
  obtain ⟨w,U,hWword⟩ :=
    List.exists_cons_of_ne_nil (reverse_one_nonempty W hWr)
  have hT : bounded T := fun x hx => hV x
    (by rw [hVword]; exact List.mem_cons_of_mem v hx)
  have hU : bounded U := fun x hx => hW x
    (by rw [hWword]; exact List.mem_cons_of_mem w hx)
  have ha := reverse_bit T 1 hT (by decide)
  have hc := reverse_bit U 0 hU (by decide)
  have hv : v≤13 := by
    simpa only [hVword,List.cons_append,List.headD_cons] using
      (terminal16_head_bounds (V++[10,13]) 3 hState).2
  have hVport : (v+exitCarry T.reverse 1)/10=1 := by
    simpa only [hVword,List.reverse_cons,exit_append,exitCarry] using hVr
  have hWport : (w+exitCarry U.reverse 0)/10=1 := by
    simpa only [hWword,List.reverse_cons,exit_append,exitCarry] using hWr
  let g := v%10+(v+exitCarry T.reverse 1)%10
  let G := aligned T (v/10) 1
  have hVIword : aligned V 0 1=g::G := by
    simp only [hVword,aligned_cons,Nat.add_zero,g,G]
  have hG : bounded G := fun x hx => hVI x
    (by rw [hVIword]; exact List.mem_cons_of_mem g hx)
  have hb := reverse_bit G 0 hG (by decide)
  have hVIport : exitCarry (aligned V 0 1).reverse 0=
      (g+exitCarry G.reverse 0)/10 := by
    rw [hVIword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hFirst : w=(g+1)%10+4+(g+exitCarry G.reverse 0)/10 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h60
    rw [hVIport,hVIword,padded_scan_cons,hWword] at hh
    simpa only [List.headD_cons,Nat.add_assoc] using hh.symm
  let l := w%10+(w+exitCarry U.reverse 0)%10
  let H := aligned U (w/10) 0
  have hWIword : aligned W 0 0=l::H := by
    simp only [hWword,aligned_cons,Nat.add_zero,l,H]
  have hH : bounded H := fun x hx => hWI x
    (by rw [hWIword]; exact List.mem_cons_of_mem l hx)
  have hd := reverse_bit H 0 hH (by decide)
  have hWIport : exitCarry (aligned W 0 0).reverse 0=
      (l+exitCarry H.reverse 0)/10 := by
    rw [hWIword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hSecond : (l+1)%10+8+(l+exitCarry H.reverse 0)/10=9 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h62
    rw [hWIport,hWIword,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_assoc] using hh
  have hRows := six_eight_nine_rows v (exitCarry T.reverse 1)
    (exitCarry G.reverse 0) w (exitCarry U.reverse 0) (exitCarry H.reverse 0)
    hv ha hb hc hd hVport (by simpa only [g] using hFirst) hWport
    (by simpa only [l] using hSecond)
  rcases hRows with hZero|hOne
  · obtain ⟨hv12,hTr,hw9,hUr,hHr⟩ := hZero
    have hV12 : V=12::T := by simpa only [hv12] using hVword
    have hW9 : W=9::U := by simpa only [hw9] using hWword
    have hGdef : G=aligned T 1 1 := by simp only [G,hv12,Nat.reduceDiv]
    have hHdef : H=aligned U 0 0 := by simp only [H,hw9,Nat.reduceDiv]
    have hM : bounded (aligned T 1 1) := by simpa only [hGdef] using hG
    have hN : bounded (aligned U 0 0) := by simpa only [hHdef] using hH
    have hNr : exitCarry (aligned U 0 0).reverse 0=1 := by
      simpa only [hHdef] using hHr
    have hMbit := reverse_bit (aligned T 1 1) 0 hM (by decide)
    have hVI4 : aligned V 0 1=4::aligned T 1 1 := by
      rw [hV12,aligned_cons,hTr] <;>
      simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hVIzero : exitCarry (aligned V 0 1).reverse 0=0 := by
      rw [hVI4,List.reverse_cons,exit_append]
      simp only [exitCarry]
      omega
    have hMod : (4+exitCarry (aligned T 1 1).reverse 0)%10=
        4+exitCarry (aligned T 1 1).reverse 0 :=
      Nat.mod_eq_of_lt (by omega)
    have hCut60 : paddedScan (aligned T 1 1) 0 0
        (4+exitCarry (aligned T 1 1).reverse 0) 2=U := by
      have hh := h60
      rw [hVIzero,hVI4,padded_scan_cons,hW9] at hh
      have ht := (List.cons.inj hh).2
      simpa only [Nat.reduceAdd,Nat.reduceDiv,hMod] using ht
    have hWI9 : aligned W 0 0=9::aligned U 0 0 := by
      rw [hW9,aligned_cons,hUr] <;>
      simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hWIone : exitCarry (aligned W 0 0).reverse 0=1 := by
      rw [hWI9,List.reverse_cons,exit_append]
      simp only [exitCarry,hNr,Nat.reduceAdd,Nat.reduceDiv]
    have hCut62 : paddedScan (aligned U 0 0) 1 0 0 8=Z++[16] := by
      have hh := h62
      rw [hWIone,hWI9,padded_scan_cons] at hh
      have ht := (List.cons.inj hh).2
      simpa only [hNr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using ht
    have hTstate : Terminal16State (T++[10,13]) 9 :=
      terminal16_normal_step (T++[10,13]) 3 12
        (by simpa only [hV12,List.cons_append] using hState)
        (by decide) (by decide)
    exact False.elim (zero_following_carry_impossible T U Z
      hT hU hZ hM hN hZI hTstate hTr hUr hNr hCut60 hCut62 hImage)
  · refine ⟨T,?_,hOne.2.1⟩
    simpa only [hOne.1] using hVword

#print axioms phase60_phase62_nine_positive_earlier_carry
end PhaseSixtyThreeFifteenNineEarlierCarry
end UniformCapLeftTailDynamics
