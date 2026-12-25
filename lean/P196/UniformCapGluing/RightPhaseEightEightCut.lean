import P196.UniformCapGluing.RightPhaseEightResidualCuts

/-!
Uncompiled original-root22/head17 continuation. Actual phase6 third8
forces phase8 second9 through the closing cycle and shared physical carries.
The earlier explicit phase8-second8 exclusion is retained as a corollary.
No rank, finite envelope, cap witness or actual196 entry is assumed or proved.
-/
namespace N76RightPhaseEightEightCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightSpatialFifthCoherence N76RightHighPairProjection
open N76RightLowPairProjection N76RightLowJointProjection
open N76RightInteriorCoherence N76RightTerminalSuffix
open N76RightWidthFour N76RightPhaseEightSixClosingCut
open N76RightPhaseEightResidualCuts
set_option warningAsError true
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000


/-- A bounded carry is split before using it in a nested quotient. -/
private theorem carry_cases (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by
  cases c with
  | zero => exact Or.inl rfl
  | succ c =>
      have hz : c=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hc)
      subst c
      exact Or.inr rfl

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem actual_high_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=1)
    (hn : P.length+1=f.targetLeft.length+n) (hz : n<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    highPairValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=coeff Z n := by
  have he := accepted_shifted_coefficient f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at he
  exact he

private theorem actual_low_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=0)
    (hn : P.length=f.targetLeft.length+n) (hz : n+1<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    lowJointValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=
      (coeff Z n,coeff Z (n+1)) := by
  obtain ⟨hu,hv⟩ := accepted_aligned_pair f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at hu
  apply Prod.ext
  · exact hu
  · exact hv

private theorem actual_fourth_bounds
    (R : Nat → List Nat) (h : Right228 R 0)
    (t u v a q : Nat) (T : List Nat) (ht : t<228)
    (hw : R t=u::v::a::q::T) :
    q≤18 ∧ exitCarry T.reverse (tableFrame (t%76)).highIn≤1 := by
  have edge := h t ht
  have hq : q≤18 := edge.1 q (by simp [hw])
  have hb : bounded T.reverse := by
    intro x hx
    exact edge.1 x (by simp [hw,List.mem_reverse.mp hx])
  exact ⟨hq,exit_bound T.reverse (tableFrame (t%76)).highIn
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb⟩

private theorem coeff_lt (R : Nat → List Nat) (h : Right228 R 0)
    (t : Fin 228) (j : Nat) : coeff (R t) j<19 := by
  have hb : bounded (R t) := by
    intro x hx
    exact (h t t.isLt).1 x (by simp [hx])
  unfold coeff
  cases he : (R t).drop j with
  | nil => simp
  | cons a T =>
    have hm : a∈(R t).drop j := by simp [he]
    have ha := hb a (List.mem_of_mem_drop hm)
    simp only [List.headD_cons]
    omega

private theorem high_carries (a q y : Nat) (h : HighPairAllowed a q y) :
    ∃ lo hi : Nat, lo≤1 ∧ hi≤1 ∧ highPairValue a q lo hi=y := by
  simp only [HighPairAllowed,highPairOutputs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h
  · exact ⟨0,0,by decide,by decide,h.symm⟩
  · exact ⟨0,1,by decide,by decide,h.symm⟩
  · exact ⟨1,0,by decide,by decide,h.symm⟩
  · exact ⟨1,1,by decide,by decide,h.symm⟩

private theorem high_to_ten_scalar (a q lo hi : Nat)
    (ha : a=5 ∨ a=14) (hq : q≤18) (hl : lo≤1) (hh : hi≤1)
    (he : highPairValue a q lo hi=10) : q=5 ∨ q=14 := by
  rcases ha with rfl|rfl
  · have zl : (5+lo)/10=0 := by omega
    have bh : (q+hi)/10≤1 := by omega
    have dh : (5+(q+hi)/10)%10=5+(q+hi)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [highPairValue,zl,Nat.add_zero,dh] at he
    rcases carry_cases ((q+hi)/10) bh with hcarry|hcarry <;>
      rw [hcarry] at he <;> omega
  · have zl : (14+lo)/10=1 := by omega
    have bh : (q+hi)/10≤1 := by omega
    have dh : (14+(q+hi)/10)%10=4+(q+hi)/10 := by omega
    simp only [highPairValue,zl,dh] at he
    rcases carry_cases ((q+hi)/10) bh with hcarry|hcarry <;>
      rw [hcarry] at he <;> omega

private theorem high_to_ten (a q : Nat) (ha : a=5 ∨ a=14)
    (hq : q≤18) (h : HighPairAllowed a q 10) : q=5 ∨ q=14 := by
  obtain ⟨lo,hi,hl,hh,he⟩ := high_carries a q 10 h
  exact high_to_ten_scalar a q lo hi ha hq hl hh he

private theorem high_upper_scalar (a q lo hi : Nat)
    (ha : a=5 ∨ a=14) (hq : q≤18) (hl : lo≤1) (hh : hi≤1) :
    highPairValue a q lo hi≤15 := by
  rcases ha with rfl|rfl
  · have zl : (5+lo)/10=0 := by omega
    have bh : (q+hi)/10≤1 := by omega
    have dh : (5+(q+hi)/10)%10=5+(q+hi)/10 :=
      Nat.mod_eq_of_lt (by omega)
    have bm : q%10<10 := Nat.mod_lt q (by decide)
    simp only [highPairValue,zl,Nat.add_zero,dh]
    omega
  · have zl : (14+lo)/10=1 := by omega
    have bh : (q+hi)/10≤1 := by omega
    have dh : (14+(q+hi)/10)%10=4+(q+hi)/10 := by omega
    have bm : (q+1)%10<10 := Nat.mod_lt (q+1) (by decide)
    simp only [highPairValue,zl,dh]
    omega

private theorem low_collar (r : Nat) (hr : r≤1)
    (he : (10+1)%10+(10+r)%10=2) : r=1 := by omega

private theorem high_after_fourteen_lower
    (a q r lo k : Nat) (ha : a=5 ∨ a=14)
    (hq : q≤18) (hr : r≤18) (hl : lo≤1) (hk : k≤1)
    (hfirst : highPairValue a q lo ((r+k)/10)=14) :
    8≤highPairValue q r ((a+lo)/10) k := by
  have hc : (r+k)/10≤1 := by omega
  have hqcarry : (q+(r+k)/10)/10≤1 := by omega
  rcases ha with rfl|rfl
  · have hlow : (5+lo)/10=0 := by omega
    have hmod : (5+(q+(r+k)/10)/10)%10=5+(q+(r+k)/10)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [highPairValue,hlow,Nat.add_zero,hmod] at hfirst
    have hqcases : (q=9 ∧ (r+k)/10=0) ∨ q=18 := by
      rcases carry_cases ((q+(r+k)/10)/10) hqcarry with hcarry|hcarry <;>
        rw [hcarry] at hfirst <;> omega
    rcases hqcases with ⟨rfl,hzero⟩|rfl
    · rw [hlow]
      change 8≤r%10+(9+(r+k)/10)%10
      rw [hzero]
      omega
    · have hmod18 : (18+(r+k)/10)%10=8+(r+k)/10 := by omega
      rw [hlow]
      change 8≤(r+1)%10+(18+(r+k)/10)%10
      rw [hmod18]
      omega
  · have hlow : (14+lo)/10=1 := by omega
    have hmod : (14+(q+(r+k)/10)/10)%10=4+(q+(r+k)/10)/10 := by omega
    simp only [highPairValue,hlow,hmod] at hfirst
    have hq18 : q=18 := by
      rcases carry_cases ((q+(r+k)/10)/10) hqcarry with hcarry|hcarry <;>
        rw [hcarry] at hfirst <;> omega
    subst q
    have hmod18 : (18+(r+k)/10)%10=8+(r+k)/10 := by omega
    rw [hlow]
    change 8≤(r+1)%10+(18+(r+k)/10)%10
    rw [hmod18]
    omega

private theorem split_five (W : List Nat) (hw : 5≤W.length) :
    W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::coeff W 4::W.drop 5 := by
  match W with
  | a::b::q::r::s::T => rfl
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw
  | [_,_,_,_] => simp at hw

private theorem split_four (W : List Nat) (hw : 4≤W.length) :
    W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::W.drop 4 := by
  match W with
  | a::b::q::r::T => rfl
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

theorem right228_root2299_fifth_ne_zero
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,5≤(R p).length)
    (h0 : coeff (R 0) 0=2) (h1 : coeff (R 0) 1=2)
    (h2 : coeff (R 0) 2=9) (h3 : coeff (R 0) 3=9) :
    coeff (R 0) 4≠0 := by
  intro h4
  let A := fun j => coeff (R 226) j
  let B := fun j => coeff (R 227) j
  let T := (R 226).drop 5
  let U := (R 227).drop 5
  have rowA := split_five (R 226) (hw ⟨226,by decide⟩)
  have rowB := split_five (R 227) (hw ⟨227,by decide⟩)
  change R 226=A 0::A 1::A 2::A 3::A 4::T at rowA
  change R 227=B 0::B 1::B 2::B 3::B 4::U at rowB
  have close := h 227 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 1 2)
    ([10,10]++R 227) ([2,2]++R 0) at close
  rw [rowB] at close
  have forced := low_closing_prefix22_projection (tableFrame 75) (B 4::U) (R 0)
    (B 0) (B 1) (B 2) (B 3) 1
    (table_shape 75 (by decide)).highIn (by decide +kernel) (by decide +kernel)
    (Nat.le_trans (by decide) (hw ⟨0,by decide⟩)) h0 h1 close
  have previous := h 226 (by decide)
  change Accept (rightFrame (tableFrame 74) 1 5 10)
    ([14,14]++R 226) ([10,10]++R 227) at previous
  rw [rowA] at previous
  have zlen : 7≤([10,10]++R 227).length := by
    simpa only [List.length_append,List.length_cons,List.length_nil] using
      Nat.add_le_add_left (hw ⟨227,by decide⟩) 2
  have first := physical_high_pair_projection (tableFrame 74) [14]
    (A 1::A 2::A 3::A 4::T) ([10,10]++R 227)
    14 (A 0) 1 5 10 2 (by decide)
    (table_shape 74 (by decide)).highIn (by decide +kernel)
    (by decide +kernel) (Nat.lt_of_lt_of_le (by decide) zlen) previous
  change HighPairAllowed 14 (A 0) (B 0) at first
  rw [forced.1] at first
  have bounds (j : Nat) : A j≤18 :=
    Nat.le_of_lt_succ (coeff_lt R h ⟨226,by decide⟩ j)
  have a0 := high_to_ten 14 (A 0) (Or.inr rfl) (bounds 0) first
  have pair0 := right228_high_pair_projection R 0 h ⟨226,by decide⟩ 0
    (by decide +kernel) (fun p => Nat.le_trans (by decide) (hw p))
  change HighPairAllowed (A 0) (A 1) (B 1) at pair0
  rw [forced.2.1] at pair0
  have a1 := high_to_ten (A 0) (A 1) a0 (bounds 1) pair0
  have pair1 := right228_high_pair_projection R 0 h ⟨226,by decide⟩ 1
    (by decide +kernel) (fun p => Nat.le_trans (by decide) (hw p))
  change HighPairAllowed (A 1) (A 2) (B 2) at pair1
  rw [forced.2.2.1] at pair1
  have a2 := high_to_ten (A 1) (A 2) a1 (bounds 2) pair1
  let lo := exitCarry [14,14,A 0,A 1] 1
  let k := exitCarry T.reverse (tableFrame 74).highIn
  have hp : bounded [14,14,A 0,A 1] := by
    intro x hx
    exact previous.1 x (List.mem_append_left (A 2::A 3::A 4::T) hx)
  have hlo : lo≤1 := exit_bound _ _ (by decide) hp
  have ht : bounded T.reverse := by
    intro x hx
    exact previous.1 x (by simp [List.mem_reverse.mp hx])
  have hk : k≤1 := exit_bound _ _
    (table_shape 74 (by decide)).highIn ht
  have hc : (A 4+k)/10≤1 := by have hb := bounds 4; omega
  have e3 := actual_high_value (tableFrame 74) [14,14,A 0,A 1]
    (A 4::T) ([10,10]++R 227) (A 2) (A 3) 1 5 10 5
    (by rfl) (by rfl) (Nat.lt_of_lt_of_le (by decide) zlen) previous
  rw [reverse_exit] at e3
  change highPairValue (A 2) (A 3) lo ((A 4+k)/10)=B 3 at e3
  have e4 := actual_high_value (tableFrame 74) [14,14,A 0,A 1,A 2]
    T ([10,10]++R 227) (A 3) (A 4) 1 5 10 6
    (by rfl) (by rfl) (Nat.lt_of_lt_of_le (by decide) zlen) previous
  have hlo' : exitCarry [14,14,A 0,A 1,A 2] 1=(A 2+lo)/10 := by
    change exitCarry ([14,14,A 0,A 1]++[A 2]) 1=(A 2+lo)/10
    rw [exit_append]
    rfl
  rw [hlo'] at e4
  change highPairValue (A 3) (A 4) ((A 2+lo)/10) k=B 4 at e4
  have dmax := high_upper_scalar (A 2) (A 3) lo ((A 4+k)/10)
    a2 (bounds 3) hlo hc
  rw [e3] at dmax
  rw [forced.1,forced.2.1,forced.2.2.1] at close
  let beta := exitCarry U.reverse (tableFrame 75).highIn
  have hu : bounded U.reverse := by
    intro x hx
    exact close.1 x (by simp [List.mem_reverse.mp hx])
  have hbeta : beta≤1 := exit_bound _ _
    (table_shape 75 (by decide)).highIn hu
  have b4 : B 4≤18 := Nat.le_of_lt_succ (coeff_lt R h ⟨227,by decide⟩ 4)
  have b3 : B 3≤18 := Nat.le_of_lt_succ (coeff_lt R h ⟨227,by decide⟩ 3)
  have cb : (B 4+beta)/10≤1 := by omega
  have cd : (B 3+(B 4+beta)/10)/10≤1 := by omega
  have rootlen : 7≤([2,2]++R 0).length := by
    simpa only [List.length_append,List.length_cons,List.length_nil] using
      Nat.add_le_add_left (hw (0 : Fin 228)) 2
  have low3 := accepted_aligned_pair (tableFrame 75) [10,10,10,10]
    (B 4::U) ([2,2]++R 0) 10 (B 3) 1 1 2 1 3
    (by rfl) (by rfl) rfl (Nat.lt_of_lt_of_le (by decide) rootlen) close
  have lfirst := low3.1
  have lsecond := low3.2
  rw [reverse_exit,reverse_exit] at lfirst
  change (10+1)%10+(10+(B 3+(B 4+beta)/10)/10)%10=coeff (R 0) 1 at lfirst
  rw [h1] at lfirst
  have out := low_collar ((B 3+(B 4+beta)/10)/10) cd lfirst
  rw [reverse_exit] at lsecond
  change (B 3+1)%10+(B 3+(B 4+beta)/10)%10=coeff (R 0) 2 at lsecond
  rw [h2] at lsecond
  have d14 : B 3=14 := by omega
  have out0 : (B 4+beta)/10=0 := by omega
  have e3fourteen : highPairValue (A 2) (A 3) lo ((A 4+k)/10)=14 :=
    e3.trans d14
  have lower := high_after_fourteen_lower (A 2) (A 3) (A 4) lo k
    a2 (bounds 3) (bounds 4) hlo hk e3fourteen
  rw [e4] at lower
  rw [d14] at close
  have low4 := accepted_aligned_pair (tableFrame 75) [10,10,10,10,10]
    U ([2,2]++R 0) 14 (B 4) 1 1 2 1 4
    (by rfl) (by rfl) rfl (Nat.lt_of_lt_of_le (by decide) rootlen) close
  have last := low4.2
  change (B 4+1)%10+(B 4+beta)%10=coeff (R 0) 3 at last
  have e9 : B 4=9 := by
    rw [h3] at last
    omega
  have beta0 : beta=0 := by omega
  rw [e9] at close
  cases hu0 : U with
  | nil =>
      have closeNil : Accept (rightFrame (tableFrame 75) 1 1 2)
          ([10,10]++[10,10,10,14,9]) ([2,2]++R 0) := by
        simpa only [hu0] using close
      have hlen := accepted_length (rightFrame (tableFrame 75) 1 1 2)
        ([10,10]++[10,10,10,14,9]) ([2,2]++R 0)
        (by decide +kernel) closeNil
      simp only [List.length_append,List.length_cons,List.length_nil] at hlen
      have rootlen5 : (R 0).length=5 := by omega
      have rr := split_five (R 0) (hw (0 : Fin 228))
      rw [h0,h1,h2,h3,h4] at rr
      have rootfive : R 0=[2,2,9,9,0] := by
        cases ht : (R 0).drop 5 with
        | nil => simpa only [ht] using rr
        | cons a V =>
            have lr := congrArg List.length rr
            simp only [ht,List.length_cons,List.length_nil] at lr
            omega
      have terminal := right228_root_terminal_four R 0 h [2,2,9,9] 0
        (by simpa using rootfive)
      omega
  | cons x X =>
      have closeCons : Accept (rightFrame (tableFrame 75) 1 1 2)
          ([10,10]++10::10::10::14::9::x::X) ([2,2]++R 0) := by
        simpa only [hu0] using close
      let ell := exitCarry X.reverse (tableFrame 75).highIn
      have exit0 : (x+ell)/10=0 := by
        have hb := beta0
        dsimp only [beta] at hb
        simp only [hu0,reverse_exit] at hb
        exact hb
      have cell5 := accepted_aligned_pair (tableFrame 75)
        [10,10,10,10,10,14] X ([2,2]++R 0) 9 x 1 1 2 1 5
        (by rfl) (by rfl) rfl
        (Nat.lt_of_lt_of_le (by decide) rootlen) closeCons
      have fifth := cell5.2
      change (x+1)%10+(x+ell)%10=coeff (R 0) 4 at fifth
      rw [h4] at fifth
      omega



private theorem opening_nine_carry (c : Nat) (hc : c≤1)
    (he : highPairValue 2 9 0 c=11) : c=0 := by
  by_cases hz : c=0
  · exact hz
  have one : c=1 := by omega
  subst c
  simp [highPairValue] at he

private theorem eight_tail_next_nine
    (a2 a3 a4 a5 a6 a7 k2 k3 k4 k5 k6 k7 : Nat)
    (hk2 : k2≤1) (hk3 : k3≤1) (hk4 : k4≤1)
    (hk5 : k5≤1) (hk6 : k6≤1) (hk7 : k7≤1)
    (e1 : lowJointValue 11 18 0 1=(3,a2))
    (e2 : highPairValue 3 a2 0 k2=a3)
    (e3 : lowJointValue 12 a3 1 k3=(6,a4))
    (e4 : highPairValue 6 a4 1 k4=a5)
    (e5 : lowJointValue 13 a5 1 k5=(8,a6))
    (e6 : highPairValue 8 a6 0 k6=a7) :
    4+(14+(a7+k7)/10)%10=9 := by
  have x2 := congrArg Prod.snd e1
  change (18+1)%10+(18+1)%10=a2 at x2
  have a2eq : a2=18 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using x2.symm
  change a2%10+(3+(a2+k2)/10)%10=a3 at e2
  have carry2 : (a2+k2)/10=1 := by omega
  rw [carry2,a2eq] at e2
  have a3eq : a3=12 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using e2.symm
  have x4 := congrArg Prod.snd e3
  change (a3+1)%10+(a3+k3)%10=a4 at x4
  have a4b : 5≤a4 ∧ a4≤6 := by omega
  change a4%10+(6+(a4+k4)/10)%10=a5 at e4
  have carry4 : (a4+k4)/10=0 := by omega
  rw [carry4] at e4
  simp only [Nat.add_zero,Nat.reduceMod] at e4
  have a5b : 11≤a5 ∧ a5≤12 := by omega
  have x6 := congrArg Prod.snd e5
  change (a5+1)%10+(a5+k5)%10=a6 at x6
  have a6b : 3≤a6 ∧ a6≤6 := by omega
  change a6%10+(8+(a6+k6)/10)%10=a7 at e6
  have carry6 : (a6+k6)/10=0 := by omega
  rw [carry6] at e6
  simp only [Nat.add_zero,Nat.reduceMod] at e6
  have a7b : 11≤a7 ∧ a7≤14 := by omega
  have lastcarry : (a7+k7)/10=1 := by omega
  rw [lastcarry]

private theorem eight_root_prefix_and_next_second
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw5 : ∀ p : Fin 228,5≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17)
    (eight : coeff (R 6) 2=8) :
    coeff (R 0) 2=9 ∧ coeff (R 0) 3=9 ∧ coeff (R 8) 1=9 := by
  have hw : ∀ p : Fin 228,4≤(R p).length :=
    fun p => Nat.le_trans (by decide) (hw5 p)
  have hist := right228_root22_head17_residual_third_histories
    R h hw W hroot head8 (Or.inr (Or.inl eight))
  unfold ResidualThirdHistory at hist
  have trace : coeff (R 0) 2=9 ∧ coeff (R 1) 2=11 ∧
      coeff (R 2) 2=3 ∧ coeff (R 3) 2=12 ∧
      coeff (R 4) 2=6 ∧ coeff (R 5) 2=13 := by
    rcases hist with h5|h8|h14
    · have impossible : (8 : Nat)=5 := eight.symm.trans h5.1
      omega
    · exact h8.2
    · have impossible : (8 : Nat)=14 := eight.symm.trans h14.1
      omega
  have opening := right228_root22_head17_opening_pairs R h hw W hroot head8
  let A := fun t => coeff (R t) 3
  let T := fun t => (R t).drop 4
  let K := fun t => exitCarry (T t).reverse (tableFrame (t%76)).highIn
  have bounds (i : Fin 8) : A i≤18 ∧ K i≤1 := by
    have hi : (i : Nat)<228 := Nat.lt_trans i.isLt (by decide)
    have row := split_four (R i) (hw ⟨i,hi⟩)
    exact actual_fourth_bounds R h i (coeff (R i) 0) (coeff (R i) 1)
      (coeff (R i) 2) (A i) (T i) hi row
  have q0 := trace.1
  have q1 := trace.2.1
  have q2 := trace.2.2.1
  have q3 := trace.2.2.2.1
  have q4 := trace.2.2.2.2.1
  have q5 := trace.2.2.2.2.2

  have p0 := opening 0 (by decide)
  change coeff (R 0) 0=2 ∧ coeff (R 0) 1=2 at p0
  have row0 := split_four (R 0) (hw (0 : Fin 228))
  rw [p0.1,p0.2,q0] at row0
  change R 0=2::2::9::A 0::T 0 at row0
  have p1 := opening 1 (by decide)
  change coeff (R 1) 0=4 ∧ coeff (R 1) 1=4 at p1
  have row1 := split_four (R 1) (hw (1 : Fin 228))
  rw [p1.1,p1.2,q1] at row1
  change R 1=4::4::11::A 1::T 1 at row1
  have p2 := opening 2 (by decide)
  change coeff (R 2) 0=8 ∧ coeff (R 2) 1=9 at p2
  have row2 := split_four (R 2) (hw (2 : Fin 228))
  rw [p2.1,p2.2,q2] at row2
  change R 2=8::9::3::A 2::T 2 at row2
  have p3 := opening 3 (by decide)
  change coeff (R 3) 0=16 ∧ coeff (R 3) 1=17 at p3
  have row3 := split_four (R 3) (hw (3 : Fin 228))
  rw [p3.1,p3.2,q3] at row3
  change R 3=16::17::12::A 3::T 3 at row3
  have p4 := opening 4 (by decide)
  change coeff (R 4) 0=14 ∧ coeff (R 4) 1=16 at p4
  have row4 := split_four (R 4) (hw (4 : Fin 228))
  rw [p4.1,p4.2,q4] at row4
  change R 4=14::16::6::A 4::T 4 at row4
  have p5 := opening 5 (by decide)
  change coeff (R 5) 0=10 ∧ coeff (R 5) 1=12 at p5
  have row5 := split_four (R 5) (hw (5 : Fin 228))
  rw [p5.1,p5.2,q5] at row5
  change R 5=10::12::13::A 5::T 5 at row5
  have p6 := opening 6 (by decide)
  change coeff (R 6) 0=2 ∧ coeff (R 6) 1=6 at p6
  have row6 := split_four (R 6) (hw (6 : Fin 228))
  rw [p6.1,p6.2,eight] at row6
  change R 6=2::6::8::A 6::T 6 at row6
  have hp6 := right228_high_pair_projection R 0 h ⟨6,by decide⟩ 1
    (by decide +kernel) (fun p => Nat.le_trans (by decide) (hw5 p))
  change HighPairAllowed (coeff (R 6) 1) (coeff (R 6) 2) (coeff (R 7) 2) at hp6
  rw [p6.2,eight] at hp6
  have q7 : coeff (R 7) 2=14 := by
    simpa [HighPairAllowed,highPairOutputs,highPairValue] using hp6
  have p7 := opening 7 (by decide)
  change coeff (R 7) 0=4 ∧ coeff (R 7) 1=8 at p7
  have row7 := split_four (R 7) (hw (7 : Fin 228))
  rw [p7.1,p7.2,q7] at row7
  change R 7=4::8::14::A 7::T 7 at row7

  have edge0 := h 0 (by decide)
  change Accept (rightFrame (tableFrame 0) 0 2 4)
    ([2,2]++R 0) ([4,4]++R 1) at edge0
  rw [row0,row1] at edge0
  have e0 := actual_high_value (tableFrame 0) [2,2,2,2] (T 0)
    (4::4::4::4::11::A 1::T 1) 9 (A 0) 0 2 4 5
    (by rfl) (by rfl) (by simp) edge0
  change highPairValue 9 (A 0) 0 (K 0)=A 1 at e0
  have edge1 := h 1 (by decide)
  change Accept (rightFrame (tableFrame 1) 0 4 8)
    ([4,4]++R 1) ([8,8]++R 2) at edge1
  rw [row1,row2] at edge1
  have e1 := actual_low_value (tableFrame 1) [4,4,4,4] (T 1)
    (8::8::8::9::3::A 2::T 2) 11 (A 1) 0 4 8 4
    (by rfl) (by rfl) (by simp) edge1
  change lowJointValue 11 (A 1) 0 (K 1)=(3,A 2) at e1
  have edge2 := h 2 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 8 16)
    ([8,8]++R 2) ([16,16]++R 3) at edge2
  rw [row2,row3] at edge2
  have e2 := actual_high_value (tableFrame 2) [8,8,8,9] (T 2)
    (16::16::16::17::12::A 3::T 3) 3 (A 2) 0 8 16 5
    (by rfl) (by rfl) (by simp) edge2
  change highPairValue 3 (A 2) 0 (K 2)=A 3 at e2
  have edge3 := h 3 (by decide)
  change Accept (rightFrame (tableFrame 3) 1 7 14)
    ([16,16]++R 3) ([14,14]++R 4) at edge3
  rw [row3,row4] at edge3
  have e3 := actual_low_value (tableFrame 3) [16,16,16,17] (T 3)
    (14::14::14::16::6::A 4::T 4) 12 (A 3) 1 7 14 4
    (by rfl) (by rfl) (by simp) edge3
  change lowJointValue 12 (A 3) 1 (K 3)=(6,A 4) at e3

  have edge4 := h 4 (by decide)
  change Accept (rightFrame (tableFrame 4) 1 5 10)
    ([14,14]++R 4) ([10,10]++R 5) at edge4
  rw [row4,row5] at edge4
  have e4 := actual_high_value (tableFrame 4) [14,14,14,16] (T 4)
    (10::10::10::12::13::A 5::T 5) 6 (A 4) 1 5 10 5
    (by rfl) (by rfl) (by simp) edge4
  change highPairValue 6 (A 4) 1 (K 4)=A 5 at e4
  have edge5 := h 5 (by decide)
  change Accept (rightFrame (tableFrame 5) 1 1 2)
    ([10,10]++R 5) ([2,2]++R 6) at edge5
  rw [row5,row6] at edge5
  have e5 := actual_low_value (tableFrame 5) [10,10,10,12] (T 5)
    (2::2::2::6::8::A 6::T 6) 13 (A 5) 1 1 2 4
    (by rfl) (by rfl) (by simp) edge5
  change lowJointValue 13 (A 5) 1 (K 5)=(8,A 6) at e5
  have edge6 := h 6 (by decide)
  change Accept (rightFrame (tableFrame 6) 0 2 4)
    ([2,2]++R 6) ([4,4]++R 7) at edge6
  rw [row6,row7] at edge6
  have e6 := actual_high_value (tableFrame 6) [2,2,2,6] (T 6)
    (4::4::4::8::14::A 7::T 7) 8 (A 6) 0 2 4 5
    (by rfl) (by rfl) (by simp) edge6
  change highPairValue 8 (A 6) 0 (K 6)=A 7 at e6
  have edge7 := h 7 (by decide)
  change Accept (rightFrame (tableFrame 7) 0 4 8)
    ([4,4]++R 7) ([8,8]++R 8) at edge7
  rw [row7] at edge7
  have z8 : 4<([8,8]++R 8).length := by
    have hh := hw5 (8 : Fin 228)
    change 5≤(R 8).length at hh
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have e7 := actual_low_value (tableFrame 7) [4,4,4,8] (T 7)
    ([8,8]++R 8) 14 (A 7) 0 4 8 3 (by rfl) (by rfl) z8 edge7
  have last := congrArg Prod.fst e7
  change 4+(14+(A 7+K 7)/10)%10=coeff (R 8) 1 at last

  have guard0 := actual_high_value (tableFrame 0) [2,2,2] (A 0::T 0)
    (4::4::4::4::11::A 1::T 1) 2 9 0 2 4 4
    (by rfl) (by rfl) (by simp) edge0
  rw [reverse_exit] at guard0
  change highPairValue 2 9 0 ((A 0+K 0)/10)=11 at guard0
  have cb0 : (A 0+K 0)/10≤1 := by
    have b : A 0≤18 ∧ K 0≤1 := bounds (0 : Fin 8)
    omega
  have exit0 := opening_nine_carry _ cb0 guard0
  have lower := right228_root229_fourth_ge_nine R h hw5 p0.1 p0.2 q0
  change 9≤A 0 at lower
  have root4 : A 0=9 := by omega
  have k0zero : K 0=0 := by omega
  have a1eq : A 1=18 := by
    rw [root4,k0zero] at e0
    simpa [highPairValue] using e0.symm
  rw [a1eq] at e1
  have k1one : K 1=1 := by
    by_cases one : K 1=1
    · exact one
    · exfalso
      have k1zero : K 1=0 := by
        have carryBound : K 1≤1 := (bounds (1 : Fin 8)).2
        omega
      let x := coeff (R 0) 4
      let z := coeff (R 1) 4
      let Y := (R 0).drop 5
      let Z := (R 1).drop 5
      let gamma0 := exitCarry Y.reverse (tableFrame 0).highIn
      let gamma1 := exitCarry Z.reverse (tableFrame 1).highIn
      have row0five := split_five (R 0) (hw5 (0 : Fin 228))
      rw [p0.1,p0.2,q0] at row0five
      change R 0=2::2::9::A 0::x::Y at row0five
      rw [root4] at row0five
      have row1five := split_five (R 1) (hw5 (1 : Fin 228))
      rw [p1.1,p1.2,q1] at row1five
      change R 1=4::4::11::A 1::z::Z at row1five
      rw [a1eq] at row1five
      have tail0 : T 0=x::Y :=
        congrArg (fun L : List Nat => L.drop 4) row0five
      have tail1 : T 1=z::Z :=
        congrArg (fun L : List Nat => L.drop 4) row1five
      have xSmall : (x+gamma0)/10=0 := by
        have he := k0zero
        change exitCarry (T 0).reverse (tableFrame 0).highIn=0 at he
        rw [tail0,reverse_exit] at he
        exact he
      have zSmall : (z+gamma1)/10=0 := by
        have he := k1zero
        change exitCarry (T 1).reverse (tableFrame 1).highIn=0 at he
        rw [tail1,reverse_exit] at he
        exact he
      have edge0f := h 0 (by decide)
      change Accept (rightFrame (tableFrame 0) 0 2 4)
        ([2,2]++R 0) ([4,4]++R 1) at edge0f
      rw [row0five] at edge0f
      have zlen1 : 6<([4,4]++R 1).length := by
        have hh := hw5 (1 : Fin 228)
        change 5≤(R 1).length at hh
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have ef := actual_high_value (tableFrame 0) [2,2,2,2,9] Y
        ([4,4]++R 1) 9 x 0 2 4 6 (by rfl) (by rfl) zlen1 edge0f
      change highPairValue 9 x 0 gamma0=z at ef
      change x%10+(9+(x+gamma0)/10)%10=z at ef
      rw [xSmall] at ef
      have fifthzero : coeff (R 0) 4=0 := by
        change x=0
        omega
      exact right228_root2299_fifth_ne_zero R h hw5 p0.1 p0.2 q0 root4 fifthzero

  have e1one := e1
  rw [k1one] at e1one
  have lastNine := eight_tail_next_nine (A 2) (A 3) (A 4) (A 5) (A 6) (A 7)
    (K 2) (K 3) (K 4) (K 5) (K 6) (K 7)
    (bounds (2 : Fin 8)).2 (bounds (3 : Fin 8)).2
    (bounds (4 : Fin 8)).2 (bounds (5 : Fin 8)).2
    (bounds (6 : Fin 8)).2 (bounds (7 : Fin 8)).2
    e1one e2 e3 e4 e5 e6
  exact ⟨q0,root4,last.symm.trans lastNine⟩

/-- The actual closing cycle forces phase8 second9 when phase6 third8.
Every carry is taken from its original row; no phase8 envelope is assumed. -/
theorem right228_root22_head17_phase6_eight_structure
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17) (eight : coeff (R 6) 2=8) :
    coeff (R 0) 2=9 ∧ coeff (R 0) 3=9 ∧ coeff (R 8) 1=9 := by
  have hw5 : ∀ p : Fin 228,5≤(R p).length := by
    intro p
    have lower := hw p
    have excluded := right228_phase_width_ne_four R h p
    omega
  exact eight_root_prefix_and_next_second R h hw5 W hroot head8 eight

/-- The explicit phase8 prefix17,8 contradicts the forced second9. -/
theorem right228_root22_head17_second8_phase6_third_ne_eight
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17) (second8 : coeff (R 8) 1=8) :
    coeff (R 6) 2≠8 := by
  intro eight
  have facts := right228_root22_head17_phase6_eight_structure R h hw W hroot head8 eight
  have second9 := facts.2.2
  omega

#print axioms right228_root2299_fifth_ne_zero
#print axioms right228_root22_head17_phase6_eight_structure
#print axioms right228_root22_head17_second8_phase6_third_ne_eight
end N76RightPhaseEightEightCut
