import P196.UniformCapGluing.RightPhaseEightResidualCuts

/-!
Uncompiled actual-row refinement of the remaining phase6 third14 branch.
ResidualCuts and SixClosingCut remain explicit uncompiled dependencies.
Their selected proof-only revisions are pinned in SOURCE_CLOSURE.json.
All previous modules and gates are preserved as source history.
The phase8 second3/third9 values remain explicit premises; no rank8,
Check019, finite graph or new envelope membership is assumed.
-/
namespace N76RightPhaseEightFourteenStructure
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
open N76RightLowPairProjection N76RightWidthFour N76RightTerminalSuffix
open N76RightPhaseEightResidualCuts
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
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

private theorem low_collar (r : Nat) (hr : r≤1)
    (he : (10+1)%10+(10+r)%10=2) : r=1 := by omega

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

private theorem split_four (W : List Nat) (hw : 4≤W.length) :
    W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::W.drop 4 := by
  match W with
  | a::b::q::r::T => rfl
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

private theorem split_five (W : List Nat) (hw : 5≤W.length) :
    W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::coeff W 4::W.drop 5 := by
  match W with
  | a::b::q::r::s::T => rfl
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw
  | [_,_,_,_] => simp at hw

private theorem high_after_thirteen_lower
    (a q r lo k : Nat) (ha : a=5 ∨ a=14)
    (hq : q≤18) (hr : r≤18) (hl : lo≤1) (hk : k≤1)
    (hfirst : highPairValue a q lo ((r+k)/10)=13) :
    7≤highPairValue q r ((a+lo)/10) k := by
  have hc : (r+k)/10≤1 := by omega
  have hqcarry : (q+(r+k)/10)/10≤1 := by omega
  have hqcases : q=8 ∨ q=17 := by
    rcases ha with rfl|rfl
    · have hlow : (5+lo)/10=0 := by omega
      have hmod : (5+(q+(r+k)/10)/10)%10=5+(q+(r+k)/10)/10 :=
        Nat.mod_eq_of_lt (by omega)
      simp only [highPairValue,hlow,Nat.add_zero,hmod] at hfirst
      rcases carry_cases ((q+(r+k)/10)/10) hqcarry with hcarry|hcarry
      · have hqsmall : q≤9 := by omega
        rw [hcarry] at hfirst
        omega
      · have hqlarge : 9≤q := by omega
        rw [hcarry] at hfirst
        omega
    · have hlow : (14+lo)/10=1 := by omega
      have hmod : (14+(q+(r+k)/10)/10)%10=4+(q+(r+k)/10)/10 := by omega
      simp only [highPairValue,hlow,hmod] at hfirst
      rcases carry_cases ((q+(r+k)/10)/10) hqcarry with hcarry|hcarry
      · have hqsmall : q≤9 := by omega
        rw [hcarry] at hfirst
        omega
      · have hqlarge : 9≤q := by omega
        rw [hcarry] at hfirst
        omega
  have hlo : (a+lo)/10≤1 := by rcases ha with hh|hh <;> omega
  rcases hqcases with rfl|rfl
  · have zero : (8+(a+lo)/10)/10=0 := by omega
    have rem : (8+(r+k)/10)%10=8+(r+k)/10 := by omega
    simp only [highPairValue,zero,Nat.add_zero,rem]
    omega
  · have one : (17+(a+lo)/10)/10=1 := by omega
    have rem : (17+(r+k)/10)%10=7+(r+k)/10 := by omega
    simp only [highPairValue,one,rem]
    omega

private theorem low_thirteen_fourth_options (e k y : Nat)
    (he : 7≤e) (hk : k≤1) (hz : (e+k)/10=0)
    (hy : (e+1)%10+(e+k)%10=y) :
    y=9 ∨ y=15 ∨ y=16 ∨ y=17 ∨ y=18 := by omega


private theorem root227_fourth_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,5≤(R p).length)
    (h0 : coeff (R 0) 0=2) (h1 : coeff (R 0) 1=2)
    (h2 : coeff (R 0) 2=7) :
    coeff (R 0) 3=9 ∨ coeff (R 0) 3=15 ∨ coeff (R 0) 3=16 ∨
      coeff (R 0) 3=17 ∨ coeff (R 0) 3=18 := by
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
  have d13 : B 3=13 := by omega
  have out0 : (B 4+beta)/10=0 := by omega
  have e3thirteen : highPairValue (A 2) (A 3) lo ((A 4+k)/10)=13 :=
    e3.trans d13
  have lower := high_after_thirteen_lower (A 2) (A 3) (A 4) lo k
    a2 (bounds 3) (bounds 4) hlo hk e3thirteen
  rw [e4] at lower
  rw [d13] at close
  have low4 := accepted_aligned_pair (tableFrame 75) [10,10,10,10,10]
    U ([2,2]++R 0) 13 (B 4) 1 1 2 1 4
    (by rfl) (by rfl) rfl (Nat.lt_of_lt_of_le (by decide) rootlen) close
  have last := low4.2
  change (B 4+1)%10+(B 4+beta)%10=coeff (R 0) 3 at last
  exact low_thirteen_fourth_options (B 4) beta (coeff (R 0) 3) lower hbeta out0 last



private theorem low11_three_nine (q k : Nat)
    (hq : q≤18) (hk : k≤1)
    (h : lowJointValue 11 q 0 k=(3,9)) : q=14 ∧ k=0 := by
  have hu := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  change 1+(11+(q+k)/10)%10=3 at hu
  change (q+1)%10+(q+k)%10=9 at hv
  have hc : (q+k)/10≤1 := by omega
  have hm : (11+(q+k)/10)%10=1+(q+k)/10 := by omega
  rw [hm] at hu
  omega

private theorem high14_fourteen (q k : Nat)
    (hq : q≤18) (hk : k≤1)
    (h : highPairValue 14 q 0 k=14) : q=18 := by
  change (q+1)%10+(14+(q+k)/10)%10=14 at h
  have hc : (q+k)/10≤1 := by omega
  have hm : (14+(q+k)/10)%10=4+(q+k)/10 := by omega
  rw [hm] at h
  omega

private theorem low16_fourteen_eighteen (q k : Nat)
    (hq : q≤18) (hk : k≤1)
    (h : lowJointValue 16 q 1 k=(14,18)) : q=18 ∧ k=1 := by
  have hu := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  change 7+(16+(q+k)/10)%10=14 at hu
  change (q+1)%10+(q+k)%10=18 at hv
  have hc : (q+k)/10≤1 := by omega
  have hm : (16+(q+k)/10)%10=6+(q+k)/10 := by omega
  rw [hm] at hu
  omega

private theorem high18_eighteen (q k : Nat)
    (hq : q≤18) (hk : k≤1)
    (h : highPairValue 18 q 1 k=18) : q=18 := by
  change (q+1)%10+(18+(q+k)/10)%10=18 at h
  have hc : (q+k)/10≤1 := by omega
  have hm : (18+(q+k)/10)%10=8+(q+k)/10 := by omega
  rw [hm] at h
  omega

private theorem low18_eighteen_eighteen (q k : Nat)
    (hq : q≤18) (hk : k≤1)
    (h : lowJointValue 18 q 1 k=(18,18)) : q=18 ∧ k=1 := by
  have hu := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  change 9+(18+(q+k)/10)%10=18 at hu
  change (q+1)%10+(q+k)%10=18 at hv
  have hc : (q+k)/10≤1 := by omega
  have hm : (18+(q+k)/10)%10=8+(q+k)/10 := by omega
  rw [hm] at hu
  omega

private theorem high9_eighteen (q k : Nat)
    (hq : q≤18) (hk : k≤1)
    (h : highPairValue 9 q 0 k=18) : q=9 ∧ k=0 := by
  change q%10+(9+(q+k)/10)%10=18 at h
  have hc : (q+k)/10≤1 := by omega
  omega

private theorem low9_nine_nine (q k : Nat)
    (hq : q≤18) (hk : k≤1)
    (h : lowJointValue 9 q 0 k=(9,9)) : (q=9 ∨ q=14) ∧ k=1 := by
  have hu := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  change 9+(9+(q+k)/10)%10=9 at hu
  change q%10+(q+k)%10=9 at hv
  have hc : (q+k)/10≤1 := by omega
  omega

private theorem high7_nine_or_fourteen (q y k : Nat)
    (hq : q≤18) (hk : k≤1) (hy : y=9 ∨ y=14)
    (h : highPairValue 7 q 0 k=y) :
    q=2 ∨ q=7 ∨ q=11 ∨ q=16 := by
  change q%10+(7+(q+k)/10)%10=y at h
  have hc : (q+k)/10≤1 := by omega
  have hm : (7+(q+k)/10)%10=7+(q+k)/10 := by omega
  rw [hm] at h
  rcases carry_cases ((q+k)/10) hc with hcarry|hcarry <;>
    rw [hcarry] at h <;>
    rcases hy with hy|hy <;> omega

def FourteenFourthTrace (A K : Nat → Nat) : Prop :=
  A 0=16 ∧ A 1=14 ∧ A 2=9 ∧ A 3=18 ∧
  A 4=18 ∧ A 5=18 ∧ A 6=18 ∧ A 7=14 ∧
  K 1=1 ∧ K 2=0 ∧ K 3=1 ∧ K 5=1 ∧ K 7=0

private theorem fourth_column_fourteen (A K : Nat → Nat)
    (ba : ∀ i,i<8 → A i≤18) (bk : ∀ i,i<8 → K i≤1)
    (root : A 0=9 ∨ A 0=15 ∨ A 0=16 ∨ A 0=17 ∨ A 0=18)
    (e0 : highPairValue 7 (A 0) 0 (K 0)=A 1)
    (e1 : lowJointValue 9 (A 1) 0 (K 1)=(9,A 2))
    (e2 : highPairValue 9 (A 2) 0 (K 2)=A 3)
    (e3 : lowJointValue 18 (A 3) 1 (K 3)=(18,A 4))
    (e4 : highPairValue 18 (A 4) 1 (K 4)=A 5)
    (e5 : lowJointValue 16 (A 5) 1 (K 5)=(14,A 6))
    (e6 : highPairValue 14 (A 6) 0 (K 6)=A 7)
    (e7 : lowJointValue 11 (A 7) 0 (K 7)=(3,9)) :
    FourteenFourthTrace A K := by
  have a7 := low11_three_nine (A 7) (K 7)
    (ba 7 (by decide)) (bk 7 (by decide)) e7
  rw [a7.1] at e6
  have a6 := high14_fourteen (A 6) (K 6)
    (ba 6 (by decide)) (bk 6 (by decide)) e6
  rw [a6] at e5
  have a5 := low16_fourteen_eighteen (A 5) (K 5)
    (ba 5 (by decide)) (bk 5 (by decide)) e5
  rw [a5.1] at e4
  have a4 := high18_eighteen (A 4) (K 4)
    (ba 4 (by decide)) (bk 4 (by decide)) e4
  rw [a4] at e3
  have a3 := low18_eighteen_eighteen (A 3) (K 3)
    (ba 3 (by decide)) (bk 3 (by decide)) e3
  rw [a3.1] at e2
  have a2 := high9_eighteen (A 2) (K 2)
    (ba 2 (by decide)) (bk 2 (by decide)) e2
  rw [a2.1] at e1
  have a1 := low9_nine_nine (A 1) (K 1)
    (ba 1 (by decide)) (bk 1 (by decide)) e1
  have choices := high7_nine_or_fourteen (A 0) (A 1) (K 0)
    (ba 0 (by decide)) (bk 0 (by decide)) a1.1 e0
  have a0 : A 0=16 := by
    rcases root with hh|hh|hh|hh|hh <;>
      rcases choices with hh'|hh'|hh'|hh' <;> omega
  have a1eq : A 1=14 := by
    have hk0 := bk 0 (by decide)
    have c0 : (16+K 0)/10=1 := by omega
    rw [a0] at e0
    simpa only [highPairValue,c0,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using e0.symm
  exact ⟨a0,a1eq,a2.1,a3.1,a4,a5.1,a6,a7.1,
    a1.2,a2.2,a3.2,a5.2,a7.2⟩


private theorem select_fourteen_history (Q : Nat → Nat)
    (h : ResidualThirdHistory Q) (fourteen : Q 6=14) :
    Q 0=7 ∧ Q 1=9 ∧ Q 2=9 ∧ Q 3=18 ∧ Q 4=18 ∧ Q 5=16 := by
  rcases h with h|h|h
  · omega
  · omega
  · exact h.2

/-- The original phase8 second3/third9 values determine the fourth column
of the q6=14 branch, including five actual suffix exits. These phase8
values are explicit premises, not inferred from a missing rank theorem. -/
theorem right228_root22_head17_fourteen_fourth_trace
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17)
    (fourteen : coeff (R 6) 2=14)
    (second8 : coeff (R 8) 1=3) (third8 : coeff (R 8) 2=9) :
    FourteenFourthTrace (fun t => coeff (R t) 3)
      (fun t => exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn) := by
  have histories := right228_root22_head17_residual_third_histories
    R h hw W hroot head8 (Or.inr (Or.inr fourteen))
  have trace := select_fourteen_history (fun t => coeff (R t) 2) histories fourteen
  have opening := right228_root22_head17_opening_pairs R h hw W hroot head8
  have q0 : coeff (R 0) 2=7 := trace.1
  have q1 : coeff (R 1) 2=9 := trace.2.1
  have q2 : coeff (R 2) 2=9 := trace.2.2.1
  have q3 : coeff (R 3) 2=18 := trace.2.2.2.1
  have q4 : coeff (R 4) 2=18 := trace.2.2.2.2.1
  have q5 : coeff (R 5) 2=16 := trace.2.2.2.2.2
  have q6 : coeff (R 6) 2=14 := fourteen
  have q7 : coeff (R 7) 2=11 := by
    have head6 := (opening 6 (by decide)).2
    change coeff (R 6) 1=6 at head6
    have hp := right228_high_pair_projection R 0 h (6 : Fin 228) 1
      (by rfl) (fun p => Nat.le_trans (by decide) (hw p))
    change HighPairAllowed (coeff (R 6) 1) (coeff (R 6) 2)
      (coeff (R 7) 2) at hp
    rw [head6,fourteen] at hp
    simpa only [HighPairAllowed,highPairOutputs,highPairValue,
      List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,or_self] using hp
  let A := fun t => coeff (R t) 3
  let T := fun t => (R t).drop 4
  let K := fun t => exitCarry (T t).reverse (tableFrame (t%76)).highIn
  have p0 := opening 0 (by decide)
  change coeff (R 0) 0=2 ∧ coeff (R 0) 1=2 at p0
  have row0 := split_four (R 0) (hw (0 : Fin 228))
  rw [p0.1,p0.2,q0] at row0
  change R 0=2::2::7::A 0::T 0 at row0
  have p1 := opening 1 (by decide)
  change coeff (R 1) 0=4 ∧ coeff (R 1) 1=4 at p1
  have row1 := split_four (R 1) (hw (1 : Fin 228))
  rw [p1.1,p1.2,q1] at row1
  change R 1=4::4::9::A 1::T 1 at row1
  have p2 := opening 2 (by decide)
  change coeff (R 2) 0=8 ∧ coeff (R 2) 1=9 at p2
  have row2 := split_four (R 2) (hw (2 : Fin 228))
  rw [p2.1,p2.2,q2] at row2
  change R 2=8::9::9::A 2::T 2 at row2
  have p3 := opening 3 (by decide)
  change coeff (R 3) 0=16 ∧ coeff (R 3) 1=17 at p3
  have row3 := split_four (R 3) (hw (3 : Fin 228))
  rw [p3.1,p3.2,q3] at row3
  change R 3=16::17::18::A 3::T 3 at row3
  have p4 := opening 4 (by decide)
  change coeff (R 4) 0=14 ∧ coeff (R 4) 1=16 at p4
  have row4 := split_four (R 4) (hw (4 : Fin 228))
  rw [p4.1,p4.2,q4] at row4
  change R 4=14::16::18::A 4::T 4 at row4
  have p5 := opening 5 (by decide)
  change coeff (R 5) 0=10 ∧ coeff (R 5) 1=12 at p5
  have row5 := split_four (R 5) (hw (5 : Fin 228))
  rw [p5.1,p5.2,q5] at row5
  change R 5=10::12::16::A 5::T 5 at row5
  have p6 := opening 6 (by decide)
  change coeff (R 6) 0=2 ∧ coeff (R 6) 1=6 at p6
  have row6 := split_four (R 6) (hw (6 : Fin 228))
  rw [p6.1,p6.2,q6] at row6
  change R 6=2::6::14::A 6::T 6 at row6
  have p7 := opening 7 (by decide)
  change coeff (R 7) 0=4 ∧ coeff (R 7) 1=8 at p7
  have row7 := split_four (R 7) (hw (7 : Fin 228))
  rw [p7.1,p7.2,q7] at row7
  change R 7=4::8::11::A 7::T 7 at row7
  have row8 := split_four (R 8) (hw (8 : Fin 228))
  rw [head8,second8,third8] at row8
  change R 8=17::3::9::A 8::T 8 at row8
  have bounds (i : Nat) (hi : i<8) : A i≤18 ∧ K i≤1 := by
    have ha := coeff_lt R h ⟨i,by omega⟩ 3
    have hb : bounded ((R i).drop 4).reverse := by
      intro x hx
      have hm : x∈R i := List.mem_of_mem_drop (List.mem_reverse.mp hx)
      exact (h i (by omega)).1 x (by simp [hm])
    exact ⟨Nat.le_of_lt_succ ha,
      exit_bound _ _ (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb⟩
  have edge0 := h 0 (by decide)
  change Accept (rightFrame (tableFrame 0) 0 2 4)
    ([2,2]++R 0) ([4,4]++R 1) at edge0
  rw [row0,row1] at edge0
  have e0 := actual_high_value (tableFrame 0) [2,2,2,2] (T 0)
    (4::4::4::4::9::A 1::T 1) 7 (A 0) 0 2 4 5
    (by rfl) (by rfl) (by simp) edge0
  change highPairValue 7 (A 0) 0 (K 0)=A 1 at e0
  have edge1 := h 1 (by decide)
  change Accept (rightFrame (tableFrame 1) 0 4 8)
    ([4,4]++R 1) ([8,8]++R 2) at edge1
  rw [row1,row2] at edge1
  have e1 := actual_low_value (tableFrame 1) [4,4,4,4] (T 1)
    (8::8::8::9::9::A 2::T 2) 9 (A 1) 0 4 8 4
    (by rfl) (by rfl) (by simp) edge1
  change lowJointValue 9 (A 1) 0 (K 1)=(9,A 2) at e1
  have edge2 := h 2 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 8 16)
    ([8,8]++R 2) ([16,16]++R 3) at edge2
  rw [row2,row3] at edge2
  have e2 := actual_high_value (tableFrame 2) [8,8,8,9] (T 2)
    (16::16::16::17::18::A 3::T 3) 9 (A 2) 0 8 16 5
    (by rfl) (by rfl) (by simp) edge2
  change highPairValue 9 (A 2) 0 (K 2)=A 3 at e2
  have edge3 := h 3 (by decide)
  change Accept (rightFrame (tableFrame 3) 1 7 14)
    ([16,16]++R 3) ([14,14]++R 4) at edge3
  rw [row3,row4] at edge3
  have e3 := actual_low_value (tableFrame 3) [16,16,16,17] (T 3)
    (14::14::14::16::18::A 4::T 4) 18 (A 3) 1 7 14 4
    (by rfl) (by rfl) (by simp) edge3
  change lowJointValue 18 (A 3) 1 (K 3)=(18,A 4) at e3
  have edge4 := h 4 (by decide)
  change Accept (rightFrame (tableFrame 4) 1 5 10)
    ([14,14]++R 4) ([10,10]++R 5) at edge4
  rw [row4,row5] at edge4
  have e4 := actual_high_value (tableFrame 4) [14,14,14,16] (T 4)
    (10::10::10::12::16::A 5::T 5) 18 (A 4) 1 5 10 5
    (by rfl) (by rfl) (by simp) edge4
  change highPairValue 18 (A 4) 1 (K 4)=A 5 at e4
  have edge5 := h 5 (by decide)
  change Accept (rightFrame (tableFrame 5) 1 1 2)
    ([10,10]++R 5) ([2,2]++R 6) at edge5
  rw [row5,row6] at edge5
  have e5 := actual_low_value (tableFrame 5) [10,10,10,12] (T 5)
    (2::2::2::6::14::A 6::T 6) 16 (A 5) 1 1 2 4
    (by rfl) (by rfl) (by simp) edge5
  change lowJointValue 16 (A 5) 1 (K 5)=(14,A 6) at e5
  have edge6 := h 6 (by decide)
  change Accept (rightFrame (tableFrame 6) 0 2 4)
    ([2,2]++R 6) ([4,4]++R 7) at edge6
  rw [row6,row7] at edge6
  have e6 := actual_high_value (tableFrame 6) [2,2,2,6] (T 6)
    (4::4::4::8::11::A 7::T 7) 14 (A 6) 0 2 4 5
    (by rfl) (by rfl) (by simp) edge6
  change highPairValue 14 (A 6) 0 (K 6)=A 7 at e6
  have edge7 := h 7 (by decide)
  change Accept (rightFrame (tableFrame 7) 0 4 8)
    ([4,4]++R 7) ([8,8]++R 8) at edge7
  rw [row7,row8] at edge7
  have e7 := actual_low_value (tableFrame 7) [4,4,4,8] (T 7)
    (8::8::17::3::9::A 8::T 8) 11 (A 7) 0 4 8 3
    (by rfl) (by rfl) (by simp) edge7
  change lowJointValue 11 (A 7) 0 (K 7)=(3,9) at e7
  have hw5 : ∀ p : Fin 228,5≤(R p).length := by
    intro p
    have h4 := hw p
    have hn := right228_phase_width_ne_four R h p
    omega
  have h0 : coeff (R 0) 0=2 := by simp [coeff,hroot]
  have h1 : coeff (R 0) 1=2 := by simp [coeff,hroot]
  have rootOptions := root227_fourth_options R h hw5 h0 h1 q0
  change A 0=9 ∨ A 0=15 ∨ A 0=16 ∨ A 0=17 ∨ A 0=18 at rootOptions
  exact fourth_column_fourteen A K
    (fun i hi => (bounds i hi).1) (fun i hi => (bounds i hi).2)
    rootOptions e0 e1 e2 e3 e4 e5 e6 e7


/-- The retained terminal constraints prevent this branch from ending at
its newly forced fourth coefficient or immediately after it. No common
width premise is introduced. -/
theorem right228_root22_head17_fourteen_root_prefix
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17)
    (fourteen : coeff (R 6) 2=14)
    (second8 : coeff (R 8) 1=3) (third8 : coeff (R 8) 2=9) :
    (∃ T : List Nat,R 0=[2,2,7,16]++T ∧ 2≤T.length) ∧
      6≤(R 0).length := by
  have hist := right228_root22_head17_residual_third_histories
    R h hw W hroot head8 (Or.inr (Or.inr fourteen))
  have hthird := select_fourteen_history (fun t => coeff (R t) 2) hist fourteen
  have ht := right228_root22_head17_fourteen_fourth_trace
    R h hw W hroot head8 fourteen second8 third8
  have hfourth : coeff (R 0) 3=16 := ht.1
  have h0 : coeff (R 0) 0=2 := by simp [coeff,hroot]
  have h1 : coeff (R 0) 1=2 := by simp [coeff,hroot]
  have row := split_four (R 0) (hw (0 : Fin 228))
  have hthird0 : coeff (R 0) 2=7 := hthird.1
  rw [h0,h1,hthird0,hfourth] at row
  let T := (R 0).drop 4
  have hT : R 0=[2,2,7,16]++T := row
  have len : 2≤T.length := by
    cases ht0 : T with
    | nil =>
      have last := (right228_root_terminal_four R 0 h [2,2,7] 16
        (by simpa only [ht0,List.append_nil] using hT)).1
      omega
    | cons a V =>
      cases V with
      | nil =>
        have penult := right228_root_penultimate_options R 0 h [2,2,7] 16 a
          (by simpa only [ht0] using hT)
        rcases penult with hp|hp <;> omega
      | cons b V =>
        simp [ht0]
  refine ⟨⟨T,hT,len⟩,?_⟩
  rw [hT]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

#print axioms right228_root22_head17_fourteen_fourth_trace
#print axioms right228_root22_head17_fourteen_root_prefix
end N76RightPhaseEightFourteenStructure
