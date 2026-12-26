import P196.NeutralNineCap.EightBulkThirteenTenThreePredecessors
import P196.NeutralNineCap.EightBulkTenClosingProfile
import P196.NeutralNineCap.EightBulkRootCharge

/-! Source-only continuation of the frozen three/twelve opening branch.
The same two genuine final rows restrict the surviving root predecessors.
The root charge is applied only to the original returned family. -/
namespace NeutralNineCap.EightBulkThirteenTenClosingRestriction
open Agent2Exterior PaperMod11
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkTenCorridorTransport
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem even_six_image (u v r c : Nat)
    (hu : u≤18) (hv : v≤18) (hc : c≤1) (hr : r=1 ∨ r=10) :
    evenTail [u,v,r,5,9,10] c 1 0=
      [(v+(u+c)/10)%10+(u+(v+r/10)/10)%10,
       (r+(v+(u+c)/10)/10)%10+(v+r/10)%10,6,15,0,2] := by
  have hq : (u+c)/10≤1 := by omega
  have hp : (v+(u+c)/10)/10≤1 := by omega
  rcases hr with rfl|rfl
  · have hd : (1+(v+(u+c)/10)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    simp [evenTail,digits,exitCarry,hd]
  · have hd : (10+(v+(u+c)/10)/10)/10=1 := by omega
    simp [evenTail,digits,exitCarry,hd]

private theorem odd_five_image (E D n : Nat)
    (hreset : D+(E+n)/10<10) :
    oddTail [E,D,6,15,0] n 2=
      [(E+n)%10+E%10,2*D+(E+n)/10,13,10,1,4] := by
  have hd : (D+(E+n)/10)/10=0 := Nat.div_eq_of_lt hreset
  have hm : (D+(E+n)/10)%10=D+(E+n)/10 := Nat.mod_eq_of_lt hreset
  have hDq : D/10=0 := Nat.div_eq_of_lt (by omega)
  have hDm : D%10=D := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hDq,hDm] <;> omega

private theorem middle_inverse (v r q D : Nat)
    (hv : v≤18) (hr : r=1 ∨ r=10) (hq : q≤1)
    (hD : D=(r+(v+q)/10)%10+(v+r/10)%10) :
    (D=1 → v=0 ∨ (v=9 ∧ r=10 ∧ q=1)) ∧
    (D=6 → v=5 ∨ v=14) := by
  have hp : (v+q)/10≤1 := by omega
  rcases hr with rfl|rfl
  · have hm : (1+(v+q)/10)%10=1+(v+q)/10 := Nat.mod_eq_of_lt (by omega)
    have hD' : D=1+(v+q)/10+v%10 := by
      simpa only [Nat.reduceDiv,Nat.add_zero,hm] using hD
    by_cases hlo : v≤8
    · have hdiv : (v+q)/10=0 := Nat.div_eq_of_lt (by omega)
      have hmod : v%10=v := Nat.mod_eq_of_lt (by omega)
      constructor <;> intro h <;> omega
    · by_cases h9 : v=9
      · have hdiv : (v+q)/10=q := by omega
        have hmod : v%10=9 := by rw [h9] <;> rfl
        constructor <;> intro h <;> omega
      · have hdiv : (v+q)/10=1 := by omega
        have hmod : v%10=v-10 := by omega
        constructor <;> intro h <;> omega
  · have hm : (10+(v+q)/10)%10=(v+q)/10 := by omega
    have hD' : D=(v+q)/10+(v+1)%10 := by
      simpa only [Nat.reduceDiv,hm] using hD
    by_cases hlo : v≤8
    · have hdiv : (v+q)/10=0 := Nat.div_eq_of_lt (by omega)
      have hmod : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
      constructor <;> intro h <;> omega
    · by_cases h9 : v=9
      · have hdiv : (v+q)/10=q := by omega
        have hmod : (v+1)%10=0 := by rw [h9] <;> rfl
        constructor <;> intro h <;> omega
      · have hdiv : (v+q)/10=1 := by omega
        have hmod : (v+1)%10=v-9 := by omega
        constructor <;> intro h <;> omega

private theorem middle_first_bounds (u v r q E D : Nat)
    (hv : v≤18) (hr : r=1 ∨ r=10) (hq : q≤1)
    (hE : E=(v+q)%10+(u+(v+r/10)/10)%10)
    (hD : D=(r+(v+q)/10)%10+(v+r/10)%10) :
    (D=1 → E≤10) ∧ (D=6 → 4≤E) := by
  have hi := middle_inverse v r q D hv hr hq hD
  constructor
  · intro hD1
    rcases hi.1 hD1 with hv0|⟨hv9,hr10,hq1⟩
    · have hqm : q%10=q := Nat.mod_eq_of_lt (by omega)
      have hum : u%10≤9 := by omega
      rcases hr with hrr|hrr <;>
        simp only [hv0,hrr,Nat.zero_add,Nat.reduceDiv,Nat.add_zero,hqm] at hE <;> omega
    · have hum : (u+1)%10≤9 := by omega
      simp only [hv9,hr10,hq1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add] at hE
      omega
  · intro hD6
    rcases hi.2 hD6 with hv5|hv14
    · have hm : (5+q)%10=5+q := Nat.mod_eq_of_lt (by omega)
      rcases hr with hrr|hrr <;>
        simp only [hv5,hrr,Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero,hm] at hE <;> omega
    · have hm : (14+q)%10=4+q := by omega
      rcases hr with hrr|hrr <;>
        simp only [hv14,hrr,Nat.reduceDiv,Nat.reduceAdd,hm] at hE <;> omega

private theorem closing_selection (E D n a z : Nat)
    (hE : E≤18) (hn : n≤1) (ha : a=3 ∨ a=12)
    (haeq : a=2*D+(E+n)/10)
    (hzeq : z=(E+n)%10+E%10)
    (hbounds : (D=1 → E≤10) ∧ (D=6 → 4≤E))
    (hz : z=0 ∨ z=4 ∨ z=9 ∨ z=13 ∨ z=6 ∨ z=15) :
    (a=3 ∧ (z=0 ∨ z=9)) ∨
    (a=12 ∧ (z=9 ∨ z=13 ∨ z=15)) := by
  have hq : (E+n)/10≤1 := by omega
  rcases ha with ha3|ha12
  · have hD1 : D=1 := by omega
    have hq1 : (E+n)/10=1 := by omega
    have hE10 : E≤10 := hbounds.1 hD1
    by_cases hE9 : E=9
    · have hn1 : n=1 := by omega
      have hmod : (E+n)%10=0 := by omega
      have hmod' : E%10=9 := by omega
      exact Or.inl ⟨ha3,Or.inr (by omega)⟩
    · have hEeq : E=10 := by omega
      have hmod : (E+n)%10=n := by omega
      have hmod' : E%10=0 := by omega
      exact Or.inl ⟨ha3,Or.inl (by omega)⟩
  · have hD6 : D=6 := by omega
    have hq0 : (E+n)/10=0 := by omega
    have hE4 : 4≤E := hbounds.2 hD6
    have hmod : (E+n)%10=E+n := Nat.mod_eq_of_lt (by omega)
    have hmod' : E%10=E := Nat.mod_eq_of_lt (by omega)
    exact Or.inr ⟨ha12,by omega⟩

private theorem actual_closing_selection
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (z a : Nat) (ha : a=3 ∨ a=12)
    (hz : z=0 ∨ z=4 ∨ z=9 ∨ z=13 ∨ z=6 ∨ z=15)
    (hroot : word 0++R 0=P0++[z,a,13,10,1,4]) :
    (a=3 ∧ (z=0 ∨ z=9)) ∨
    (a=12 ∧ (z=9 ∨ z=13 ∨ z=15)) := by
  obtain ⟨hXb,hYb,_,he,ho⟩ := tenProfileClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  obtain ⟨P,W,r,hX,hY,hr,hW0⟩ :=
    EightBulkTenClosingProfile.returning_full_nonexceptional_closing_profile
      k R hk h (P0++[z,a]) 0 (by decide) (by
        simpa only [Nat.add_zero,List.append_assoc,List.cons_append,List.nil_append] using hroot)
  change X=P++[r,5,9,10] at hX
  change Y=W++[6,15,0] at hY
  have hw : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
    have hm : (304*k-2)%304=302 := by omega
    simp only [word,shift,EightBulkRotation.phase,hm] <;> rfl
  have hlen : 8≤X.length := by
    dsimp only [X]
    rw [hw]
    simp
  have hPlen : 4≤P.length := by
    have hl := congrArg List.length hX
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨Q,v,hP⟩ : ∃ Q v, P=Q++[v] := by
    rcases List.eq_nil_or_concat P with hp|⟨Q,v,hp⟩
    · simp only [hp,List.length_nil] at hPlen
      omega
    · exact ⟨Q,v,by simpa only [List.concat_eq_append] using hp⟩
  have hQlen : 3≤Q.length := by
    rw [hP,List.length_append] at hPlen
    change 4≤Q.length+1 at hPlen
    omega
  obtain ⟨H,u,hQ⟩ : ∃ H u, Q=H++[u] := by
    rcases List.eq_nil_or_concat Q with hq|⟨H,u,hq⟩
    · simp only [hq,List.length_nil] at hQlen
      omega
    · exact ⟨H,u,by simpa only [List.concat_eq_append] using hq⟩
  have hX6 : X=H++[u,v,r,5,9,10] := by
    simpa only [hP,hQ,List.append_assoc,List.singleton_append] using hX
  have hu : u≤18 := hXb u (by change u∈X; rw [hX6]; simp)
  have hv : v≤18 := hXb v (by change v∈X; rw [hX6]; simp)
  let c := exitCarry H 1
  have hc : c≤1 := exit_bound H 1 (by decide) (by
    intro t ht
    apply hXb t
    change t∈X
    rw [hX6]
    exact List.mem_append_left _ ht)
  let q := (u+c)/10
  have hq : q≤1 := by dsimp only [q]; omega
  let E := (v+q)%10+(u+(v+r/10)/10)%10
  let D := (r+(v+q)/10)%10+(v+r/10)%10
  obtain ⟨V,hwE⟩ := even_window_split H [v,r,5,9,10] u 1 1 0 (highA 302)
  have hY5 : Y=V++[E,D,6,15,0] := by
    have hh := hwE.symm.trans (by simpa only [hX6,Nat.zero_add] using he)
    change V++evenTail [u,v,r,5,9,10] c 1 0=Y++[2] at hh
    rw [even_six_image u v r c hu hv hc hr] at hh
    have hh' : (V++[E,D,6,15,0])++[2]=Y++[2] := by
      simpa only [E,D,q,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hWV : W=V++[E,D] := by
    have hh : W++[6,15,0]=(V++[E,D])++[6,15,0] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hY.symm.trans hY5
    exact List.append_cancel_right hh
  have hEb : E≤18 := hYb E (by change E∈Y; rw [hY5]; simp)
  let n := exitCarry V 0
  have hn : n≤1 := exit_bound V 0 (by decide) (by
    intro t ht
    apply hYb t
    change t∈Y
    rw [hY5]
    exact List.mem_append_left _ ht)
  have hreset : D+(E+n)/10<10 := by
    rw [hWV,exit_append] at hW0
    change (D+(E+n)/10)/10=0 at hW0
    omega
  obtain ⟨U,hwO⟩ := odd_window_split V [E,D,6,15,0] 0 2
  have hraw : U++[(E+n)%10+E%10,2*D+(E+n)/10,13,10,1,4]=
      [9]++(word 0++R 0) := by
    have hh := hwO.symm.trans (by simpa only [hY5] using ho)
    change U++oddTail [E,D,6,15,0] n 2=[9]++(word 0++R 0) at hh
    rw [odd_five_image E D n hreset] at hh
    exact hh
  have hpair : (U++[(E+n)%10+E%10])++[2*D+(E+n)/10]=
      (([9]++P0)++[z])++[a] := by
    have hh : ((U++[(E+n)%10+E%10])++[2*D+(E+n)/10])++[13,10,1,4]=
        ((([9]++P0)++[z])++[a])++[13,10,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw
    exact List.append_cancel_right hh
  have haeq : 2*D+(E+n)/10=a := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hpair
  rw [haeq] at hpair
  have hprefix := List.append_cancel_right hpair
  have hzeq : (E+n)%10+E%10=z := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hprefix
  have hbounds := middle_first_bounds u v r q E D hv hr hq rfl rfl
  exact closing_selection E D n a z hEb hn ha haeq.symm hzeq.symm hbounds hz

private theorem opening_nine_three_image (c : Nat) (hc : c≤1) :
    evenTail [9,3,13,1,1,4] c 1 0=[12+c,7,5,2,5,5] := by
  have hq : (9+c)/10=c := by omega
  have hd : (3+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (3+c)%10=3+c := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hq,hd,hm] <;> omega

private theorem actual_nine_three_prefix_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P P1 : List Nat)
    (hroot : word 0++R 0=P++[9,3,13,10,1,4])
    (hrow : word 1++R 1=P1++[7,5,2,5])
    (hcarry : exitCarry P1 0=0) : False := by
  let A : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hA : OpeningWindows A C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hs0 : A 0=(P++[9,3])++[13,10,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  let X : Nat → List Nat := fun t =>
    if t=0 then P++[9,3,13,1,1,4] else A t
  have hW : OpeningWindows X C (fun _ => 9) := by
    have ht := tenCorridorOpeningTransport A C (fun _ => 9) hA
      (P++[9,3]) 13 (by decide) hs0
    simpa only [X,List.append_assoc,List.cons_append,List.nil_append] using ht
  have h0 : X 0=P++[9,3,13,1,1,4] := rfl
  let c := exitCarry P (C 0)
  have hc : c≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro t ht
    apply hW.source_bounded 0 (by decide) t
    rw [h0]
    exact List.mem_append_left _ ht)
  obtain ⟨Q,hw⟩ := even_window_split P [3,13,1,1,4] 9 (C 0) 1 0 9
  have h1 : X 1=Q++[12+c,7,5,2,5] := by
    have hh := hw.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change Q++evenTail [9,3,13,1,1,4] c 1 0=X 1++[5] at hh
    rw [opening_nine_three_image c hc] at hh
    have hh' : (Q++[12+c,7,5,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hP1 : P1=Q++[12+c] := by
    have hh : P1++[7,5,2,5]=(Q++[12+c])++[7,5,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hrow.symm.trans h1
    exact List.append_cancel_right hh
  rw [hP1,exit_append] at hcarry
  change (12+c+exitCarry Q 0)/10=0 at hcarry
  omega

private theorem full_prefix_charge
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z a : Nat)
    (hroot : word 0++R 0=P++[z,a,13,10,1,4]) :
    alternatingSum P%11=
      (-1-(2+(z:Int)-(a:Int))*paritySign P.length)%11 := by
  have hc := EightBulkRootCharge.returning_right_cap_root_charge k R hk h
  have hword : alternatingSum (word 0)=(-22:Int) := rfl
  have hlen : (word 0).length=8 := rfl
  have hsum : alternatingSum [z,a,13,10,1,4]=(z:Int)-(a:Int) := by
    simp only [alternatingSum] <;> omega
  have he := congrArg alternatingSum hroot
  simp only [alternatingSum_append,hword,hlen,hsum,
    show paritySign 8=(1:Int) from rfl,Int.one_mul] at he
  have hl := congrArg List.length hroot
  simp only [List.length_append,hlen,List.length_cons,List.length_nil] at hl
  have hp : (R 0).length%2=P.length%2 := by omega
  have hsign : paritySign (R 0).length=paritySign P.length := by
    rw [paritySign_mod,paritySign_mod,hp]
  rw [hsign] at hc
  rcases paritySign_cases P.length with hpar|hpar <;>
    simp only [hpar,Int.one_mul,Int.mul_one,Int.mul_neg_one] at he hc ⊢ <;> omega

private theorem cap_prefix_charge
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z a : Nat)
    (hroot : R 0=P++[z,a,13,10,1,4]) :
    alternatingSum P%11=
      (-1-(2+(z:Int)-(a:Int))*paritySign P.length)%11 := by
  have hc := EightBulkRootCharge.returning_right_cap_root_charge k R hk h
  have hsum : alternatingSum [z,a,13,10,1,4]=(z:Int)-(a:Int) := by
    simp only [alternatingSum] <;> omega
  rw [hroot,alternatingSum_append,List.length_append,paritySign_add,hsum] at hc
  have hsign : paritySign [z,a,13,10,1,4].length=(1:Int) := rfl
  rw [hsign,Int.mul_one] at hc
  rcases paritySign_cases P.length with hpar|hpar <;>
    simp only [hpar,Int.one_mul,Int.mul_one,Int.mul_neg_one] at hc ⊢ <;> omega

/-- The genuine closing pair narrows the frozen three/twelve opening
alternatives. Both opening carry branches are retained, and the same
original return fixes the displayed root-prefix charge. -/
theorem returning_full_three_twelve_closing_restriction
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z a : Nat) (ha : a=3 ∨ a=12)
    (hroot : word 0++R 0=P++[z,a,13,10,1,4]) :
    ∃ b, b≤1 ∧ ∃ P1 P3 P5,
      word 1++R 1=P1++[7,5,2,5] ∧ exitCarry P1 0=b ∧
      word 3++R 3=P3++[6+b,5,5] ∧ exitCarry P3 0=1-b ∧
      word 5++R 5=P5++[5+b,2] ∧ exitCarry P5 0=0 ∧
      ((a=3 ∧ z=0 ∧ b=0) ∨
       (a=12 ∧ (z=9 ∨ z=13) ∧ b=0) ∨
       (a=12 ∧ z=15 ∧ b=1)) ∧
      alternatingSum P%11=
        (-1-(2+(z:Int)-(a:Int))*paritySign P.length)%11 := by
  obtain ⟨b,hb,P1,P3,P5,h1,hc1,h3,hc3,h5,hc5,hzold⟩ :=
    EightBulkThirteenTenThreePredecessors.returning_full_three_twelve_predecessors
      k R hk h P z a ha hroot
  have hz : z=0 ∨ z=4 ∨ z=9 ∨ z=13 ∨ z=6 ∨ z=15 := by
    rcases hzold with h0|h1 <;> omega
  have hclosing := actual_closing_selection k R hk h P z a ha hz hroot
  have hnine : ¬(a=3 ∧ z=9) := by
    intro hh
    have hb0 : b=0 := by rcases hzold with h0|h1 <;> omega
    have hs : word 0++R 0=P++[9,3,13,10,1,4] := by
      simpa only [hh.1,hh.2] using hroot
    exact actual_nine_three_prefix_impossible k R hk h P P1 hs h1 (hc1.trans hb0)
  have hfinal : (a=3 ∧ z=0 ∧ b=0) ∨
      (a=12 ∧ (z=9 ∨ z=13) ∧ b=0) ∨
      (a=12 ∧ z=15 ∧ b=1) := by
    rcases hzold with h0|h1 <;> rcases hclosing with ha3|ha12 <;> omega
  exact ⟨b,hb,P1,P3,P5,h1,hc1,h3,hc3,h5,hc5,hfinal,
    full_prefix_charge k R hk h P z a hroot⟩

theorem returning_cap_three_twelve_closing_restriction
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z a : Nat) (ha : a=3 ∨ a=12)
    (hroot : R 0=P++[z,a,13,10,1,4]) :
    ∃ b, b≤1 ∧ ∃ P1 P3 P5,
      word 1++R 1=P1++[7,5,2,5] ∧ exitCarry P1 0=b ∧
      word 3++R 3=P3++[6+b,5,5] ∧ exitCarry P3 0=1-b ∧
      word 5++R 5=P5++[5+b,2] ∧ exitCarry P5 0=0 ∧
      ((a=3 ∧ z=0 ∧ b=0) ∨
       (a=12 ∧ (z=9 ∨ z=13) ∧ b=0) ∨
       (a=12 ∧ z=15 ∧ b=1)) ∧
      alternatingSum P%11=
        (-1-(2+(z:Int)-(a:Int))*paritySign P.length)%11 := by
  have hs : word 0++R 0=(word 0++P)++[z,a,13,10,1,4] := by
    simp only [hroot,List.append_assoc]
  obtain ⟨b,hb,P1,P3,P5,h1,hc1,h3,hc3,h5,hc5,hfinal,_hcharge⟩ :=
    returning_full_three_twelve_closing_restriction k R hk h (word 0++P) z a ha hs
  exact ⟨b,hb,P1,P3,P5,h1,hc1,h3,hc3,h5,hc5,hfinal,
    cap_prefix_charge k R hk h P z a hroot⟩

#print axioms returning_full_three_twelve_closing_restriction
#print axioms returning_cap_three_twelve_closing_restriction
end NeutralNineCap.EightBulkThirteenTenClosingRestriction
