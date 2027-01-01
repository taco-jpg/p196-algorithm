import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Coupled original32/34/36 pullback. Every source, image, carry and
terminal suffix belongs to the same complete maps. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseThirtyTwoThirtySixOriginalZeroPullback

def mixedHead (x i r : Nat) : Nat := (x+i)%10+(x+r)%10

abbrev JFirst (j r : Nat) : Prop := (j=2 ∧ r=1) ∨ (j=7 ∧ r=0)
abbrev KSecond (b r q : Nat) : Prop :=
  (b=14 ∧ r=0 ∧ q=0) ∨ (b=18 ∧ r=1)
abbrev ThirdRows (c f r : Nat) : Prop :=
  (c=3 ∧ f=9 ∧ r=1) ∨ (c=7 ∧ f=11 ∧ r=1) ∨ (c=7 ∧ f=16 ∧ r=0)

private theorem reverse_bit (W : List Nat) (i : Nat)
    (hW : bounded W) (hi : i≤1) : exitCarry W.reverse i≤1 :=
  exit_bound W.reverse i hi (fun n hn => hW n (List.mem_reverse.mp hn))

private theorem three_length (n m : Nat)
    (h : n+1=m+1+1+1+1) : n=m+3 := by omega
private theorem equal_length (n m : Nat) (h : n+1=m+1) : n=m := by omega
private theorem first_length (n m : Nat) (h : n+1=m+3) : n=m+2 := by omega
private theorem second_length (n m : Nat) (h : n+1=m+2) : n=m+1 := by omega
private theorem length_nonempty (W : List Nat) (n k : Nat)
    (hk : 0<k) (h : W.length=n+k) : W≠[] := by
  intro hz
  have hh := h
  simp only [hz,List.length_nil] at hh
  omega
private theorem j_first (j r q : Nat)
    (hj : j≤18) (hr : r≤1) (hq : q≤1)
    (hReverse : (j+r)/10=0)
    (hHead : (mixedHead j 0 r+1)%10+(mixedHead j 0 r+q)/10=6) :
    JFirst j r := by
  have hjs : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  rcases hjs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hrs with rfl|rfl
  all_goals rcases hqs with rfl|rfl
  all_goals simp_all only [JFirst,mixedHead,Nat.reduceAdd,Nat.reduceSub,
    Nat.reduceDiv,Nat.reduceMod]
  all_goals (first | decide | omega)

private theorem k_first (a r q j : Nat)
    (ha : a≤11) (hr : r≤1) (hq : q≤1)
    (hReverse : (a+r)/10=1) (hj : j=2 ∨ j=7)
    (hHead : mixedHead a 1 r%10+(mixedHead a 1 r+q)/10=j) :
    a=10 ∧ r=1 ∧ j=2 := by
  have has : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  rcases has with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hrs with rfl|rfl
  all_goals rcases hqs with rfl|rfl
  all_goals simp_all only [mixedHead,Nat.reduceAdd,Nat.reduceSub,
    Nat.reduceDiv,Nat.reduceMod]
  all_goals (first | decide | omega)

private theorem selected_j_first (r : Nat) (h : JFirst 2 r) : r=1 := by
  rcases h with ⟨_,hr⟩|⟨hh,_⟩
  · exact hr
  · exact Nat.noConfusion hh

private theorem j_second (e r q : Nat)
    (he : e≤12) (hr : r≤1) (hq : q≤1)
    (hReverse : (e+r)/10=1)
    (hHead : mixedHead e 0 r%10+5+(mixedHead e 0 r+q)/10=8) :
    e=11 ∧ r=1 := by
  have hes : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 ∨ e=9 ∨ e=10 ∨ e=11 ∨ e=12 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  rcases hes with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hrs with rfl|rfl
  all_goals rcases hqs with rfl|rfl
  all_goals simp_all only [mixedHead,Nat.reduceAdd,Nat.reduceSub,
    Nat.reduceDiv,Nat.reduceMod]
  all_goals (first | decide | omega)

private theorem k_second (b r q : Nat)
    (hb : b≤18) (hr : r≤1) (hq : q≤1)
    (hReverse : (b+r)/10=1)
    (hHead : mixedHead b 1 r%10+2+(mixedHead b 1 r+q)/10=11) :
    KSecond b r q := by
  have hbs : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  rcases hbs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hrs with rfl|rfl
  all_goals rcases hqs with rfl|rfl
  all_goals simp_all only [KSecond,mixedHead,Nat.reduceAdd,Nat.reduceSub,
    Nat.reduceDiv,Nat.reduceMod]
  all_goals (first | decide | omega)

private theorem second_coefficients (b r q : Nat) (h : KSecond b r q) :
    (b+1)/10=1 ∧ 9≤b ∧ b≤18 := by
  rcases h with ⟨rfl,_,_⟩|⟨rfl,_⟩
  all_goals decide

private theorem j_third (c f r q : Nat)
    (hc : c=3 ∨ c=7) (hf : f≤18) (hr : r≤1) (hq : q≤1)
    (hReverse : (f+r)/10=1)
    (hHead : mixedHead f 1 r%10+3+(mixedHead f 1 r+q)/10=c) :
    ThirdRows c f r := by
  have hfs : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 ∨ f=8 ∨ f=9 ∨ f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=15 ∨ f=16 ∨ f=17 ∨ f=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  rcases hfs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hrs with rfl|rfl
  all_goals rcases hqs with rfl|rfl
  all_goals simp_all only [ThirdRows,mixedHead,Nat.reduceAdd,Nat.reduceSub,
    Nat.reduceDiv,Nat.reduceMod]
  all_goals (first | decide | omega)

private theorem third_coefficients (c f r : Nat) (h : ThirdRows c f r) :
    (f+1)/10=1 ∧ 9≤f ∧ f≤18 ∧ (f=9 ∨ f=11 ∨ f=16) := by
  rcases h with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩
  all_goals decide

private theorem fourteen_impossible (v r q f : Nat)
    (hv : v≤18) (hr : r≤1) (hq : q≤1)
    (hReverse : (v+r)/10=0) (hLo : 5≤v+1)
    (hImage : (mixedHead v 1 r+q)/10=0)
    (hf : f=9 ∨ f=11 ∨ f=16)
    (hHead : mixedHead v 1 r%10+9=f) : False := by
  have hvs : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 ∨ v=16 ∨ v=17 ∨ v=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  rcases hvs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hrs with rfl|rfl
  all_goals rcases hqs with rfl|rfl
  all_goals simp_all only [mixedHead,Nat.reduceAdd,Nat.reduceSub,
    Nat.reduceDiv,Nat.reduceMod]
  all_goals (first | decide | omega)

private theorem small_padding (p q : Nat) (hp : p≤8) (hq : q≤1) :
    (p+q)%10=p+q := Nat.mod_eq_of_lt (by omega)

private theorem eighteen_padding (q : Nat) (hq : q≤1) :
    (18+q)%10=8+q := by
  have hqs : q=0 ∨ q=1 := by omega
  rcases hqs with rfl|rfl
  all_goals decide

structure OriginalThirtyTwoThirtySixCut
    (K J D : List Nat) (c f : Nat) (V E : List Nat) : Prop where
  source33_word : K=10::18::V
  source35_word : J=2::11::f::E
  bounded_v : bounded V
  bounded_image_v : bounded (aligned V 1 1)
  v_reverse : exitCarry V.reverse 1=1
  v_forward : exitCarry V 1=1
  v_state : Terminal16State (V++[16,16]) 9
  bounded_e : bounded E
  bounded_image_e : bounded (aligned E 1 1)
  e_forward : exitCarry E 1=1
  e_state : Terminal16State (E++[10,13]) (f-9)
  rows : ThirdRows c f (exitCarry E.reverse 1)
  full34_residual : paddedScan (aligned V 1 1) 1 1
    (8+exitCarry (aligned V 1 1).reverse 1) 4=(f::E)++[10]
  full36_residual : paddedScan (aligned E 1 1)
    (mixedHead f 1 (exitCarry E.reverse 1)/10) 0
    ((mixedHead f 1 (exitCarry E.reverse 1)+
      exitCarry (aligned E 1 1).reverse 0)%10) 2=D++[4]
  full34 : paddedScan (aligned K 1 1) 0 1
    (exitCarry (aligned K 1 1).reverse 1) 4=J++[10]
  full36 : paddedScan (aligned J 0 1) 1 0
    (exitCarry (aligned J 0 1).reverse 0) 2=(6::8::c::D)++[4]

theorem phase32_phase34_phase36_original_zero_pullback
    (K J D : List Nat) (c : Nat)
    (hK : bounded K) (hJ : bounded J)
    (hKI : bounded (aligned K 1 1)) (hJI : bounded (aligned J 0 1))
    (hKr : exitCarry K.reverse 1=1) (hKf : exitCarry K 1=1)
    (hJr : exitCarry J.reverse 1=0) (hJf : exitCarry J 0=1)
    (hKState : Terminal16State (K++[16,16]) 1)
    (hJState : Terminal16State (J++[10,13]) 0)
    (hc : c=3 ∨ c=7)
    (h34 : paddedScan (aligned K 1 1) 0 1
      (exitCarry (aligned K 1 1).reverse 1) 4=J++[10])
    (h36 : paddedScan (aligned J 0 1) 1 0
      (exitCarry (aligned J 0 1).reverse 0) 2=(6::8::c::D)++[4]) :
    ∃ f V E, OriginalThirtyTwoThirtySixCut K J D c f V E := by
  have hJLength : J.length=D.length+3 := by
    apply three_length
    simpa only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.add_zero,Nat.reduceAdd] using
      congrArg List.length h36
  have hKLength : K.length=J.length := by
    apply equal_length
    simpa only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.add_zero,Nat.reduceAdd] using
      congrArg List.length h34
  have hJne : J≠[] := length_nonempty J D.length 3 (by decide) hJLength
  have hKne : K≠[] := length_nonempty K D.length 3 (by decide)
    (hKLength.trans hJLength)
  obtain ⟨j,L,hJword⟩ := List.exists_cons_of_ne_nil hJne
  obtain ⟨a,B,hKword⟩ := List.exists_cons_of_ne_nil hKne
  have hL : bounded L := fun n hn => hJ n
    (by rw [hJword]; exact List.mem_cons_of_mem j hn)
  have hB : bounded B := fun n hn => hK n
    (by rw [hKword]; exact List.mem_cons_of_mem a hn)
  let rL := exitCarry L.reverse 1
  let rB := exitCarry B.reverse 1
  have hrL : rL≤1 := reverse_bit L 1 hL (by decide)
  have hrB : rB≤1 := reverse_bit B 1 hB (by decide)
  let IL := aligned L (j/10) 1
  let IB := aligned B ((a+1)/10) 1
  let gj := mixedHead j 0 rL
  let ga := mixedHead a 1 rB
  have hJImage : aligned J 0 1=gj::IL := by
    simpa only [hJword,gj,IL,mixedHead,rL,Nat.add_zero] using aligned_cons j L 0 1
  have hKImage : aligned K 1 1=ga::IB := by
    simpa only [hKword,ga,IB,mixedHead,rB] using aligned_cons a B 1 1
  have hIL : bounded IL := fun n hn => hJI n
    (by rw [hJImage]; exact List.mem_cons_of_mem gj hn)
  have hIB : bounded IB := fun n hn => hKI n
    (by rw [hKImage]; exact List.mem_cons_of_mem ga hn)
  have hqL : exitCarry IL.reverse 0≤1 := reverse_bit IL 0 hIL (by decide)
  have hqB : exitCarry IB.reverse 1≤1 := reverse_bit IB 1 hIB (by decide)
  have hj : j≤18 := hJ j (by rw [hJword]; exact List.mem_cons_self)
  have hJPort : (j+rL)/10=0 := by
    simpa only [hJword,List.reverse_cons,exit_append,exitCarry,rL] using hJr
  have hKPort : (a+rB)/10=1 := by
    simpa only [hKword,List.reverse_cons,exit_append,exitCarry,rB] using hKr
  have hJHead : (gj+1)%10+(gj+exitCarry IL.reverse 0)/10=6 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h36
    simpa only [hJImage,padded_scan_cons,List.headD_cons,List.cons_append,
      List.reverse_cons,exit_append,exitCarry] using hh
  have hFirst := j_first j rL (exitCarry IL.reverse 0) hj hrL hqL hJPort hJHead
  have hj27 : j=2 ∨ j=7 := by
    rcases hFirst with ⟨hj2,_⟩|⟨hj7,_⟩
    · exact Or.inl hj2
    · exact Or.inr hj7
  have haBounds := terminal16_head_bounds (K++[16,16]) 1 hKState
  have ha : a≤11 := by
    simpa only [hKword,List.cons_append,List.headD_cons,Nat.reduceAdd] using haBounds.2
  have hKHead : ga%10+(ga+exitCarry IB.reverse 1)/10=j := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h34
    simpa only [hKImage,hJword,padded_scan_cons,List.headD_cons,
      List.cons_append,List.reverse_cons,exit_append,exitCarry,Nat.add_zero] using hh
  obtain ⟨ha10,hrB1,hj2⟩ := k_first a rB (exitCarry IB.reverse 1) j
    ha hrB hqB hKPort hj27 hKHead
  have hrL1 : rL=1 := selected_j_first rL (by simpa only [hj2] using hFirst)
  have hK10 : K=10::B := by simpa only [ha10] using hKword
  have hJ2 : J=2::L := by simpa only [hj2] using hJword
  have hKImage2 : aligned K 1 1=2::aligned B 1 1 := by
    simpa only [ga,IB,mixedHead,ha10,hrB1,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hKImage
  have hJImage5 : aligned J 0 1=5::aligned L 0 1 := by
    simpa only [gj,IL,mixedHead,hj2,hrL1,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hJImage
  have hBI : bounded (aligned B 1 1) := fun n hn => hKI n
    (by rw [hKImage2]; exact List.mem_cons_of_mem 2 hn)
  have hLI : bounded (aligned L 0 1) := fun n hn => hJI n
    (by rw [hJImage5]; exact List.mem_cons_of_mem 5 hn)
  have hqBI := reverse_bit (aligned B 1 1) 1 hBI (by decide)
  have hqLI := reverse_bit (aligned L 0 1) 0 hLI (by decide)
  have hPad2 := small_padding 2 _ (by decide) hqBI
  have hPad5 := small_padding 5 _ (by decide) hqLI
  have h34B : paddedScan (aligned B 1 1) 0 1
      (2+exitCarry (aligned B 1 1).reverse 1) 4=L++[10] := by
    have hh := congrArg List.tail h34
    rw [hKImage2,padded_scan_cons] at hh
    simpa only [hJ2,List.cons_append,List.tail_cons,Nat.reduceAdd,
      Nat.reduceDiv,hPad2] using hh
  have h36L : paddedScan (aligned L 0 1) 0 0
      (5+exitCarry (aligned L 0 1).reverse 0) 2=(8::c::D)++[4] := by
    have hh := congrArg List.tail h36
    rw [hJImage5,padded_scan_cons] at hh
    simpa only [List.cons_append,List.tail_cons,Nat.reduceAdd,
      Nat.reduceDiv,hPad5] using hh
  have hBState : Terminal16State (B++[16,16]) 9 :=
    terminal16_normal_step (B++[16,16]) 1 10
      (by simpa only [hK10,List.cons_append] using hKState)
      (by decide) (by decide)
  have hLState : Terminal16State (L++[10,13]) 2 :=
    terminal16_normal_step (L++[10,13]) 0 2
      (by simpa only [hJ2,List.cons_append] using hJState)
      (by decide) (by decide)
  have hLLength : L.length=D.length+2 := by
    apply first_length
    simpa only [hJ2,List.length_cons] using hJLength
  have hBLength : B.length=D.length+2 := by
    apply first_length
    simpa only [hK10,List.length_cons] using hKLength.trans hJLength
  have hLne := length_nonempty L D.length 2 (by decide) hLLength
  have hBne := length_nonempty B D.length 2 (by decide) hBLength
  obtain ⟨e,F,hLword⟩ := List.exists_cons_of_ne_nil hLne
  obtain ⟨b,V,hBword⟩ := List.exists_cons_of_ne_nil hBne
  have hF : bounded F := fun n hn => hL n
    (by rw [hLword]; exact List.mem_cons_of_mem e hn)
  have hV : bounded V := fun n hn => hB n
    (by rw [hBword]; exact List.mem_cons_of_mem b hn)
  let rF := exitCarry F.reverse 1
  let rV := exitCarry V.reverse 1
  have hrF := reverse_bit F 1 hF (by decide)
  have hrV := reverse_bit V 1 hV (by decide)
  let IF := aligned F (e/10) 1
  let IV := aligned V ((b+1)/10) 1
  let ge := mixedHead e 0 rF
  let gb := mixedHead b 1 rV
  have hLImage : aligned L 0 1=ge::IF := by
    simpa only [hLword,ge,IF,mixedHead,rF,Nat.add_zero] using aligned_cons e F 0 1
  have hBImage : aligned B 1 1=gb::IV := by
    simpa only [hBword,gb,IV,mixedHead,rV] using aligned_cons b V 1 1
  have hIF : bounded IF := fun n hn => hLI n
    (by rw [hLImage]; exact List.mem_cons_of_mem ge hn)
  have hIV : bounded IV := fun n hn => hBI n
    (by rw [hBImage]; exact List.mem_cons_of_mem gb hn)
  have hqF := reverse_bit IF 0 hIF (by decide)
  have hqV := reverse_bit IV 1 hIV (by decide)
  have heBounds := terminal16_head_bounds (L++[10,13]) 2 hLState
  have he : e≤12 := by
    simpa only [hLword,List.cons_append,List.headD_cons,Nat.reduceAdd] using heBounds.2
  have hLPort : (e+rF)/10=1 := by
    simpa only [rL,hLword,List.reverse_cons,exit_append,exitCarry,rF] using hrL1
  have hBPort : (b+rV)/10=1 := by
    simpa only [rB,hBword,List.reverse_cons,exit_append,exitCarry,rV] using hrB1
  have hLHead : ge%10+5+(ge+exitCarry IF.reverse 0)/10=8 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h36L
    simpa only [hLImage,padded_scan_cons,List.headD_cons,List.cons_append,
      List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.add_assoc] using hh
  obtain ⟨he11,hrF1⟩ := j_second e rF (exitCarry IF.reverse 0)
    he hrF hqF hLPort hLHead
  have hL11 : L=11::F := by simpa only [he11] using hLword
  have hLImage3 : aligned L 0 1=3::aligned F 1 1 := by
    simpa only [ge,IF,mixedHead,he11,hrF1,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hLImage
  have hFI : bounded (aligned F 1 1) := fun n hn => hLI n
    (by rw [hLImage3]; exact List.mem_cons_of_mem 3 hn)
  have hqFI := reverse_bit (aligned F 1 1) 0 hFI (by decide)
  have hPad3 := small_padding 3 _ (by decide) hqFI
  have h36F : paddedScan (aligned F 1 1) 0 0
      (3+exitCarry (aligned F 1 1).reverse 0) 2=(c::D)++[4] := by
    have hh := congrArg List.tail h36L
    rw [hLImage3,padded_scan_cons] at hh
    simpa only [List.cons_append,List.tail_cons,Nat.add_zero,
      Nat.reduceDiv,hPad3] using hh
  have hFState : Terminal16State (F++[10,13]) 9 :=
    terminal16_normal_step (F++[10,13]) 2 11
      (by simpa only [hL11,List.cons_append] using hLState)
      (by decide) (by decide)
  have hb : b≤18 := hB b (by rw [hBword]; exact List.mem_cons_self)
  have hBHead : gb%10+2+(gb+exitCarry IV.reverse 1)/10=11 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h34B
    simpa only [hBImage,hL11,padded_scan_cons,List.headD_cons,List.cons_append,
      List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.add_assoc] using hh
  have hSecond := k_second b rV (exitCarry IV.reverse 1)
    hb hrV hqV hBPort hBHead
  obtain ⟨hbDiv,hbLo,hbHi⟩ := second_coefficients b rV
    (exitCarry IV.reverse 1) hSecond
  have hVI : bounded (aligned V 1 1) := by simpa only [IV,hbDiv] using hIV
  have h34V : paddedScan (aligned V 1 1) (gb/10) 1
      ((gb+exitCarry (aligned V 1 1).reverse 1)%10) 4=F++[10] := by
    have hh := congrArg List.tail h34B
    rw [hBImage,padded_scan_cons] at hh
    simpa only [hL11,List.cons_append,List.tail_cons,Nat.add_zero,IV,hbDiv] using hh
  have hVState : Terminal16State (V++[16,16]) (b-9) :=
    terminal16_normal_step (V++[16,16]) 9 b
      (by simpa only [hBword,List.cons_append] using hBState) hbLo hbHi
  have hFLength : F.length=D.length+1 := by
    apply second_length
    simpa only [hL11,List.length_cons] using hLLength
  have hVLength : V.length=D.length+1 := by
    apply second_length
    simpa only [hBword,List.length_cons] using hBLength
  have hFne := length_nonempty F D.length 1 (by decide) hFLength
  obtain ⟨f,E,hFword⟩ := List.exists_cons_of_ne_nil hFne
  have hE : bounded E := fun n hn => hF n
    (by rw [hFword]; exact List.mem_cons_of_mem f hn)
  let rE := exitCarry E.reverse 1
  let IE := aligned E ((f+1)/10) 1
  let gf := mixedHead f 1 rE
  have hrE := reverse_bit E 1 hE (by decide)
  have hFImage : aligned F 1 1=gf::IE := by
    simpa only [hFword,gf,IE,mixedHead,rE] using aligned_cons f E 1 1
  have hIE : bounded IE := fun n hn => hFI n
    (by rw [hFImage]; exact List.mem_cons_of_mem gf hn)
  have hqE := reverse_bit IE 0 hIE (by decide)
  have hf : f≤18 := hF f (by rw [hFword]; exact List.mem_cons_self)
  have hFPort : (f+rE)/10=1 := by
    simpa only [rF,hFword,List.reverse_cons,exit_append,exitCarry,rE] using hrF1
  have hFHead : gf%10+3+(gf+exitCarry IE.reverse 0)/10=c := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h36F
    simpa only [hFImage,padded_scan_cons,List.headD_cons,List.cons_append,
      List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.add_assoc] using hh
  have hThird := j_third c f rE (exitCarry IE.reverse 0)
    hc hf hrE hqE hFPort hFHead
  obtain ⟨hfDiv,hfLo,hfHi,hfCases⟩ := third_coefficients c f rE hThird
  have hEI : bounded (aligned E 1 1) := by simpa only [IE,hfDiv] using hIE
  have hEState : Terminal16State (E++[10,13]) (f-9) :=
    terminal16_normal_step (E++[10,13]) 9 f
      (by simpa only [hFword,List.cons_append] using hFState) hfLo hfHi
  have h36E : paddedScan (aligned E 1 1) (gf/10) 0
      ((gf+exitCarry (aligned E 1 1).reverse 0)%10) 2=D++[4] := by
    have hh := congrArg List.tail h36F
    rw [hFImage,padded_scan_cons] at hh
    simpa only [List.cons_append,List.tail_cons,Nat.add_zero,IE,hfDiv] using hh
  have hEForward : exitCarry E 1=1 := by
    simpa only [hJ2,hL11,hFword,exitCarry,Nat.reduceAdd,Nat.reduceDiv,hfDiv] using hJf
  have hChosen : b=18 ∧ rV=1 := by
    rcases hSecond with ⟨hb14,hrV0,hIV0⟩|h18
    · have hVne := length_nonempty V D.length 1 (by decide) hVLength
      obtain ⟨v,W,hVword⟩ := List.exists_cons_of_ne_nil hVne
      have hW : bounded W := fun n hn => hV n
        (by rw [hVword]; exact List.mem_cons_of_mem v hn)
      let rW := exitCarry W.reverse 1
      let IW := aligned W ((v+1)/10) 1
      let gv := mixedHead v 1 rW
      have hrW := reverse_bit W 1 hW (by decide)
      have hVImage : aligned V 1 1=gv::IW := by
        simpa only [hVword,gv,IW,mixedHead,rW] using aligned_cons v W 1 1
      have hIW : bounded IW := fun n hn => hVI n
        (by rw [hVImage]; exact List.mem_cons_of_mem gv hn)
      have hqW := reverse_bit IW 1 hIW (by decide)
      have hv : v≤18 := hV v (by rw [hVword]; exact List.mem_cons_self)
      have hVPort : (v+rW)/10=0 := by
        simpa only [rV,hVword,List.reverse_cons,exit_append,exitCarry,rW] using hrV0
      have hImagePort : (gv+exitCarry IW.reverse 1)/10=0 := by
        have hz : exitCarry (aligned V 1 1).reverse 1=0 := by
          simpa only [IV,hbDiv] using hIV0
        simpa only [hVImage,List.reverse_cons,exit_append,exitCarry] using hz
      have hVState5 : Terminal16State (V++[16,16]) 5 := by
        simpa only [hb14,Nat.reduceSub] using hVState
      have hVBounds := terminal16_head_bounds (V++[16,16]) 5 hVState5
      have hvLo : 5≤v+1 := by
        simpa only [hVword,List.cons_append,List.headD_cons] using hVBounds.1
      have h34Zero : paddedScan (aligned V 1 1) 0 1 9 4=F++[10] := by
        have hz : exitCarry (aligned V 1 1).reverse 1=0 := by
          simpa only [IV,hbDiv] using hIV0
        simpa only [gb,mixedHead,hb14,hrV0,hz,Nat.reduceAdd,
          Nat.reduceMod,Nat.reduceDiv] using h34V
      have hZeroHead : gv%10+9=f := by
        have hh := congrArg (fun W : List Nat => W.headD 0) h34Zero
        simpa only [hVImage,hFword,padded_scan_cons,List.headD_cons,
          List.cons_append,Nat.add_zero] using hh
      exact False.elim (fourteen_impossible v rW (exitCarry IW.reverse 1) f
        hv hrW hqW hVPort hvLo hImagePort hfCases hZeroHead)
    · exact h18
  obtain ⟨hb18,hrV1⟩ := hChosen
  have hKFinal : K=10::18::V := by simpa only [hK10,hBword,hb18]
  have hJFinal : J=2::11::f::E := by simpa only [hJ2,hL11,hFword]
  have hVForward : exitCarry V 1=1 := by
    simpa only [hKFinal,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hKf
  have hVState9 : Terminal16State (V++[16,16]) 9 := by
    simpa only [hb18,Nat.reduceSub] using hVState
  have hqVFinal := reverse_bit (aligned V 1 1) 1 hVI (by decide)
  have hPad18 := eighteen_padding (exitCarry (aligned V 1 1).reverse 1) hqVFinal
  have h34Final : paddedScan (aligned V 1 1) 1 1
      (8+exitCarry (aligned V 1 1).reverse 1) 4=(f::E)++[10] := by
    simpa only [gb,mixedHead,hb18,hrV1,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,hPad18,hFword] using h34V
  exact ⟨f,V,E,
    { source33_word := hKFinal
      source35_word := hJFinal
      bounded_v := hV
      bounded_image_v := hVI
      v_reverse := hrV1
      v_forward := hVForward
      v_state := hVState9
      bounded_e := hE
      bounded_image_e := hEI
      e_forward := hEForward
      e_state := hEState
      rows := hThird
      full34_residual := h34Final
      full36_residual := h36E
      full34 := h34
      full36 := h36 }⟩

#print axioms phase32_phase34_phase36_original_zero_pullback
end PhaseThirtyTwoThirtySixOriginalZeroPullback
end UniformCapLeftTailDynamics
