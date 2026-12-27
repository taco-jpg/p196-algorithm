import P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenTwentyTwoLowFollowing

/-! The actual phase18/20/22 words exclude the zero-second row.
Both terminal pads and all reflected inlets remain in the hypotheses. -/
namespace UniformCapLeftTailDynamics.PhaseEighteenTwentyTwoLowZeroExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwoTwentyFourLowSources PhaseEighteenTwentyTwoLowSources
open PhaseEighteenTwentyTwoLowFollowing PhaseFifteenTwelveOneSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def phase18TenZeroTail (H : List Nat) : List Nat :=
  List.zipWith (·+·) (digits H 1++[2+exitCarry H 1])
    (exitCarry H.reverse 0::(digits H.reverse 0).reverse)

def phase20TwoTail (K : List Nat) : List Nat :=
  List.zipWith (·+·) (digits K 0++[8+exitCarry K 0])
    ((2+exitCarry K.reverse 0)::(digits K.reverse 0).reverse)

private theorem zero_mod_reverse_one_ten (v c : Nat)
    (hv : v≤18) (hc : c≤1) (hm : v%10=0)
    (hq : (v+c)/10=1) : v=10 := by
  have hl : 9≤v := by omega
  omega

theorem phase18_nine_ten_complete_factor
    (H : List Nat) (hH : bounded H) :
    phase18NineTail (10::H)=0::phase18TenZeroTail H := by
  have hc : exitCarry H.reverse 0≤1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
  have hm : (10+exitCarry H.reverse 0)%10=exitCarry H.reverse 0 := by omega
  simp only [phase18NineTail,phase18TenZeroTail,low22_reverse_digits_cons,
    hm,digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    Nat.add_zero,Nat.zero_add,Nat.reduceDiv,Nat.reduceMod]

theorem phase18_ten_zero_tail_head_upper
    (H : List Nat) (hH : bounded H) :
    (phase18TenZeroTail H).headD 0≤10 := by
  have hc : exitCarry H.reverse 0≤1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
  cases H with
  | nil => decide
  | cons x T =>
    change (x+1)%10+exitCarry (x::T).reverse 0≤10
    have hm : (x+1)%10<10 := Nat.mod_lt _ (by decide)
    omega

/-- The same complete phase18 cut identifies the source ten cell.
The reflected-zero carry makes the following target nonempty. -/
theorem phase18_zero_second_sources
    (V N : List Nat) (hV : bounded V)
    (hVr : exitCarry V.reverse 0=1)
    (hNr : exitCarry N.reverse 0=1)
    (h18 : phase18NineTail V=(0::N)++[4]) :
    ∃ H, V=10::H ∧ bounded H ∧
      phase18TenZeroTail H=N++[4] ∧ N.headD 0≤10 := by
  have hNne : N≠[] := by
    intro hn
    rw [hn] at hNr
    exact (by decide : (0:Nat)≠1) hNr
  cases V with
  | nil =>
    change (0:Nat)=1 at hVr
    exact False.elim ((by decide : (0:Nat)≠1) hVr)
  | cons v H =>
    have hv : v≤18 := hV v List.mem_cons_self
    have hH : bounded H := fun x hx => hV x (List.mem_cons_of_mem v hx)
    have hc : exitCarry H.reverse 0≤1 :=
      exit_bound H.reverse 0 (by decide)
        (fun x hx => hH x (List.mem_reverse.mp hx))
    have hq : (v+exitCarry H.reverse 0)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hVr
    have hh := congrArg (fun A : List Nat => A.headD 0) h18
    have hm : v%10=0 := by
      simpa only [phase18NineTail,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,Nat.add_zero] using hh
    have hv10 := zero_mod_reverse_one_ten v (exitCarry H.reverse 0) hv hc hm hq
    subst v
    have ht := congrArg List.tail h18
    have hcut : phase18TenZeroTail H=N++[4] := by
      simpa only [phase18_nine_ten_complete_factor H hH,List.cons_append,
        List.tail_cons] using ht
    have hupper := phase18_ten_zero_tail_head_upper H hH
    have hNhead : N.headD 0≤10 := by
      cases N with
      | nil => exact False.elim (hNne rfl)
      | cons n T =>
        have he := congrArg (fun A : List Nat => A.headD 0) hcut
        have hen : (phase18TenZeroTail H).headD 0=n := by
          simpa only [List.cons_append,List.headD_cons] using he
        change n≤10
        exact hen ▸ hupper
    exact ⟨H,rfl,hH,hcut,hNhead⟩

theorem aligned_zero_reverse_one_head_set
    (N K : List Nat) (hN : bounded N)
    (hNr : exitCarry N.reverse 0=1) (hNhead : N.headD 0≤10)
    (hKword : K=N152CarrySeparation.NeutralRunInverse.aligned N 0 0) :
    K≠[] ∧ (K.headD 0=0 ∨ K.headD 0=1 ∨ K.headD 0=9) := by
  cases N with
  | nil =>
    change (0:Nat)=1 at hNr
    exact False.elim ((by decide : (0:Nat)≠1) hNr)
  | cons n T =>
    have hT : bounded T := fun x hx => hN x (List.mem_cons_of_mem n hx)
    have hc : exitCarry T.reverse 0≤1 :=
      exit_bound T.reverse 0 (by decide)
        (fun x hx => hT x (List.mem_reverse.mp hx))
    have hq : (n+exitCarry T.reverse 0)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hNr
    have hn10 : n≤10 := by simpa only [List.headD_cons] using hNhead
    have hn : n=9 ∨ n=10 := by omega
    have hshape : K=(n%10+(n+exitCarry T.reverse 0)%10)::
        N152CarrySeparation.NeutralRunInverse.aligned T (n/10) 0 := by
      simpa only [aligned_cons,Nat.add_zero] using hKword
    have hKne : K≠[] := by
      intro hz
      rw [hz] at hshape
      cases hshape
    refine ⟨hKne,?_⟩
    have hh := congrArg (fun A : List Nat => A.headD 0) hshape
    have he : K.headD 0=n%10+(n+exitCarry T.reverse 0)%10 := by
      simpa only [List.headD_cons] using hh
    rcases hn with hn9|hn10
    · have h1 : exitCarry T.reverse 0=1 := by rw [hn9] at hq; omega
      exact Or.inr (Or.inr (by
        simpa only [hn9,h1,Nat.reduceAdd,Nat.reduceMod] using he))
    · have hcrows : exitCarry T.reverse 0=0 ∨ exitCarry T.reverse 0=1 := by omega
      rcases hcrows with h0|h1
      · exact Or.inl (by
          simpa only [hn10,h0,Nat.reduceAdd,Nat.reduceMod] using he)
      · exact Or.inr (Or.inl (by
          simpa only [hn10,h1,Nat.reduceAdd,Nat.reduceMod] using he))

theorem phase20_two_complete_factor
    (K : List Nat) (hK : bounded K) :
    phase20SevenTail (2::K)=9::phase20TwoTail K := by
  have hc : exitCarry K.reverse 0≤1 :=
    exit_bound K.reverse 0 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
  have hq : (2+exitCarry K.reverse 0)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hm : (2+exitCarry K.reverse 0)%10=2+exitCarry K.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hwhole : exitCarry (2::K).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  simp only [phase20SevenTail,phase20TwoTail,low22_reverse_digits_cons,
    hwhole,hm,digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

private theorem two_tail_head_rows (k c y : Nat)
    (hk : k=0 ∨ k=1 ∨ k=9) (hc : c≤1)
    (hy : y=k%10+2+(k+c)/10) :
    y=2 ∨ y=3 ∨ y=11 ∨ y=12 := by
  have hcases : c=0 ∨ c=1 := by omega
  rcases hk with rfl|rfl|rfl <;>
  rcases hcases with rfl|rfl <;>
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hy <;> omega

/-- The terminal16 is retained when the target tail is empty. -/
theorem phase20_two_low_head_sources
    (K Y : List Nat) (hK : bounded K) (hY : bounded Y)
    (hKne : K≠[])
    (hKhead : K.headD 0=0 ∨ K.headD 0=1 ∨ K.headD 0=9)
    (hYr : exitCarry Y.reverse 1=1)
    (h20 : phase20SevenTail (2::K)=(9::Y)++[16]) :
    phase20TwoTail K=Y++[16] ∧ Y≠[] ∧
      (Y.headD 0=11 ∨ Y.headD 0=12) := by
  have ht := congrArg List.tail h20
  have hcut : phase20TwoTail K=Y++[16] := by
    simpa only [phase20_two_complete_factor K hK,List.cons_append,
      List.tail_cons] using ht
  cases K with
  | nil => exact False.elim (hKne rfl)
  | cons k F =>
    have hF : bounded F := fun x hx => hK x (List.mem_cons_of_mem k hx)
    have hc : exitCarry F.reverse 0≤1 :=
      exit_bound F.reverse 0 (by decide)
        (fun x hx => hF x (List.mem_reverse.mp hx))
    have hheads : k=0 ∨ k=1 ∨ k=9 := by
      simpa only [List.headD_cons] using hKhead
    have hh := congrArg (fun A : List Nat => A.headD 0) hcut
    have he : (Y++[16]).headD 0=
        k%10+2+(k+exitCarry F.reverse 0)/10 := by
      have he' : k%10+(2+(k+exitCarry F.reverse 0)/10)=
          (Y++[16]).headD 0 := by
        simpa only [phase20TwoTail,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
          exit_append,exitCarry,Nat.add_zero] using hh
      simpa only [Nat.add_assoc] using he'.symm
    have hrows := two_tail_head_rows k (exitCarry F.reverse 0)
      ((Y++[16]).headD 0) hheads hc he
    have hYne : Y≠[] := by
      intro hn
      have hbad : (16:Nat)=2 ∨ (16:Nat)=3 ∨
          (16:Nat)=11 ∨ (16:Nat)=12 := by
        simpa only [hn,List.nil_append,List.headD_cons] using hrows
      rcases hbad with hb|hb|hb|hb <;> omega
    refine ⟨hcut,hYne,?_⟩
    cases Y with
    | nil => exact False.elim (hYne rfl)
    | cons y S =>
      have hS : bounded S := fun x hx => hY x (List.mem_cons_of_mem y hx)
      have hs : exitCarry S.reverse 1≤1 :=
        exit_bound S.reverse 1 (by decide)
          (fun x hx => hS x (List.mem_reverse.mp hx))
      have hq : (y+exitCarry S.reverse 1)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hYr
      have hy9 : 9≤y := by omega
      have hyrows : y=2 ∨ y=3 ∨ y=11 ∨ y=12 := by
        simpa only [List.cons_append,List.headD_cons] using hrows
      change y=11 ∨ y=12
      rcases hyrows with h2|h3|h11|h12
      · omega
      · omega
      · exact Or.inl h11
      · exact Or.inr h12

private theorem eleven_twelve_aligned_head_upper (y c : Nat)
    (hy : y=11 ∨ y=12) (hc : c≤1) :
    y%10+(y+c)%10≤5 := by
  have hcases : c=0 ∨ c=1 := by omega
  rcases hy with rfl|rfl <;> rcases hcases with rfl|rfl <;> decide

theorem aligned_eleven_twelve_reverse_zero
    (Y L : List Nat) (hY : bounded Y) (hL : bounded L)
    (hYne : Y≠[]) (hYhead : Y.headD 0=11 ∨ Y.headD 0=12)
    (hLword : L=N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) :
    exitCarry L.reverse 1=0 := by
  cases Y with
  | nil => exact False.elim (hYne rfl)
  | cons y S =>
    have hS : bounded S := fun x hx => hY x (List.mem_cons_of_mem y hx)
    have hc : exitCarry S.reverse 1≤1 :=
      exit_bound S.reverse 1 (by decide)
        (fun x hx => hS x (List.mem_reverse.mp hx))
    let z := y%10+(y+exitCarry S.reverse 1)%10
    let T := N152CarrySeparation.NeutralRunInverse.aligned S (y/10) 1
    have hshape : L=z::T := by
      simpa only [aligned_cons,Nat.add_zero,z,T] using hLword
    have hz : z≤5 := eleven_twelve_aligned_head_upper y
      (exitCarry S.reverse 1)
      (by simpa only [List.headD_cons] using hYhead) hc
    have hT : bounded T := fun x hx =>
      hL x (by rw [hshape]; exact List.mem_cons_of_mem z hx)
    have ht : exitCarry T.reverse 1≤1 :=
      exit_bound T.reverse 1 (by decide)
        (fun x hx => hT x (List.mem_reverse.mp hx))
    rw [hshape,List.reverse_cons,exit_append]
    change (z+exitCarry T.reverse 1)/10=0
    exact Nat.div_eq_of_lt (by omega)

/-- The three complete residuals are retained. The contradiction is the
same phase22 head6 versus the forced reflected-one outlet zero. -/
theorem phase18_twenty_two_zero_impossible
    (V N K Y L Z : List Nat)
    (hV : bounded V) (hN : bounded N) (hK : bounded K)
    (hY : bounded Y) (hL : bounded L)
    (hVr : exitCarry V.reverse 0=1)
    (hNr : exitCarry N.reverse 0=1)
    (hYr : exitCarry Y.reverse 1=1)
    (hKword : K=N152CarrySeparation.NeutralRunInverse.aligned N 0 0)
    (hLword : L=N152CarrySeparation.NeutralRunInverse.aligned Y 0 1)
    (h18 : phase18NineTail V=(0::N)++[4])
    (h20 : phase20SevenTail (2::K)=(9::Y)++[16])
    (h22 : phase22FifteenTail (9::L)=Z)
    (hZ6 : Z.headD 0=6) : False := by
  obtain ⟨H,hVword,hH,h18cut,hNhead⟩ :=
    phase18_zero_second_sources V N hV hVr hNr h18
  obtain ⟨hKne,hKheads⟩ :=
    aligned_zero_reverse_one_head_set N K hN hNr hNhead hKword
  obtain ⟨h20cut,hYne,hYheads⟩ :=
    phase20_two_low_head_sources K Y hK hY hKne hKheads hYr h20
  have hLr := aligned_eleven_twelve_reverse_zero Y L hY hL hYne hYheads hLword
  have hh := congrArg (fun A : List Nat => A.headD 0) h22
  have hbad : (5:Nat)=6 := by
    simpa only [phase22FifteenTail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,hLr,hZ6,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,Nat.zero_add] using hh
  exact (by decide : (5:Nat)≠6) hbad

private theorem zero_following_state
    (c w s h v p : Nat)
    (hstate : LowThirteenSevenFollowingState 0 c w s h v p) :
    c=1 ∧ w=2 ∧ s=9 ∧ h=1 ∧ v=9 ∧ p=6 := by
  rcases hstate with hlo|hhi
  · rcases hlo with ⟨_,hc,hw,hs,hh,hv,hp⟩|⟨hz,_⟩|⟨hz,_⟩
    · exact ⟨hc,hw,hs,hh,hv,hp⟩
    · omega
    · omega
  · simp only [TwelveOneLaterSecondState,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hhi
    rcases hhi with ⟨hz,_⟩|⟨hz,_⟩|⟨hz,_⟩|⟨hz,_⟩|
      ⟨hz,_⟩|⟨hz,_⟩|⟨hz,_⟩ <;> omega

theorem low_thirteen_seven_following_second_ne_zero
    (U A W B D Z : List Nat)
    (hSources : ThirteenSevenFollowingSources U A W B D Z) :
    A.tail.headD 0≠0 := by
  intro hZero
  obtain ⟨V,N,K,Y,L,a,w,s,v,hUword,hAword,hWword,hBword,hDword,
    hV,hN,hK,hY,hL,hVne,hVr,hAr,hBr,hKword,hLword,hCalign,hTalign,
    h18,h20,h22,hc,hk,hh,hd,ha,hw,hs,hv,hzero,hwform,hsform,
    hcarry,hvform,hpform,hstate⟩ := hSources
  have ha0 : a=0 := by
    simpa only [hAword,List.tail_cons,List.headD_cons] using hZero
  subst a
  obtain ⟨hNr,hw2,hs9,hYr,hv9,hZ6⟩ := zero_following_state
    (exitCarry N.reverse 0) w s (exitCarry Y.reverse 1) v (Z.headD 0) hstate
  subst w
  subst s
  subst v
  exact phase18_twenty_two_zero_impossible V N K Y L Z
    hV hN hK hY hL hVr hNr hYr
    (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hKword)
    (by simpa only [Nat.reduceDiv] using hLword)
    h18 h20 h22 hZ6

abbrev PhaseEighteenTwentyTwoLowNonzeroTrace
    (Q : Nat → List Nat) (Z : List Nat) : Prop :=
  PhaseEighteenTwentyTwoLowFollowingTrace Q Z ∧ (Q 19).tail.headD 0≠0

theorem phase18_phase22_actual_low_nonzero
    (Q : Nat → List Nat) (Z : List Nat)
    (hFollowing : PhaseEighteenTwentyTwoLowFollowingTrace Q Z) :
    PhaseEighteenTwentyTwoLowNonzeroTrace Q Z :=
  ⟨hFollowing,low_thirteen_seven_following_second_ne_zero
    (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) hFollowing.2⟩

theorem returning_phase18_phase22_actual_low_nonzero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (Z : List Nat)
    (hLow : PhaseTwentyTwoTwentyFourLowTrace Q Z) :
    PhaseEighteenTwentyTwoLowNonzeroTrace Q Z :=
  phase18_phase22_actual_low_nonzero Q Z
    (returning_phase18_phase22_actual_low_following Q h Z hLow)

#print axioms phase18_nine_ten_complete_factor
#print axioms phase18_zero_second_sources
#print axioms aligned_zero_reverse_one_head_set
#print axioms phase20_two_complete_factor
#print axioms phase20_two_low_head_sources
#print axioms aligned_eleven_twelve_reverse_zero
#print axioms phase18_twenty_two_zero_impossible
#print axioms low_thirteen_seven_following_second_ne_zero
#print axioms phase18_phase22_actual_low_nonzero
#print axioms returning_phase18_phase22_actual_low_nonzero

end UniformCapLeftTailDynamics.PhaseEighteenTwentyTwoLowZeroExclusion
