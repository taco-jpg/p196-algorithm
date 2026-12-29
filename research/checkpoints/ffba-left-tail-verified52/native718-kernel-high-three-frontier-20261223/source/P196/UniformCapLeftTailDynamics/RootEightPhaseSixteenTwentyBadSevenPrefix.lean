import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Symbolic exclusion from the same complete phase16, phase18, and
phase20 maps. All carry steps are local normal-cell equations or reuse
the accepted terminal16 bounds and deficit obstruction.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixteenTwentyBadSevenPrefix

theorem phase16_phase18_thirteen_one_eight_seven_impossible
    (E R : List Nat)
    (hE : bounded E)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hHead : E.headD 0=4 ∨ E.headD 0=9)
    (h16 : Terminal16State (E++[13]) 3)
    (h18 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
        (13::1::8::7::R)++[4]) : False := by
  obtain ⟨e,D,hEword⟩ : ∃ e D, E=e::D := by
    cases E with
    | nil =>
      have hf : (0:Nat)=4 ∨ (0:Nat)=9 := hHead
      omega
    | cons e D => exact ⟨e,D,rfl⟩
  have he : e=4 ∨ e=9 := by
    simpa only [hEword,List.headD_cons] using hHead
  have heBound : e≤18 := hE e (by rw [hEword]; exact List.mem_cons_self)
  have hD : bounded D := fun x hx => hE x
    (by rw [hEword]; exact List.mem_cons_of_mem e hx)
  let l := (e+1)/10
  have hl : l≤1 := by dsimp [l]; omega
  let d := exitCarry D.reverse 1
  have hd : d≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  let g := (e+1)%10+(e+d)%10
  let M := N152CarrySeparation.NeutralRunInverse.aligned D l 1
  have hWord :
      N152CarrySeparation.NeutralRunInverse.aligned E 1 1=g::M := by
    simp only [hEword,N152CarrySeparation.NeutralRunInverse.aligned_cons,g,M,l,d]
  have hg : g≤18 := hImage g (by rw [hWord]; exact List.mem_cons_self)
  have hM : bounded M := fun x hx => hImage x
    (by rw [hWord]; exact List.mem_cons_of_mem g hx)
  let q := exitCarry M.reverse 0
  have hq : q≤1 := exit_bound M.reverse 0 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
  have hMap :
      (g%10+(3+(g+q)/10))::paddedScan M (g/10) 0 ((g+q)%10) 2=
        13::((1::8::7::R)++[4]) := by
    simpa only [hWord,padded_scan_cons,List.reverse_cons,exit_append,
      exitCarry,List.cons_append,Nat.add_zero,q] using h18
  have hgdef : g=(e+1)%10+(e+d)%10 := rfl
  have hFirst := (List.cons.inj hMap).1
  have hg9 : g=9 := by omega
  have hd0 : d=0 := by omega
  have hq1 : q=1 := by omega
  have hCutD : paddedScan M 0 0 0 2=(1::8::7::R)++[4] := by
    simpa only [hg9,hq1,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using (List.cons.inj hMap).2
  have hDne : D≠[] := by
    intro hn
    have hh := congrArg List.length hCutD
    rw [padded_scan_length] at hh
    dsimp [M] at hh
    rw [PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hh
    simp only [hn,List.length_nil,List.length_cons,List.length_append] at hh
    omega
  obtain ⟨f,F,hDword⟩ : ∃ f F, D=f::F := by
    cases D with
    | nil => exact False.elim (hDne rfl)
    | cons f F => exact ⟨f,F,rfl⟩
  have hf : f≤18 := hD f (by rw [hDword]; exact List.mem_cons_self)
  have hF : bounded F := fun x hx => hD x
    (by rw [hDword]; exact List.mem_cons_of_mem f hx)
  let s := exitCarry F.reverse 1
  have hs : s≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  let a := (f+l)%10+(f+s)%10
  let N := N152CarrySeparation.NeutralRunInverse.aligned F ((f+l)/10) 1
  have hMword : M=a::N := by
    simp only [M,hDword,N152CarrySeparation.NeutralRunInverse.aligned_cons,a,N,s]
  have ha : a≤18 := hM a (by rw [hMword]; exact List.mem_cons_self)
  have hN : bounded N := fun x hx => hM x
    (by rw [hMword]; exact List.mem_cons_of_mem a hx)
  let u := exitCarry N.reverse 0
  have hu : u≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hDreverse : (f+s)/10=0 := by
    simpa only [d,hDword,List.reverse_cons,exit_append,exitCarry,s] using hd0
  have hMreverse : (a+u)/10=1 := by
    simpa only [q,hMword,List.reverse_cons,exit_append,exitCarry,u] using hq1
  have hMapF :
      (a%10)::paddedScan N (a/10) 0 ((a+u)%10) 2=(1::8::7::R)++[4] := by
    simpa only [hMword,padded_scan_cons,Nat.add_zero] using hCutD
  have hSecond : a%10=1 := (List.cons.inj hMapF).1
  have hadef : a=(f+l)%10+(f+s)%10 := rfl
  have ha11 : a=11 := by omega
  have hf5 : f=5 := by omega
  have hsl : s+l=1 := by omega
  have hforward : (f+l)/10=0 := by omega
  have hNword : N=N152CarrySeparation.NeutralRunInverse.aligned F 0 1 := by
    dsimp [N]
    rw [hforward]
  have hmod : (a+u)%10=1+u := by omega
  have hdiv : a/10=1 := by omega
  have hCutF :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned F 0 1) 1 0
        (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned F 0 1).reverse 0) 2=
        (8::7::R)++[4] := by
    have ht := (List.cons.inj hMapF).2
    rw [hdiv,hmod] at ht
    simpa only [u,hNword] using ht
  have hFstate : AlignedPaddedState F ((8::7::R)++[4]) 0 1 0 2 2 s :=
    { source_bounded := hF
      image_bounded := by simpa only [hNword] using hN
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := rfl
      source_reverse_bit := hs
      scan := ⟨1,1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned F 0 1).reverse 0,
        by decide,by omega,hCutF⟩ }
  have hEshape : E=e::5::F := by rw [hEword,hDword,hf5]
  have hTermD : Terminal16State (5::(F++[13])) (e-3) := by
    apply terminal16_normal_step (5::(F++[13])) 3 e
    · simpa only [hEshape,List.cons_append] using h16
    · omega
    · omega
  rcases he with he4|he9
  · have hl0 : l=0 := by dsimp [l]; omega
    have hs1 : s=1 := by omega
    have hTermF : Terminal16State (F++[13]) 4 := by
      apply terminal16_normal_step (F++[13]) 1 5
      · simpa only [he4,Nat.reduceSub] using hTermD
      · decide
      · decide
    have hFstate1 : AlignedPaddedState F ((8::7::R)++[4]) 0 1 0 2 2 1 := by
      simpa only [hs1] using hFstate
    obtain ⟨x,G,sG,k,hFword,hx,hsG,hk,heq,hGstate⟩ :=
      aligned_padded_normal_step F ((7::R)++[4]) 0 1 0 2 2 1 6
        (by simpa only [List.cons_append] using hFstate1)
        (by simp) (by decide) (by decide)
    have hUpper := (terminal16_head_bounds (F++[13]) 4 hTermF).2
    have hx14 : x≤14 := by
      simpa only [hFword,List.cons_append,List.headD_cons] using hUpper
    have hx13 : x=13 := by omega
    have hsG0 : sG=0 := by omega
    have hTermG : Terminal16State (G++[13]) 9 := by
      apply terminal16_normal_step (G++[13]) 4 13
      · simpa only [hFword,hx13,List.cons_append] using hTermF
      · decide
      · decide
    have hGstate0 : AlignedPaddedState G ((7::R)++[4]) 1 1 0 6 2 0 := by
      simpa only [hsG0] using hGstate
    obtain ⟨y,H,sH,kH,hGword,hy,hsH,hkH,heqH,_⟩ :=
      aligned_padded_normal_step G (R++[4]) 1 1 0 6 2 0 1
        (by simpa only [List.cons_append] using hGstate0)
        (by simp) (by decide) (by decide)
    have hLower := (terminal16_head_bounds (G++[13]) 9 hTermG).1
    have hy8 : 8≤y := by
      have hh : 9≤y+1 := by
        simpa only [hGword,List.cons_append,List.headD_cons] using hLower
      omega
    omega
  · have hl1 : l=1 := by dsimp [l]; omega
    have hs0 : s=0 := by omega
    have hFr : exitCarry (F++[13]).reverse 1=0 := by
      have hBase : exitCarry F.reverse 1=0 := by simpa only [s] using hs0
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hBase
    exact terminal16_deficit_reverse_zero_impossible (F++[13]) 6
      (by decide) (by simpa only [he9,Nat.reduceSub] using hTermD) hFr

structure Bad21Cells (S : List Nat) (a : Nat) where
  tail : List Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  x4 : Nat
  x5 : Nat
  x6 : Nat
  x7 : Nat
  r2 : Nat
  r3 : Nat
  r4 : Nat
  r5 : Nat
  r6 : Nat
  r7 : Nat
  r8 : Nat
  k1 : Nat
  k2 : Nat
  k3 : Nat
  k4 : Nat
  k5 : Nat
  k6 : Nat
  k7 : Nat
  word : S=13::x1::x2::x3::x4::x5::x6::x7::tail
  tail_bounded : bounded tail
  tail_reverse : exitCarry tail.reverse 0=r8
  source_bounds : x1≤18 ∧ x2≤18 ∧ x3≤18 ∧ x4≤18 ∧ x5≤18 ∧ x6≤18 ∧ x7≤18
  reverse_bits : r2≤1 ∧ r3≤1 ∧ r4≤1 ∧ r5≤1 ∧ r6≤1 ∧ r7≤1 ∧ r8≤1
  image_bits : k1≤1 ∧ k2≤1 ∧ k3≤1 ∧ k4≤1 ∧ k5≤1 ∧ k6≤1 ∧ k7≤1
  eq1 : 2*x1+1+r2=3+9*k1
  eq2 : 2*x2+r3=7+9*k2+20*r2
  eq3 : 2*x3+r2+r4=5+9*k3+20*r3
  eq4 : 2*x4+r3+r5=2+9*k4+20*r4
  eq5 : 2*x5+r4+r6=5+9*k5+20*r5
  eq6 : 2*x6+r5+r7=2+9*k6+20*r6
  eq7 : 2*x7+r6+r8=(a-2)+9*k7+20*r7

theorem phase20_bad21_cells
    (S U : List Nat) (a : Nat) (ha : a=9 ∨ a=10)
    (hHead : S.headD 0=13)
    (hstate : AlignedPaddedState S
      ((7::10::10::12::7::7::7::a::U)++[16]) 1 0 0 0 8 1) :
    Nonempty (Bad21Cells S a) := by
  obtain ⟨x0,S1,r1,k0,h0,hx0,hr1,hk0,e0,s1⟩ :=
    aligned_padded_normal_step S ((10::10::12::7::7::7::a::U)++[16])
      1 0 0 0 8 1 7
      (by simpa only [List.cons_append] using hstate)
      (by simp) (by decide) (by decide)
  have hx013 : x0=13 := by simpa only [h0,List.headD_cons] using hHead
  have hr10 : r1=0 := by omega
  subst x0
  subst r1
  obtain ⟨x1,S2,r2,k1,h1,hx1,hr2,hk1,e1,s2⟩ :=
    aligned_padded_normal_step S1 ((10::12::7::7::7::a::U)++[16])
      1 0 0 7 8 0 3
      (by simpa only [List.cons_append] using s1)
      (by simp) (by decide) (by decide)
  obtain ⟨x2,S3,r3,k2,h2,hx2,hr3,hk2,e2,s3⟩ :=
    aligned_padded_normal_step S2 ((12::7::7::7::a::U)++[16])
      0 0 0 3 8 r2 7
      (by simpa only [List.cons_append] using s2)
      (by simp) (by decide) (by decide)
  obtain ⟨x3,S4,r4,k3,h3,hx3,hr4,hk3,e3,s4⟩ :=
    aligned_padded_normal_step S3 ((7::7::7::a::U)++[16])
      r2 0 0 7 8 r3 5
      (by simpa only [List.cons_append] using s3)
      (by simp) (by decide) (by decide)
  obtain ⟨x4,S5,r5,k4,h4,hx4,hr5,hk4,e4,s5⟩ :=
    aligned_padded_normal_step S4 ((7::7::a::U)++[16])
      r3 0 0 5 8 r4 2
      (by simpa only [List.cons_append] using s4)
      (by simp) (by decide) (by decide)
  obtain ⟨x5,S6,r6,k5,h5,hx5,hr6,hk5,e5,s6⟩ :=
    aligned_padded_normal_step S5 ((7::a::U)++[16])
      r4 0 0 2 8 r5 5
      (by simpa only [List.cons_append] using s5)
      (by simp) (by decide) (by decide)
  obtain ⟨x6,S7,r7,k6,h6,hx6,hr7,hk6,e6,s7⟩ :=
    aligned_padded_normal_step S6 ((a::U)++[16])
      r5 0 0 5 8 r6 2
      (by simpa only [List.cons_append] using s6)
      (by simp) (by decide) (by decide)
  have ha2 : 2+(a-2)=a := by omega
  obtain ⟨x7,T,r8,k7,h7,hx7,hr8,hk7,e7,s8⟩ :=
    aligned_padded_normal_step S7 (U++[16])
      r6 0 0 2 8 r7 (a-2)
      (by simpa only [ha2,List.cons_append] using s7)
      (by simp) (by omega) (by omega)
  refine ⟨
    { tail := T
      x1 := x1
      x2 := x2
      x3 := x3
      x4 := x4
      x5 := x5
      x6 := x6
      x7 := x7
      r2 := r2
      r3 := r3
      r4 := r4
      r5 := r5
      r6 := r6
      r7 := r7
      r8 := r8
      k1 := k1
      k2 := k2
      k3 := k3
      k4 := k4
      k5 := k5
      k6 := k6
      k7 := k7
      word := by rw [h0,h1,h2,h3,h4,h5,h6,h7]
      tail_bounded := s8.source_bounded
      tail_reverse := s8.source_reverse
      source_bounds := ⟨hx1,hx2,hx3,hx4,hx5,hx6,hx7⟩
      reverse_bits := ⟨hr2,hr3,hr4,hr5,hr6,hr7,hr8⟩
      image_bits := ⟨hk1,hk2,hk3,hk4,hk5,hk6,hk7⟩
      eq1 := by simpa only [Nat.mul_zero,Nat.add_zero] using e1
      eq2 := by simpa only [Nat.add_zero] using e2
      eq3 := e3
      eq4 := e4
      eq5 := e5
      eq6 := e6
      eq7 := e7 }⟩

private theorem terminal16_cons_bounds
    (x b : Nat) (U : List Nat) (h : Terminal16State (x::U) b) :
    b≤x+1 ∧ x≤b+10 := by
  simpa only [List.cons_append,List.headD_cons] using
    terminal16_head_bounds (x::U) b h

theorem bad21_cells_terminal_impossible
    (S : List Nat) (a : Nat) (ha : a=9 ∨ a=10)
    (d : Bad21Cells S a)
    (h18 : Terminal16State (S++[4,10]) 3)
    (hEarlier : ∀ R, S=13::1::8::7::R → False) : False := by
  rcases d with
    ⟨T,x1,x2,x3,x4,x5,x6,x7,r2,r3,r4,r5,r6,r7,r8,k1,k2,k3,k4,k5,k6,k7,
      hword,hT,hTr,hxs,hrs,hks,e1,e2,e3,e4,e5,e6,e7⟩
  rcases hxs with ⟨hx1,hx2,hx3,hx4,hx5,hx6,hx7⟩
  rcases hrs with ⟨hr2,hr3,hr4,hr5,hr6,hr7,hr8⟩
  rcases hks with ⟨hk1,hk2,hk3,hk4,hk5,hk6,hk7⟩
  let V := T++[4,10]
  have st : Terminal16State (13::x1::x2::x3::x4::x5::x6::x7::V) 3 := by
    simpa only [hword,List.cons_append,V] using h18
  have first : (x1=1 ∧ r2=0) ∨ (x1=5 ∧ r2=1) := by omega
  rcases first with ⟨hx1v,hr2v⟩|⟨hx1v,hr2v⟩
  · subst x1
    subst r2
    have st2 : Terminal16State (x2::x3::x4::x5::x6::x7::V) 2 :=
      terminal16_excess_low_step (x2::x3::x4::x5::x6::x7::V) 3 1
        (by decide) (by decide) st
    have second : (x2=3 ∧ r3=1) ∨ (x2=8 ∧ r3=0) := by omega
    rcases second with ⟨hx2v,hr3v⟩|⟨hx2v,hr3v⟩
    · subst x2
      subst r3
      have st3 : Terminal16State (x3::x4::x5::x6::x7::V) 1 :=
        terminal16_normal_step (x3::x4::x5::x6::x7::V) 2 3 st2
          (by decide) (by decide)
      have bounds := terminal16_cons_bounds x3 1 (x4::x5::x6::x7::V) st3
      omega
    · subst x2
      subst r3
      have st3 : Terminal16State (x3::x4::x5::x6::x7::V) 6 :=
        terminal16_normal_step (x3::x4::x5::x6::x7::V) 2 8 st2
          (by decide) (by decide)
      have bounds := terminal16_cons_bounds x3 6 (x4::x5::x6::x7::V) st3
      have hx3v : x3=7 := by omega
      apply hEarlier (x4::x5::x6::x7::T)
      simpa only [hx3v] using hword
  · subst x1
    subst r2
    have st2 : Terminal16State (x2::x3::x4::x5::x6::x7::V) 6 :=
      terminal16_excess_low_step (x2::x3::x4::x5::x6::x7::V) 3 5
        (by decide) (by decide) st
    have bounds2 := terminal16_cons_bounds x2 6 (x3::x4::x5::x6::x7::V) st2
    have hx2v : x2=13 := by omega
    have hr3v : r3=1 := by omega
    subst x2
    subst r3
    have st3 : Terminal16State (x3::x4::x5::x6::x7::V) 7 :=
      terminal16_normal_step (x3::x4::x5::x6::x7::V) 6 13 st2
        (by decide) (by decide)
    have third : (x3=12 ∧ r4=0) ∨ (x3=16 ∧ r4=1) := by omega
    rcases third with ⟨hx3v,hr4v⟩|⟨hx3v,hr4v⟩
    · subst x3
      subst r4
      have st4 : Terminal16State (x4::x5::x6::x7::V) 5 :=
        terminal16_normal_step (x4::x5::x6::x7::V) 7 12 st3
          (by decide) (by decide)
      have bounds4 := terminal16_cons_bounds x4 5 (x5::x6::x7::V) st4
      have hx4v : x4=5 := by omega
      have hr5v : r5=0 := by omega
      subst x4
      subst r5
      have st5 : Terminal16State (x5::x6::x7::V) 0 :=
        terminal16_normal_step (x5::x6::x7::V) 5 5 st4
          (by decide) (by decide)
      have fifth : (x5=2 ∧ r6=1) ∨ (x5=7 ∧ r6=0) := by omega
      rcases fifth with ⟨hx5v,hr6v⟩|⟨hx5v,hr6v⟩
      · subst x5
        subst r6
        have st6 : Terminal16State (x6::x7::V) 2 :=
          terminal16_normal_step (x6::x7::V) 0 2 st5
            (by decide) (by decide)
        have bounds6 := terminal16_cons_bounds x6 2 (x7::V) st6
        have hx6v : x6=11 := by omega
        have hr7v : r7=0 := by omega
        subst x6
        subst r7
        have st7 : Terminal16State (x7::V) 9 :=
          terminal16_normal_step (x7::V) 2 11 st6
            (by decide) (by decide)
        have bounds7 := terminal16_cons_bounds x7 9 V st7
        have hx7v : x7=8 := by omega
        have hr8v : r8=0 := by omega
        have hVr : exitCarry V.reverse 1=0 := by
          have hT0 : exitCarry T.reverse 0=0 := by omega
          simpa only [V,List.reverse_append,List.reverse_cons,List.reverse_nil,
            List.nil_append,List.cons_append,exit_append,exitCarry,
            Nat.reduceAdd,Nat.reduceDiv] using hT0
        exact terminal16_deficit_reverse_zero_impossible V 9 (by decide)
          (by simpa only [hx7v] using st7) hVr
      · subst x5
        subst r6
        have st6 : Terminal16State (x6::x7::V) 7 :=
          terminal16_normal_step (x6::x7::V) 0 7 st5
            (by decide) (by decide)
        have bounds6 := terminal16_cons_bounds x6 7 (x7::V) st6
        omega
    · subst x3
      subst r4
      have st4 : Terminal16State (x4::x5::x6::x7::V) 9 :=
        terminal16_normal_step (x4::x5::x6::x7::V) 7 16 st3
          (by decide) (by decide)
      have fourth : (x4=10 ∧ r5=1) ∨ (x4=15 ∧ r5=0) := by omega
      rcases fourth with ⟨hx4v,hr5v⟩|⟨hx4v,hr5v⟩
      · subst x4
        subst r5
        have st5 : Terminal16State (x5::x6::x7::V) 1 :=
          terminal16_normal_step (x5::x6::x7::V) 9 10 st4
            (by decide) (by decide)
        have bounds5 := terminal16_cons_bounds x5 1 (x6::x7::V) st5
        omega
      · subst x4
        subst r5
        have st5 : Terminal16State (x5::x6::x7::V) 6 :=
          terminal16_normal_step (x5::x6::x7::V) 9 15 st4
            (by decide) (by decide)
        have bounds5 := terminal16_cons_bounds x5 6 (x6::x7::V) st5
        have hx5v : x5=6 := by omega
        have hr6v : r6=1 := by omega
        subst x5
        subst r6
        have st6 : Terminal16State (x6::x7::V) 0 :=
          terminal16_normal_step (x6::x7::V) 6 6 st5
            (by decide) (by decide)
        have bounds6 := terminal16_cons_bounds x6 0 (x7::V) st6
        omega

theorem complete_phase16_phase18_phase20_bad21_impossible
    (B E S U : List Nat) (a : Nat) (ha : a=9 ∨ a=10)
    (hBimage : bounded (N152CarrySeparation.NeutralRunInverse.aligned B 1 1))
    (hE : bounded E)
    (hEimage : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hS : bounded S)
    (hSimage : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hEhead : E.headD 0=4 ∨ E.headD 0=9)
    (hShead : S.headD 0=13) (hSr : exitCarry S.reverse 0=1)
    (h16 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=E)
    (h18 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
        S++[4])
    (h20 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
        (0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
        (7::10::10::12::7::7::7::a::U)++[16]) : False := by
  have state16 : Terminal16State (E++[13]) 3 := by
    simpa only [Nat.reduceAdd] using
      padded_terminal16_state
        (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) E 0 1
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1)
        4 3 hBimage (by decide) (by decide) (by decide) (by omega) h16.symm
  have state18 : Terminal16State (S++[4,10]) 3 := by
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using
      padded_terminal16_state
        (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) (S++[4]) 0 0
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0)
        2 3 hEimage (by decide) (by decide) (by decide) (by omega) h18.symm
  have state20 : AlignedPaddedState S
      ((7::10::10::12::7::7::7::a::U)++[16]) 1 0 0 0 8 1 :=
    { source_bounded := hS
      image_bounded := hSimage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hSr
      source_reverse_bit := by decide
      scan := ⟨0,0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0,
        by decide,by omega,h20⟩ }
  obtain ⟨cells⟩ := phase20_bad21_cells S U a ha hShead state20
  apply bad21_cells_terminal_impossible S a ha cells state18
  intro R hword
  apply phase16_phase18_thirteen_one_eight_seven_impossible E R hE hEimage hEhead state16
  simpa only [hword,List.cons_append] using h18

theorem complete_phase16_phase18_phase20_bad21_take_impossible
    (B E S A : List Nat) (a : Nat) (ha : a=9 ∨ a=10)
    (hBimage : bounded (N152CarrySeparation.NeutralRunInverse.aligned B 1 1))
    (hE : bounded E)
    (hEimage : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hS : bounded S)
    (hSimage : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hEhead : E.headD 0=4 ∨ E.headD 0=9)
    (hShead : S.headD 0=13) (hSr : exitCarry S.reverse 0=1)
    (h16 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=E)
    (h18 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
        S++[4])
    (h20 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
        (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
        A++[16]) :
    A.take 8≠[7,10,10,12,7,7,7,a] := by
  intro hprefix
  have hword : A=[7,10,10,12,7,7,7,a]++A.drop 8 := by
    have hh := (List.take_append_drop 8 A).symm
    rw [hprefix] at hh
    exact hh
  apply complete_phase16_phase18_phase20_bad21_impossible
    B E S (A.drop 8) a ha hBimage hE hEimage hS hSimage
    hEhead hShead hSr h16 h18
  simpa only [Nat.zero_add,hword,List.cons_append,List.nil_append] using h20

#print axioms phase16_phase18_thirteen_one_eight_seven_impossible
#print axioms phase20_bad21_cells
#print axioms terminal16_cons_bounds
#print axioms bad21_cells_terminal_impossible
#print axioms complete_phase16_phase18_phase20_bad21_impossible
#print axioms complete_phase16_phase18_phase20_bad21_take_impossible
end PhaseSixteenTwentyBadSevenPrefix
end UniformCapLeftTailDynamics
