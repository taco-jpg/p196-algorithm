import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOneBackwardEighteen

/-! The complete phase16/18/20/22/24/26/28/30 cuts on the same words.
The finite tables are necessary-prefix supersets; the final contradiction
uses the original phase16 residual, including its empty-suffix border. -/
namespace UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixObstruction
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenEighteenSmallOneSources
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFourteenThirtySmallOnePrefixTables
open PhaseFourteenThirtySmallOneBackwardPrefixes
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem thirteen_head_source (s q : Nat) (hs : s≤18) (hq : q≤1)
    (he : (s+1)%10+(3+(s+q)/10)=13) : s=18 := by
  have hss : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨
      s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨
      s=14 ∨ s=15 ∨ s=16 ∨ s=17 ∨ s=18 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  rcases hss with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hqs with rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at he ⊢
  all_goals first | decide | omega

theorem phase16_thirteen_head_upper (S J : List Nat)
    (hS : bounded S) (hmap : J=phase16ThirteenTail S) : J.headD 0≤13 := by
  change J=paddedScan S 1 1 (3+exitCarry S.reverse 1) 4 at hmap
  have hr : exitCarry S.reverse 1≤1 :=
    exit_bound S.reverse 1 (by decide)
      (fun x hx => hS x (List.mem_reverse.mp hx))
  cases S with
  | nil =>
    change J=[9] at hmap
    rw [hmap] <;> decide
  | cons s K =>
    have he : J.headD 0=(s+1)%10+(3+exitCarry (s::K).reverse 1) := by
      rw [hmap,padded_scan_cons] <;> rfl
    have hm := Nat.mod_lt (s+1) (by decide : 0<10)
    omega

theorem phase16_thirteen_following_lower (S J : List Nat)
    (hS : bounded S) (hmap : J=phase16ThirteenTail S)
    (hj : J.headD 0=13) : 8≤J.tail.headD 0 := by
  change J=paddedScan S 1 1 (3+exitCarry S.reverse 1) 4 at hmap
  cases S with
  | nil =>
    change J=[9] at hmap
    have hbad : (9:Nat)=13 := by simpa only [hmap,List.headD_cons] using hj
    omega
  | cons s K =>
    have hs : s≤18 := hS s List.mem_cons_self
    have hK : bounded K := fun x hx => hS x (List.mem_cons_of_mem s hx)
    have hq : exitCarry K.reverse 1≤1 :=
      exit_bound K.reverse 1 (by decide)
        (fun x hx => hK x (List.mem_reverse.mp hx))
    have hr : exitCarry (s::K).reverse 1=(s+exitCarry K.reverse 1)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
    have he : (s+1)%10+(3+(s+exitCarry K.reverse 1)/10)=13 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      simp only [padded_scan_cons,List.headD_cons,hr] at hh
      exact hh.symm.trans hj
    have hs18 := thirteen_head_source s (exitCarry K.reverse 1) hs hq he
    subst s
    have hpad : (18+exitCarry K.reverse 1)%10=8+exitCarry K.reverse 1 := by omega
    have ht : J.tail=paddedScan K 1 1 ((18+exitCarry K.reverse 1)%10) 4 := by
      have hh := congrArg List.tail hmap
      simpa only [padded_scan_cons,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv] using hh
    cases K with
    | nil =>
      rw [ht]
      change 8≤14
      decide
    | cons k A =>
      have hh : J.tail.headD 0=
          (k+1)%10+(8+exitCarry (k::A).reverse 1) := by
        rw [ht,padded_scan_cons,hpad] <;> rfl
      omega

theorem phase16_rejects_last_prefix (S J : List Nat)
    (hS : bounded S) (hmap : J=phase16ThirteenTail S)
    (h : lastPrefixAllowed ((4::5::J).take 9)=true) : False := by
  have hu := phase16_thirteen_head_upper S J hS hmap
  cases J with
  | nil => change false=true at h; cases h
  | cons j T =>
    cases T with
    | nil => change false=true at h; cases h
    | cons d U =>
      have hs : j=17 ∨ (j=13 ∧ d≤5) := by
        simpa only [List.take_succ_cons,lastPrefixAllowed,decide_eq_true_eq] using h
      change j≤13 at hu
      rcases hs with h17 | ⟨h13,hd⟩
      · omega
      · have hl := phase16_thirteen_following_lower S (j::d::U) hS hmap h13
        change 8≤d at hl
        omega

theorem padded_append_length
    (X G Y : List Nat) (l h i j p t c : Nat)
    (hG : G=N152CarrySeparation.NeutralRunInverse.aligned X l h)
    (hmap : paddedScan G i j p t=Y++[c]) : X.length=Y.length := by
  have hg : G.length=X.length :=
    (congrArg List.length hG).trans (aligned_length X l h)
  have hm := congrArg List.length hmap
  simp only [padded_scan_length,List.length_append,List.length_cons,
    List.length_nil,Nat.reduceAdd] at hm
  omega

theorem padded_cons_length
    (X G Y : List Nat) (l h i j p t c : Nat)
    (hG : G=N152CarrySeparation.NeutralRunInverse.aligned X l h)
    (hmap : paddedScan G i j p t=c::Y) : X.length=Y.length := by
  have hg : G.length=X.length :=
    (congrArg List.length hG).trans (aligned_length X l h)
  have hm := congrArg List.length hmap
  simp only [padded_scan_length,List.length_cons] at hm
  omega

theorem cut_padded_prefix (F prefix Y Z : List Nat) (n : Nat)
    (h : F=prefix++(Y++Z)) :
    F=(prefix++Y.take n)++(Y.drop n++Z) := by
  calc
    F=prefix++(Y++Z) := h
    _=prefix++((Y.take n++Y.drop n)++Z) :=
      congrArg (fun W : List Nat => prefix++(W++Z)) (List.take_append_drop n Y).symm
    _=(prefix++Y.take n)++(Y.drop n++Z) := by
      simp only [List.append_assoc]

theorem certify_actual_prefix
    (cfg : PrefixConfig) (input out : DigitTrie) (n : Nat)
    (X G Y Z : List Nat) (h j t : Nat)
    (hX : bounded X) (hG : bounded G)
    (hl : cfg.sourceInlet≤1) (hh : h≤1)
    (hi : cfg.residualInlet≤1) (hj : j≤1)
    (hlenX : cfg.prepend.length+n≤X.length) (hlenY : n≤Y.length)
    (hword : G=N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h)
    (hseed : ∃ seed, seed∈cfg.seeds ∧ ∃ R, X=seed++R)
    (hsource : exitCarry X.reverse h=cfg.sourceReverse)
    (hport : exitCarry G.reverse j∈cfg.reflectedPorts)
    (hmap : paddedScan G cfg.residualInlet j
      (prefixPad cfg (exitCarry G.reverse j)) t=cfg.prepend++(Y++Z))
    (hcheck : inverseCheck cfg (trieWords n input) out=true)
    (htarget : trieContains (Y.take n) input=true) :
    trieContains (X.take (cfg.prepend.length+n)) out=true := by
  have htlen : (Y.take n).length=n := by
    simp only [List.length_take,Nat.min_eq_left hlenY]
  obtain ⟨seed,hseedmem,R,hseedword⟩ := hseed
  have hbounded : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h) := by
    rw [←hword]
    exact hG
  have hport' : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h).reverse j
        ∈cfg.reflectedPorts := by
    rw [←hword]
    exact hport
  have hcut := cut_padded_prefix
    (paddedScan G cfg.residualInlet j (prefixPad cfg (exitCarry G.reverse j)) t)
    cfg.prepend Y Z n hmap
  have hlen : (cfg.prepend++Y.take n).length≤X.length := by
    simpa only [List.length_append,htlen] using hlenX
  have hp := run_prefix_cover cfg X seed (Y.take n) (Y.drop n++Z) h j t
    hX hbounded hl hh hi hj hlen ⟨R,hseedword⟩ hseedmem hsource hport'
    (by simpa only [hword] using hcut)
  have hc := checked_prefix_step cfg input out n (Y.take n)
    (X.take (cfg.prepend++Y.take n).length) hcheck htarget htlen hp
  simpa only [List.length_append,htlen] using hc

theorem head_seed (X : List Nat) (a : Nat) (hn : 1≤X.length)
    (hh : X.headD 0=a) : ∃ R, X=[a]++R := by
  cases X with
  | nil => change 1≤0 at hn; omega
  | cons x R =>
    change x=a at hh
    subst x
    exact ⟨R,rfl⟩

structure ActualBackwardChain (Q : Nat → List Nat) : Prop where
  b17 : bounded (Q 17)
  b18 : bounded (Q 18)
  b19 : bounded (Q 19)
  b20 : bounded (Q 20)
  b21 : bounded (Q 21)
  b22 : bounded (Q 22)
  b23 : bounded (Q 23)
  b24 : bounded (Q 24)
  b25 : bounded (Q 25)
  b26 : bounded (Q 26)
  b27 : bounded (Q 27)
  b28 : bounded (Q 28)
  b29 : bounded (Q 29)
  b30 : bounded (Q 30)
  a18 : Q 18=N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1
  a20 : Q 20=N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0
  a22 : Q 22=N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1
  a24 : Q 24=N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1
  a26 : Q 26=N152CarrySeparation.NeutralRunInverse.aligned (Q 25) 0 0
  a28 : Q 28=N152CarrySeparation.NeutralRunInverse.aligned (Q 27) 1 1
  a30 : Q 30=N152CarrySeparation.NeutralRunInverse.aligned (Q 29) 0 1
  m18 : paddedScan (Q 18) 0 0 4 2=Q 19++[4]
  m20 : paddedScan (Q 20) 0 0 0 8=Q 21++[16]
  m22 : paddedScan (Q 22) 0 1 5 4=10::Q 23
  m24 : paddedScan (Q 24) 0 0 (1+exitCarry (Q 24).reverse 0) 2=Q 25++[4]
  m26 : paddedScan (Q 26) 0 0 0 8=Q 27++[16]
  m28 : paddedScan (Q 28) 0 1 (7+exitCarry (Q 28).reverse 1) 4=Q 29++[10]
  m30 : paddedScan (Q 30) 1 0 5 2=6::Q 31
  s17 : exitCarry (Q 17).reverse 1=0
  s19 : exitCarry (Q 19).reverse 0=1
  s21 : exitCarry (Q 21).reverse 1=0
  s23 : exitCarry (Q 23).reverse 1=0
  s25 : exitCarry (Q 25).reverse 0=0
  s27 : exitCarry (Q 27).reverse 1=0
  s29 : exitCarry (Q 29).reverse 1=1
  r18 : exitCarry (Q 18).reverse 0=1
  r20 : exitCarry (Q 20).reverse 0=0
  r22 : exitCarry (Q 22).reverse 1=1
  r26 : exitCarry (Q 26).reverse 0=1
  r30 : exitCarry (Q 30).reverse 0=0
  origin : ∃ S J, bounded S ∧ Q 17=4::5::J ∧ J=phase16ThirteenTail S
  p19 : ∃ N, Q 19=13::1::N
  p21 : ∃ Y, Q 21=7::10::Y
  h23 : (Q 23).headD 0=6 ∨ (Q 23).headD 0=7
  h25 : (Q 25).headD 0=5 ∨ (Q 25).headD 0=7
  h27 : (Q 27).headD 0=1 ∨ (Q 27).headD 0=5
  p29 : ∃ T, Q 29=10::6::5::T
  p31 : ∃ P, Q 31=4::5::9::9::9::9::4::P ∧
    exitCarry P 0=0 ∧ exitCarry P.reverse 0=1

private theorem seven_prefix_nine (P : List Nat) (h : 2≤P.length) :
    9≤(4::5::9::9::9::9::4::P).length := by
  simp only [List.length_cons]
  omega

theorem actual_backward_chain_impossible
    (Q : Nat → List Nat) (h : ActualBackwardChain Q) : False := by
  obtain ⟨P,h31,hPf,hPr⟩ := h.p31
  have n31 : 9≤(Q 31).length := by
    rw [h31]
    exact seven_prefix_nine P (opposite_zero_exits_length P hPf hPr)
  have e29 := padded_cons_length (Q 29) (Q 30) (Q 31)
    0 1 1 0 5 2 6 h.a30 h.m30
  have n29 : 9≤(Q 29).length := e29.symm ▸ n31
  have e27 := padded_append_length (Q 27) (Q 28) (Q 29)
    1 1 0 1 (7+exitCarry (Q 28).reverse 1) 4 10 h.a28 h.m28
  have n27 : 9≤(Q 27).length := e27.symm ▸ n29
  have e25 := padded_append_length (Q 25) (Q 26) (Q 27)
    0 0 0 0 0 8 16 h.a26 h.m26
  have n25 : 9≤(Q 25).length := e25.symm ▸ n27
  have e23 := padded_append_length (Q 23) (Q 24) (Q 25)
    1 1 0 0 (1+exitCarry (Q 24).reverse 0) 2 4 h.a24 h.m24
  have n23 : 9≤(Q 23).length := e23.symm ▸ n25
  have e21 := padded_cons_length (Q 21) (Q 22) (Q 23)
    0 1 0 1 5 4 10 h.a22 h.m22
  have n21 : 9≤(Q 21).length := e21.symm ▸ n23
  have e19 := padded_append_length (Q 19) (Q 20) (Q 21)
    1 0 0 0 0 8 16 h.a20 h.m20
  have n19 : 9≤(Q 19).length := e19.symm ▸ n21
  have e17 := padded_append_length (Q 17) (Q 18) (Q 19)
    1 1 0 0 4 2 4 h.a18 h.m18
  have n17 : 9≤(Q 17).length := e17.symm ▸ n19
  have seed29 : ∃ seed, seed∈phase30Config.seeds ∧ ∃ R, Q 29=seed++R := by
    obtain ⟨T,ht⟩ := h.p29
    exact ⟨[10,6,5],by decide,T,ht⟩
  have seed27 : ∃ seed, seed∈phase28Config.seeds ∧ ∃ R, Q 27=seed++R := by
    rcases h.h27 with hh | hh
    · exact ⟨[1],by decide,head_seed (Q 27) 1 (Nat.le_trans (by decide) n27) hh⟩
    · exact ⟨[5],by decide,head_seed (Q 27) 5 (Nat.le_trans (by decide) n27) hh⟩
  have seed25 : ∃ seed, seed∈phase26Config.seeds ∧ ∃ R, Q 25=seed++R := by
    rcases h.h25 with hh | hh
    · exact ⟨[5],by decide,head_seed (Q 25) 5 (Nat.le_trans (by decide) n25) hh⟩
    · exact ⟨[7],by decide,head_seed (Q 25) 7 (Nat.le_trans (by decide) n25) hh⟩
  have seed23 : ∃ seed, seed∈phase24Config.seeds ∧ ∃ R, Q 23=seed++R := by
    rcases h.h23 with hh | hh
    · exact ⟨[6],by decide,head_seed (Q 23) 6 (Nat.le_trans (by decide) n23) hh⟩
    · exact ⟨[7],by decide,head_seed (Q 23) 7 (Nat.le_trans (by decide) n23) hh⟩
  have seed21 : ∃ seed, seed∈phase22Config.seeds ∧ ∃ R, Q 21=seed++R := by
    obtain ⟨Y,hy⟩ := h.p21
    exact ⟨[7,10],by decide,Y,hy⟩
  have seed19 : ∃ seed, seed∈phase20Config.seeds ∧ ∃ R, Q 19=seed++R := by
    obtain ⟨N,hn⟩ := h.p19
    exact ⟨[13,1],by decide,N,hn⟩
  obtain ⟨S,J,hS,h17,hJmap⟩ := h.origin
  have seed17 : ∃ seed, seed∈phase18Config.seeds ∧ ∃ R, Q 17=seed++R :=
    ⟨[4,5],by decide,J,h17⟩
  have rp28 : exitCarry (Q 28).reverse 1∈phase28Config.reflectedPorts := by
    have hb := exit_bound (Q 28).reverse 1 (by decide)
      (fun x hx => h.b28 x (List.mem_reverse.mp hx))
    change exitCarry (Q 28).reverse 1∈([0,1]:List Nat)
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have rp24 : exitCarry (Q 24).reverse 0∈phase24Config.reflectedPorts := by
    have hb := exit_bound (Q 24).reverse 0 (by decide)
      (fun x hx => h.b24 x (List.mem_reverse.mp hx))
    change exitCarry (Q 24).reverse 0∈([0,1]:List Nat)
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have m30 : paddedScan (Q 30) 1 0 5 2=[6,4,5,9,9,9,9,4]++P :=
    h.m30.trans (congrArg (List.cons 6) h31)
  have p29 := certify_actual_prefix phase30Config phase30Input phase30Output 8
    (Q 29) (Q 30) [6,4,5,9,9,9,9,4] P 1 0 2 h.b29 h.b30
    (by decide) (by decide) (by decide) (by decide)
    (Nat.le_trans (by decide) n29) (by decide) h.a30 seed29 h.s29
    (by simp only [phase30Config,h.r30,List.mem_cons,List.not_mem_nil,or_false])
    (by simpa only [phase30Config,prefixPad,h.r30,Nat.add_zero,List.nil_append] using m30)
    phase30_prefix_check (by decide)
  have p29' : trieContains ((Q 29).take 8) phase30Output=true := p29
  have p27 := certify_actual_prefix phase28Config phase30Output phase28Output 8
    (Q 27) (Q 28) (Q 29) [10] 1 1 4 h.b27 h.b28
    (by decide) (by decide) (by decide) (by decide)
    (Nat.le_trans (by decide) n27) (Nat.le_trans (by decide) n29)
    h.a28 seed27 h.s27 rp28
    (by simpa only [phase28Config,prefixPad,List.nil_append] using h.m28)
    phase28_prefix_check p29'
  have p27' : trieContains ((Q 27).take 8) phase28Output=true := p27
  have p25 := certify_actual_prefix phase26Config phase28Output phase26Output 8
    (Q 25) (Q 26) (Q 27) [16] 0 0 8 h.b25 h.b26
    (by decide) (by decide) (by decide) (by decide)
    (Nat.le_trans (by decide) n25) (Nat.le_trans (by decide) n27)
    h.a26 seed25 h.s25
    (by simp only [phase26Config,h.r26,List.mem_cons,List.not_mem_nil,or_false])
    (by simpa only [phase26Config,prefixPad,List.nil_append] using h.m26)
    phase26_prefix_check p27'
  have p25' : trieContains ((Q 25).take 8) phase26Output=true := p25
  have p23 := certify_actual_prefix phase24Config phase26Output phase24Output 8
    (Q 23) (Q 24) (Q 25) [4] 1 0 2 h.b23 h.b24
    (by decide) (by decide) (by decide) (by decide)
    (Nat.le_trans (by decide) n23) (Nat.le_trans (by decide) n25)
    h.a24 seed23 h.s23 rp24
    (by simpa only [phase24Config,prefixPad,List.nil_append] using h.m24)
    phase24_prefix_check p25'
  have p23' : trieContains ((Q 23).take 8) phase24Output=true := p23
  have p21 := certify_actual_prefix phase22Config phase24Output phase22Output 8
    (Q 21) (Q 22) (Q 23) [] 1 1 4 h.b21 h.b22
    (by decide) (by decide) (by decide) (by decide)
    n21 (Nat.le_trans (by decide) n23) h.a22 seed21 h.s21
    (by simp only [phase22Config,h.r22,List.mem_cons,List.not_mem_nil,or_false])
    (by simpa only [phase22Config,prefixPad,h.r22,Nat.reduceAdd,
      List.append_nil,List.singleton_append] using h.m22)
    phase22_prefix_check p23'
  have p21' : trieContains ((Q 21).take 9) phase22Output=true := p21
  have p19 := certify_actual_prefix phase20Config phase22Output phase20Output 9
    (Q 19) (Q 20) (Q 21) [16] 0 0 8 h.b19 h.b20
    (by decide) (by decide) (by decide) (by decide)
    n19 n21 h.a20 seed19 h.s19
    (by simp only [phase20Config,h.r20,List.mem_cons,List.not_mem_nil,or_false])
    (by simpa only [phase20Config,prefixPad,h.r20,Nat.reduceAdd,List.nil_append] using h.m20)
    phase20_prefix_check p21'
  have p19' : trieContains ((Q 19).take 9) phase20Output=true := p19
  have p17 := certify_actual_prefix phase18Config phase20Output phase18Output 9
    (Q 17) (Q 18) (Q 19) [4] 1 0 2 h.b17 h.b18
    (by decide) (by decide) (by decide) (by decide)
    n17 n19 h.a18 seed17 h.s17
    (by simp only [phase18Config,h.r18,List.mem_cons,List.not_mem_nil,or_false])
    (by simpa only [phase18Config,prefixPad,h.r18,Nat.reduceAdd,List.nil_append] using h.m18)
    phase18_prefix_check p19'
  have p17' : trieContains ((Q 17).take 9) phase18Output=true := p17
  have hn17 : ((Q 17).take 9).length=9 := by
    simp only [List.length_take,Nat.min_eq_left n17]
  have hlast := phase18_checked_head ((Q 17).take 9) hn17 p17'
  exact phase16_rejects_last_prefix S J hS hJmap
    (by simpa only [h17] using hlast)

#print axioms UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixObstruction.phase16_thirteen_head_upper
#print axioms UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixObstruction.phase16_thirteen_following_lower
#print axioms UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixObstruction.phase16_rejects_last_prefix
#print axioms UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixObstruction.certify_actual_prefix
#print axioms UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixObstruction.actual_backward_chain_impossible
end UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixObstruction
