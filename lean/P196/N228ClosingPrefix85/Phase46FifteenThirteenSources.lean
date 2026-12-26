import P196.N228ClosingPrefix85.Phase44EarlierSources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-! New necessary predecessors for the remaining phase50 prefix15,13.
The two private prefix-extraction proofs below reuse the accepted
Phase46PairExclusions formulas; the new results are the correlated
phase47 and phase46 restrictions and their original First228 lift. -/

private theorem remaining1513_phase46_pair_formula (A T : List Nat) (x y : Nat)
    (h46 : Accept closing46 A (x::y::T)) :
    ∃ a b F, A=a::b::F ∧ bounded F ∧ a≤18 ∧ b≤18 ∧
      exitCarry F.reverse 0≤1 ∧
      (a+1)%10+(6+(a+(b+exitCarry F.reverse 0)/10)/10)=x ∧
      (b+(a+1)/10)%10+(a+(b+exitCarry F.reverse 0)/10)%10=y := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, A=a::b::F := by
    have hn := accepted_length closing46 A (x::y::T) (by decide) h46
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h46.1 a (by simp)
  have hb : b≤18 := h46.1 b (by simp)
  have bF : bounded F := fun z hz => h46.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have hr : (b+exitCarry F.reverse 0)/10≤1 := by omega
  have he : (a+(b+exitCarry F.reverse 0)/10)/10=0 ∨
      (a+(b+exitCarry F.reverse 0)/10)/10=1 := by omega
  have hp := take_window_prefix closing46 [a,b] F
  have hw := h46.2.2.1
  change frameWindow closing46 ([a,b]++F)=[]++(x::y::T)++[5] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing46 [a,b] (exitCarry F.reverse 0)=[x,y] := by
    simpa [closing46] using hp.symm
  have hp1 :
      [(a+1)%10+(6+(a+(b+exitCarry F.reverse 0)/10)/10),
       (b+(a+1)/10)%10+(a+(b+exitCarry F.reverse 0)/10)%10]=[x,y] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing46,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,F,rfl,bF,ha,hb,hk,hp1.1,hp1.2.1⟩

private theorem remaining1513_phase47_pair_formula (A T : List Nat) (x y : Nat)
    (h47 : Accept closing47 A (x::y::T)) :
    ∃ a b F, A=a::b::F ∧ bounded F ∧ a≤18 ∧ b≤18 ∧
      exitCarry F.reverse 0≤1 ∧
      (a+(b+exitCarry F.reverse 0)/10)/10=1 ∧
      (a+1)%10+(a+(b+exitCarry F.reverse 0)/10)%10=x ∧
      (b+(a+1)/10)%10+(b+exitCarry F.reverse 0)%10=y := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, A=a::b::F := by
    have hn := accepted_length closing47 A (x::y::T) (by decide) h47
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h47.1 a (by simp)
  have hb : b≤18 := h47.1 b (by simp)
  have bF : bounded F := fun z hz => h47.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have he : exitCarry (a::b::F).reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => h47.1 z (List.mem_reverse.mp hz))
  have hhi : exitCarry (a::b::F).reverse 0=1 := by
    have hg := h47.2.1
    change (if exitCarry (a::b::F).reverse 0=0 then false else true)=true at hg
    by_cases hz : exitCarry (a::b::F).reverse 0=0
    · rw [if_pos hz] at hg
      cases hg
    · omega
  have hq : (a+(b+exitCarry F.reverse 0)/10)/10=1 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing47 [a,b] F
  have hw := h47.2.2.1
  change frameWindow closing47 ([a,b]++F)=[]++(x::y::T)++[10] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing47 [a,b] (exitCarry F.reverse 0)=[x,y] := by
    simpa [closing47,f1] using hp.symm
  have hp1 :
      [(a+1)%10+(a+(b+exitCarry F.reverse 0)/10)%10,
       (b+(a+1)/10)%10+(b+exitCarry F.reverse 0)%10]=[x,y] := by
    simpa [prefixFrame,closing47,f1,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,F,rfl,bF,ha,hb,hk,hq,hp1.1,hp1.2.1⟩

private theorem remaining1513_phase47_sources_scalar (a b k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hq : (a+(b+k)/10)/10=1)
    (h0 : (a+1)%10+(a+(b+k)/10)%10=x)
    (h1 : (b+(a+1)/10)%10+(b+k)%10=y)
    (hxy : (x=5 ∧ y=10) ∨ (x=14 ∧ y=1) ∨ (x=14 ∧ y=10)) :
    (x=5 ∧ y=10 ∧ a=12 ∧ b=4 ∧ k=1) ∨
    (x=14 ∧ y=1 ∧ a=16 ∧ b=10 ∧ k=0) ∨
    (x=14 ∧ y=10 ∧ a=16 ∧ b=14 ∧ k=1) := by
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
  have hbq : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
  have hda := Nat.mod_add_div (a+1) 10
  have hea := Nat.mod_add_div (a+(b+k)/10) 10
  have hdb := Nat.mod_add_div (b+(a+1)/10) 10
  have hdk := Nat.mod_add_div (b+k) 10
  rw [hq] at hea
  rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    rcases hl with hl|hl <;> rcases hr with hr|hr <;> rcases hbq with hbq|hbq
  all_goals
    rw [hl] at hda
    rw [hr] at hdk
    rw [hbq] at hdb
    omega

private theorem remaining1513_phase46_sources_scalar (a b k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+(6+(a+(b+k)/10)/10)=x)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=y)
    (hxy : (x=12 ∧ y=4) ∨ (x=16 ∧ y=10) ∨ (x=16 ∧ y=14)) :
    (x=12 ∧ y=4 ∧ a=14 ∧ b=9 ∧ k=0) ∨
    (x=16 ∧ y=10 ∧ a=18 ∧ (b=1 ∨ b=10)) ∨
    (x=16 ∧ y=14 ∧ a=18 ∧ (b=5 ∨ b=14)) := by
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
  have he : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  have hbq : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
  have hda := Nat.mod_add_div (a+1) 10
  have hea := Nat.mod_add_div (a+(b+k)/10) 10
  have hdb := Nat.mod_add_div (b+(a+1)/10) 10
  have hdk := Nat.mod_add_div (b+k) 10
  rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    rcases hl with hl|hl <;> rcases hr with hr|hr <;>
      rcases he with he|he <;> rcases hbq with hbq|hbq
  all_goals
    rw [hl] at hda
    rw [he] at hea
    rw [hbq] at hdb
    rw [hr] at hdk
    omega

/-- The three actual phase48 pairs on the phase50 prefix15,13 route
have five possible phase46 pairs. The actual phase47 word and its
reverse carry remain correlated with each case. -/
theorem phases46_47_prefix1513_predecessors (A B T : List Nat) (x y : Nat)
    (h46 : Accept closing46 A B) (h47 : Accept closing47 B (x::y::T))
    (hxy : (x=5 ∧ y=10) ∨ (x=14 ∧ y=1) ∨ (x=14 ∧ y=10)) :
    ∃ a b c d H J, A=a::b::H ∧ B=c::d::J ∧ bounded H ∧ bounded J ∧
      ((x=5 ∧ y=10 ∧ a=14 ∧ b=9 ∧ exitCarry H.reverse 0=0 ∧
          c=12 ∧ d=4 ∧ exitCarry J.reverse 0=1) ∨
       (x=14 ∧ y=1 ∧ a=18 ∧ (b=1 ∨ b=10) ∧
          c=16 ∧ d=10 ∧ exitCarry J.reverse 0=0) ∨
       (x=14 ∧ y=10 ∧ a=18 ∧ (b=5 ∨ b=14) ∧
          c=16 ∧ d=14 ∧ exitCarry J.reverse 0=1)) := by
  obtain ⟨c,d,J,hB,bJ,hc,hd,hJ,hq,h0,h1⟩ :=
    remaining1513_phase47_pair_formula B T x y h47
  have hs47 := remaining1513_phase47_sources_scalar
    c d (exitCarry J.reverse 0) x y hc hd hJ hq h0 h1 hxy
  have hcd : (c=12 ∧ d=4) ∨ (c=16 ∧ d=10) ∨ (c=16 ∧ d=14) := by
    rcases hs47 with u|u|u <;> omega
  have e46 : Accept closing46 A (c::d::J) := by
    simpa only [hB] using h46
  obtain ⟨a,b,H,hA,bH,ha,hb,hH,h2,h3⟩ :=
    remaining1513_phase46_pair_formula A J c d e46
  have hs46 := remaining1513_phase46_sources_scalar
    a b (exitCarry H.reverse 0) c d ha hb hH h2 h3 hcd
  refine ⟨a,b,c,d,H,J,hA,hB,bH,bJ,?_⟩
  rcases hs47 with u|u|u <;> rcases hs46 with v|v|v <;> omega

/-- Every independent original lap with phase50 prefix15,13 has this
correlated four-edge predecessor chain. No finite tail length is fixed. -/
theorem first228_phase50_prefix1513_phase46_five_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h50 : Q ((76*k.val+202)%228)=15::13::T) :
    ∃ a b c d x y H J F G,
      bounded H ∧ bounded J ∧ bounded F ∧ bounded G ∧
      Q ((76*k.val+198)%228)=a::b::H ∧
      Q ((76*k.val+199)%228)=c::d::J ∧
      Q ((76*k.val+200)%228)=x::y::F ∧
      Q ((76*k.val+201)%228)=7::6::G ∧
      exitCarry G.reverse 0=1 ∧
      Accept closing46 (a::b::H) (c::d::J) ∧
      Accept closing47 (c::d::J) (x::y::F) ∧
      Accept closing48 (x::y::F) (7::6::G) ∧
      Accept closing49 (7::6::G) (15::13::T) ∧
      ((x=5 ∧ y=10 ∧ a=14 ∧ b=9 ∧ exitCarry H.reverse 0=0 ∧
          c=12 ∧ d=4 ∧ exitCarry J.reverse 0=1) ∨
       (x=14 ∧ y=1 ∧ a=18 ∧ (b=1 ∨ b=10) ∧
          c=16 ∧ d=10 ∧ exitCarry J.reverse 0=0) ∨
       (x=14 ∧ y=10 ∧ a=18 ∧ (b=5 ∨ b=14) ∧
          c=16 ∧ d=14 ∧ exitCarry J.reverse 0=1)) := by
  obtain ⟨x,y,z,w,F,G,bF,bG,hF,hG,e48,e49,hcase⟩ :=
    first228_phase50_remaining_earlier_sources Q h k T 15 13 h50
      (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have hkeep : z=7 ∧ w=6 ∧ exitCarry G.reverse 0=1 ∧
      ((x=5 ∧ y=10) ∨ (x=14 ∧ (y=1 ∨ y=10))) := by
    rcases hcase with bad|good|bad
    · omega
    · exact good.2.2
    · omega
  obtain ⟨rfl,rfl,hGcarry,hpairs⟩ := hkeep
  have hxy : (x=5 ∧ y=10) ∨ (x=14 ∧ y=1) ∨ (x=14 ∧ y=10) := by omega
  let s : Nat := (76*k.val+198)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=46 := by dsimp [s]; omega
  have hm1 : (s+1)%76=47 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hr1 : (76*k.val+199)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+200)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he46 : Accept closing46 (Q s) (Q (s+1)) := by
    simpa only [hm0,table46,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he47 : Accept closing47 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table47,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht : Q (s+2)=x::y::F := by simpa only [hr2] using hF
  have he47' : Accept closing47 (Q (s+1)) (x::y::F) := by
    simpa only [ht] using he47
  obtain ⟨a,b,c,d,H,J,hA,hB,bH,bJ,hcases⟩ :=
    phases46_47_prefix1513_predecessors (Q s) (Q (s+1)) F x y he46 he47' hxy
  have hA' : Q ((76*k.val+198)%228)=a::b::H := by simpa only [s] using hA
  have hB' : Q ((76*k.val+199)%228)=c::d::J := by simpa only [hr1] using hB
  have e46 : Accept closing46 (a::b::H) (c::d::J) := by
    simpa only [hA,hB] using he46
  have e47 : Accept closing47 (c::d::J) (x::y::F) := by
    simpa only [hB] using he47'
  exact ⟨a,b,c,d,x,y,H,J,F,G,bH,bJ,bF,bG,hA',hB',hF,hG,hGcarry,
    e46,e47,e48,e49,hcases⟩

private theorem remaining1513_phase44_triple_formula (A T : List Nat) (x y : Nat)
    (h44 : Accept closing44 A (8::x::y::T)) :
    ∃ a b c F, A=a::b::c::F ∧ bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ exitCarry F.reverse 1≤1 ∧
      (a+1)%10+(4+(a+(b+(c+exitCarry F.reverse 1)/10)/10)/10)=8 ∧
      (b+(a+1)/10)%10+(a+(b+(c+exitCarry F.reverse 1)/10)/10)%10=x ∧
      (c+(b+(a+1)/10)/10)%10+(b+(c+exitCarry F.reverse 1)/10)%10=y := by
  have hn := accepted_length closing44 A (8::x::y::T) (by decide) h44
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, A=a::b::c::F := by
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b A =>
        cases A with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h44.1 a (by simp)
  have hb : b≤18 := h44.1 b (by simp)
  have hc : c≤18 := h44.1 c (by simp)
  have bF : bounded F := fun z hz => h44.1 z (by simp [hz])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have hs : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hr : (b+(c+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have he : (a+(b+(c+exitCarry F.reverse 1)/10)/10)/10=0 ∨
      (a+(b+(c+exitCarry F.reverse 1)/10)/10)/10=1 := by omega
  have hp := take_window_prefix closing44 [a,b,c] F
  have hw := h44.2.2.1
  change frameWindow closing44 ([a,b,c]++F)=[]++(8::x::y::T)++[5] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing44 [a,b,c] (exitCarry F.reverse 1)=[8,x,y] := by
    simpa [closing44] using hp.symm
  have hp1 :
      [(a+1)%10+(4+(a+(b+(c+exitCarry F.reverse 1)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+exitCarry F.reverse 1)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+exitCarry F.reverse 1)/10)%10]=[8,x,y] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing44,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hp1.1,hp1.2.1,hp1.2.2.1⟩

private theorem remaining1513_phase45_triple_formula (A T : List Nat) (x y : Nat)
    (hlen : 3≤A.length) (h45 : Accept closing45 A (x::y::T)) :
    ∃ a b c F, A=a::b::c::F ∧ bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ exitCarry F.reverse 0≤1 ∧
      (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 ∧
      a%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10=16 ∧
      (b+a/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10=x ∧
      (c+(b+a/10)/10)%10+(c+exitCarry F.reverse 0)%10=y := by
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, A=a::b::c::F := by
    cases A with
    | nil => simp at hlen
    | cons a A =>
      cases A with
      | nil => simp at hlen
      | cons b A =>
        cases A with
        | nil => simp at hlen
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h45.1 a (by simp)
  have hb : b≤18 := h45.1 b (by simp)
  have hc : c≤18 := h45.1 c (by simp)
  have bF : bounded F := fun z hz => h45.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have hhi : exitCarry (a::b::c::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::b::c::F).reverse 0=0
    · exact hz
    · have hg := h45.2.1
      change (if exitCarry (a::b::c::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing45 [a,b,c] F
  have hw := h45.2.2.1
  change frameWindow closing45 ([a,b,c]++F)=[16]++(x::y::T)++[] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing45 [a,b,c] (exitCarry F.reverse 0)=[16,x,y] := by
    simpa [closing45] using hp.symm
  have hp1 :
      [a%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (b+a/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10,
       (c+(b+a/10)/10)%10+(c+exitCarry F.reverse 0)%10]=[16,x,y] := by
    simpa [prefixFrame,closing45,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hq,hp1.1,hp1.2.1,hp1.2.2.1⟩

private theorem remaining1513_phase44_nine_lower_scalar (a b c k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+(4+(a+(b+(c+k)/10)/10)/10)=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=x)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=y) :
    (x=9 → 5≤y) := by
  have hs : (c+k)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have he : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  have hm : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
  have hda := Nat.mod_add_div (a+1) 10
  have hea := Nat.mod_add_div (a+(b+(c+k)/10)/10) 10
  have hdb := Nat.mod_add_div (b+(a+1)/10) 10
  have hbr := Nat.mod_add_div (b+(c+k)/10) 10
  have hcm : (c+(b+(a+1)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  intro hx
  all_goals
    rcases hl with hl|hl <;> rcases hr with hr|hr <;>
      rcases he with he|he <;> rcases hm with hm|hm
  all_goals
    rw [hl] at hda
    rw [he] at hea
    rw [hm] at hdb
    rw [hr] at hbr
    omega

private theorem remaining1513_phase44_nine_lower (A T : List Nat) (y : Nat)
    (h44 : Accept closing44 A (8::9::y::T)) : 5≤y := by
  obtain ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,h0,h1,h2⟩ :=
    remaining1513_phase44_triple_formula A T 9 y h44
  exact remaining1513_phase44_nine_lower_scalar a b c (exitCarry F.reverse 1) 9 y
    ha hb hc hk h0 h1 h2 rfl

private theorem remaining1513_phase45_eighteen_scalar (a b c k y : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hq : (a+(b+(c+k)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+k)/10)/10)%10=16)
    (h1 : (b+a/10)%10+(b+(c+k)/10)%10=18)
    (h2 : (c+(b+a/10)/10)%10+(c+k)%10=y) :
    a=8 ∧ b=9 ∧ 2*c≤y := by
  have hs : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10≤1 := by omega
  have hal : a/10=0 := by omega
  have hda := Nat.mod_add_div a 10
  have hea := Nat.mod_add_div (a+(b+(c+k)/10)/10) 10
  rw [hal] at hda
  rw [hq] at hea
  have ha8 : a=8 := by omega
  have hr0 : (b+(c+k)/10)/10=0 := by omega
  subst a
  simp only [Nat.reduceDiv,Nat.add_zero] at h1 h2
  have hbq : b/10=0 := by omega
  have hdb := Nat.mod_add_div b 10
  have hbr := Nat.mod_add_div (b+(c+k)/10) 10
  rw [hbq] at hdb
  rw [hr0] at hbr
  rw [hbq,Nat.add_zero] at h2
  have hb9 : b=9 := by omega
  have hs0 : (c+k)/10=0 := by omega
  have hcklt : c+k<10 := by omega
  have hclt : c<10 := by omega
  subst b
  rw [Nat.mod_eq_of_lt hclt,Nat.mod_eq_of_lt hcklt] at h2
  exact ⟨rfl,rfl,by omega⟩

/-- Across the two complete actual edges, a phase46 head18 forces
its second coefficient to be at least10. The two-cell boundary case
is checked from the full terminal window rather than omitted. -/
theorem phases44_45_prefix18_second_lower (A B T : List Nat) (y : Nat)
    (h44 : Accept closing44 A B) (h45 : Accept closing45 B (18::y::T)) :
    10≤y := by
  by_cases hlen : 3≤B.length
  · obtain ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hq,h0,h1,h2⟩ :=
      remaining1513_phase45_triple_formula B T 18 y hlen h45
    obtain ⟨rfl,rfl,hc2⟩ := remaining1513_phase45_eighteen_scalar
      a b c (exitCarry F.reverse 0) y ha hb hc hk hq h0 h1 h2
    have hc5 := remaining1513_phase44_nine_lower A F c h44
    omega
  · have hn := accepted_length closing45 B (18::y::T) (by decide) h45
    obtain ⟨a,b,rfl⟩ : ∃ a b, B=[a,b] := by
      cases B with
      | nil => simp at hn
      | cons a B =>
        cases B with
        | nil =>
          simp only [List.length_cons,List.length_nil] at hn
          omega
        | cons b B =>
          cases B with
          | nil => exact ⟨a,b,rfl⟩
          | cons c F =>
            simp only [List.length_cons] at hlen
            omega
    simp only [List.length_cons,List.length_nil] at hn
    have hT : T=[] := List.length_eq_zero.mp (by omega)
    subst T
    have hdrop := congrArg (fun xs : List Nat => xs.drop 2) h45.2.2.1
    by_cases hz : exitCarry ([a,b] : List Nat) 0=0
    · have hy : y=10 := by
        simpa [frameWindow,closing45,window,digits,List.zipWith,hz] using hdrop.symm
      omega
    · have hy : y=11 := by
        simpa [frameWindow,closing45,window,digits,List.zipWith,hz] using hdrop.symm
      omega

/-- The second-coefficient bound holds independently in every lap
of the original228-edge problem, without a tail-length premise. -/
theorem first228_phase46_prefix18_second_lower
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (y : Nat)
    (h46 : Q ((76*k.val+198)%228)=18::y::T) : 10≤y := by
  let s : Nat := (76*k.val+196)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=44 := by dsimp [s]; omega
  have hm1 : (s+1)%76=45 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hr : (76*k.val+198)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he44 : Accept closing44 (Q s) (Q (s+1)) := by
    simpa only [hm0,table44,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he45 : Accept closing45 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table45,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht : Q (s+2)=18::y::T := by simpa only [hr] using h46
  have he45' : Accept closing45 (Q (s+1)) (18::y::T) := by
    simpa only [ht] using he45
  exact phases44_45_prefix18_second_lower (Q s) (Q (s+1)) T y he44 he45'

/-- Two of the five predecessor pairs contradict the preceding actual
phase44/45 edges. The remaining three pairs retain the full original
phase46..49 chain and each actual carry condition. -/
theorem first228_phase50_prefix1513_phase46_three_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h50 : Q ((76*k.val+202)%228)=15::13::T) :
    ∃ a b c d x y H J F G,
      bounded H ∧ bounded J ∧ bounded F ∧ bounded G ∧
      Q ((76*k.val+198)%228)=a::b::H ∧
      Q ((76*k.val+199)%228)=c::d::J ∧
      Q ((76*k.val+200)%228)=x::y::F ∧
      Q ((76*k.val+201)%228)=7::6::G ∧
      exitCarry G.reverse 0=1 ∧
      Accept closing46 (a::b::H) (c::d::J) ∧
      Accept closing47 (c::d::J) (x::y::F) ∧
      Accept closing48 (x::y::F) (7::6::G) ∧
      Accept closing49 (7::6::G) (15::13::T) ∧
      ((x=5 ∧ y=10 ∧ a=14 ∧ b=9 ∧ exitCarry H.reverse 0=0 ∧
          c=12 ∧ d=4 ∧ exitCarry J.reverse 0=1) ∨
       (x=14 ∧ y=1 ∧ a=18 ∧ b=10 ∧
          c=16 ∧ d=10 ∧ exitCarry J.reverse 0=0) ∨
       (x=14 ∧ y=10 ∧ a=18 ∧ b=14 ∧
          c=16 ∧ d=14 ∧ exitCarry J.reverse 0=1)) := by
  obtain ⟨a,b,c,d,x,y,H,J,F,G,bH,bJ,bF,bG,hA,hB,hF,hG,hGcarry,
      e46,e47,e48,e49,hcases⟩ :=
    first228_phase50_prefix1513_phase46_five_sources Q h k T h50
  have hbound : a=18 → 10≤b := by
    intro ha
    have hp : Q ((76*k.val+198)%228)=18::b::H := by
      simpa only [ha] using hA
    exact first228_phase46_prefix18_second_lower Q h k H b hp
  refine ⟨a,b,c,d,x,y,H,J,F,G,bH,bJ,bF,bG,hA,hB,hF,hG,hGcarry,
    e46,e47,e48,e49,?_⟩
  rcases hcases with u|u|u
  · exact Or.inl u
  · rcases u with ⟨hx,hy,ha,hb,hc,hd,hJcarry⟩
    have hbmin := hbound ha
    exact Or.inr (Or.inl ⟨hx,hy,ha,by omega,hc,hd,hJcarry⟩)
  · rcases u with ⟨hx,hy,ha,hb,hc,hd,hJcarry⟩
    have hbmin := hbound ha
    exact Or.inr (Or.inr ⟨hx,hy,ha,by omega,hc,hd,hJcarry⟩)

private theorem remaining1513_prefix_three
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c x y z : Nat) (A B : List Nat) (ht : f.targetLeft=[])
    (h : Accept f (a::b::c::A) (x::y::z::B)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[x,y,z] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [ht] using hp.symm

private theorem remaining1513_predecessor_tail
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b x y z : Nat) (A B : List Nat) (hg : Geometry f)
    (h : Accept f (a::b::A) (x::y::z::B)) :
    ∃ c C, A=c::C := by
  have hn := accepted_length f (a::b::A) (x::y::z::B) hg h
  cases A with
  | nil =>
    simp only [List.length_cons,List.length_nil] at hn
    omega
  | cons c C => exact ⟨c,C,rfl⟩

private theorem remaining1513_phase48_third_upper
    (a b w r : Nat) (F G : List Nat)
    (h48 : Accept closing48 (a::b::w::F) (7::6::r::G))
    (hab : (a=5 ∧ b=10) ∨ (a=14 ∧ (b=1 ∨ b=10))) :
    r≤11 := by
  have hw : w≤18 := h48.1 w (by simp)
  have bF : bounded F := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hq : (w+exitCarry F.reverse 1)/10=0 ∨
      (w+exitCarry F.reverse 1)/10=1 := by omega
  have hp := remaining1513_prefix_three closing48 a b w 7 6 r F G rfl h48
  have hd := congrArg (List.drop 2) hp
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · rcases hq with hq|hq
    all_goals
      simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
      omega
  · rcases hb with rfl|rfl
    all_goals
      rcases hq with hq|hq
    all_goals
      simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
      omega

private theorem remaining1513_phase49_third
    (r s : Nat) (G T : List Nat)
    (h49 : Accept closing49 (7::6::r::G) (15::13::s::T))
    (hG : exitCarry (r::G).reverse 0=1) :
    r%10+(r+exitCarry G.reverse 0)%10=s := by
  have hq : (r+exitCarry G.reverse 0)/10=1 := by
    simpa only [high_cons] using hG
  have hp := remaining1513_prefix_three closing49 7 6 r 15 13 s G T rfl h49
  have hd := congrArg (List.drop 2) hp
  simpa [prefixFrame,closing49,f5,digits,exitCarry,hq] using hd

private theorem remaining1513_phase50_third
    (s t : Nat) (T U : List Nat)
    (h50 : Accept closing50 (15::13::s::T) (7::10::t::U)) :
    (s+1)%10+3+(s+exitCarry T.reverse 1)/10=t := by
  have hs : s≤18 := h50.1 s (by simp)
  have bT : bounded T := fun x hx => h50.1 x (by simp [hx])
  have hk : exitCarry T.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bT x (List.mem_reverse.mp hx))
  have hq : (s+exitCarry T.reverse 1)/10=0 ∨
      (s+exitCarry T.reverse 1)/10=1 := by omega
  have hp := remaining1513_prefix_three closing50 15 13 s 7 10 t T U rfl h50
  have hd := congrArg (List.drop 2) hp
  rcases hq with hq|hq
  all_goals simpa [prefixFrame,closing50,digits,exitCarry,hq,Nat.add_assoc] using hd

private theorem remaining1513_middle_scalar
    (r s t n p q : Nat) (hr : r≤11) (hn : n≤1) (hp : p≤1) (hq : q≤1)
    (hG : (r+n)/10=1)
    (h49 : r%10+(r+n)%10=s)
    (h50 : (s+1)%10+3+(s+p)/10=t)
    (hU : (t+q)/10=1) : False := by
  have hrc : r=9 ∨ r=10 ∨ r=11 := by omega
  have hnc : n=0 ∨ n=1 := by omega
  have hpc : p=0 ∨ p=1 := by omega
  rcases hrc with rfl|rfl|rfl
  all_goals rcases hnc with rfl|rfl
  all_goals simp at hG h49
  all_goals subst s
  all_goals rcases hpc with rfl|rfl
  all_goals simp at h50
  all_goals subst t
  all_goals omega

/-- The three original phase48 source pairs for phase50 prefix15,13
force a phase49 third cell at most11. The actual reverse carries at
phases49 and51 then conflict after the complete phase50 transition.
Nonempty tails follow from the phase51 carry and accepted lengths. -/
theorem phases48_to50_prefix1513_carry_conflict
    (a b : Nat) (F G T U : List Nat) (bU : bounded U)
    (hab : (a=5 ∧ b=10) ∨ (a=14 ∧ (b=1 ∨ b=10)))
    (h48 : Accept closing48 (a::b::F) (7::6::G))
    (h49 : Accept closing49 (7::6::G) (15::13::T))
    (h50 : Accept closing50 (15::13::T) (7::10::U))
    (hG : exitCarry G.reverse 0=1)
    (hU : exitCarry U.reverse 0=1) : False := by
  obtain ⟨t,U0,rfl⟩ : ∃ t U0, U=t::U0 := by
    cases U with
    | nil => simp [exitCarry] at hU
    | cons t U0 => exact ⟨t,U0,rfl⟩
  obtain ⟨s,T0,rfl⟩ := remaining1513_predecessor_tail
    closing50 15 13 7 10 t T U0 (by decide) h50
  obtain ⟨r,G0,rfl⟩ := remaining1513_predecessor_tail
    closing49 7 6 15 13 s G T0 (by decide) h49
  obtain ⟨w,F0,rfl⟩ := remaining1513_predecessor_tail
    closing48 a b 7 6 r F G0 (by decide) h48
  have hr := remaining1513_phase48_third_upper a b w r F0 G0 h48 hab
  have bG0 : bounded G0 := fun x hx => h49.1 x (by simp [hx])
  have bT0 : bounded T0 := fun x hx => h50.1 x (by simp [hx])
  have bU0 : bounded U0 := fun x hx => bU x (by simp [hx])
  have hn : exitCarry G0.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bG0 x (List.mem_reverse.mp hx))
  have hp : exitCarry T0.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bT0 x (List.mem_reverse.mp hx))
  have hq : exitCarry U0.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bU0 x (List.mem_reverse.mp hx))
  have hg : (r+exitCarry G0.reverse 0)/10=1 := by
    simpa only [high_cons] using hG
  have hu : (t+exitCarry U0.reverse 0)/10=1 := by
    simpa only [high_cons] using hU
  exact remaining1513_middle_scalar r s t
    (exitCarry G0.reverse 0) (exitCarry T0.reverse 1) (exitCarry U0.reverse 0)
    hr hn hp hq hg
    (remaining1513_phase49_third r s G0 T0 h49 hG)
    (remaining1513_phase50_third s t T0 U0 h50) hu

/-- An original phase53 prefix9,7 excludes phase50 prefix15,13.
All three physical edges and both suffix carries belong to the same Q
and the same independent Fin3 lap. -/
theorem first228_phase53_prefix97_no_phase50_prefix1513
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (V T : List Nat)
    (h53 : Q ((76*k.val+205)%228)=9::7::V) :
    Q ((76*k.val+202)%228)≠15::13::T := by
  intro h50
  obtain ⟨a,b,c,d,F,G,bF,bG,h48word,h49word,e48,e49,hcases⟩ :=
    first228_phase50_remaining_earlier_sources Q h k T 15 13 h50
      (Or.inr (Or.inl ⟨rfl,rfl⟩))
  rcases hcases with hother|hmid|hother
  · omega
  · rcases hmid with ⟨hx,hy,rfl,rfl,hGcarry,hab⟩
    obtain ⟨F1,G1,H1,a1,b1,bF1,bG1,bH1,hword,hfuture⟩ :=
      first228_phase53_prefix97_phase50_sources Q h k V h53
    have hab1 : a1=15 ∧ b1=13 := by
      have hw := hword.symm.trans h50
      simp only [List.cons.injEq] at hw
      exact ⟨hw.1,hw.2.1⟩
    rcases hfuture with ⟨h52,h51,hcarry,ha,hb⟩|
        ⟨h52,h51,hcarry,ha,hb⟩|⟨h52,h51,hcarry,hpair⟩
    · omega
    · let s : Nat := (76*k.val+202)%228
      have hk : k.val<3 := k.isLt
      have hs : s<228 := Nat.mod_lt _ (by decide)
      have hs1 : s+1<228 := by dsimp [s]; omega
      have hm0 : s%76=50 := by dsimp [s]; omega
      have hr1 : (76*k.val+203)%228=s+1 := by dsimp [s]; omega
      have hl := (literal_first228_iff_original Q).mpr h
      have he : Accept closing50 (Q s) (Q (s+1)) := by
        simpa only [hm0,table50,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
          using hl s hs
      have ht50 : Q s=15::13::T := by simpa only [s] using h50
      have ht51 : Q (s+1)=7::10::G1 := by simpa only [hr1] using h51
      have e50 : Accept closing50 (15::13::T) (7::10::G1) := by
        simpa only [ht50,ht51] using he
      exact phases48_to50_prefix1513_carry_conflict
        a b F G T G1 bG1 hab e48 e49 e50 hGcarry hcarry
    · omega
  · omega

/-- On the original phase59 prefix9,11 route, phase50 prefix15,13
is impossible. The route hypothesis is retained explicitly. -/
theorem first228_phase59_prefix911_no_phase50_prefix1513
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (V T : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::V) :
    Q ((76*k.val+202)%228)≠15::13::T := by
  obtain ⟨u,v,z,J,D,bJ,bD,h55,h54,h53,hcases,hrest⟩ :=
    first228_phase59_prefix911_phase53_sources Q h k V h59
  exact first228_phase53_prefix97_no_phase50_prefix1513 Q h k (z::D) T h53

#print axioms phases46_47_prefix1513_predecessors
#print axioms first228_phase50_prefix1513_phase46_five_sources
#print axioms phases44_45_prefix18_second_lower
#print axioms first228_phase46_prefix18_second_lower
#print axioms first228_phase50_prefix1513_phase46_three_sources
#print axioms phases48_to50_prefix1513_carry_conflict
#print axioms first228_phase53_prefix97_no_phase50_prefix1513
#print axioms first228_phase59_prefix911_no_phase50_prefix1513
end N228ClosingPrefix85
