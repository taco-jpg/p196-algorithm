import P196.N228ClosingPrefix85.Phase42Prefix71Exclusion

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem remaining42_phase44_three_cell_formula (A T : List Nat) (x y : Nat)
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

private theorem remaining42_phase45_three_cell_formula (A T : List Nat) (x y : Nat)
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

private theorem remaining42_phase43_three_cell_formula (A T : List Nat) (x y z : Nat)
    (h43 : Accept closing43 A (x::y::z::T)) :
    ∃ a b c F, A=a::b::c::F ∧ bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ exitCarry F.reverse 0≤1 ∧
      (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 ∧
      a%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10=x ∧
      (b+a/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10=y ∧
      (c+(b+a/10)/10)%10+(c+exitCarry F.reverse 0)%10=z := by
  have hn := accepted_length closing43 A (x::y::z::T) (by decide) h43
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
  have ha : a≤18 := h43.1 a (by simp)
  have hb : b≤18 := h43.1 b (by simp)
  have hc : c≤18 := h43.1 c (by simp)
  have bF : bounded F := fun z hz => h43.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have hhi : exitCarry (a::b::c::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::b::c::F).reverse 0=0
    · exact hz
    · have hg := h43.2.1
      change (if exitCarry (a::b::c::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing43 [a,b,c] F
  have hw := h43.2.2.1
  change frameWindow closing43 ([a,b,c]++F)=[]++(x::y::z::T)++[10] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing43 [a,b,c] (exitCarry F.reverse 0)=[x,y,z] := by
    simpa [closing43] using hp.symm
  have hp1 :
      [a%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (b+a/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10,
       (c+(b+a/10)/10)%10+(c+exitCarry F.reverse 0)%10]=[x,y,z] := by
    simpa [prefixFrame,closing43,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hq,hp1.1,hp1.2.1,hp1.2.2.1⟩

private theorem remaining42_phase42_three_cell_formula (A T : List Nat) (x y z : Nat)
    (h42 : Accept closing42 A (x::y::z::T)) :
    ∃ a b c F, A=a::b::c::F ∧ bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ exitCarry F.reverse 0≤1 ∧
      a%10+(5+(a+(b+(c+exitCarry F.reverse 0)/10)/10)/10)=x ∧
      (b+a/10)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10=y ∧
      (c+(b+a/10)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10=z := by
  have hn := accepted_length closing42 A (x::y::z::T) (by decide) h42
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
  have ha : a≤18 := h42.1 a (by simp)
  have hb : b≤18 := h42.1 b (by simp)
  have hc : c≤18 := h42.1 c (by simp)
  have bF : bounded F := fun z hz => h42.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have hs : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hr : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  have he : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 ∨
      (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 := by omega
  have hp := take_window_prefix closing42 [a,b,c] F
  have hw := h42.2.2.1
  change frameWindow closing42 ([a,b,c]++F)=[]++(x::y::z::T)++[5] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing42 [a,b,c] (exitCarry F.reverse 0)=[x,y,z] := by
    simpa [closing42] using hp.symm
  have hp1 :
      [a%10+(5+(a+(b+(c+exitCarry F.reverse 0)/10)/10)/10),
       (b+a/10)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (c+(b+a/10)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10]=[x,y,z] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing42,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hp1.1,hp1.2.1,hp1.2.2.1⟩
private theorem remaining42_phase45_prefix1610_scalar (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hq : (a+(b+(c+k)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+k)/10)/10)%10=16)
    (h1 : (b+a/10)%10+(b+(c+k)/10)%10=16)
    (h2 : (c+(b+a/10)/10)%10+(c+k)%10=10) :
    a=8 ∧ b=8 ∧ c=5 ∧ k=0 := by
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
  have hb8 : b=8 := by omega
  have hs0 : (c+k)/10=0 := by omega
  have hcq : c/10=0 := by omega
  have hdc := Nat.mod_add_div c 10
  have hck := Nat.mod_add_div (c+k) 10
  rw [hcq] at hdc
  rw [hs0] at hck
  exact ⟨rfl,hb8,by omega⟩

private theorem remaining42_phase44_head8_scalar (a r : Nat)
    (ha : a≤18) (hr : r≤1)
    (h0 : (a+1)%10+(4+(a+r)/10)=8) : a=3 ∨ a=12 := by
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have he : (a+r)/10=0 ∨ (a+r)/10=1 := by omega
  have hd := Nat.mod_add_div (a+1) 10
  rcases hl with hl|hl <;> rcases he with he|he
  all_goals
    rw [hl] at hd
    rw [he] at h0
    omega

private theorem remaining42_phase44_tail5_scalar (c k : Nat)
    (hc : c≤18) (hk : k≤1)
    (he : c%10+(5+(c+k)/10)%10=5) : c=0 := by
  have hs : (c+k)/10≤1 := by omega
  have hm : (5+(c+k)/10)%10=5+(c+k)/10 := by omega
  rw [hm] at he
  have hs0 : (c+k)/10=0 := by omega
  have hcq : c/10=0 := by omega
  have hd := Nat.mod_add_div c 10
  rw [hcq] at hd
  omega

private theorem remaining42_phase44_tail14_scalar (c k : Nat)
    (hc : c≤18) (hk : k≤1)
    (he : (c+1)%10+(14+(c+k)/10)%10=5) :
    c=0 ∨ (c=9 ∧ k=1) := by
  have hs : (c+k)/10≤1 := by omega
  have hm : (14+(c+k)/10)%10=4+(c+k)/10 := by omega
  rw [hm] at he
  have hsc : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have hcc : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
  have hd := Nat.mod_add_div (c+1) 10
  rcases hsc with hsc|hsc <;> rcases hcc with hcc|hcc
  all_goals
    rw [hcc] at hd
    rw [hsc] at he
    omega

private theorem remaining42_phase44_prefix885_scalar (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+(4+(a+(b+(c+k)/10)/10)/10)=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=8)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=5) :
    (a=3 ∨ a=12) ∧
      ((b=5 ∧ c=0) ∨ (b=14 ∧ c=0) ∨ (b=14 ∧ c=9 ∧ k=1)) := by
  have hs : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10≤1 := by omega
  have hac := remaining42_phase44_head8_scalar a ((b+(c+k)/10)/10) ha hr h0
  have hbc : b=5 ∨ b=14 := by
    rcases hac with ha3|ha12
    · subst a
      have hm : (3+(b+(c+k)/10)/10)%10=3+(b+(c+k)/10)/10 := by omega
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at h1
      rw [hm] at h1
      have hbq : b/10=0 ∨ b/10=1 := by omega
      have hrq : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
      have hd := Nat.mod_add_div b 10
      rcases hbq with hbq|hbq <;> rcases hrq with hrq|hrq
      all_goals
        rw [hbq] at hd
        rw [hrq] at h1
        omega
    · subst a
      have hm : (12+(b+(c+k)/10)/10)%10=2+(b+(c+k)/10)/10 := by omega
      simp only [Nat.reduceAdd,Nat.reduceDiv] at h1
      rw [hm] at h1
      have hbq : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
      have hrq : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
      have hd := Nat.mod_add_div (b+1) 10
      rcases hbq with hbq|hbq <;> rcases hrq with hrq|hrq
      all_goals
        rw [hbq] at hd
        rw [hrq] at h1
        omega
  refine ⟨hac,?_⟩
  rcases hbc with hb5|hb14
  · subst b
    have he : c%10+(5+(c+k)/10)%10=5 := by
      rcases hac with rfl|rfl
      all_goals simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using h2
    exact Or.inl ⟨rfl,remaining42_phase44_tail5_scalar c k hc hk he⟩
  · subst b
    have he : (c+1)%10+(14+(c+k)/10)%10=5 := by
      rcases hac with rfl|rfl
      all_goals simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using h2
    rcases remaining42_phase44_tail14_scalar c k hc hk he with hc0|⟨hc9,hk1⟩
    · exact Or.inr (Or.inl ⟨rfl,hc0⟩)
    · exact Or.inr (Or.inr ⟨rfl,hc9,hk1⟩)

private theorem remaining42_phase43_sources_scalar (a b c k x y z : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hx : x=3 ∨ x=12)
    (hyz : (y=5 ∧ z=0) ∨ (y=14 ∧ z=0) ∨ (y=14 ∧ z=9))
    (hq : (a+(b+(c+k)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+k)/10)/10)%10=x)
    (h1 : (b+a/10)%10+(b+(c+k)/10)%10=y)
    (h2 : (c+(b+a/10)/10)%10+(c+k)%10=z) :
    a=1 ∨ (x=12 ∧ a=6 ∧
      ((y=5 ∧ z=0 ∧ b=2 ∧ c=10 ∧ k=0) ∨
       (y=14 ∧ z=0 ∧ b=7 ∧ c=0 ∧ k=0) ∨
       (y=14 ∧ z=9 ∧ b=7 ∧ c=4 ∧ k=1))) := by
  have hs : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10≤1 := by omega
  have hal : a/10=0 := by omega
  have hda := Nat.mod_add_div a 10
  have hea := Nat.mod_add_div (a+(b+(c+k)/10)/10) 10
  rw [hal] at hda
  rw [hq] at hea
  rcases hx with hx3|hx12
  · left
    omega
  · have ha6 : a=6 := by omega
    have hr0 : (b+(c+k)/10)/10=0 := by omega
    have hbq : b/10=0 := by omega
    have hdb := Nat.mod_add_div b 10
    have hbr := Nat.mod_add_div (b+(c+k)/10) 10
    rw [hbq] at hdb
    rw [hr0] at hbr
    rw [hal,Nat.add_zero] at h1 h2
    rw [hbq,Nat.add_zero] at h2
    refine Or.inr ⟨hx12,ha6,?_⟩
    rcases hyz with ⟨hy5,hz0⟩|⟨hy14,hz0⟩|⟨hy14,hz9⟩
    · have hb2 : b=2 := by omega
      have hs1 : (c+k)/10=1 := by omega
      have hdc := Nat.mod_add_div c 10
      have hck := Nat.mod_add_div (c+k) 10
      rw [hs1] at hck
      have hcq : c/10=0 ∨ c/10=1 := by omega
      left
      refine ⟨hy5,hz0,hb2,?_⟩
      rcases hcq with hcq|hcq
      all_goals rw [hcq] at hdc
      all_goals omega
    · have hb7 : b=7 := by omega
      have hs0 : (c+k)/10=0 := by omega
      have hcq : c/10=0 := by omega
      have hdc := Nat.mod_add_div c 10
      have hck := Nat.mod_add_div (c+k) 10
      rw [hcq] at hdc
      rw [hs0] at hck
      exact Or.inr (Or.inl ⟨hy14,hz0,hb7,by omega⟩)
    · have hb7 : b=7 := by omega
      have hs0 : (c+k)/10=0 := by omega
      have hcq : c/10=0 := by omega
      have hdc := Nat.mod_add_div c 10
      have hck := Nat.mod_add_div (c+k) 10
      rw [hcq] at hdc
      rw [hs0] at hck
      exact Or.inr (Or.inr ⟨hy14,hz9,hb7,by omega⟩)

private theorem remaining42_phase42_head6_cases (a r : Nat)
    (ha : a≤18) (hr : r≤1)
    (h0 : a%10+(5+(a+r)/10)=6) : a=1 ∨ a=10 := by
  have hl : a/10=0 ∨ a/10=1 := by omega
  have he : (a+r)/10=0 ∨ (a+r)/10=1 := by omega
  have hd := Nat.mod_add_div a 10
  rcases hl with hl|hl <;> rcases he with he|he
  all_goals
    rw [hl] at hd
    rw [he] at h0
    omega

private theorem remaining42_phase42_no67_small_scalar (a b c k z : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) (hz : z≤4)
    (h0 : a%10+(5+(a+(b+(c+k)/10)/10)/10)=6)
    (h1 : (b+a/10)%10+(a+(b+(c+k)/10)/10)%10=7)
    (h2 : (c+(b+a/10)/10)%10+(b+(c+k)/10)%10=z) : False := by
  have hs : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10≤1 := by omega
  have hac := remaining42_phase42_head6_cases a ((b+(c+k)/10)/10) ha hr h0
  have hbc : b=6 ∨ b=15 := by
    rcases hac with ha1|ha10
    · subst a
      have hm : (1+(b+(c+k)/10)/10)%10=1+(b+(c+k)/10)/10 := by omega
      simp only [Nat.reduceDiv,Nat.add_zero] at h1
      rw [hm] at h1
      have hbq : b/10=0 ∨ b/10=1 := by omega
      have hrq : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
      have hd := Nat.mod_add_div b 10
      rcases hbq with hbq|hbq <;> rcases hrq with hrq|hrq
      all_goals
        rw [hbq] at hd
        rw [hrq] at h1
        omega
    · subst a
      have hm : (10+(b+(c+k)/10)/10)%10=(b+(c+k)/10)/10 := by omega
      simp only [Nat.reduceDiv] at h1
      rw [hm] at h1
      have hbq : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
      have hrq : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
      have hd := Nat.mod_add_div (b+1) 10
      rcases hbq with hbq|hbq <;> rcases hrq with hrq|hrq
      all_goals
        rw [hbq] at hd
        rw [hrq] at h1
        omega
  rcases hbc with hb6|hb15
  · subst b
    have he : c%10+(6+(c+k)/10)%10=z := by
      rcases hac with rfl|rfl
      all_goals simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero] using h2
    have hm : (6+(c+k)/10)%10=6+(c+k)/10 := by omega
    rw [hm] at he
    omega
  · subst b
    have he : (c+1)%10+(15+(c+k)/10)%10=z := by
      rcases hac with rfl|rfl
      all_goals simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero] using h2
    have hm : (15+(c+k)/10)%10=5+(c+k)/10 := by omega
    rw [hm] at he
    omega

private theorem remaining42_phase42_tail1_scalar (c k : Nat)
    (hc : c≤18) (hk : k≤1)
    (he : c%10+(1+(c+k)/10)%10=10) :
    (c=9 ∧ k=0) ∨ c=18 := by
  have hs : (c+k)/10≤1 := by omega
  have hm : (1+(c+k)/10)%10=1+(c+k)/10 := by omega
  rw [hm] at he
  have hsc : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have hcc : c/10=0 ∨ c/10=1 := by omega
  have hd := Nat.mod_add_div c 10
  rcases hsc with hsc|hsc <;> rcases hcc with hcc|hcc
  all_goals
    rw [hcc] at hd
    rw [hsc] at he
    omega

private theorem remaining42_phase42_tail10_scalar (c k : Nat)
    (hc : c≤18) (hk : k≤1)
    (he : (c+1)%10+(10+(c+k)/10)%10=10) : c=18 := by
  have hs : (c+k)/10≤1 := by omega
  have hm : (10+(c+k)/10)%10=(c+k)/10 := by omega
  rw [hm] at he
  have hrem : (c+1)%10<10 := Nat.mod_lt _ (by decide)
  have hs1 : (c+k)/10=1 := by omega
  have hcc : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
  have hd := Nat.mod_add_div (c+1) 10
  rcases hcc with hcc|hcc
  all_goals rw [hcc] at hd
  all_goals omega

private theorem remaining42_phase42_sources6210_scalar (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : a%10+(5+(a+(b+(c+k)/10)/10)/10)=6)
    (h1 : (b+a/10)%10+(a+(b+(c+k)/10)/10)%10=2)
    (h2 : (c+(b+a/10)/10)%10+(b+(c+k)/10)%10=10) :
    (a=1 ∨ a=10) ∧
      ((b=1 ∧ c=9 ∧ k=0) ∨ (b=1 ∧ c=18) ∨ (b=10 ∧ c=18)) := by
  have hs : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10≤1 := by omega
  have hac := remaining42_phase42_head6_cases a ((b+(c+k)/10)/10) ha hr h0
  have hbc : b=1 ∨ b=10 := by
    rcases hac with ha1|ha10
    · subst a
      have hm : (1+(b+(c+k)/10)/10)%10=1+(b+(c+k)/10)/10 := by omega
      simp only [Nat.reduceDiv,Nat.add_zero] at h1
      rw [hm] at h1
      have hbq : b/10=0 ∨ b/10=1 := by omega
      have hrq : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
      have hd := Nat.mod_add_div b 10
      rcases hbq with hbq|hbq <;> rcases hrq with hrq|hrq
      all_goals
        rw [hbq] at hd
        rw [hrq] at h1
        omega
    · subst a
      have hm : (10+(b+(c+k)/10)/10)%10=(b+(c+k)/10)/10 := by omega
      simp only [Nat.reduceDiv] at h1
      rw [hm] at h1
      have hbq : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
      have hrq : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
      have hd := Nat.mod_add_div (b+1) 10
      rcases hbq with hbq|hbq <;> rcases hrq with hrq|hrq
      all_goals
        rw [hbq] at hd
        rw [hrq] at h1
        omega
  refine ⟨hac,?_⟩
  rcases hbc with hb1|hb10
  · subst b
    have he : c%10+(1+(c+k)/10)%10=10 := by
      rcases hac with rfl|rfl
      all_goals simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero] using h2
    rcases remaining42_phase42_tail1_scalar c k hc hk he with ⟨hc9,hk0⟩|hc18
    · exact Or.inl ⟨rfl,hc9,hk0⟩
    · exact Or.inr (Or.inl ⟨rfl,hc18⟩)
  · subst b
    have he : (c+1)%10+(10+(c+k)/10)%10=10 := by
      rcases hac with rfl|rfl
      all_goals simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero] using h2
    exact Or.inr (Or.inr ⟨rfl,remaining42_phase42_tail10_scalar c k hc hk he⟩)

/-- The surviving phase46 prefix16,10 has one phase43 triple.
The phase42 predecessor retains six correlated three-cell families. -/
theorem phases42_43_44_45_prefix1610_sources
    (A B C D T : List Nat) (hlen : 3≤D.length)
    (h42 : Accept closing42 A B) (h43 : Accept closing43 B C)
    (h44 : Accept closing44 C D) (h45 : Accept closing45 D (16::10::T)) :
    ∃ F G H I a b c,
      bounded F ∧ bounded G ∧ bounded H ∧ bounded I ∧
      D=8::8::5::F ∧ C=12::5::0::G ∧ B=6::2::10::H ∧ A=a::b::c::I ∧
      exitCarry F.reverse 0=0 ∧ exitCarry H.reverse 0=0 ∧
      (a=1 ∨ a=10) ∧
      ((b=1 ∧ c=9 ∧ exitCarry I.reverse 0=0) ∨
       (b=1 ∧ c=18) ∨ (b=10 ∧ c=18)) := by
  obtain ⟨d,e,f,F,rfl,bF,hd,he,hf,hkf,hqf,hhf,hsf,htf⟩ :=
    remaining42_phase45_three_cell_formula D T 16 10 hlen h45
  obtain ⟨hd8,he8,hf5,hFcarry⟩ := remaining42_phase45_prefix1610_scalar
    d e f (exitCarry F.reverse 0) hd he hf hkf hqf hhf hsf htf
  subst d
  subst e
  subst f
  obtain ⟨x,y,z,G,rfl,bG,hx,hy,hz,hkg,hhg,hsg,htg⟩ :=
    remaining42_phase44_three_cell_formula C F 8 5 h44
  obtain ⟨hxc,hyzc⟩ := remaining42_phase44_prefix885_scalar
    x y z (exitCarry G.reverse 1) hx hy hz hkg hhg hsg htg
  have hyz : (y=5 ∧ z=0) ∨ (y=14 ∧ z=0) ∨ (y=14 ∧ z=9) := by
    rcases hyzc with h5|h140|⟨hy14,hz9,_⟩
    · exact Or.inl h5
    · exact Or.inr (Or.inl h140)
    · exact Or.inr (Or.inr ⟨hy14,hz9⟩)
  obtain ⟨u,v,w,H,rfl,bH,hu,hv,hw,hkh,hqh,hhh,hsh,hth⟩ :=
    remaining42_phase43_three_cell_formula B G x y z h43
  have hbranches := remaining42_phase43_sources_scalar
    u v w (exitCarry H.reverse 0) x y z hu hv hw hkh hxc hyz hqh hhh hsh hth
  rcases hbranches with hu1|⟨hx12,hu6,hpaths⟩
  · subst u
    obtain ⟨p,q,r,I,hA,bI,hp,hq,hr,hki,hhi,_,_⟩ :=
      remaining42_phase42_three_cell_formula A H 1 v w h42
    omega
  · subst x
    subst u
    rcases hpaths with ⟨hy5,hz0,hv2,hw10,hHcarry⟩|
        ⟨hy14,hz0,hv7,hw0,hHcarry⟩|⟨hy14,hz9,hv7,hw4,hHcarry⟩
    · subst y
      subst z
      subst v
      subst w
      obtain ⟨a,b,c,I,rfl,bI,ha,hb,hc,hki,hhi,hsi,hti⟩ :=
        remaining42_phase42_three_cell_formula A H 6 2 10 h42
      obtain ⟨hac,hbc⟩ := remaining42_phase42_sources6210_scalar
        a b c (exitCarry I.reverse 0) ha hb hc hki hhi hsi hti
      exact ⟨F,G,H,I,a,b,c,bF,bG,bH,bI,rfl,(by simp [hHcarry]),rfl,rfl,hFcarry,hHcarry,hac,hbc⟩
    · subst v
      subst w
      obtain ⟨a,b,c,I,hA,bI,ha,hb,hc,hki,hhi,hsi,hti⟩ :=
        remaining42_phase42_three_cell_formula A H 6 7 0 h42
      exact False.elim (remaining42_phase42_no67_small_scalar
        a b c (exitCarry I.reverse 0) 0 ha hb hc hki (by decide) hhi hsi hti)
    · subst v
      subst w
      obtain ⟨a,b,c,I,hA,bI,ha,hb,hc,hki,hhi,hsi,hti⟩ :=
        remaining42_phase42_three_cell_formula A H 6 7 4 h42
      exact False.elim (remaining42_phase42_no67_small_scalar
        a b c (exitCarry I.reverse 0) 4 ha hb hc hki (by decide) hhi hsi hti)

/-- Every original phase50 prefix6,9 carries the unique phase43 triple6,2,10.
All eight actual edges, complete tails and the three original laps are retained. -/
theorem first228_phase50_prefix69_phase43_prefix6210
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h50 : Q ((76*k.val+202)%228)=6::9::T) :
    ∃ F G H I U J V W a b c,
      bounded F ∧ bounded G ∧ bounded H ∧ bounded I ∧
      bounded U ∧ bounded J ∧ bounded V ∧ bounded W ∧
      Q ((76*k.val+194)%228)=a::b::c::I ∧
      Q ((76*k.val+195)%228)=6::2::10::H ∧
      Q ((76*k.val+196)%228)=12::5::0::G ∧
      Q ((76*k.val+197)%228)=8::8::5::F ∧
      Q ((76*k.val+198)%228)=16::10::U ∧
      Q ((76*k.val+199)%228)=14::8::J ∧
      Q ((76*k.val+200)%228)=9::18::V ∧
      Q ((76*k.val+201)%228)=2::9::W ∧
      exitCarry F.reverse 0=0 ∧ exitCarry H.reverse 0=0 ∧
      exitCarry J.reverse 0=1 ∧ exitCarry W.reverse 0=1 ∧
      (a=1 ∨ a=10) ∧
      ((b=1 ∧ c=9 ∧ exitCarry I.reverse 0=0) ∨
       (b=1 ∧ c=18) ∨ (b=10 ∧ c=18)) ∧
      Accept closing42 (a::b::c::I) (6::2::10::H) ∧
      Accept closing43 (6::2::10::H) (12::5::0::G) ∧
      Accept closing44 (12::5::0::G) (8::8::5::F) ∧
      Accept closing45 (8::8::5::F) (16::10::U) ∧
      Accept closing46 (16::10::U) (14::8::J) ∧
      Accept closing47 (14::8::J) (9::18::V) ∧
      Accept closing48 (9::18::V) (2::9::W) ∧
      Accept closing49 (2::9::W) (6::9::T) := by
  obtain ⟨U,J,V,W,bU,bJ,bV,bW,hU,hJ,hV,hW,hJcarry,hWcarry,e46,e47,e48,e49⟩ :=
    first228_phase50_prefix69_phase46_prefix1610 Q h k T h50
  have hJlen : 1≤J.length := by
    cases J with
    | nil => simp [exitCarry] at hJcarry
    | cons j J => simp
  have hn46 := accepted_length closing46 (16::10::U) (14::8::J) (by decide) e46
  simp only [List.length_cons] at hn46
  have hlen46 : 3≤(Q ((76*k.val+198)%228)).length := by
    rw [hU]
    simp only [List.length_cons]
    omega
  let s := (76*k.val+194)%228
  have hk := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hs4 : s+4<228 := by dsimp [s]; omega
  have hm0 : s%76=42 := by dsimp [s]; omega
  have hm1 : (s+1)%76=43 := by dsimp [s]; omega
  have hm2 : (s+2)%76=44 := by dsimp [s]; omega
  have hm3 : (s+3)%76=45 := by dsimp [s]; omega
  have hi1 : s+1=(76*k.val+195)%228 := by dsimp [s]; omega
  have hi2 : s+2=(76*k.val+196)%228 := by dsimp [s]; omega
  have hi3 : s+3=(76*k.val+197)%228 := by dsimp [s]; omega
  have hi4 : s+4=(76*k.val+198)%228 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have e42 : Accept closing42 (Q s) (Q (s+1)) := by
    simpa only [hm0,table42,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have e43 : Accept closing43 (Q (s+1)) (Q (s+2)) := by
    have hn : s+1+1=s+2 := by omega
    simpa only [hm1,table43,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have e44 : Accept closing44 (Q (s+2)) (Q (s+3)) := by
    have hn : s+2+1=s+3 := by omega
    simpa only [hm2,table44,hn,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3] using hl (s+2) hs2
  have e45 : Accept closing45 (Q (s+3)) (Q (s+4)) := by
    have hn : s+3+1=s+4 := by omega
    simpa only [hm3,table45,hn,Nat.mod_eq_of_lt hs3,Nat.mod_eq_of_lt hs4] using hl (s+3) hs3
  have hn45 := accepted_length closing45 (Q (s+3)) (Q (s+4)) (by decide) e45
  have hlen45 : 3≤(Q (s+3)).length := by rw [←hi4] at hlen46; omega
  have ht : Q (s+4)=16::10::U := by rw [hi4]; exact hU
  rw [ht] at e45
  obtain ⟨F,G,H,I,a,b,c,bF,bG,bH,bI,hD,hC,hB,hA,hFcarry,hHcarry,hac,hbc⟩ :=
    phases42_43_44_45_prefix1610_sources
      (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) U hlen45 e42 e43 e44 e45
  have hI : Q ((76*k.val+194)%228)=a::b::c::I := by simpa only [s] using hA
  have hH : Q ((76*k.val+195)%228)=6::2::10::H := by rw [←hi1]; exact hB
  have hG : Q ((76*k.val+196)%228)=12::5::0::G := by rw [←hi2]; exact hC
  have hF : Q ((76*k.val+197)%228)=8::8::5::F := by rw [←hi3]; exact hD
  rw [hA,hB] at e42
  rw [hB,hC] at e43
  rw [hC,hD] at e44
  rw [hD] at e45
  exact ⟨F,G,H,I,U,J,V,W,a,b,c,bF,bG,bH,bI,bU,bJ,bV,bW,
    hI,hH,hG,hF,hU,hJ,hV,hW,hFcarry,hHcarry,hJcarry,hWcarry,
    hac,hbc,e42,e43,e44,e45,e46,e47,e48,e49⟩

#print axioms phases42_43_44_45_prefix1610_sources
#print axioms first228_phase50_prefix69_phase43_prefix6210
end N228ClosingPrefix85
