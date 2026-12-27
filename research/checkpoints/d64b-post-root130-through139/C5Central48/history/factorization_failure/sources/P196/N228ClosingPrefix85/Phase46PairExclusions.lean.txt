import P196.N228ClosingPrefix85.Phase48FurtherPairExclusions

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

def closing46 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,0,0,[4],[6],[],true,true,[5],[7],[],true,true,[],[5]⟩
def closing47 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame := f1

theorem table46 : tableFrame 46=closing46 := rfl
theorem table47 : tableFrame 47=closing47 := rfl

private theorem phase46_two_cell_formula (A T : List Nat) (x y : Nat)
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

private theorem phase46_pair_bounds_scalar (a b k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+(6+(a+(b+k)/10)/10)=x)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=y) :
    (x=11 → 3≤y) ∧ (x=9 → y≤12) ∧ (x=12 → 4≤y) := by
  have hr : (b+k)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have he : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  have hd := Nat.mod_add_div (a+1) 10
  have heq := Nat.mod_add_div (a+(b+k)/10) 10
  have hbm : (b+(a+1)/10)%10<10 := Nat.mod_lt _ (by decide)
  refine ⟨?_,?_,?_⟩
  · intro hx
    rcases hl with hl|hl <;> rcases he with he|he
    all_goals
      rw [hl] at hd
      rw [he] at heq
      omega
  · intro hx
    rcases hl with hl|hl <;> rcases he with he|he
    all_goals
      rw [hl] at hd
      rw [he] at heq
      omega
  · intro hx
    rcases hl with hl|hl <;> rcases he with he|he
    all_goals
      rw [hl] at hd
      rw [he] at heq
      omega

private theorem phase46_pair_bounds (A T : List Nat) (x y : Nat)
    (h46 : Accept closing46 A (x::y::T)) :
    (x=11 → 3≤y) ∧ (x=9 → y≤12) ∧ (x=12 → 4≤y) := by
  obtain ⟨a,b,F,rfl,bF,ha,hb,hk,h0,h1⟩ :=
    phase46_two_cell_formula A T x y h46
  exact phase46_pair_bounds_scalar a b (exitCarry F.reverse 0) x y ha hb hk h0 h1

private theorem phase47_two_cell_formula (A T : List Nat) (x y : Nat)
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

private theorem phase47_forbidden_sources_scalar (a b k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hq : (a+(b+k)/10)/10=1)
    (h0 : (a+1)%10+(a+(b+k)/10)%10=x)
    (h1 : (b+(a+1)/10)%10+(b+k)%10=y)
    (hbad : (x=3 ∧ y=3) ∨ (x=5 ∧ y=1) ∨ (x=5 ∧ y=4) ∨
      (x=0 ∧ y=9) ∨ (x=0 ∧ y=18)) :
    (a=11 ∧ b=1 ∧ k=0) ∨ (a=12 ∧ b=0 ∧ k=0) ∨
      (a=12 ∧ b=1 ∧ k=1) ∨ (a=9 ∧ b=14 ∧ k=0) ∨
      (a=9 ∧ b=18 ∧ k=1) := by
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
  have hbq : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
  have hda := Nat.mod_add_div (a+1) 10
  have hea := Nat.mod_add_div (a+(b+k)/10) 10
  have hdb := Nat.mod_add_div (b+(a+1)/10) 10
  have hdk := Nat.mod_add_div (b+k) 10
  rw [hq] at hea
  rcases hbad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    rcases hl with hl|hl <;> rcases hr with hr|hr <;> rcases hbq with hbq|hbq
  all_goals
    rw [hl] at hda
    rw [hr] at hdk
    rw [hbq] at hdb
    omega

/-- Five phase48 target pairs contradict the actual immediately preceding
phase46/47 edges. The phase47 guard is the reverse high carry1. -/
theorem phases46_47_no_forbidden_pairs (A B T : List Nat) (x y : Nat)
    (h46 : Accept closing46 A B) (h47 : Accept closing47 B (x::y::T))
    (hbad : (x=3 ∧ y=3) ∨ (x=5 ∧ y=1) ∨ (x=5 ∧ y=4) ∨
      (x=0 ∧ y=9) ∨ (x=0 ∧ y=18)) : False := by
  obtain ⟨a,b,F,rfl,bF,ha,hb,hk,hq,h0,h1⟩ :=
    phase47_two_cell_formula B T x y h47
  have hbounds := phase46_pair_bounds A F a b h46
  have hs := phase47_forbidden_sources_scalar
    a b (exitCarry F.reverse 0) x y ha hb hk hq h0 h1 hbad
  rcases hs with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · have hy := hbounds.1 ha
    omega
  · have hy := hbounds.2.2 ha
    omega
  · have hy := hbounds.2.2 ha
    omega
  · have hy := hbounds.2.1 ha
    omega
  · have hy := hbounds.2.1 ha
    omega

/-- These exclusions apply separately to all three original laps. -/
theorem first228_phase48_no_forbidden_pairs
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (x y : Nat)
    (h48 : Q ((76*k.val+200)%228)=x::y::T)
    (hbad : (x=3 ∧ y=3) ∨ (x=5 ∧ y=1) ∨ (x=5 ∧ y=4) ∨
      (x=0 ∧ y=9) ∨ (x=0 ∧ y=18)) : False := by
  let s : Nat := (76*k.val+198)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=46 := by dsimp [s]; omega
  have hm1 : (s+1)%76=47 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hr : (76*k.val+200)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he46 : Accept closing46 (Q s) (Q (s+1)) := by
    simpa only [hm0,table46,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he47 : Accept closing47 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table47,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht : Q (s+2)=x::y::T := by simpa only [hr] using h48
  have he47' : Accept closing47 (Q (s+1)) (x::y::T) := by
    simpa only [ht] using he47
  exact phases46_47_no_forbidden_pairs (Q s) (Q (s+1)) T x y he46 he47' hbad

private theorem phase48_two_cell_formula (A T : List Nat) (x y : Nat)
    (h48 : Accept closing48 A (x::y::T)) :
    ∃ a b F, A=a::b::F ∧ bounded F ∧ a≤18 ∧ b≤18 ∧
      exitCarry F.reverse 1≤1 ∧
      (a+1)%10+(1+(a+(b+exitCarry F.reverse 1)/10)/10)=x ∧
      (b+(a+1)/10)%10+(a+(b+exitCarry F.reverse 1)/10)%10=y := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, A=a::b::F := by
    have hn := accepted_length closing48 A (x::y::T) (by decide) h48
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h48.1 a (by simp)
  have hb : b≤18 := h48.1 b (by simp)
  have bF : bounded F := fun z hz => h48.1 z (by simp [hz])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have hr : (b+exitCarry F.reverse 1)/10≤1 := by omega
  have he : (a+(b+exitCarry F.reverse 1)/10)/10=0 ∨
      (a+(b+exitCarry F.reverse 1)/10)/10=1 := by omega
  have hp := take_window_prefix closing48 [a,b] F
  have hw := h48.2.2.1
  change frameWindow closing48 ([a,b]++F)=[]++(x::y::T)++[5] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing48 [a,b] (exitCarry F.reverse 1)=[x,y] := by
    simpa [closing48] using hp.symm
  have hp1 :
      [(a+1)%10+(1+(a+(b+exitCarry F.reverse 1)/10)/10),
       (b+(a+1)/10)%10+(a+(b+exitCarry F.reverse 1)/10)%10]=[x,y] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing48,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,F,rfl,bF,ha,hb,hk,hp1.1,hp1.2.1⟩

private theorem phase48_pair_bounds_scalar (a b k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+(1+(a+(b+k)/10)/10)=x)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=y) :
    (x=5 → 2≤y) ∧ (x=2 → y≤10) ∧ (x=7 → 4≤y) := by
  have hr : (b+k)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have he : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  have hd := Nat.mod_add_div (a+1) 10
  have heq := Nat.mod_add_div (a+(b+k)/10) 10
  have hbm : (b+(a+1)/10)%10<10 := Nat.mod_lt _ (by decide)
  refine ⟨?_,?_,?_⟩
  · intro hx
    rcases hl with hl|hl <;> rcases he with he|he
    all_goals
      rw [hl] at hd
      rw [he] at heq
      omega
  · intro hx
    rcases hl with hl|hl <;> rcases he with he|he
    all_goals
      rw [hl] at hd
      rw [he] at heq
      omega
  · intro hx
    rcases hl with hl|hl <;> rcases he with he|he
    all_goals
      rw [hl] at hd
      rw [he] at heq
      omega

private theorem phase48_pair_bounds (A T : List Nat) (x y : Nat)
    (h48 : Accept closing48 A (x::y::T)) :
    (x=5 → 2≤y) ∧ (x=2 → y≤10) ∧ (x=7 → 4≤y) := by
  obtain ⟨a,b,F,rfl,bF,ha,hb,hk,h0,h1⟩ :=
    phase48_two_cell_formula A T x y h48
  exact phase48_pair_bounds_scalar a b (exitCarry F.reverse 1) x y ha hb hk h0 h1

private theorem phase49_two_cell_formula_for_restriction (A T : List Nat) (x y : Nat)
    (h49 : Accept closing49 A (x::y::T)) :
    ∃ a b F, A=a::b::F ∧ bounded F ∧ a≤18 ∧ b≤18 ∧
      exitCarry F.reverse 0≤1 ∧
      (a+(b+exitCarry F.reverse 0)/10)/10=0 ∧
      (a+1)%10+(a+(b+exitCarry F.reverse 0)/10)%10=x ∧
      (b+(a+1)/10)%10+(b+exitCarry F.reverse 0)%10=y := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, A=a::b::F := by
    have hn := accepted_length closing49 A (x::y::T) (by decide) h49
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h49.1 a (by simp)
  have hb : b≤18 := h49.1 b (by simp)
  have bF : bounded F := fun z hz => h49.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hhi : exitCarry (a::b::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::b::F).reverse 0=0
    · exact hz
    · have hg := h49.2.1
      change (if exitCarry (a::b::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+(b+exitCarry F.reverse 0)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing49 [a,b] F
  have hw := h49.2.2.1
  change frameWindow closing49 ([a,b]++F)=[]++(x::y::T)++[10] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing49 [a,b] (exitCarry F.reverse 0)=[x,y] := by
    simpa [closing49,f5] using hp.symm
  have hp1 :
      [(a+1)%10+(a+(b+exitCarry F.reverse 0)/10)%10,
       (b+(a+1)/10)%10+(b+exitCarry F.reverse 0)%10]=[x,y] := by
    simpa [prefixFrame,closing49,f5,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,F,rfl,bF,ha,hb,hk,hq,hp1.1,hp1.2.1⟩

private theorem phase49_prefix69_sources_scalar (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hq : (a+(b+k)/10)/10=0)
    (h0 : (a+1)%10+(a+(b+k)/10)%10=6)
    (h1 : (b+(a+1)/10)%10+(b+k)%10=9) :
    a=2 ∧ (b=9 ∨ b=14) ∧ k=1 := by
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
  have hbq : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
  have hda := Nat.mod_add_div (a+1) 10
  have hea := Nat.mod_add_div (a+(b+k)/10) 10
  have hdb := Nat.mod_add_div (b+(a+1)/10) 10
  have hdk := Nat.mod_add_div (b+k) 10
  rw [hq] at hea
  rcases hl with hl|hl <;> rcases hr with hr|hr <;> rcases hbq with hbq|hbq
  all_goals
    rw [hl] at hda
    rw [hr] at hdk
    rw [hbq] at hdb
    omega

private theorem phase48_prefix29_sources_scalar (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+(1+(a+(b+k)/10)/10)=2)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=9) :
    (a=0 ∧ b=9) ∨ (a=0 ∧ b=18) ∨ (a=9 ∧ b=18) := by
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
  have he : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  have hbq : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
  have hda := Nat.mod_add_div (a+1) 10
  have hea := Nat.mod_add_div (a+(b+k)/10) 10
  have hdb := Nat.mod_add_div (b+(a+1)/10) 10
  have hdk := Nat.mod_add_div (b+k) 10
  rcases hl with hl|hl <;> rcases hr with hr|hr <;>
    rcases he with he|he <;> rcases hbq with hbq|hbq
  all_goals
    rw [hl] at hda
    rw [he] at hea
    rw [hbq] at hdb
    rw [hr] at hdk
    omega

/-- The surviving phase50 prefix6,9 has a unique two-cell phase48
prefix9,18 and phase49 prefix2,9. Both full original edges remain attached,
and the reverse carry1 belongs to the actual phase49 remainder G. -/
theorem first228_phase50_prefix69_earlier_source
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h50 : Q ((76*k.val+202)%228)=6::9::T) :
    ∃ F G, bounded F ∧ bounded G ∧
      Q ((76*k.val+200)%228)=9::18::F ∧
      Q ((76*k.val+201)%228)=2::9::G ∧
      exitCarry G.reverse 0=1 ∧
      Accept closing48 (9::18::F) (2::9::G) ∧
      Accept closing49 (2::9::G) (6::9::T) := by
  let s : Nat := (76*k.val+200)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=48 := by dsimp [s]; omega
  have hm1 : (s+1)%76=49 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hr1 : (76*k.val+201)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+202)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he48 : Accept closing48 (Q s) (Q (s+1)) := by
    simpa only [hm0,table48,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he49 : Accept closing49 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table49,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht : Q (s+2)=6::9::T := by simpa only [hr2] using h50
  have he49' : Accept closing49 (Q (s+1)) (6::9::T) := by
    simpa only [ht] using he49
  obtain ⟨a,b,G,hG,bG,ha,hb,hkc,hq,h0,h1⟩ :=
    phase49_two_cell_formula_for_restriction (Q (s+1)) T 6 9 he49'
  obtain ⟨ha2,hbc,hGcarry⟩ :=
    phase49_prefix69_sources_scalar a b (exitCarry G.reverse 0) ha hb hkc hq h0 h1
  subst a
  have h48b : Accept closing48 (Q s) (2::b::G) := by
    simpa only [hG] using he48
  have hb10 := (phase48_pair_bounds (Q s) G 2 b h48b).2.1 rfl
  have hb9 : b=9 := by omega
  subst b
  obtain ⟨a,b,F,hF,bF,ha,hb,hkc,h0,h1⟩ :=
    phase48_two_cell_formula (Q s) G 2 9 h48b
  have hcases := phase48_prefix29_sources_scalar
    a b (exitCarry F.reverse 1) ha hb hkc h0 h1
  rcases hcases with ⟨ha0,hb9⟩|⟨ha0,hb18⟩|⟨ha9,hb18⟩
  · have hbad : Q ((76*k.val+200)%228)=0::9::F := by
      simpa only [s,ha0,hb9] using hF
    exact False.elim (first228_phase48_no_forbidden_pairs Q h k F 0 9 hbad
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
  · have hbad : Q ((76*k.val+200)%228)=0::18::F := by
      simpa only [s,ha0,hb18] using hF
    exact False.elim (first228_phase48_no_forbidden_pairs Q h k F 0 18 hbad
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))))
  · have hF' : Q s=9::18::F := by simpa only [ha9,hb18] using hF
    have h48' : Accept closing48 (9::18::F) (2::9::G) := by
      simpa only [hF'] using h48b
    have h49' : Accept closing49 (2::9::G) (6::9::T) := by
      simpa only [hG] using he49'
    exact ⟨F,G,bF,bG,by simpa only [s] using hF',
      by simpa only [hr1] using hG,hGcarry,h48',h49'⟩

private theorem phase49_remaining_sources_scalar (a b k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hq : (a+(b+k)/10)/10=0)
    (h0 : (a+1)%10+(a+(b+k)/10)%10=x)
    (h1 : (b+(a+1)/10)%10+(b+k)%10=y)
    (hxy : (x=11 ∧ y=12) ∨ (x=15 ∧ y=13) ∨ (x=15 ∧ y=18)) :
    (x=11 ∧ y=12 ∧ a=5 ∧ b=6 ∧ k=0) ∨
    (x=15 ∧ y=13 ∧ a=7 ∧ b=6 ∧ k=1) ∨
    (x=15 ∧ y=18 ∧ a=7 ∧ b=9 ∧ k=0) := by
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

private theorem phase48_remaining_sources_scalar (a b k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+(1+(a+(b+k)/10)/10)=x)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=y) :
    ((x=5 ∧ y=6) → (a=3 ∨ a=12) ∧ (b=3 ∨ b=12)) ∧
    ((x=7 ∧ y=6) → (a=5 ∨ a=14) ∧ (b=1 ∨ b=10)) ∧
    ((x=7 ∧ y=9) → (a=5 ∨ a=14) ∧ (b=4 ∨ b=13)) := by
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
  have he : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  have hbq : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
  have hda := Nat.mod_add_div (a+1) 10
  have hea := Nat.mod_add_div (a+(b+k)/10) 10
  have hdb := Nat.mod_add_div (b+(a+1)/10) 10
  have hdk := Nat.mod_add_div (b+k) 10
  refine ⟨?_,?_,?_⟩
  all_goals
    intro hxy
    rcases hxy with ⟨rfl,rfl⟩
    rcases hl with hl|hl <;> rcases hr with hr|hr <;>
      rcases he with he|he <;> rcases hbq with hbq|hbq
  all_goals
    rw [hl] at hda
    rw [he] at hea
    rw [hbq] at hdb
    rw [hr] at hdk
    omega

/-- The other three surviving phase50 pairs each have three phase48
sources. Both complete edges and the actual phase49 tail carry remain. -/
theorem first228_phase50_remaining_earlier_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (x y : Nat)
    (h50 : Q ((76*k.val+202)%228)=x::y::T)
    (hxy : (x=11 ∧ y=12) ∨ (x=15 ∧ y=13) ∨ (x=15 ∧ y=18)) :
    ∃ a b c d F G, bounded F ∧ bounded G ∧
      Q ((76*k.val+200)%228)=a::b::F ∧
      Q ((76*k.val+201)%228)=c::d::G ∧
      Accept closing48 (a::b::F) (c::d::G) ∧
      Accept closing49 (c::d::G) (x::y::T) ∧
      ((x=11 ∧ y=12 ∧ c=5 ∧ d=6 ∧ exitCarry G.reverse 0=0 ∧
        ((a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))) ∨
       (x=15 ∧ y=13 ∧ c=7 ∧ d=6 ∧ exitCarry G.reverse 0=1 ∧
        ((a=5 ∧ b=10) ∨ (a=14 ∧ (b=1 ∨ b=10)))) ∨
       (x=15 ∧ y=18 ∧ c=7 ∧ d=9 ∧ exitCarry G.reverse 0=0 ∧
        ((a=5 ∧ b=13) ∨ (a=14 ∧ (b=4 ∨ b=13))))) := by
  let s : Nat := (76*k.val+200)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=48 := by dsimp [s]; omega
  have hm1 : (s+1)%76=49 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hr1 : (76*k.val+201)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+202)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he48 : Accept closing48 (Q s) (Q (s+1)) := by
    simpa only [hm0,table48,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he49 : Accept closing49 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table49,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht : Q (s+2)=x::y::T := by simpa only [hr2] using h50
  have he49' : Accept closing49 (Q (s+1)) (x::y::T) := by
    simpa only [ht] using he49
  obtain ⟨c,d,G,hG,bG,hc,hd,hGc,hq,h0,h1⟩ :=
    phase49_two_cell_formula_for_restriction (Q (s+1)) T x y he49'
  have hs49 := phase49_remaining_sources_scalar
    c d (exitCarry G.reverse 0) x y hc hd hGc hq h0 h1 hxy
  have he48' : Accept closing48 (Q s) (c::d::G) := by
    simpa only [hG] using he48
  obtain ⟨a,b,F,hF,bF,ha,hb,hFc,h2,h3⟩ :=
    phase48_two_cell_formula (Q s) G c d he48'
  have hs48 := phase48_remaining_sources_scalar
    a b (exitCarry F.reverse 1) c d ha hb hFc h2 h3
  have hF' : Q ((76*k.val+200)%228)=a::b::F := by
    simpa only [s] using hF
  have hnot33 : ¬(a=3 ∧ b=3) := by
    intro hab
    exact first228_phase48_no_forbidden_pairs Q h k F a b hF' (Or.inl hab)
  have hnot51 : ¬(a=5 ∧ b=1) := by
    intro hab
    exact first228_phase48_no_forbidden_pairs Q h k F a b hF'
      (Or.inr (Or.inl hab))
  have hnot54 : ¬(a=5 ∧ b=4) := by
    intro hab
    exact first228_phase48_no_forbidden_pairs Q h k F a b hF'
      (Or.inr (Or.inr (Or.inl hab)))
  have hG' : Q ((76*k.val+201)%228)=c::d::G := by
    simpa only [hr1] using hG
  have he48'' : Accept closing48 (a::b::F) (c::d::G) := by
    simpa only [hF] using he48'
  have he49'' : Accept closing49 (c::d::G) (x::y::T) := by
    simpa only [hG] using he49'
  refine ⟨a,b,c,d,F,G,bF,bG,hF',hG',he48'',he49'',?_⟩
  rcases hs49 with ⟨hx,hy,hc,hd,hcarry⟩|⟨hx,hy,hc,hd,hcarry⟩|⟨hx,hy,hc,hd,hcarry⟩
  · have hsources := hs48.1 ⟨hc,hd⟩
    exact Or.inl ⟨hx,hy,hc,hd,hcarry,by omega⟩
  · have hsources := hs48.2.1 ⟨hc,hd⟩
    exact Or.inr (Or.inl ⟨hx,hy,hc,hd,hcarry,by omega⟩)
  · have hsources := hs48.2.2 ⟨hc,hd⟩
    exact Or.inr (Or.inr ⟨hx,hy,hc,hd,hcarry,by omega⟩)

/-- Projecting the complete earlier-source descriptions leaves ten
possible phase48 pairs on the original phase59 prefix9,11 route.
Each original lap is treated separately; the tails stay arbitrary. -/
theorem first228_phase59_prefix911_phase48_pairs
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    ∃ a b F, bounded F ∧ Q ((76*k.val+200)%228)=a::b::F ∧
      ((a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)) ∨
       (a=5 ∧ b=10) ∨ (a=14 ∧ (b=1 ∨ b=10)) ∨
       (a=9 ∧ b=18) ∨
       (a=5 ∧ b=13) ∨ (a=14 ∧ (b=4 ∨ b=13))) := by
  obtain ⟨F,G,H,x,y,bF,bG,bH,h50,hcases⟩ :=
    first228_phase59_prefix911_phase50_pairs_refined Q h k T h59
  by_cases h69 : x=6 ∧ y=9
  · obtain ⟨hx,hy⟩ := h69
    have h50' : Q ((76*k.val+202)%228)=6::9::H := by
      simpa only [hx,hy] using h50
    obtain ⟨E,D,bE,bD,h48,h49,hcarry,he48,he49⟩ :=
      first228_phase50_prefix69_earlier_source Q h k H h50'
    exact ⟨9,18,E,bE,h48,by omega⟩
  · have hxy : (x=11 ∧ y=12) ∨ (x=15 ∧ y=13) ∨ (x=15 ∧ y=18) := by
      rcases hcases with ⟨h52,h51,hc,hx,hy⟩|⟨h52,h51,hc,hx,hy⟩|⟨h52,h51,hc,hmore⟩
      · exact Or.inl ⟨hx,hy⟩
      · exact Or.inr (Or.inl ⟨hx,hy⟩)
      · rcases hmore with ⟨hx,hy,hcH⟩|⟨hx,hy⟩
        · exact False.elim (h69 ⟨hx,hy⟩)
        · exact Or.inr (Or.inr ⟨hx,hy⟩)
    obtain ⟨a,b,c,d,E,D,bE,bD,h48,h49,he48,he49,hsource⟩ :=
      first228_phase50_remaining_earlier_sources Q h k H x y h50 hxy
    refine ⟨a,b,E,bE,h48,?_⟩
    rcases hsource with ⟨hx,hy,hc,hd,hcarry,hpairs⟩|⟨hx,hy,hc,hd,hcarry,hpairs⟩|⟨hx,hy,hc,hd,hcarry,hpairs⟩
    all_goals omega

#print axioms phases46_47_no_forbidden_pairs
#print axioms first228_phase48_no_forbidden_pairs
#print axioms first228_phase50_prefix69_earlier_source
#print axioms first228_phase50_remaining_earlier_sources
#print axioms first228_phase59_prefix911_phase48_pairs
end N228ClosingPrefix85
