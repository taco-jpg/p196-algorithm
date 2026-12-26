import P196.N228ClosingPrefix85.Phase61Sources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge N228ClosingPrefix856SixEdges
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def prior36 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,1,0,[0],[3],[],true,true,[1],[4],[],true,true,[],[2]⟩

private def prior37 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,0,1,[2],[],[2],true,true,[3],[],[2],false,true,[17],[]⟩

private theorem table36 : tableFrame 36=prior36 := rfl
private theorem table37 : tableFrame 37=prior37 := rfl

private theorem source_three (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P T : List Nat) (x y z : Nat)
    (gf : Geometry f) (h : Accept f P (x::y::z::T)) :
    ∃ a b c A, P=a::b::c::A := by
  have hn := accepted_length f P (x::y::z::T) gf h
  cases P with
  | nil => simp at hn
  | cons a P =>
    cases P with
    | nil => simp at hn
    | cons b P =>
      cases P with
      | nil => simp at hn
      | cons c A => exact ⟨a,b,c,A,rfl⟩

private theorem prefix_three (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (a b c x y z : Nat) (A T : List Nat)
    (hf : f.targetLeft=[])
    (h : Accept f (a::b::c::A) (x::y::z::T)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[x,y,z] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem prefix_three_shifted
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c w x y z : Nat) (A T : List Nat) (hf : f.targetLeft=[w])
    (h : Accept f (a::b::c::A) (x::y::z::T)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[w,x,y] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem formula36_three (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame prior36 [a,b,c] k =
      [a%10+(3+(a+(b+(c+k)/10)/10)/10),
       (b+a/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+a/10)/10)%10+(b+(c+k)/10)%10] := by
  have hcq : (c+k)/10≤1 := by omega
  have hbq : (b+(c+k)/10)/10≤1 := by omega
  have haq : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  rcases haq with haq|haq <;>
    simp [prefixFrame,prior36,digits,exitCarry,haq]

private theorem head36_eight (a p : Nat)
    (ha : a≤18) (hp : p≤1)
    (hs : a%10+(3+(a+p)/10)=8) : a=5 ∨ a=14 := by
  have hd := Nat.mod_add_div a 10
  have hq : a/10=0 ∨ a/10=1 := by omega
  have hg : (a+p)/10=0 ∨ (a+p)/10=1 := by omega
  rcases hq with hq|hq
  all_goals rcases hg with hg|hg
  all_goals rw [hq] at hd
  all_goals rw [hg] at hs
  all_goals omega

private theorem second36_nine (a b q : Nat)
    (ha : a=5 ∨ a=14) (hb : b≤18) (hq : q≤1)
    (hs : (b+a/10)%10+(a+(b+q)/10)%10=9) : b=4 ∨ b=13 := by
  have hg : (b+q)/10=0 ∨ (b+q)/10=1 := by omega
  rcases ha with rfl|rfl
  all_goals rcases hg with hg|hg
  all_goals rw [hg] at hs
  all_goals simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hs
  all_goals omega

/-- The actual phase36 frame cannot output8,9,1: the first two
coefficients force source second4 or13, making its third output at least3. -/
theorem phase36_no_prefix891 (P T : List Nat)
    (h36 : Accept (tableFrame 36) P (8::9::1::T)) : False := by
  have he : Accept prior36 P (8::9::1::T) := by
    simpa only [table36] using h36
  obtain ⟨a,b,c,F,rfl⟩ := source_three prior36 P T 8 9 1 (by decide) he
  have ha : a≤18 := he.1 a (by simp)
  have hb : b≤18 := he.1 b (by simp)
  have hc : c≤18 := he.1 c (by simp)
  have bF : bounded F := fun v hv => he.1 v (by simp [hv])
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := prefix_three prior36 a b c 8 9 1 F T rfl he
  change prefixFrame prior36 [a,b,c] (exitCarry F.reverse 1)=[8,9,1] at hp
  rw [formula36_three a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  have hcq : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hbq : (b+(c+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have haa := head36_eight a ((b+(c+exitCarry F.reverse 1)/10)/10) ha hbq hp.1
  have hbb := second36_nine a b ((c+exitCarry F.reverse 1)/10) haa hb hcq hp.2.1
  have ht := hp.2.2.1
  rcases hbb with rfl|rfl
  · have hm : (4+(c+exitCarry F.reverse 1)/10)%10=
        4+(c+exitCarry F.reverse 1)/10 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at ht
    omega
  · have hm : (13+(c+exitCarry F.reverse 1)/10)%10=
        3+(c+exitCarry F.reverse 1)/10 := by omega
    rw [hm] at ht
    omega

private theorem formula37_three (a b c k : Nat) :
    prefixFrame prior37 [a,b,c] k =
      [(a+1)%10+(a+(b+(c+k)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+k)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+k)%10] := by
  simp [prefixFrame,prior37,digits,exitCarry]

private theorem head37_seventeen (a p : Nat)
    (ha : a≤18) (hp : p≤1) (hg : (a+p)/10=0)
    (hs : (a+1)%10+(a+p)%10=17) : a=8 ∧ p=0 := by
  have hsmall : a+p<10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at hs
  by_cases ha9 : a=9
  · subst a
    simp at hs
    omega
  · have ha8 : a≤8 := by omega
    rw [Nat.mod_eq_of_lt (show a+1<10 by omega)] at hs
    omega

private theorem phase37_prefix182_source (P T : List Nat) (z : Nat)
    (h37 : Accept prior37 P (18::2::z::T)) :
    ∃ F, P=8::9::1::F := by
  obtain ⟨a,b,c,F,rfl⟩ := source_three prior37 P T 18 2 z (by decide) h37
  have ha : a≤18 := h37.1 a (by simp)
  have hb : b≤18 := h37.1 b (by simp)
  have hc : c≤18 := h37.1 c (by simp)
  have bF : bounded F := fun v hv => h37.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hg : exitCarry (a::b::c::F).reverse 0=0 := by
    have hgate := h37.2.1
    change (if exitCarry (a::b::c::F).reverse 0=0 then true else false)=true at hgate
    by_cases he : exitCarry (a::b::c::F).reverse 0=0
    · exact he
    · rw [if_neg he] at hgate
      cases hgate
  rw [high_cons,high_cons,high_cons] at hg
  have hp := prefix_three_shifted prior37 a b c 17 18 2 z F T rfl h37
  change prefixFrame prior37 [a,b,c] (exitCarry F.reverse 0)=[17,18,2] at hp
  rw [formula37_three] at hp
  simp only [List.cons.injEq] at hp
  have hcq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hbq : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  obtain ⟨rfl,hbp0⟩ := head37_seventeen a
    ((b+(c+exitCarry F.reverse 0)/10)/10) ha hbq hg hp.1
  have hsecond : b%10+(b+(c+exitCarry F.reverse 0)/10)%10=18 := by
    simpa using hp.2.1
  have hbdata : b=9 ∧ (c+exitCarry F.reverse 0)/10=0 := by
    have hsmall : b+(c+exitCarry F.reverse 0)/10<10 := by omega
    have hbsmall : b<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hbsmall] at hsecond
    omega
  obtain ⟨rfl,hcq0⟩ := hbdata
  have hthird : c%10+(c+exitCarry F.reverse 0)%10=2 := by
    simpa using hp.2.2.1
  have hcdata : c=1 ∧ exitCarry F.reverse 0=0 := by
    have hsmall : c+exitCarry F.reverse 0<10 := by omega
    have hcsmall : c<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hcsmall] at hthird
    omega
  obtain ⟨rfl,hk0⟩ := hcdata
  exact ⟨F,rfl⟩

/-- Consecutive actual phases36/37 exclude an18,2 prefix with any third
coefficient. The source word is shared by both complete Accept relations. -/
theorem phases36_37_no_prefix182 (P R T : List Nat) (z : Nat)
    (h36 : Accept (tableFrame 36) P R)
    (h37 : Accept (tableFrame 37) R (18::2::z::T)) : False := by
  have he37 : Accept prior37 R (18::2::z::T) := by
    simpa only [table37] using h37
  obtain ⟨F,hR⟩ := phase37_prefix182_source R T z he37
  have he36 : Accept (tableFrame 36) P (8::9::1::F) := by
    simpa only [hR] using h36
  exact phase36_no_prefix891 P F he36

/-- This obstruction applies at the actual phase38 word in every independent
original lap, without width, nonempty-tail or equal-lap assumptions. -/
theorem first228_phase38_no_prefix182
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (z : Nat) :
    Q ((76*k.val+190)%228)≠18::2::z::T := by
  intro h38
  let s : Nat := (76*k.val+188)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm : s%76=36 := by dsimp [s]; omega
  have hm1 : (s+1)%76=37 := by dsimp [s]; omega
  have hr : (76*k.val+190)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he36 : Accept (tableFrame 36) (Q s) (Q (s+1)) := by
    simpa only [hm,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have he37 : Accept (tableFrame 37) (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have hz : Q (s+2)=18::2::z::T := by simpa only [hr] using h38
  rw [hz] at he37
  exact phases36_37_no_prefix182 (Q s) (Q (s+1)) T z he36 he37

private theorem formula61_three (a b c k : Nat) :
    prefixFrame closing61 [a,b,c] k =
      [a%10+(a+(b+(c+k)/10)/10)%10,
       (b+a/10)%10+(b+(c+k)/10)%10,
       (c+(b+a/10)/10)%10+(c+k)%10] := by
  simp [prefixFrame,closing61,closing71,digits,exitCarry]

private theorem head61_fifteen (a p : Nat)
    (ha : a≤18) (hp : p≤1) (hgate : (a+p)/10=1)
    (hs : a%10+(a+p)%10=15) : a=17 ∧ p=1 := by
  have hd := Nat.mod_add_div a 10
  have he := Nat.mod_add_div (a+p) 10
  rw [hgate] at he
  have hqa : a/10=0 ∨ a/10=1 := by omega
  rcases hqa with hqa|hqa <;> rw [hqa] at hd <;> omega

private theorem second61_four_thirteen_six (b q y : Nat)
    (hb : b≤18) (hq : q≤1) (hgate : (b+q)/10=1)
    (hy : y=4 ∨ y=13 ∨ y=6)
    (hs : (b+1)%10+(b+q)%10=y) :
    (y=4 ∧ b=11 ∧ q=1) ∨
      (y=13 ∧ b=16 ∧ q=0) ∨ (y=6 ∧ b=12 ∧ q=1) := by
  have hb9 : 9≤b := by omega
  by_cases hb10 : 10≤b
  · have hdiv : (b+1)/10=1 := by omega
    have hd := Nat.mod_add_div (b+1) 10
    have he := Nat.mod_add_div (b+q) 10
    rw [hdiv] at hd
    rw [hgate] at he
    rcases hy with rfl|rfl|rfl <;> omega
  · have hb' : b=9 := by omega
    subst b
    have hq' : q=1 := by omega
    subst q
    rcases hy with rfl|rfl|rfl <;> simp at hs

private theorem phase61_target15_data (P T : List Nat) (B C : Nat)
    (h61 : Accept closing61 P (15::B::C::T)) :
    ∃ b c F, P=17::b::c::F ∧ bounded F ∧ b≤18 ∧ c≤18 ∧
      exitCarry F.reverse 0≤1 ∧ (b+(c+exitCarry F.reverse 0)/10)/10=1 ∧
      (b+1)%10+(b+(c+exitCarry F.reverse 0)/10)%10=B ∧
      (c+(b+1)/10)%10+(c+exitCarry F.reverse 0)%10=C := by
  obtain ⟨a,b,c,F,rfl⟩ := source_three closing61 P T 15 B C (by decide) h61
  have ha : a≤18 := h61.1 a (by simp)
  have hb : b≤18 := h61.1 b (by simp)
  have hc : c≤18 := h61.1 c (by simp)
  have bF : bounded F := fun v hv => h61.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hfull := exit_bound (a::b::c::F).reverse 0 (by decide)
    (fun v hv => h61.1 v (List.mem_reverse.mp hv))
  have hne : exitCarry (a::b::c::F).reverse 0≠0 := by
    intro hz
    have hg := h61.2.1
    change (if exitCarry (a::b::c::F).reverse 0=0 then false else true)=true at hg
    rw [hz] at hg
    simp at hg
  have hg : exitCarry (a::b::c::F).reverse 0=1 := by omega
  rw [high_cons,high_cons,high_cons] at hg
  have hp := prefix_three closing61 a b c 15 B C F T rfl h61
  change prefixFrame closing61 [a,b,c] (exitCarry F.reverse 0)=[15,B,C] at hp
  rw [formula61_three] at hp
  simp only [List.cons.injEq] at hp
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hbp : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  obtain ⟨rfl,hbp1⟩ :=
    head61_fifteen a ((b+(c+exitCarry F.reverse 0)/10)/10) ha hbp hg hp.1
  have hsecond : (b+1)%10+(b+(c+exitCarry F.reverse 0)/10)%10=B := by
    simpa only [Nat.reduceDiv] using hp.2.1
  have hthird : (c+(b+1)/10)%10+(c+exitCarry F.reverse 0)%10=C := by
    simpa only [Nat.reduceDiv] using hp.2.2.1
  exact ⟨b,c,F,rfl,bF,hb,hc,hk,hbp1,hsecond,hthird⟩

private def prior38 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,1,0,[0],[7],[],true,true,[1],[8],[],true,true,[],[5]⟩

private theorem table38 : tableFrame 38=prior38 := rfl

private theorem formula38_three (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame prior38 [a,b,c] k =
      [(a+1)%10+(7+(a+(b+(c+k)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10] := by
  have hcq : (c+k)/10≤1 := by omega
  have hbq : (b+(c+k)/10)/10≤1 := by omega
  have haq : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  rcases haq with haq|haq <;>
    simp [prefixFrame,prior38,digits,exitCarry,haq]

private theorem head38_seventeen (a p : Nat)
    (ha : a≤18) (hp : p≤1)
    (hs : (a+1)%10+(7+(a+p)/10)=17) : a=18 := by
  have hd := Nat.mod_add_div (a+1) 10
  have hq : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hg : (a+p)/10=0 ∨ (a+p)/10=1 := by omega
  rcases hq with hq|hq
  all_goals rcases hg with hg|hg
  all_goals rw [hq] at hd
  all_goals rw [hg] at hs
  all_goals omega

private theorem second38_eleven (b q : Nat) (hb : b≤18) (hq : q≤1)
    (hs : (b+1)%10+(18+(b+q)/10)%10=11) : b=2 ∨ b=11 := by
  have hg : (b+q)/10=0 ∨ (b+q)/10=1 := by omega
  rcases hg with hg|hg
  all_goals rw [hg] at hs
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hs
  all_goals omega

private theorem third38_nine (b c k : Nat)
    (hb : b=2 ∨ b=11) (hc : c≤18) (hk : k≤1)
    (hs : (c+(b+1)/10)%10+(b+(c+k)/10)%10=9) : c=7 ∨ c=16 := by
  have hg : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  rcases hb with rfl|rfl
  all_goals rcases hg with hg|hg
  all_goals rw [hg] at hs
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hs
  all_goals omega

private theorem phase38_prefix17119_source (P T : List Nat)
    (h38 : Accept prior38 P (17::11::9::T)) :
    ∃ b c A, P=18::b::c::A ∧ bounded A ∧
      (b=2 ∨ b=11) ∧ (c=7 ∨ c=16) := by
  obtain ⟨a,b,c,A,rfl⟩ := source_three prior38 P T 17 11 9 (by decide) h38
  have ha : a≤18 := h38.1 a (by simp)
  have hb : b≤18 := h38.1 b (by simp)
  have hc : c≤18 := h38.1 c (by simp)
  have bA : bounded A := fun v hv => h38.1 v (by simp [hv])
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun v hv => bA v (List.mem_reverse.mp hv))
  have hp := prefix_three prior38 a b c 17 11 9 A T rfl h38
  change prefixFrame prior38 [a,b,c] (exitCarry A.reverse 1)=[17,11,9] at hp
  rw [formula38_three a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  have hcq : (c+exitCarry A.reverse 1)/10≤1 := by omega
  have hbq : (b+(c+exitCarry A.reverse 1)/10)/10≤1 := by omega
  have ha18 := head38_seventeen a ((b+(c+exitCarry A.reverse 1)/10)/10) ha hbq hp.1
  rcases ha18 with rfl
  have hsecond : (b+1)%10+(18+(b+(c+exitCarry A.reverse 1)/10)/10)%10=11 := by
    simpa using hp.2.1
  have hbb := second38_eleven b ((c+exitCarry A.reverse 1)/10) hb hcq hsecond
  have hthird : (c+(b+1)/10)%10+(b+(c+exitCarry A.reverse 1)/10)%10=9 := by
    simpa using hp.2.2.1
  have hcc := third38_nine b c (exitCarry A.reverse 1) hbb hc hk hthird
  exact ⟨b,c,A,rfl,bA,hbb,hcc⟩

private theorem phase39_prefix1540_source (P T : List Nat)
    (h39 : Accept (tableFrame 39) P (15::4::0::T)) :
    ∃ F, P=17::11::9::F ∧ bounded F ∧ exitCarry F.reverse 0=1 := by
  have hf : tableFrame 39=closing61 := rfl
  have he : Accept closing61 P (15::4::0::T) := by
    simpa only [hf] using h39
  obtain ⟨b,c,F,hP,bF,hb,hc,hk,hgate,hsecond,hthird⟩ :=
    phase61_target15_data P T 4 0 he
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hbq : b=11 ∧ (c+exitCarry F.reverse 0)/10=1 := by
    have hh := second61_four_thirteen_six b ((c+exitCarry F.reverse 0)/10) 4
      hb hq hgate (Or.inl rfl) hsecond
    rcases hh with ⟨hy,hb',hq'⟩|⟨hy,hb',hq'⟩|⟨hy,hb',hq'⟩ <;> omega
  obtain ⟨rfl,hq1⟩ := hbq
  change (c+1)%10+(c+exitCarry F.reverse 0)%10=0 at hthird
  have hd := Nat.mod_add_div (c+exitCarry F.reverse 0) 10
  rw [hq1] at hd
  have hsum : c+exitCarry F.reverse 0=10 := by omega
  have hcdiv : (c+1)/10=1 := by omega
  have hemod := Nat.mod_add_div (c+1) 10
  rw [hcdiv] at hemod
  have hcdata : c=9 ∧ exitCarry F.reverse 0=1 := by omega
  obtain ⟨rfl,hk1⟩ := hcdata
  exact ⟨F,hP,bF,hk1⟩

/-- For the surviving15,4,0 target, the same four actual edges force
phase38 source18,11,7 or18,11,16 and phase39 source17,11,9 with high tail carry1. -/
theorem phases36_39_prefix1540_ancestry
    (P R S U T : List Nat)
    (h36 : Accept (tableFrame 36) P R)
    (h37 : Accept (tableFrame 37) R S)
    (h38 : Accept (tableFrame 38) S U)
    (h39 : Accept (tableFrame 39) U (15::4::0::T)) :
    ∃ c A F, bounded A ∧ bounded F ∧ (c=7 ∨ c=16) ∧
      S=18::11::c::A ∧ U=17::11::9::F ∧ exitCarry F.reverse 0=1 := by
  obtain ⟨F,hU,bF,hFcarry⟩ := phase39_prefix1540_source U T h39
  have he38 : Accept prior38 S (17::11::9::F) := by
    simpa only [table38,hU] using h38
  obtain ⟨b,c,A,hS,bA,hb,hc⟩ := phase38_prefix17119_source S F he38
  have hb11 : b=11 := by
    rcases hb with hb2|hb11
    · have he37 : Accept (tableFrame 37) R (18::2::c::A) := by
        simpa only [hS,hb2] using h37
      exact False.elim (phases36_37_no_prefix182 P R A c h36 he37)
    · exact hb11
  have hS' : S=18::11::c::A := by simpa only [hb11] using hS
  exact ⟨c,A,F,bA,bF,hc,hS',hU,hFcarry⟩

/-- Original-cycle version of the four-edge ancestry restriction.
Every intermediate word is the corresponding word of the same Q and the same lap. -/
theorem first228_phase40_prefix1540_ancestry
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h40 : Q ((76*k.val+192)%228)=15::4::0::T) :
    ∃ c A F, bounded A ∧ bounded F ∧ (c=7 ∨ c=16) ∧
      Q ((76*k.val+190)%228)=18::11::c::A ∧
      Q ((76*k.val+191)%228)=17::11::9::F ∧ exitCarry F.reverse 0=1 := by
  let s : Nat := (76*k.val+188)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hs4 : s+4<228 := by dsimp [s]; omega
  have hm : s%76=36 := by dsimp [s]; omega
  have hm1 : (s+1)%76=37 := by dsimp [s]; omega
  have hm2 : (s+2)%76=38 := by dsimp [s]; omega
  have hm3 : (s+3)%76=39 := by dsimp [s]; omega
  have hr2 : (76*k.val+190)%228=s+2 := by dsimp [s]; omega
  have hr3 : (76*k.val+191)%228=s+3 := by dsimp [s]; omega
  have hr4 : (76*k.val+192)%228=s+4 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he36 : Accept (tableFrame 36) (Q s) (Q (s+1)) := by
    simpa only [hm,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have he37 : Accept (tableFrame 37) (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have he38 : Accept (tableFrame 38) (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3] using hl (s+2) hs2
  have he39 : Accept (tableFrame 39) (Q (s+3)) (15::4::0::T) := by
    have he : Accept (tableFrame 39) (Q (s+3)) (Q (s+4)) := by
      simpa only [hm3,Nat.mod_eq_of_lt hs3,Nat.mod_eq_of_lt hs4] using hl (s+3) hs3
    have hz : Q (s+4)=15::4::0::T := by simpa only [hr4] using h40
    simpa only [hz] using he
  obtain ⟨c,A,F,bA,bF,hc,hS,hU,hFcarry⟩ :=
    phases36_39_prefix1540_ancestry (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T
      he36 he37 he38 he39
  refine ⟨c,A,F,bA,bF,hc,?_,?_,hFcarry⟩
  · simpa only [hr2] using hS
  · simpa only [hr3] using hU

private theorem source_four
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (P T : List Nat) (x y z w : Nat)
    (gf : Geometry f) (h : Accept f P (x::y::z::w::T)) :
    ∃ a b c d A, P=a::b::c::d::A := by
  have hn := accepted_length f P (x::y::z::w::T) gf h
  cases P with
  | nil => simp at hn
  | cons a P =>
    cases P with
    | nil => simp at hn
    | cons b P =>
      cases P with
      | nil => simp at hn
      | cons c P =>
        cases P with
        | nil => simp at hn
        | cons d A => exact ⟨a,b,c,d,A,rfl⟩

private theorem prefix_four
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c d x y z w : Nat) (A T : List Nat) (hf : f.targetLeft=[])
    (h : Accept f (a::b::c::d::A) (x::y::z::w::T)) :
    prefixFrame f [a,b,c,d] (exitCarry A.reverse f.highIn)=[x,y,z,w] := by
  have hp := take_window_prefix f [a,b,c,d] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c,d]++A)=f.targetLeft++(x::y::z::w::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem prefix_four_shifted
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c d w x y z : Nat) (A T : List Nat) (hf : f.targetLeft=[w])
    (h : Accept f (a::b::c::d::A) (x::y::z::T)) :
    prefixFrame f [a,b,c,d] (exitCarry A.reverse f.highIn)=[w,x,y,z] := by
  have hp := take_window_prefix f [a,b,c,d] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c,d]++A)=f.targetLeft++(x::y::z::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem formula36_four (a b c d k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hk : k≤1) :
    prefixFrame prior36 [a,b,c,d] k =
      [a%10+(3+(a+(b+(c+(d+k)/10)/10)/10)/10),
       (b+a/10)%10+(a+(b+(c+(d+k)/10)/10)/10)%10,
       (c+(b+a/10)/10)%10+(b+(c+(d+k)/10)/10)%10,
       (d+(c+(b+a/10)/10)/10)%10+(c+(d+k)/10)%10] := by
  have hdq : (d+k)/10≤1 := by omega
  have hcq : (c+(d+k)/10)/10≤1 := by omega
  have hbq : (b+(c+(d+k)/10)/10)/10≤1 := by omega
  have haq : (a+(b+(c+(d+k)/10)/10)/10)/10=0 ∨
      (a+(b+(c+(d+k)/10)/10)/10)/10=1 := by omega
  rcases haq with haq|haq <;>
    simp [prefixFrame,prior36,digits,exitCarry,haq]

private theorem third36_five (a b c q : Nat)
    (ha : a=5 ∨ a=14) (hb : b=4 ∨ b=13) (hc : c≤18) (hq : q≤1)
    (hs : (c+(b+a/10)/10)%10+(b+(c+q)/10)%10=5) : c=1 ∨ c=10 := by
  have hg : (c+q)/10=0 ∨ (c+q)/10=1 := by omega
  rcases ha with rfl|rfl
  all_goals rcases hb with rfl|rfl
  all_goals rcases hg with hg|hg
  all_goals rw [hg] at hs
  all_goals simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hs
  all_goals omega

private theorem phase36_prefix895_fourth_bound (P T : List Nat) (w : Nat)
    (h36 : Accept (tableFrame 36) P (8::9::5::w::T)) : w≤11 := by
  have he : Accept prior36 P (8::9::5::w::T) := by
    simpa only [table36] using h36
  obtain ⟨a,b,c,d,A,rfl⟩ := source_four prior36 P T 8 9 5 w (by decide) he
  have ha : a≤18 := he.1 a (by simp)
  have hb : b≤18 := he.1 b (by simp)
  have hc : c≤18 := he.1 c (by simp)
  have hd : d≤18 := he.1 d (by simp)
  have bA : bounded A := fun v hv => he.1 v (by simp [hv])
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun v hv => bA v (List.mem_reverse.mp hv))
  have hp := prefix_four prior36 a b c d 8 9 5 w A T rfl he
  change prefixFrame prior36 [a,b,c,d] (exitCarry A.reverse 1)=[8,9,5,w] at hp
  rw [formula36_four a b c d _ ha hb hc hd hk] at hp
  simp only [List.cons.injEq] at hp
  have hdq : (d+exitCarry A.reverse 1)/10≤1 := by omega
  have hcq : (c+(d+exitCarry A.reverse 1)/10)/10≤1 := by omega
  have hbq : (b+(c+(d+exitCarry A.reverse 1)/10)/10)/10≤1 := by omega
  have haa := head36_eight a ((b+(c+(d+exitCarry A.reverse 1)/10)/10)/10)
    ha hbq hp.1
  have hbb := second36_nine a b ((c+(d+exitCarry A.reverse 1)/10)/10)
    haa hb hcq hp.2.1
  have hcc := third36_five a b c ((d+exitCarry A.reverse 1)/10)
    haa hbb hc hdq hp.2.2.1
  have hlast := hp.2.2.2.1
  rcases haa with rfl|rfl
  all_goals rcases hbb with rfl|rfl
  all_goals rcases hcc with rfl|rfl
  all_goals simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hlast
  all_goals omega

private theorem phase37_prefix1811_source (P T : List Nat) (z : Nat)
    (h37 : Accept prior37 P (18::11::z::T)) :
    ∃ F, P=8::9::5::F ∧ bounded F ∧ exitCarry F.reverse 0=1 := by
  obtain ⟨a,b,c,F,rfl⟩ := source_three prior37 P T 18 11 z (by decide) h37
  have ha : a≤18 := h37.1 a (by simp)
  have hb : b≤18 := h37.1 b (by simp)
  have hc : c≤18 := h37.1 c (by simp)
  have bF : bounded F := fun v hv => h37.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hg : exitCarry (a::b::c::F).reverse 0=0 := by
    have hgate := h37.2.1
    change (if exitCarry (a::b::c::F).reverse 0=0 then true else false)=true at hgate
    by_cases he : exitCarry (a::b::c::F).reverse 0=0
    · exact he
    · rw [if_neg he] at hgate
      cases hgate
  rw [high_cons,high_cons,high_cons] at hg
  have hp := prefix_three_shifted prior37 a b c 17 18 11 z F T rfl h37
  change prefixFrame prior37 [a,b,c] (exitCarry F.reverse 0)=[17,18,11] at hp
  rw [formula37_three] at hp
  simp only [List.cons.injEq] at hp
  have hcq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hbq : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  obtain ⟨rfl,hbp0⟩ := head37_seventeen a
    ((b+(c+exitCarry F.reverse 0)/10)/10) ha hbq hg hp.1
  have hsecond : b%10+(b+(c+exitCarry F.reverse 0)/10)%10=18 := by
    simpa using hp.2.1
  have hbdata : b=9 ∧ (c+exitCarry F.reverse 0)/10=0 := by
    have hsmall : b+(c+exitCarry F.reverse 0)/10<10 := by omega
    have hbsmall : b<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hbsmall] at hsecond
    omega
  obtain ⟨rfl,hcq0⟩ := hbdata
  have hthird : c%10+(c+exitCarry F.reverse 0)%10=11 := by
    simpa using hp.2.2.1
  have hcdata : c=5 ∧ exitCarry F.reverse 0=1 := by
    have hsmall : c+exitCarry F.reverse 0<10 := by omega
    have hcsmall : c<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hcsmall] at hthird
    omega
  obtain ⟨rfl,hk1⟩ := hcdata
  exact ⟨F,rfl,bF,hk1⟩

private theorem formula37_four (a b c d k : Nat) :
    prefixFrame prior37 [a,b,c,d] k =
      [(a+1)%10+(a+(b+(c+(d+k)/10)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+(d+k)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+(d+k)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(d+k)%10] := by
  simp [prefixFrame,prior37,digits,exitCarry]

private theorem phase37_prefix1811_fourth_source (P T : List Nat) (z : Nat)
    (hz : z=7 ∨ z=16) (h37 : Accept prior37 P (18::11::z::T)) :
    ∃ d D, P=8::9::5::d::D ∧ (d=13 ∨ d=18) := by
  obtain ⟨F,hP,bF,hF⟩ := phase37_prefix1811_source P T z h37
  cases F with
  | nil => simp [exitCarry] at hF
  | cons d D =>
    have hd : d≤18 := bF d (by simp)
    have bD : bounded D := fun v hv => bF v (by simp [hv])
    have hk : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
      (fun v hv => bD v (List.mem_reverse.mp hv))
    have hg : (d+exitCarry D.reverse 0)/10=1 := by
      simpa only [high_cons] using hF
    have he : Accept prior37 (8::9::5::d::D) (18::11::z::T) := by
      simpa only [hP] using h37
    have hp := prefix_four_shifted prior37 8 9 5 d 17 18 11 z D T rfl he
    change prefixFrame prior37 [8,9,5,d] (exitCarry D.reverse 0)=[17,18,11,z] at hp
    rw [formula37_four] at hp
    simp only [List.cons.injEq] at hp
    have hlast : d%10+(d+exitCarry D.reverse 0)%10=z := by
      simpa using hp.2.2.2.1
    have hdcase : d=13 ∨ d=18 := by
      have hmod := Nat.mod_add_div d 10
      have hmod' := Nat.mod_add_div (d+exitCarry D.reverse 0) 10
      rw [hg] at hmod'
      have hdiv : d/10=0 ∨ d/10=1 := by omega
      rcases hz with rfl|rfl
      all_goals rcases hdiv with hdiv|hdiv
      all_goals rw [hdiv] at hmod
      all_goals omega
    exact ⟨d,D,hP,hdcase⟩

/-- The two remaining18,11,z prefixes require a preceding fourth coefficient
13 or18. The actual phase36 edge bounds that same coefficient by11. -/
theorem phases36_37_no_prefix1811seven_sixteen (P R T : List Nat) (z : Nat)
    (hz : z=7 ∨ z=16)
    (h36 : Accept (tableFrame 36) P R)
    (h37 : Accept (tableFrame 37) R (18::11::z::T)) : False := by
  have he37 : Accept prior37 R (18::11::z::T) := by
    simpa only [table37] using h37
  obtain ⟨d,D,hR,hd⟩ := phase37_prefix1811_fourth_source R T z hz he37
  have he36 : Accept (tableFrame 36) P (8::9::5::d::D) := by
    simpa only [hR] using h36
  have hbound := phase36_prefix895_fourth_bound P D d he36
  rcases hd with rfl|rfl <;> omega

/-- Four consecutive actual edges exclude15,4,0 at every finite width.
No tail is assumed nonempty: phase37's forced carry supplies its needed fourth source coefficient. -/
theorem phases36_39_no_prefix1540 (P R S U T : List Nat)
    (h36 : Accept (tableFrame 36) P R)
    (h37 : Accept (tableFrame 37) R S)
    (h38 : Accept (tableFrame 38) S U)
    (h39 : Accept (tableFrame 39) U (15::4::0::T)) : False := by
  obtain ⟨c,A,F,bA,bF,hc,hS,hU,hFcarry⟩ :=
    phases36_39_prefix1540_ancestry P R S U T h36 h37 h38 h39
  have he37 : Accept (tableFrame 37) R (18::11::c::A) := by
    simpa only [hS] using h37
  exact phases36_37_no_prefix1811seven_sixteen P R A c hc h36 he37

/-- The actual phase40 word in each independent original lap cannot start15,4,0.
The four predecessor edges belong to the same Q; no equality between laps is used. -/
theorem first228_phase40_no_prefix1540
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) :
    Q ((76*k.val+192)%228)≠15::4::0::T := by
  intro h40
  let s : Nat := (76*k.val+188)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hs4 : s+4<228 := by dsimp [s]; omega
  have hm : s%76=36 := by dsimp [s]; omega
  have hm1 : (s+1)%76=37 := by dsimp [s]; omega
  have hm2 : (s+2)%76=38 := by dsimp [s]; omega
  have hm3 : (s+3)%76=39 := by dsimp [s]; omega
  have hr2 : (76*k.val+190)%228=s+2 := by dsimp [s]; omega
  have hr3 : (76*k.val+191)%228=s+3 := by dsimp [s]; omega
  have hr4 : (76*k.val+192)%228=s+4 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he36 : Accept (tableFrame 36) (Q s) (Q (s+1)) := by
    simpa only [hm,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have he37 : Accept (tableFrame 37) (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have he38 : Accept (tableFrame 38) (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3] using hl (s+2) hs2
  have he39 : Accept (tableFrame 39) (Q (s+3)) (15::4::0::T) := by
    have he : Accept (tableFrame 39) (Q (s+3)) (Q (s+4)) := by
      simpa only [hm3,Nat.mod_eq_of_lt hs3,Nat.mod_eq_of_lt hs4] using hl (s+3) hs3
    have hz : Q (s+4)=15::4::0::T := by simpa only [hr4] using h40
    simpa only [hz] using he
  exact phases36_39_no_prefix1540 (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T
    he36 he37 he38 he39

private theorem phases36_37_prefix1811_third (P R T : List Nat) (z : Nat)
    (h36 : Accept (tableFrame 36) P R)
    (h37 : Accept (tableFrame 37) R (18::11::z::T)) :
    z≤3 ∨ z=9 := by
  have he37 : Accept prior37 R (18::11::z::T) := by
    simpa only [table37] using h37
  obtain ⟨F,hR,bF,hF⟩ := phase37_prefix1811_source R T z he37
  cases F with
  | nil => simp [exitCarry] at hF
  | cons d D =>
    have he36 : Accept (tableFrame 36) P (8::9::5::d::D) := by
      simpa only [hR] using h36
    have hd11 := phase36_prefix895_fourth_bound P D d he36
    have bD : bounded D := fun v hv => bF v (by simp [hv])
    have hk : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
      (fun v hv => bD v (List.mem_reverse.mp hv))
    have hg : (d+exitCarry D.reverse 0)/10=1 := by
      simpa only [high_cons] using hF
    have he : Accept prior37 (8::9::5::d::D) (18::11::z::T) := by
      simpa only [hR] using he37
    have hp := prefix_four_shifted prior37 8 9 5 d 17 18 11 z D T rfl he
    change prefixFrame prior37 [8,9,5,d] (exitCarry D.reverse 0)=[17,18,11,z] at hp
    rw [formula37_four] at hp
    simp only [List.cons.injEq] at hp
    have hlast : d%10+(d+exitCarry D.reverse 0)%10=z := by
      simpa using hp.2.2.2.1
    have hmod := Nat.mod_add_div d 10
    have hmod' := Nat.mod_add_div (d+exitCarry D.reverse 0) 10
    rw [hg] at hmod'
    have hdiv : d/10=0 ∨ d/10=1 := by omega
    rcases hdiv with hdiv|hdiv <;> rw [hdiv] at hmod <;> omega

private theorem phase39_prefix154_source (P T : List Nat) (z : Nat)
    (h39 : Accept (tableFrame 39) P (15::4::z::T)) :
    ∃ c F, P=17::11::c::F ∧ bounded F ∧ c≤18 ∧ 9≤c := by
  have hf : tableFrame 39=closing61 := rfl
  have he : Accept closing61 P (15::4::z::T) := by
    simpa only [hf] using h39
  obtain ⟨b,c,F,hP,bF,hb,hc,hk,hgate,hsecond,hthird⟩ :=
    phase61_target15_data P T 4 z he
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hbq : b=11 ∧ (c+exitCarry F.reverse 0)/10=1 := by
    have hh := second61_four_thirteen_six b ((c+exitCarry F.reverse 0)/10) 4
      hb hq hgate (Or.inl rfl) hsecond
    rcases hh with ⟨hy,hb',hq'⟩|⟨hy,hb',hq'⟩|⟨hy,hb',hq'⟩ <;> omega
  obtain ⟨rfl,hq1⟩ := hbq
  have hc9 : 9≤c := by omega
  exact ⟨c,F,hP,bF,hc,hc9⟩

private theorem phase38_prefix1711_source (P T : List Nat) (z : Nat)
    (h38 : Accept prior38 P (17::11::z::T)) :
    ∃ b c A, P=18::b::c::A ∧ bounded A ∧ c≤18 ∧
      exitCarry A.reverse 1≤1 ∧ (b=2 ∨ b=11) ∧
      (c+(b+1)/10)%10+(b+(c+exitCarry A.reverse 1)/10)%10=z := by
  obtain ⟨a,b,c,A,rfl⟩ := source_three prior38 P T 17 11 z (by decide) h38
  have ha : a≤18 := h38.1 a (by simp)
  have hb : b≤18 := h38.1 b (by simp)
  have hc : c≤18 := h38.1 c (by simp)
  have bA : bounded A := fun v hv => h38.1 v (by simp [hv])
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun v hv => bA v (List.mem_reverse.mp hv))
  have hp := prefix_three prior38 a b c 17 11 z A T rfl h38
  change prefixFrame prior38 [a,b,c] (exitCarry A.reverse 1)=[17,11,z] at hp
  rw [formula38_three a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  have hcq : (c+exitCarry A.reverse 1)/10≤1 := by omega
  have hbq : (b+(c+exitCarry A.reverse 1)/10)/10≤1 := by omega
  have ha18 := head38_seventeen a ((b+(c+exitCarry A.reverse 1)/10)/10) ha hbq hp.1
  rcases ha18 with rfl
  have hsecond : (b+1)%10+(18+(b+(c+exitCarry A.reverse 1)/10)/10)%10=11 := by
    simpa using hp.2.1
  have hbb := second38_eleven b ((c+exitCarry A.reverse 1)/10) hb hcq hsecond
  have hthird : (c+(b+1)/10)%10+(b+(c+exitCarry A.reverse 1)/10)%10=z := by
    simpa using hp.2.2.1
  exact ⟨b,c,A,rfl,bA,hc,hk,hbb,hthird⟩

/-- Consecutive actual phases36 through39 exclude15,4 followed by any third
coefficient. The same phase39 coefficient would be at least9 and at most5. -/
theorem phases36_39_no_prefix154 (P R S U T : List Nat) (z : Nat)
    (h36 : Accept (tableFrame 36) P R)
    (h37 : Accept (tableFrame 37) R S)
    (h38 : Accept (tableFrame 38) S U)
    (h39 : Accept (tableFrame 39) U (15::4::z::T)) : False := by
  obtain ⟨c,F,hU,bF,hc,hc9⟩ := phase39_prefix154_source U T z h39
  have he38 : Accept prior38 S (17::11::c::F) := by
    simpa only [table38,hU] using h38
  obtain ⟨b,x,A,hS,bA,hx,hk,hb,hthird⟩ := phase38_prefix1711_source S F c he38
  have hb11 : b=11 := by
    rcases hb with hb2|hb11
    · have he37 : Accept (tableFrame 37) R (18::2::x::A) := by
        simpa only [hS,hb2] using h37
      exact False.elim (phases36_37_no_prefix182 P R A x h36 he37)
    · exact hb11
  subst b
  have he37 : Accept (tableFrame 37) R (18::11::x::A) := by
    simpa only [hS] using h37
  have hxcase := phases36_37_prefix1811_third P R A x h36 he37
  change (x+1)%10+(11+(x+exitCarry A.reverse 1)/10)%10=c at hthird
  have hc5 : c≤5 := by
    rcases hxcase with hx3|rfl
    · have hq0 : (x+exitCarry A.reverse 1)/10=0 := by omega
      have hm : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
      rw [hq0,hm] at hthird
      simp only [Nat.add_zero,Nat.reduceMod] at hthird
      omega
    · have hq : (9+exitCarry A.reverse 1)/10=0 ∨
          (9+exitCarry A.reverse 1)/10=1 := by omega
      rcases hq with hq|hq
      all_goals rw [hq] at hthird
      all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at hthird
      all_goals omega
  omega

/-- All independent original laps exclude15,4,z for every third coefficient and finite tail. -/
theorem first228_phase40_no_prefix154
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (z : Nat) :
    Q ((76*k.val+192)%228)≠15::4::z::T := by
  intro h40
  let s : Nat := (76*k.val+188)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hs4 : s+4<228 := by dsimp [s]; omega
  have hm : s%76=36 := by dsimp [s]; omega
  have hm1 : (s+1)%76=37 := by dsimp [s]; omega
  have hm2 : (s+2)%76=38 := by dsimp [s]; omega
  have hm3 : (s+3)%76=39 := by dsimp [s]; omega
  have hr2 : (76*k.val+190)%228=s+2 := by dsimp [s]; omega
  have hr3 : (76*k.val+191)%228=s+3 := by dsimp [s]; omega
  have hr4 : (76*k.val+192)%228=s+4 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he36 : Accept (tableFrame 36) (Q s) (Q (s+1)) := by
    simpa only [hm,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have he37 : Accept (tableFrame 37) (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have he38 : Accept (tableFrame 38) (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3] using hl (s+2) hs2
  have he39 : Accept (tableFrame 39) (Q (s+3)) (15::4::z::T) := by
    have he : Accept (tableFrame 39) (Q (s+3)) (Q (s+4)) := by
      simpa only [hm3,Nat.mod_eq_of_lt hs3,Nat.mod_eq_of_lt hs4] using hl (s+3) hs3
    have hz : Q (s+4)=15::4::z::T := by simpa only [hr4] using h40
    simpa only [hz] using he
  exact phases36_39_no_prefix154 (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T z
    he36 he37 he38 he39


private theorem phase36_prefix89_third_lower (P T : List Nat) (z : Nat)
    (h36 : Accept (tableFrame 36) P (8::9::z::T)) : 3≤z := by
  have he : Accept prior36 P (8::9::z::T) := by
    simpa only [table36] using h36
  obtain ⟨a,b,c,F,rfl⟩ := source_three prior36 P T 8 9 z (by decide) he
  have ha : a≤18 := he.1 a (by simp)
  have hb : b≤18 := he.1 b (by simp)
  have hc : c≤18 := he.1 c (by simp)
  have bF : bounded F := fun v hv => he.1 v (by simp [hv])
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := prefix_three prior36 a b c 8 9 z F T rfl he
  change prefixFrame prior36 [a,b,c] (exitCarry F.reverse 1)=[8,9,z] at hp
  rw [formula36_three a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  have hcq : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hbq : (b+(c+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have haa := head36_eight a ((b+(c+exitCarry F.reverse 1)/10)/10) ha hbq hp.1
  have hbb := second36_nine a b ((c+exitCarry F.reverse 1)/10) haa hb hcq hp.2.1
  have ht := hp.2.2.1
  rcases hbb with rfl|rfl
  · have hm : (4+(c+exitCarry F.reverse 1)/10)%10=
        4+(c+exitCarry F.reverse 1)/10 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at ht
    omega
  · have hm : (13+(c+exitCarry F.reverse 1)/10)%10=
        3+(c+exitCarry F.reverse 1)/10 := by omega
    rw [hm] at ht
    omega

private theorem phase37_prefix184_source (P T : List Nat) (z : Nat)
    (h37 : Accept prior37 P (18::4::z::T)) :
    ∃ F, P=8::9::2::F := by
  obtain ⟨a,b,c,F,rfl⟩ := source_three prior37 P T 18 4 z (by decide) h37
  have ha : a≤18 := h37.1 a (by simp)
  have hb : b≤18 := h37.1 b (by simp)
  have hc : c≤18 := h37.1 c (by simp)
  have bF : bounded F := fun v hv => h37.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hg : exitCarry (a::b::c::F).reverse 0=0 := by
    have hgate := h37.2.1
    change (if exitCarry (a::b::c::F).reverse 0=0 then true else false)=true at hgate
    by_cases he : exitCarry (a::b::c::F).reverse 0=0
    · exact he
    · rw [if_neg he] at hgate
      cases hgate
  rw [high_cons,high_cons,high_cons] at hg
  have hp := prefix_three_shifted prior37 a b c 17 18 4 z F T rfl h37
  change prefixFrame prior37 [a,b,c] (exitCarry F.reverse 0)=[17,18,4] at hp
  rw [formula37_three] at hp
  simp only [List.cons.injEq] at hp
  have hcq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hbq : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  obtain ⟨rfl,hbp0⟩ := head37_seventeen a
    ((b+(c+exitCarry F.reverse 0)/10)/10) ha hbq hg hp.1
  have hsecond : b%10+(b+(c+exitCarry F.reverse 0)/10)%10=18 := by
    simpa using hp.2.1
  have hbdata : b=9 ∧ (c+exitCarry F.reverse 0)/10=0 := by
    have hsmall : b+(c+exitCarry F.reverse 0)/10<10 := by omega
    have hbsmall : b<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hbsmall] at hsecond
    omega
  obtain ⟨rfl,hcq0⟩ := hbdata
  have hthird : c%10+(c+exitCarry F.reverse 0)%10=4 := by
    simpa using hp.2.2.1
  have hcdata : c=2 ∧ exitCarry F.reverse 0=0 := by
    have hsmall : c+exitCarry F.reverse 0<10 := by omega
    have hcsmall : c<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hcsmall] at hthird
    omega
  obtain ⟨rfl,hk0⟩ := hcdata
  exact ⟨F,rfl⟩

/-- The same actual phases36/37 cannot produce18,4,z: the shared earlier
word would begin8,9,2, whose third coefficient violates the phase36 bound. -/
theorem phases36_37_no_prefix184 (P R T : List Nat) (z : Nat)
    (h36 : Accept (tableFrame 36) P R)
    (h37 : Accept (tableFrame 37) R (18::4::z::T)) : False := by
  have he37 : Accept prior37 R (18::4::z::T) := by
    simpa only [table37] using h37
  obtain ⟨F,hR⟩ := phase37_prefix184_source R T z he37
  have he36 : Accept (tableFrame 36) P (8::9::2::F) := by
    simpa only [hR] using h36
  have hh : 3≤2 := phase36_prefix89_third_lower P F 2 he36
  omega

private theorem second61_eight (b q : Nat)
    (hb : b≤18) (hq : q≤1) (hgate : (b+q)/10=1)
    (hs : (b+1)%10+(b+q)%10=8) : b=13 ∧ q=1 := by
  have hb9 : 9≤b := by omega
  by_cases hb10 : 10≤b
  · have hdiv : (b+1)/10=1 := by omega
    have hd := Nat.mod_add_div (b+1) 10
    have he := Nat.mod_add_div (b+q) 10
    rw [hdiv] at hd
    rw [hgate] at he
    omega
  · have hb' : b=9 := by omega
    subst b
    have hq' : q=1 := by omega
    subst q
    simp at hs


private theorem phase39_prefix1589_source (P T : List Nat)
    (h39 : Accept (tableFrame 39) P (15::8::9::T)) :
    ∃ F, P=17::13::14::F := by
  have hf : tableFrame 39=closing61 := rfl
  have he : Accept closing61 P (15::8::9::T) := by
    simpa only [hf] using h39
  obtain ⟨b,c,F,hP,bF,hb,hc,hk,hgate,hsecond,hthird⟩ :=
    phase61_target15_data P T 8 9 he
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  obtain ⟨rfl,hq1⟩ := second61_eight b ((c+exitCarry F.reverse 0)/10)
    hb hq hgate hsecond
  change (c+1)%10+(c+exitCarry F.reverse 0)%10=9 at hthird
  have hcdiv : (c+1)/10=1 := by omega
  have hd := Nat.mod_add_div (c+1) 10
  have hemod := Nat.mod_add_div (c+exitCarry F.reverse 0) 10
  rw [hcdiv] at hd
  rw [hq1] at hemod
  have hcdata : c=14 ∧ exitCarry F.reverse 0=0 := by omega
  obtain ⟨rfl,hk0⟩ := hcdata
  exact ⟨F,hP⟩

private theorem second38_thirteen (b q : Nat) (hb : b≤18) (hq : q≤1)
    (hs : (b+1)%10+(18+(b+q)/10)%10=13) : b=4 ∨ b=13 := by
  have hg : (b+q)/10=0 ∨ (b+q)/10=1 := by omega
  rcases hg with hg|hg
  all_goals rw [hg] at hs
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hs
  all_goals omega

private theorem third38_fourteen (b c k : Nat)
    (hb : b=4 ∨ b=13) (hc : c≤18) (hk : k≤1)
    (hs : (c+(b+1)/10)%10+(b+(c+k)/10)%10=14) :
    b=4 ∧ c=9 := by
  have hg : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  rcases hb with rfl|rfl
  all_goals rcases hg with hg|hg
  all_goals rw [hg] at hs
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hs
  all_goals omega

private theorem phase38_prefix171314_source (P T : List Nat)
    (h38 : Accept prior38 P (17::13::14::T)) :
    ∃ A, P=18::4::9::A := by
  obtain ⟨a,b,c,A,rfl⟩ := source_three prior38 P T 17 13 14 (by decide) h38
  have ha : a≤18 := h38.1 a (by simp)
  have hb : b≤18 := h38.1 b (by simp)
  have hc : c≤18 := h38.1 c (by simp)
  have bA : bounded A := fun v hv => h38.1 v (by simp [hv])
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun v hv => bA v (List.mem_reverse.mp hv))
  have hp := prefix_three prior38 a b c 17 13 14 A T rfl h38
  change prefixFrame prior38 [a,b,c] (exitCarry A.reverse 1)=[17,13,14] at hp
  rw [formula38_three a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  have hcq : (c+exitCarry A.reverse 1)/10≤1 := by omega
  have hbq : (b+(c+exitCarry A.reverse 1)/10)/10≤1 := by omega
  have ha18 := head38_seventeen a ((b+(c+exitCarry A.reverse 1)/10)/10) ha hbq hp.1
  rcases ha18 with rfl
  have hsecond : (b+1)%10+(18+(b+(c+exitCarry A.reverse 1)/10)/10)%10=13 := by
    simpa using hp.2.1
  have hbb := second38_thirteen b ((c+exitCarry A.reverse 1)/10) hb hcq hsecond
  have hthird : (c+(b+1)/10)%10+(b+(c+exitCarry A.reverse 1)/10)%10=14 := by
    simpa using hp.2.2.1
  obtain ⟨rfl,rfl⟩ := third38_fourteen b c (exitCarry A.reverse 1) hbb hc hk hthird
  exact ⟨A,rfl⟩

/-- The same four actual edges exclude15,8,9 through the shared ancestry
17,13,14 then18,4,9 then8,9,2. The last word violates phase36's lower bound. -/
theorem phases36_39_no_prefix1589 (P R S U T : List Nat)
    (h36 : Accept (tableFrame 36) P R)
    (h37 : Accept (tableFrame 37) R S)
    (h38 : Accept (tableFrame 38) S U)
    (h39 : Accept (tableFrame 39) U (15::8::9::T)) : False := by
  obtain ⟨F,hU⟩ := phase39_prefix1589_source U T h39
  have he38 : Accept prior38 S (17::13::14::F) := by
    simpa only [table38,hU] using h38
  obtain ⟨A,hS⟩ := phase38_prefix171314_source S F he38
  have he37 : Accept (tableFrame 37) R (18::4::9::A) := by
    simpa only [hS] using h37
  exact phases36_37_no_prefix184 P R A 9 h36 he37

/-- Each independent original lap excludes15,8,9 with an arbitrary finite tail. -/
theorem first228_phase40_no_prefix1589
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) :
    Q ((76*k.val+192)%228)≠15::8::9::T := by
  intro h40
  let s : Nat := (76*k.val+188)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hs4 : s+4<228 := by dsimp [s]; omega
  have hm : s%76=36 := by dsimp [s]; omega
  have hm1 : (s+1)%76=37 := by dsimp [s]; omega
  have hm2 : (s+2)%76=38 := by dsimp [s]; omega
  have hm3 : (s+3)%76=39 := by dsimp [s]; omega
  have hr2 : (76*k.val+190)%228=s+2 := by dsimp [s]; omega
  have hr3 : (76*k.val+191)%228=s+3 := by dsimp [s]; omega
  have hr4 : (76*k.val+192)%228=s+4 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he36 : Accept (tableFrame 36) (Q s) (Q (s+1)) := by
    simpa only [hm,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have he37 : Accept (tableFrame 37) (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have he38 : Accept (tableFrame 38) (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3] using hl (s+2) hs2
  have he39 : Accept (tableFrame 39) (Q (s+3)) (15::8::9::T) := by
    have he : Accept (tableFrame 39) (Q (s+3)) (Q (s+4)) := by
      simpa only [hm3,Nat.mod_eq_of_lt hs3,Nat.mod_eq_of_lt hs4] using hl (s+3) hs3
    have hz : Q (s+4)=15::8::9::T := by simpa only [hr4] using h40
    simpa only [hz] using he
  exact phases36_39_no_prefix1589 (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T
    he36 he37 he38 he39


private theorem second38_sixteen (b q : Nat) (hb : b≤18) (hq : q≤1)
    (hs : (b+1)%10+(18+(b+q)/10)%10=16) : b=7 ∨ b=16 := by
  have hg : (b+q)/10=0 ∨ (b+q)/10=1 := by omega
  rcases hg with hg|hg
  all_goals rw [hg] at hs
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hs
  all_goals omega

private theorem phase38_prefix1716_third_lower (P T : List Nat) (z : Nat)
    (h38 : Accept (tableFrame 38) P (17::16::z::T)) : 6≤z := by
  have he : Accept prior38 P (17::16::z::T) := by
    simpa only [table38] using h38
  obtain ⟨a,b,c,F,rfl⟩ := source_three prior38 P T 17 16 z (by decide) he
  have ha : a≤18 := he.1 a (by simp)
  have hb : b≤18 := he.1 b (by simp)
  have hc : c≤18 := he.1 c (by simp)
  have bF : bounded F := fun v hv => he.1 v (by simp [hv])
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := prefix_three prior38 a b c 17 16 z F T rfl he
  change prefixFrame prior38 [a,b,c] (exitCarry F.reverse 1)=[17,16,z] at hp
  rw [formula38_three a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  have hcq : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hbq : (b+(c+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have ha18 := head38_seventeen a ((b+(c+exitCarry F.reverse 1)/10)/10)
    ha hbq hp.1
  rcases ha18 with rfl
  have hsecond : (b+1)%10+(18+(b+(c+exitCarry F.reverse 1)/10)/10)%10=16 := by
    simpa using hp.2.1
  have hbb := second38_sixteen b ((c+exitCarry F.reverse 1)/10) hb hcq hsecond
  have hthird : (c+(b+1)/10)%10+(b+(c+exitCarry F.reverse 1)/10)%10=z := by
    simpa using hp.2.2.1
  rcases hbb with rfl|rfl
  · have hm : (7+(c+exitCarry F.reverse 1)/10)%10=
        7+(c+exitCarry F.reverse 1)/10 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at hthird
    omega
  · have hm : (16+(c+exitCarry F.reverse 1)/10)%10=
        6+(c+exitCarry F.reverse 1)/10 := by omega
    rw [hm] at hthird
    omega

private theorem phase39_prefix1513_source (P T : List Nat) (z : Nat)
    (h39 : Accept (tableFrame 39) P (15::13::z::T)) :
    ∃ c F, P=17::16::c::F ∧ bounded F ∧ c≤18 ∧
      exitCarry F.reverse 0≤1 ∧ (c+exitCarry F.reverse 0)/10=0 ∧
      (c+1)%10+(c+exitCarry F.reverse 0)%10=z := by
  have hf : tableFrame 39=closing61 := rfl
  have he : Accept closing61 P (15::13::z::T) := by
    simpa only [hf] using h39
  obtain ⟨b,c,F,hP,bF,hb,hc,hk,hgate,hsecond,hthird⟩ :=
    phase61_target15_data P T 13 z he
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hbq : b=16 ∧ (c+exitCarry F.reverse 0)/10=0 := by
    have hh := second61_four_thirteen_six b ((c+exitCarry F.reverse 0)/10) 13
      hb hq hgate (Or.inr (Or.inl rfl)) hsecond
    rcases hh with ⟨hy,hb',hq'⟩|⟨hy,hb',hq'⟩|⟨hy,hb',hq'⟩ <;> omega
  obtain ⟨rfl,hq0⟩ := hbq
  change (c+1)%10+(c+exitCarry F.reverse 0)%10=z at hthird
  exact ⟨c,F,hP,bF,hc,hk,hq0,hthird⟩

/-- The same actual phase38/39 pair leaves a gap in the third coefficient
after15,13. Phase39 requires17,16,c with c<10; phase38 also forces c>=6.
The carry wrap at c=9 gives9, and every nonwrapping case gives at least13. -/
theorem phases38_39_prefix1513_third_gap (P R T : List Nat) (z : Nat)
    (h38 : Accept (tableFrame 38) P R)
    (h39 : Accept (tableFrame 39) R (15::13::z::T)) : z=9 ∨ 13≤z := by
  obtain ⟨c,F,hR,bF,hc,hk,hq0,hthird⟩ := phase39_prefix1513_source R T z h39
  have he38 : Accept (tableFrame 38) P (17::16::c::F) := by
    simpa only [hR] using h38
  have hc6 : 6≤c := phase38_prefix1716_third_lower P F c he38
  have hsmall : c+exitCarry F.reverse 0<10 := by omega
  by_cases hc9 : c=9
  · left
    subst c
    have hk0 : exitCarry F.reverse 0=0 := by omega
    simpa [hk0] using hthird.symm
  · right
    have hc8 : c≤8 := by omega
    rw [Nat.mod_eq_of_lt (show c+1<10 by omega),
      Nat.mod_eq_of_lt hsmall] at hthird
    omega

/-- The third-coefficient gap holds at the actual phase40 word in each
independent original lap, retaining both complete preceding Accept edges. -/
theorem first228_phase40_prefix1513_third_gap
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (z : Nat)
    (h40 : Q ((76*k.val+192)%228)=15::13::z::T) : z=9 ∨ 13≤z := by
  let s : Nat := (76*k.val+190)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm : s%76=38 := by dsimp [s]; omega
  have hm1 : (s+1)%76=39 := by dsimp [s]; omega
  have hr : (76*k.val+192)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he38 : Accept (tableFrame 38) (Q s) (Q (s+1)) := by
    simpa only [hm,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have he39 : Accept (tableFrame 39) (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have hz : Q (s+2)=15::13::z::T := by simpa only [hr] using h40
  rw [hz] at he39
  exact phases38_39_prefix1513_third_gap (Q s) (Q (s+1)) T z he38 he39


private theorem shifted_nine_zero_tail (A T : List Nat) (L z : Nat)
    (hlen : T.length=A.length)
    (hA : exitCarry A.reverse 1=0)
    (hw : window A 1 1 [L] [9] []=T++[z]) :
    exitCarry T.reverse 0≠0 := by
  induction A generalizing T with
  | nil => simp [exitCarry] at hA
  | cons a A ih =>
    cases T with
    | nil => simp at hlen
    | cons t T =>
      rw [high_cons] at hA
      rw [window_cons] at hw
      simp only [List.cons_append,List.cons.injEq] at hw
      have hfirst := hw.1
      have hrest := hw.2
      have hlen' : T.length=A.length := by simpa using hlen
      intro hz
      rw [high_cons] at hz
      by_cases ha9 : a=9
      · subst a
        have hh : exitCarry A.reverse 1=0 := by omega
        have ht : t=9 := by simpa using hfirst.symm
        have htzero : exitCarry T.reverse 0=0 := by omega
        have hw' : window A 1 1 [L] [9] []=T++[z] := by
          simpa [hh] using hrest
        exact ih T hlen' hh hw' htzero
      · have ha8 : a≤8 := by omega
        have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
        rw [hm] at hfirst
        omega

private theorem prior38_exact (Q Z : List Nat) :
    Accept prior38 Q Z ↔ bounded Q ∧
      window Q 1 1 [exitCarry Q 1] [7+exitCarry Q.reverse 1] []=Z++[5] := by
  by_cases b : bounded Q
  · have l := exit_bound Q 1 (by decide) b
    have h := exit_bound Q.reverse 1 (by decide)
      (by simpa [bounded] using b)
    have ll : exitCarry Q 1=0 ∨ exitCarry Q 1=1 := by omega
    have hh : exitCarry Q.reverse 1=0 ∨ exitCarry Q.reverse 1=1 := by omega
    rcases ll with l|l
    all_goals rcases hh with h|h
    all_goals simp [Accept,frameWindow,prior38,b,l,h]
  · simp [Accept,b]


/-- The actual17,16,6 output has the same shifted-nine finite-tail obstruction:
its source is18,16,9 with zero high remainder carry. -/
theorem phase38_prefix17166_tail_nonzero (P T : List Nat)
    (h38 : Accept (tableFrame 38) P (17::16::6::T)) :
    exitCarry T.reverse 0≠0 := by
  have he : Accept prior38 P (17::16::6::T) := by
    simpa only [table38] using h38
  obtain ⟨a,b,c,A,rfl⟩ := source_three prior38 P T 17 16 6 (by decide) he
  have ha : a≤18 := he.1 a (by simp)
  have hb : b≤18 := he.1 b (by simp)
  have hc : c≤18 := he.1 c (by simp)
  have bA : bounded A := fun v hv => he.1 v (by simp [hv])
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun v hv => bA v (List.mem_reverse.mp hv))
  have hp := prefix_three prior38 a b c 17 16 6 A T rfl he
  change prefixFrame prior38 [a,b,c] (exitCarry A.reverse 1)=[17,16,6] at hp
  rw [formula38_three a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  have hcq : (c+exitCarry A.reverse 1)/10≤1 := by omega
  have hbq : (b+(c+exitCarry A.reverse 1)/10)/10≤1 := by omega
  have ha18 := head38_seventeen a ((b+(c+exitCarry A.reverse 1)/10)/10)
    ha hbq hp.1
  rcases ha18 with rfl
  have hsecond : (b+1)%10+(18+(b+(c+exitCarry A.reverse 1)/10)/10)%10=16 := by
    simpa using hp.2.1
  have hbb := second38_sixteen b ((c+exitCarry A.reverse 1)/10) hb hcq hsecond
  have hthird : (c+(b+1)/10)%10+(b+(c+exitCarry A.reverse 1)/10)%10=6 := by
    simpa using hp.2.2.1
  have hbc : b=16 ∧ c=9 ∧ exitCarry A.reverse 1=0 := by
    rcases hbb with hb7|hb16
    · subst b
      have hm : (7+(c+exitCarry A.reverse 1)/10)%10=
          7+(c+exitCarry A.reverse 1)/10 := Nat.mod_eq_of_lt (by omega)
      rw [hm] at hthird
      omega
    · subst b
      have hm : (16+(c+exitCarry A.reverse 1)/10)%10=
          6+(c+exitCarry A.reverse 1)/10 := by omega
      rw [hm] at hthird
      have hq0 : (c+exitCarry A.reverse 1)/10=0 := by omega
      have hsmall : c+exitCarry A.reverse 1<10 := by omega
      have hc9 : c≤9 := by omega
      have hdiv : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
      have hmod := Nat.mod_add_div (c+1) 10
      change (c+1)%10+(6+(c+exitCarry A.reverse 1)/10)=6 at hthird
      rcases hdiv with hdiv|hdiv <;> rw [hdiv] at hmod <;> omega
  obtain ⟨rfl,rfl,hk0⟩ := hbc
  have hlen : T.length=A.length := by
    have hh := accepted_length prior38 (18::16::9::A) (17::16::6::T)
      (by decide) he
    simpa using hh
  have hw := ((prior38_exact (18::16::9::A) (17::16::6::T)).mp he).2
  have hw' : window A 1 1 [exitCarry A 1] [9] []=T++[5] := by
    have hdrop := congrArg (List.drop 3) hw
    simpa [window_cons,high_cons,hk0,exitCarry] using hdrop
  exact shifted_nine_zero_tail A T (exitCarry A 1) 5 hlen hk0 hw'

/-- An actual15,13,13 target needs17,16,6 with zero remaining high carry.
The immediately preceding actual phase38 edge forbids that carry state. -/
theorem phases38_39_no_prefix151313 (P R T : List Nat)
    (h38 : Accept (tableFrame 38) P R)
    (h39 : Accept (tableFrame 39) R (15::13::13::T)) : False := by
  obtain ⟨c,F,hR,bF,hc,hk,hq0,hthird⟩ := phase39_prefix1513_source R T 13 h39
  have hck : c=6 ∧ exitCarry F.reverse 0=0 := by
    have hsmall : c+exitCarry F.reverse 0<10 := by omega
    have hc9 : c≤9 := by omega
    have hdiv : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
    have hd := Nat.mod_add_div (c+1) 10
    have he := Nat.mod_add_div (c+exitCarry F.reverse 0) 10
    rw [hq0] at he
    rcases hdiv with hdiv|hdiv <;> rw [hdiv] at hd <;> omega
  obtain ⟨rfl,hk0⟩ := hck
  have he38 : Accept (tableFrame 38) P (17::16::6::F) := by
    simpa only [hR] using h38
  exact phase38_prefix17166_tail_nonzero P F he38 hk0

/-- The exact finite-tail exclusion holds in every independent original lap. -/
theorem first228_phase40_no_prefix151313
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) :
    Q ((76*k.val+192)%228)≠15::13::13::T := by
  intro h40
  let s : Nat := (76*k.val+190)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm : s%76=38 := by dsimp [s]; omega
  have hm1 : (s+1)%76=39 := by dsimp [s]; omega
  have hr : (76*k.val+192)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he38 : Accept (tableFrame 38) (Q s) (Q (s+1)) := by
    simpa only [hm,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have he39 : Accept (tableFrame 39) (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have hz : Q (s+2)=15::13::13::T := by simpa only [hr] using h40
  rw [hz] at he39
  exact phases38_39_no_prefix151313 (Q s) (Q (s+1)) T he38 he39

#print axioms phase36_no_prefix891
#print axioms phases36_37_no_prefix182
#print axioms first228_phase38_no_prefix182
#print axioms phases36_39_prefix1540_ancestry
#print axioms first228_phase40_prefix1540_ancestry
#print axioms phases36_37_no_prefix1811seven_sixteen
#print axioms phases36_39_no_prefix1540
#print axioms first228_phase40_no_prefix1540
#print axioms phases36_39_no_prefix154
#print axioms first228_phase40_no_prefix154
#print axioms phases36_37_no_prefix184
#print axioms phases36_39_no_prefix1589
#print axioms first228_phase40_no_prefix1589
#print axioms phases38_39_prefix1513_third_gap
#print axioms first228_phase40_prefix1513_third_gap
#print axioms phase38_prefix17166_tail_nonzero
#print axioms phases38_39_no_prefix151313
#print axioms first228_phase40_no_prefix151313


/-- The complete phase36 edge gives a second-coefficient bound after head8.
The proof includes a two-cell source and does not assume a third cell exists. -/
private theorem phase36_head8_second_lower (P T : List Nat) (y : Nat)
    (h36 : Accept (tableFrame 36) P (8::y::T)) : 4≤y := by
  have he : Accept prior36 P (8::y::T) := by
    simpa only [table36] using h36
  have hn := accepted_length prior36 P (8::y::T) (by decide) he
  cases P with
  | nil => simp at hn
  | cons a P =>
    cases P with
    | nil => simp at hn
    | cons b F =>
      have ha : a≤18 := he.1 a (by simp)
      have hb : b≤18 := he.1 b (by simp)
      have bF : bounded F := fun v hv => he.1 v (by simp [hv])
      have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
        (fun v hv => bF v (List.mem_reverse.mp hv))
      have hq : (b+exitCarry F.reverse 1)/10≤1 := by omega
      have hp := take_window_prefix prior36 [a,b] F
      have hw := he.2.2.1
      change frameWindow prior36 ([a,b]++F)=[]++(8::y::T)++[2] at hw
      rw [hw] at hp
      have hp' : prefixFrame prior36 [a,b] (exitCarry F.reverse 1)=[8,y] := by
        simpa using hp.symm
      have hf : prefixFrame prior36 [a,b] (exitCarry F.reverse 1)=
          [a%10+(3+(a+(b+exitCarry F.reverse 1)/10)/10),
           (b+a/10)%10+(a+(b+exitCarry F.reverse 1)/10)%10] := by
        have hg : (a+(b+exitCarry F.reverse 1)/10)/10=0 ∨
            (a+(b+exitCarry F.reverse 1)/10)/10=1 := by omega
        rcases hg with hg|hg <;>
          simp [prefixFrame,prior36,digits,exitCarry,hg]
      rw [hf] at hp'
      simp only [List.cons.injEq] at hp'
      have haa := head36_eight a ((b+exitCarry F.reverse 1)/10) ha hq hp'.1
      have hs := hp'.2.1
      rcases haa with rfl|rfl
      · have hm : (5+(b+exitCarry F.reverse 1)/10)%10=
            5+(b+exitCarry F.reverse 1)/10 :=
          Nat.mod_eq_of_lt (by omega)
        simp only [Nat.reduceDiv,Nat.add_zero] at hs
        rw [hm] at hs
        omega
      · have hm : (14+(b+exitCarry F.reverse 1)/10)%10=
            4+(b+exitCarry F.reverse 1)/10 := by omega
        simp only [Nat.reduceDiv] at hs
        rw [hm] at hs
        omega

/-- The actual phase36 second equation after head8 has two correlated
source alternatives. The incoming carry remains the same q in both terms. -/
private theorem second36_seven (a b q : Nat)
    (ha : a=5 ∨ a=14) (hb : b≤18) (hq : q≤1)
    (hs : (b+a/10)%10+(a+(b+q)/10)%10=7) : b=2 ∨ b=11 := by
  have hg : (b+q)/10=0 ∨ (b+q)/10=1 := by omega
  rcases ha with rfl|rfl
  all_goals rcases hg with hg|hg
  all_goals rw [hg] at hs
  all_goals simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hs
  all_goals omega


/-- Exact phase37 pair inversion for the two target heads used below.
A one-cell source would produce the complete word[17,4], so it is handled
before taking the two-cell prefix. The same remaining carry is retained. -/
private theorem phase37_head5_or14_source (P T : List Nat) (x : Nat)
    (hx : x=5 ∨ x=14) (h37 : Accept prior37 P (x::T)) :
    ∃ b F, P=8::b::F ∧ bounded F ∧
      ((x=5 ∧ b=2 ∧ exitCarry F.reverse 0=1) ∨
       (x=14 ∧ b=7 ∧ exitCarry F.reverse 0=0)) := by
  have hg : exitCarry P.reverse 0=0 := by
    have hgate := h37.2.1
    change (if exitCarry P.reverse 0=0 then true else false)=true at hgate
    by_cases he : exitCarry P.reverse 0=0
    · exact he
    · rw [if_neg he] at hgate
      cases hgate
  have hn := accepted_length prior37 P (x::T) (by decide) h37
  cases P with
  | nil => simp at hn
  | cons a P =>
    cases P with
    | nil =>
      have ha : a≤18 := h37.1 a (by simp)
      have hga : (a+0)/10=0 := by simpa [exitCarry] using hg
      have hp := take_window_prefix prior37 [a] []
      have hw := h37.2.2.1
      change frameWindow prior37 ([a]++[])=[17]++(x::T)++[] at hw
      rw [hw] at hp
      have hp' : prefixFrame prior37 [a] 0=[17] := by
        simpa [exitCarry] using hp.symm
      have hh : (a+1)%10+(a+0)%10=17 := by
        simpa [prefixFrame,prior37,digits,exitCarry] using hp'
      obtain ⟨rfl,_⟩ := head37_seventeen a 0 ha (by decide) hga hh
      have hfull := h37.2.2.1
      rcases hx with rfl|rfl <;>
        simp [frameWindow,prior37,window,digits,exitCarry] at hfull
    | cons b F =>
      have ha : a≤18 := h37.1 a (by simp)
      have hb : b≤18 := h37.1 b (by simp)
      have bF : bounded F := fun v hv => h37.1 v (by simp [hv])
      have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
        (fun v hv => bF v (List.mem_reverse.mp hv))
      have hq : (b+exitCarry F.reverse 0)/10≤1 := by omega
      rw [high_cons,high_cons] at hg
      have hp := take_window_prefix prior37 [a,b] F
      have hw := h37.2.2.1
      change frameWindow prior37 ([a,b]++F)=[17]++(x::T)++[] at hw
      rw [hw] at hp
      have hp' : prefixFrame prior37 [a,b] (exitCarry F.reverse 0)=[17,x] := by
        simpa using hp.symm
      have hf : prefixFrame prior37 [a,b] (exitCarry F.reverse 0)=
          [(a+1)%10+(a+(b+exitCarry F.reverse 0)/10)%10,
           (b+(a+1)/10)%10+(b+exitCarry F.reverse 0)%10] := by
        simp [prefixFrame,prior37,digits,exitCarry]
      rw [hf] at hp'
      simp only [List.cons.injEq] at hp'
      obtain ⟨rfl,hq0⟩ := head37_seventeen a
        ((b+exitCarry F.reverse 0)/10) ha hq hg hp'.1
      have hs : b%10+(b+exitCarry F.reverse 0)%10=x := by
        simpa using hp'.2.1
      have hsmall : b+exitCarry F.reverse 0<10 := by omega
      have hbsmall : b<10 := by omega
      rw [Nat.mod_eq_of_lt hbsmall,Nat.mod_eq_of_lt hsmall] at hs
      rcases hx with rfl|rfl
      · have hb2 : b=2 := by omega
        have hk1 : exitCarry F.reverse 0=1 := by omega
        exact ⟨b,F,rfl,bF,Or.inl ⟨rfl,hb2,hk1⟩⟩
      · have hb7 : b=7 := by omega
        have hk0 : exitCarry F.reverse 0=0 := by omega
        exact ⟨b,F,rfl,bF,Or.inr ⟨rfl,hb7,hk0⟩⟩


/-- Consecutive actual phases36/37 exclude every phase38 word beginning5.
The intervening word is the same complete source for phase37 and target
for phase36, including its original finite remainder. -/
theorem phases36_37_no_prefix5 (P R T : List Nat)
    (h36 : Accept (tableFrame 36) P R)
    (h37 : Accept (tableFrame 37) R (5::T)) : False := by
  have he37 : Accept prior37 R (5::T) := by
    simpa only [table37] using h37
  obtain ⟨b,F,hR,bF,hcases⟩ :=
    phase37_head5_or14_source R T 5 (Or.inl rfl) he37
  rcases hcases with ⟨_,hb2,_⟩|⟨hbad,_,_⟩
  · have he36 : Accept (tableFrame 36) P (8::2::F) := by
      simpa only [hR,hb2] using h36
    have hy := phase36_head8_second_lower P F 2 he36
    omega
  · omega


/-- The same complete phase36/37 pair excludes a phase38 prefix14,1.
The two-cell intervening word[8,7] is rejected by its full last output4;
longer words would force the forbidden phase36 prefix8,7,0. -/
theorem phases36_37_no_prefix141 (P R T : List Nat)
    (h36 : Accept (tableFrame 36) P R)
    (h37 : Accept (tableFrame 37) R (14::1::T)) : False := by
  have hthirdlower (A B : List Nat) (z : Nat)
      (hA : Accept (tableFrame 36) A (8::7::z::B)) : 1≤z := by
    have he : Accept prior36 A (8::7::z::B) := by
      simpa only [table36] using hA
    obtain ⟨a,b,c,F,rfl⟩ := source_three prior36 A B 8 7 z (by decide) he
    have ha : a≤18 := he.1 a (by simp)
    have hb : b≤18 := he.1 b (by simp)
    have hc : c≤18 := he.1 c (by simp)
    have bF : bounded F := fun v hv => he.1 v (by simp [hv])
    have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
      (fun v hv => bF v (List.mem_reverse.mp hv))
    have hp := prefix_three prior36 a b c 8 7 z F B rfl he
    change prefixFrame prior36 [a,b,c] (exitCarry F.reverse 1)=[8,7,z] at hp
    rw [formula36_three a b c _ ha hb hc hk] at hp
    simp only [List.cons.injEq] at hp
    have hcq : (c+exitCarry F.reverse 1)/10≤1 := by omega
    have hbq : (b+(c+exitCarry F.reverse 1)/10)/10≤1 := by omega
    have haa := head36_eight a ((b+(c+exitCarry F.reverse 1)/10)/10) ha hbq hp.1
    have hbb := second36_seven a b ((c+exitCarry F.reverse 1)/10)
      haa hb hcq hp.2.1
    have ht := hp.2.2.1
    rcases hbb with rfl|rfl
    · have hm : (2+(c+exitCarry F.reverse 1)/10)%10=
          2+(c+exitCarry F.reverse 1)/10 := Nat.mod_eq_of_lt (by omega)
      rw [hm] at ht
      omega
    · have hm : (11+(c+exitCarry F.reverse 1)/10)%10=
          1+(c+exitCarry F.reverse 1)/10 := by omega
      rw [hm] at ht
      omega
  have he37 : Accept prior37 R (14::1::T) := by
    simpa only [table37] using h37
  obtain ⟨b,F,hR,bF,hcases⟩ :=
    phase37_head5_or14_source R (1::T) 14 (Or.inr rfl) he37
  rcases hcases with ⟨hbad,_,_⟩|⟨_,hb7,hFcarry⟩
  · omega
  · have hR' : R=8::7::F := by simpa only [hb7] using hR
    have he37' : Accept prior37 (8::7::F) (14::1::T) := by
      simpa only [hR'] using he37
    cases F with
    | nil =>
      have hfull := he37'.2.2.1
      simp [frameWindow,prior37,window,digits,exitCarry] at hfull
    | cons c F =>
      have hhigh : (c+exitCarry F.reverse 0)/10=0 := by
        simpa only [high_cons] using hFcarry
      have hp := take_window_prefix prior37 [8,7,c] F
      have hw := he37'.2.2.1
      change frameWindow prior37 ([8,7,c]++F)=[17]++(14::1::T)++[] at hw
      rw [hw] at hp
      have hp' : prefixFrame prior37 [8,7,c] (exitCarry F.reverse 0)=[17,14,1] := by
        simpa using hp.symm
      rw [formula37_three] at hp'
      simp only [List.cons.injEq] at hp'
      have hs : c%10+(c+exitCarry F.reverse 0)%10=1 := by
        simpa using hp'.2.2.1
      have hsmall : c+exitCarry F.reverse 0<10 := by omega
      have hcsmall : c<10 := by omega
      rw [Nat.mod_eq_of_lt hcsmall,Nat.mod_eq_of_lt hsmall] at hs
      have hc0 : c=0 := by omega
      have he36 : Accept (tableFrame 36) P (8::7::0::F) := by
        simpa only [hR',hc0] using h36
      have hz := hthirdlower P F 0 he36
      omega


/-- Every independent original lap excludes a phase38 head5. -/
theorem first228_phase38_no_prefix5
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) :
    Q ((76*k.val+190)%228)≠5::T := by
  intro h38
  let s : Nat := (76*k.val+188)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm : s%76=36 := by dsimp [s]; omega
  have hm1 : (s+1)%76=37 := by dsimp [s]; omega
  have hr : (76*k.val+190)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he36 : Accept (tableFrame 36) (Q s) (Q (s+1)) := by
    simpa only [hm,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have he37 : Accept (tableFrame 37) (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have hz : Q (s+2)=5::T := by simpa only [hr] using h38
  rw [hz] at he37
  exact phases36_37_no_prefix5 (Q s) (Q (s+1)) T he36 he37

/-- Every independent original lap excludes a phase38 prefix14,1. -/
theorem first228_phase38_no_prefix141
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) :
    Q ((76*k.val+190)%228)≠14::1::T := by
  intro h38
  let s : Nat := (76*k.val+188)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm : s%76=36 := by dsimp [s]; omega
  have hm1 : (s+1)%76=37 := by dsimp [s]; omega
  have hr : (76*k.val+190)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he36 : Accept (tableFrame 36) (Q s) (Q (s+1)) := by
    simpa only [hm,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have he37 : Accept (tableFrame 37) (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have hz : Q (s+2)=14::1::T := by simpa only [hr] using h38
  rw [hz] at he37
  exact phases36_37_no_prefix141 (Q s) (Q (s+1)) T he36 he37

#print axioms phases36_37_no_prefix5
#print axioms first228_phase38_no_prefix5
#print axioms phases36_37_no_prefix141
#print axioms first228_phase38_no_prefix141

private theorem third36_five_seven (a b c q : Nat)
    (ha : a=5 ∨ a=14) (hb : b=2 ∨ b=11) (hc : c≤18) (hq : q≤1)
    (hs : (c+(b+a/10)/10)%10+(b+(c+q)/10)%10=5) : c=3 ∨ c=12 := by
  have hg : (c+q)/10=0 ∨ (c+q)/10=1 := by omega
  rcases ha with rfl|rfl
  all_goals rcases hb with rfl|rfl
  all_goals rcases hg with hg|hg
  all_goals rw [hg] at hs
  all_goals simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hs
  all_goals omega

private theorem phase36_prefix875_fourth_lower (P T : List Nat) (w : Nat)
    (h36 : Accept (tableFrame 36) P (8::7::5::w::T)) : 2≤w := by
  have he : Accept prior36 P (8::7::5::w::T) := by
    simpa only [table36] using h36
  obtain ⟨a,b,c,d,A,rfl⟩ := source_four prior36 P T 8 7 5 w (by decide) he
  have ha : a≤18 := he.1 a (by simp)
  have hb : b≤18 := he.1 b (by simp)
  have hc : c≤18 := he.1 c (by simp)
  have hd : d≤18 := he.1 d (by simp)
  have bA : bounded A := fun v hv => he.1 v (by simp [hv])
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun v hv => bA v (List.mem_reverse.mp hv))
  have hp := prefix_four prior36 a b c d 8 7 5 w A T rfl he
  change prefixFrame prior36 [a,b,c,d] (exitCarry A.reverse 1)=[8,7,5,w] at hp
  rw [formula36_four a b c d _ ha hb hc hd hk] at hp
  simp only [List.cons.injEq] at hp
  have hdq : (d+exitCarry A.reverse 1)/10≤1 := by omega
  have hcq : (c+(d+exitCarry A.reverse 1)/10)/10≤1 := by omega
  have hbq : (b+(c+(d+exitCarry A.reverse 1)/10)/10)/10≤1 := by omega
  have haa := head36_eight a ((b+(c+(d+exitCarry A.reverse 1)/10)/10)/10)
    ha hbq hp.1
  have hbb := second36_seven a b ((c+(d+exitCarry A.reverse 1)/10)/10)
    haa hb hcq hp.2.1
  have hcc := third36_five_seven a b c ((d+exitCarry A.reverse 1)/10)
    haa hbb hc hdq hp.2.2.1
  have hlast := hp.2.2.2.1
  rcases haa with rfl|rfl
  all_goals rcases hbb with rfl|rfl
  all_goals rcases hcc with rfl|rfl
  all_goals simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hlast
  all_goals omega

private theorem phase37_prefix1410_source (P T : List Nat) (z : Nat)
    (h37 : Accept prior37 P (14::10::z::T)) :
    ∃ F, P=8::7::5::F ∧ bounded F ∧ exitCarry F.reverse 0=0 := by
  obtain ⟨a,b,c,F,rfl⟩ := source_three prior37 P T 14 10 z (by decide) h37
  have ha : a≤18 := h37.1 a (by simp)
  have hb : b≤18 := h37.1 b (by simp)
  have hc : c≤18 := h37.1 c (by simp)
  have bF : bounded F := fun v hv => h37.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hg : exitCarry (a::b::c::F).reverse 0=0 := by
    have hgate := h37.2.1
    change (if exitCarry (a::b::c::F).reverse 0=0 then true else false)=true at hgate
    by_cases he : exitCarry (a::b::c::F).reverse 0=0
    · exact he
    · rw [if_neg he] at hgate
      cases hgate
  rw [high_cons,high_cons,high_cons] at hg
  have hp := prefix_three_shifted prior37 a b c 17 14 10 z F T rfl h37
  change prefixFrame prior37 [a,b,c] (exitCarry F.reverse 0)=[17,14,10] at hp
  rw [formula37_three] at hp
  simp only [List.cons.injEq] at hp
  have hcq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hbq : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  obtain ⟨rfl,hbp0⟩ := head37_seventeen a
    ((b+(c+exitCarry F.reverse 0)/10)/10) ha hbq hg hp.1
  have hsecond : b%10+(b+(c+exitCarry F.reverse 0)/10)%10=14 := by
    simpa using hp.2.1
  have hbdata : b=7 ∧ (c+exitCarry F.reverse 0)/10=0 := by
    have hsmall : b+(c+exitCarry F.reverse 0)/10<10 := by omega
    have hbsmall : b<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hbsmall] at hsecond
    omega
  obtain ⟨rfl,hcq0⟩ := hbdata
  have hthird : c%10+(c+exitCarry F.reverse 0)%10=10 := by
    simpa using hp.2.2.1
  have hcdata : c=5 ∧ exitCarry F.reverse 0=0 := by
    have hsmall : c+exitCarry F.reverse 0<10 := by omega
    have hcsmall : c<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hcsmall] at hthird
    omega
  obtain ⟨rfl,hk1⟩ := hcdata
  exact ⟨F,rfl,bF,hk1⟩

/-- Consecutive actual phases36/37 force the third coefficient after14,10
to be at least4. The empty source tail gives4 exactly; a nonempty tail
inherits the preceding edge's fourth-coefficient lower bound. -/
theorem phases36_37_prefix1410_third_lower (P R T : List Nat) (z : Nat)
    (h36 : Accept (tableFrame 36) P R)
    (h37 : Accept (tableFrame 37) R (14::10::z::T)) : 4≤z := by
  have he37 : Accept prior37 R (14::10::z::T) := by
    simpa only [table37] using h37
  obtain ⟨F,hR,bF,hF⟩ := phase37_prefix1410_source R T z he37
  cases F with
  | nil =>
    have he : Accept prior37 [8,7,5] (14::10::z::T) := by
      simpa only [hR] using he37
    have hw := he.2.2.1
    change [17,14,10,4]=17::14::10::z::(T++[]) at hw
    simp only [List.cons.injEq] at hw
    have hz4 := hw.2.2.2.1
    omega
  | cons d D =>
    have he36 : Accept (tableFrame 36) P (8::7::5::d::D) := by
      simpa only [hR] using h36
    have hd2 := phase36_prefix875_fourth_lower P D d he36
    have bD : bounded D := fun v hv => bF v (by simp [hv])
    have hk : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
      (fun v hv => bD v (List.mem_reverse.mp hv))
    have hg : (d+exitCarry D.reverse 0)/10=0 := by
      simpa only [high_cons] using hF
    have he : Accept prior37 (8::7::5::d::D) (14::10::z::T) := by
      simpa only [hR] using he37
    have hp := prefix_four_shifted prior37 8 7 5 d 17 14 10 z D T rfl he
    change prefixFrame prior37 [8,7,5,d] (exitCarry D.reverse 0)=[17,14,10,z] at hp
    rw [formula37_four] at hp
    simp only [List.cons.injEq] at hp
    have hlast : d%10+(d+exitCarry D.reverse 0)%10=z := by
      simpa using hp.2.2.2.1
    have hsmall : d+exitCarry D.reverse 0<10 := by omega
    have hdsmall : d<10 := by omega
    rw [Nat.mod_eq_of_lt hdsmall,Nat.mod_eq_of_lt hsmall] at hlast
    omega

/-- Every independent original lap satisfies the phase38 lower bound after14,10.
No width or nonempty-tail hypothesis is introduced. -/
theorem first228_phase38_prefix1410_third_lower
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (z : Nat)
    (h38 : Q ((76*k.val+190)%228)=14::10::z::T) : 4≤z := by
  let s : Nat := (76*k.val+188)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm : s%76=36 := by dsimp [s]; omega
  have hm1 : (s+1)%76=37 := by dsimp [s]; omega
  have hr : (76*k.val+190)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he36 : Accept (tableFrame 36) (Q s) (Q (s+1)) := by
    simpa only [hm,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have he37 : Accept (tableFrame 37) (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have hz : Q (s+2)=14::10::z::T := by simpa only [hr] using h38
  rw [hz] at he37
  exact phases36_37_prefix1410_third_lower (Q s) (Q (s+1)) T z he36 he37

#print axioms phases36_37_prefix1410_third_lower
#print axioms first228_phase38_prefix1410_third_lower
end N228ClosingPrefix85
