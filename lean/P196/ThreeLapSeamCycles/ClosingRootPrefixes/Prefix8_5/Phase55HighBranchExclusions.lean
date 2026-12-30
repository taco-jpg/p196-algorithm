import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.TwelveEdges.Core

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Complete physical phase54, including its terminal border2. -/
def closing54 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,1,0,[0],[8],[],true,true,[1],[9],[],true,true,[],[2]⟩

/-- Complete physical phase55. The actual reverse exit is1, and the
terminal border4 determines the actual forward exit. -/
def closing55 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,0,0,[2],[],[2],false,true,[3],[],[2],true,true,[],[4]⟩

theorem table54 : tableFrame 54=closing54 := rfl
theorem table55 : tableFrame 55=closing55 := rfl

private theorem fiftyfour_two_formula (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1) :
    prefixFrame closing54 [a,b] k =
      [(a+1)%10+(8+(a+(b+k)/10)/10),
       (b+(a+1)/10)%10+(a+(b+k)/10)%10] := by
  have hq : (b+k)/10≤1 := by omega
  have he : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  rcases he with he|he <;> simp [prefixFrame,closing54,digits,exitCarry,he]

private theorem fiftyfour_head_fifteen (a r : Nat)
    (ha : a≤18) (hr : r≤1)
    (h : (a+1)%10+(8+(a+r)/10)=15) : a=6 ∨ a=15 := by
  have hd := Nat.mod_add_div (a+1) 10
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hh : (a+r)/10=0 ∨ (a+r)/10=1 := by omega
  rcases hl with hl|hl <;> rcases hh with hh|hh
  all_goals
    rw [hl] at hd
    rw [hh] at h
    omega

private theorem fiftyfour_second_bound (a r B x : Nat)
    (hr : r≤1) (hB : B≤9) (ha : a=6 ∨ a=15)
    (h : B+(a+r)%10=x) : x≤16 := by
  have hrc : r=0 ∨ r=1 := by omega
  rcases ha with rfl|rfl <;> rcases hrc with rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at h; omega

/-- The full phase54 edge bounds the second cell following an output15.
The target may have exactly two cells; no fourth source cell is assumed. -/
theorem phase54_prefix15_second_le_sixteen (P T : List Nat) (x : Nat)
    (h54 : Accept closing54 P (15::x::T)) : x≤16 := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, P=a::b::F := by
    have hn := accepted_length closing54 P (15::x::T) (by decide) h54
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h54.1 a (by simp)
  have hb : b≤18 := h54.1 b (by simp)
  have bF : bounded F := fun q hq => h54.1 q (by simp [hq])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by omega) (by simpa using bF)
  have hr : (b+exitCarry F.reverse 1)/10≤1 := by omega
  have hp := take_window_prefix closing54 [a,b] F
  have hw := h54.2.2.1
  change frameWindow closing54 ([a,b]++F)=[]++(15::x::T)++[2] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing54 [a,b] (exitCarry F.reverse 1)=[15,x] := by
    simpa [closing54] using hp.symm
  rw [fiftyfour_two_formula a b _ ha hb hk] at hp'
  simp only [List.cons.injEq] at hp'
  have haCases := fiftyfour_head_fifteen a ((b+exitCarry F.reverse 1)/10)
    ha hr hp'.1
  have hB : (b+(a+1)/10)%10≤9 := by omega
  exact fiftyfour_second_bound a ((b+exitCarry F.reverse 1)/10)
    ((b+(a+1)/10)%10) x hr hB haCases hp'.2.1

private theorem fiftyfive_two_formula (a b k : Nat) :
    prefixFrame closing55 [a,b] k =
      [(a+1)%10+(a+(b+k)/10)%10,
       (b+(a+1)/10)%10+(b+k)%10] := by
  simp [prefixFrame,closing55,digits,exitCarry]

private theorem fiftyfive_complete_aligned (P Z : List Nat)
    (h55 : Accept closing55 P Z) :
    aligned P 1 0=Z ∧ exitCarry P 1=0 ∧ exitCarry P.reverse 0=1 := by
  have he : exitCarry P 1≤1 := exit_bound P 1 (by decide) h55.1
  have heCases : exitCarry P 1=0 ∨ exitCarry P 1=1 := by omega
  have hw0 := h55.2.2.1
  have hw : window P 1 0 [2+exitCarry P 1] [] [2]=Z++[4] := by
    rcases heCases with he0|he1
    · simpa [frameWindow,closing55,he0] using hw0
    · simpa [frameWindow,closing55,he1] using hw0
  rw [odd_window] at hw
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at hw
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hw
  simp at hlast
  have hz : exitCarry P 1=0 := by omega
  have himage : aligned P 1 0=Z := by
    have ha : aligned P 1 0++[4]=Z++[4] := by simpa [hz] using hw
    exact List.append_cancel_right ha
  have hhiBound : exitCarry P.reverse 0≤1 :=
    exit_bound P.reverse 0 (by decide) (by simpa using h55.1)
  have hhiNonzero : exitCarry P.reverse 0≠0 := by
    intro hn
    have hg := h55.2.1
    change (if exitCarry P.reverse 0=0 then false else true)=true at hg
    simp [hn] at hg
  have hhi : exitCarry P.reverse 0=1 := by omega
  exact ⟨himage,hz,hhi⟩

/-- A physical phase55 target12,18 forces the same source15,18.
Its whole finite remainder, forward exit0, reverse exit1 and aligned
target remainder are retained. -/
theorem phase55_prefix1218_source (P T : List Nat)
    (h55 : Accept closing55 P (12::18::T)) :
    ∃ F, P=15::18::F ∧ bounded F ∧ exitCarry F.reverse 0=1 ∧
      exitCarry F 1=0 ∧ T=aligned F 1 0 ∧ T.length=F.length ∧ F≠[] := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, P=a::b::F := by
    have hn := accepted_length closing55 P (12::18::T) (by decide) h55
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h55.1 a (by simp)
  have hb : b≤18 := h55.1 b (by simp)
  have bF : bounded F := fun q hq => h55.1 q (by simp [hq])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by omega) (by simpa using bF)
  have hr : (b+exitCarry F.reverse 0)/10≤1 := by omega
  obtain ⟨himage,hlo,hhi⟩ := fiftyfive_complete_aligned (a::b::F) (12::18::T) h55
  have hgate : (a+(b+exitCarry F.reverse 0)/10)/10=1 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing55 [a,b] F
  have hw := h55.2.2.1
  change frameWindow closing55 ([a,b]++F)=[]++(12::18::T)++[4] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing55 [a,b] (exitCarry F.reverse 0)=[12,18] := by
    simpa [closing55] using hp.symm
  rw [fiftyfive_two_formula] at hp'
  simp only [List.cons.injEq] at hp'
  have hfirst := hp'.1
  have hu := nonnine_cell_unique a 15 1 ((b+exitCarry F.reverse 0)/10) 1
    ha (by decide) (by decide) hr (by decide)
    (by simpa using hgate) (by simpa using hfirst) (by omega)
  have ha15 : a=15 := hu.1
  have hr1 : (b+exitCarry F.reverse 0)/10=1 := hu.2
  subst a
  have hsecond : (b+1)%10+(b+exitCarry F.reverse 0)%10=18 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using hp'.2.1
  have hv := nonnine_cell_unique b 18 1 (exitCarry F.reverse 0) 1
    hb (by decide) (by decide) hk (by decide)
    (by simpa using hr1) (by simpa using hsecond) (by omega)
  have hb18 : b=18 := hv.1
  have hk1 : exitCarry F.reverse 0=1 := hv.2
  subst b
  have he : exitCarry F 1=0 := by simpa [exitCarry] using hlo
  have ht : aligned F 1 0=T := by
    have hdrop := congrArg (List.drop 2) himage
    simpa only [aligned_cons,List.drop_succ_cons,List.drop_zero,
      Nat.reduceAdd,Nat.reduceDiv] using hdrop
  have hn := accepted_length closing55 (15::18::F) (12::18::T) (by decide) h55
  have hlen : T.length=F.length := by simpa using hn
  have hne : F≠[] := by
    intro hf
    subst F
    simpa [exitCarry] using hk1
  exact ⟨F,rfl,bF,hk1,he,ht.symm,hlen,hne⟩

/-- Consecutive complete phase54/55 edges cannot have target12,18. -/
theorem phases54_55_no_prefix1218 (P R T : List Nat)
    (h54 : Accept closing54 P R)
    (h55 : Accept closing55 R (12::18::T)) : False := by
  obtain ⟨F,hR,bF,hhi,hlo,ht,hlen,hne⟩ := phase55_prefix1218_source R T h55
  have he : Accept closing54 P (15::18::F) := by simpa only [hR] using h54
  have hbound := phase54_prefix15_second_le_sixteen P F 18 he
  omega

/-- The exclusion applies at every independently indexed original lap,
with the actual phase54/55 words and an arbitrary finite target tail. -/
theorem first228_phase56_no_prefix1218
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h56 : Q ((76*k.val+208)%228)=12::18::T) : False := by
  let s : Nat := (76*k.val+206)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=54 := by dsimp [s]; omega
  have hm1 : (s+1)%76=55 := by dsimp [s]; omega
  have hr2 : (76*k.val+208)%228=s+2 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he54 : Accept closing54 (Q s) (Q (s+1)) := by
    simpa only [hm0,table54,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he55 : Accept closing55 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table55,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht : Q (s+2)=12::18::T := by simpa only [hr2] using h56
  have he : Accept closing55 (Q (s+1)) (12::18::T) := by
    simpa only [ht] using he55
  exact phases54_55_no_prefix1218 (Q s) (Q (s+1)) T he54 he

private theorem fiftyfour_three_formula (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame closing54 [a,b,c] k =
      [(a+1)%10+(8+(a+(b+(c+k)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10] := by
  have hq : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10≤1 := by omega
  have he : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  rcases he with he|he <;> simp [prefixFrame,closing54,digits,exitCarry,he]

private theorem fiftyfour_head_eleven (a r : Nat)
    (ha : a≤18) (hr : r≤1)
    (h : (a+1)%10+(8+(a+r)/10)=11) : a=2 ∨ a=11 := by
  have hd := Nat.mod_add_div (a+1) 10
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hh : (a+r)/10=0 ∨ (a+r)/10=1 := by omega
  rcases hl with hl|hl <;> rcases hh with hh|hh
  all_goals
    rw [hl] at hd
    rw [hh] at h
    omega

private theorem fiftyfour_pair118 (a b q : Nat)
    (ha : a≤18) (hb : b≤18) (hq : q≤1)
    (h0 : (a+1)%10+(8+(a+(b+q)/10)/10)=11)
    (h1 : (b+(a+1)/10)%10+(a+(b+q)/10)%10=8) : b=6 ∨ b=15 := by
  have hr : (b+q)/10≤1 := by omega
  have hrc : (b+q)/10=0 ∨ (b+q)/10=1 := by omega
  have hd0 := Nat.mod_add_div b 10
  have hd1 := Nat.mod_add_div (b+1) 10
  rcases fiftyfour_head_eleven a ((b+q)/10) ha hr h0 with rfl|rfl
  all_goals
    rcases hrc with hr0|hr0
    all_goals
      simp only [hr0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h1
      omega

private theorem fiftyfour_third_bound (b q B x : Nat)
    (hq : q≤1) (hB : B≤9) (hb : b=6 ∨ b=15)
    (h : B+(b+q)%10=x) : x≤16 := by
  have hqc : q=0 ∨ q=1 := by omega
  rcases hb with rfl|rfl <;> rcases hqc with rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at h; omega

/-- The complete phase54 target11,8,x has third cell at most16.
The exact width-three boundary remains included. -/
theorem phase54_prefix118_third_le_sixteen (P T : List Nat) (x : Nat)
    (h54 : Accept closing54 P (11::8::x::T)) : x≤16 := by
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, P=a::b::c::F := by
    have hn := accepted_length closing54 P (11::8::x::T) (by decide) h54
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b P =>
        cases P with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h54.1 a (by simp)
  have hb : b≤18 := h54.1 b (by simp)
  have hc : c≤18 := h54.1 c (by simp)
  have bF : bounded F := fun q hq => h54.1 q (by simp [hq])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by omega) (by simpa using bF)
  have hq : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hp := take_window_prefix closing54 [a,b,c] F
  have hw := h54.2.2.1
  change frameWindow closing54 ([a,b,c]++F)=[]++(11::8::x::T)++[2] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing54 [a,b,c] (exitCarry F.reverse 1)=[11,8,x] := by
    simpa [closing54] using hp.symm
  rw [fiftyfour_three_formula a b c _ ha hb hc hk] at hp'
  simp only [List.cons.injEq] at hp'
  have hbCases := fiftyfour_pair118 a b ((c+exitCarry F.reverse 1)/10)
    ha hb hq hp'.1 hp'.2.1
  have hB : (c+(b+(a+1)/10)/10)%10≤9 := by omega
  exact fiftyfour_third_bound b ((c+exitCarry F.reverse 1)/10)
    ((c+(b+(a+1)/10)/10)%10) x hq hB hbCases hp'.2.2.1

private theorem fiftyfive_three_formula (a b c k : Nat) :
    prefixFrame closing55 [a,b,c] k =
      [(a+1)%10+(a+(b+(c+k)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+k)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+k)%10] := by
  simp [prefixFrame,closing55,digits,exitCarry]

/-- A phase55 target3,18,16 forces the source11,8,18 on the same finite
word, with reverse remainder carry0 and forward remainder exit0. -/
theorem phase55_prefix31816_source (P T : List Nat)
    (h55 : Accept closing55 P (3::18::16::T)) :
    ∃ F, P=11::8::18::F ∧ bounded F ∧ exitCarry F.reverse 0=0 ∧
      exitCarry F 1=0 ∧ T=aligned F 1 0 ∧ T.length=F.length ∧ F≠[] := by
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, P=a::b::c::F := by
    have hn := accepted_length closing55 P (3::18::16::T) (by decide) h55
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b P =>
        cases P with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h55.1 a (by simp)
  have hb : b≤18 := h55.1 b (by simp)
  have hc : c≤18 := h55.1 c (by simp)
  have bF : bounded F := fun q hq => h55.1 q (by simp [hq])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by omega) (by simpa using bF)
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hr : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  obtain ⟨himage,hlo,hhi⟩ := fiftyfive_complete_aligned (a::b::c::F) (3::18::16::T) h55
  have hgate : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing55 [a,b,c] F
  have hw := h55.2.2.1
  change frameWindow closing55 ([a,b,c]++F)=[]++(3::18::16::T)++[4] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing55 [a,b,c] (exitCarry F.reverse 0)=[3,18,16] := by
    simpa [closing55] using hp.symm
  rw [fiftyfive_three_formula] at hp'
  simp only [List.cons.injEq] at hp'
  have hfirst := hp'.1
  have hu := nonnine_cell_unique a 11 1 ((b+(c+exitCarry F.reverse 0)/10)/10) 0
    ha (by decide) (by decide) hr (by decide)
    (by simpa using hgate) (by simpa using hfirst) (by omega)
  have ha11 : a=11 := hu.1
  have hr0 : (b+(c+exitCarry F.reverse 0)/10)/10=0 := hu.2
  subst a
  have hsecond : (b+1)%10+(b+(c+exitCarry F.reverse 0)/10)%10=18 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using hp'.2.1
  have hv := nonnine_cell_unique b 8 1 ((c+exitCarry F.reverse 0)/10) 1
    hb (by decide) (by decide) hq (by decide)
    (by simpa using hr0) (by simpa using hsecond) (by omega)
  have hb8 : b=8 := hv.1
  have hq1 : (c+exitCarry F.reverse 0)/10=1 := hv.2
  subst b
  have hthird : c%10+(c+exitCarry F.reverse 0)%10=16 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hp'.2.2.1
  have hwc := nonnine_cell_unique c 18 0 (exitCarry F.reverse 0) 0
    hc (by decide) (by decide) hk (by decide)
    (by simpa using hq1) (by simpa using hthird) (by omega)
  have hc18 : c=18 := hwc.1
  have hk0 : exitCarry F.reverse 0=0 := hwc.2
  subst c
  have he : exitCarry F 1=0 := by simpa [exitCarry] using hlo
  have ht : aligned F 1 0=T := by
    have hdrop := congrArg (List.drop 3) himage
    simpa only [aligned_cons,List.drop_succ_cons,List.drop_zero,
      Nat.reduceAdd,Nat.reduceDiv] using hdrop
  have hn := accepted_length closing55 (11::8::18::F) (3::18::16::T) (by decide) h55
  have hlen : T.length=F.length := by simpa using hn
  have hne : F≠[] := by
    intro hf
    subst F
    simpa [exitCarry] using he
  exact ⟨F,rfl,bF,hk0,he,ht.symm,hlen,hne⟩

/-- The complete preceding phase54 edge excludes the forced11,8,18
source, hence consecutive phase54/55 cannot output3,18,16. -/
theorem phases54_55_no_prefix31816 (P R T : List Nat)
    (h54 : Accept closing54 P R)
    (h55 : Accept closing55 R (3::18::16::T)) : False := by
  obtain ⟨F,hR,bF,hhi,hlo,ht,hlen,hne⟩ := phase55_prefix31816_source R T h55
  have he : Accept closing54 P (11::8::18::F) := by simpa only [hR] using h54
  have hbound := phase54_prefix118_third_le_sixteen P F 18 he
  omega

/-- The three-cell exclusion uses the same actual words at each
independently indexed original lap. -/
theorem first228_phase56_no_prefix31816
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h56 : Q ((76*k.val+208)%228)=3::18::16::T) : False := by
  let s : Nat := (76*k.val+206)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=54 := by dsimp [s]; omega
  have hm1 : (s+1)%76=55 := by dsimp [s]; omega
  have hr2 : (76*k.val+208)%228=s+2 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he54 : Accept closing54 (Q s) (Q (s+1)) := by
    simpa only [hm0,table54,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he55 : Accept closing55 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table55,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht : Q (s+2)=3::18::16::T := by simpa only [hr2] using h56
  have he : Accept closing55 (Q (s+1)) (3::18::16::T) := by
    simpa only [ht] using he55
  exact phases54_55_no_prefix31816 (Q s) (Q (s+1)) T he54 he

#print axioms phase54_prefix15_second_le_sixteen
#print axioms phase55_prefix1218_source
#print axioms phases54_55_no_prefix1218
#print axioms first228_phase56_no_prefix1218
#print axioms phase54_prefix118_third_le_sixteen
#print axioms phase55_prefix31816_source
#print axioms phases54_55_no_prefix31816
#print axioms first228_phase56_no_prefix31816
end N228ClosingPrefix85
