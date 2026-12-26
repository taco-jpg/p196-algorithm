import P196.N228ClosingPrefix85.Phase61Sources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge N228ClosingPrefix856SixEdges
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def closing38 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,1,0,[0],[7],[],true,true,[1],[8],[],true,true,[],[5]⟩

theorem table38 : tableFrame 38=closing38 := rfl

private theorem source_two
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (P T : List Nat) (x y : Nat) (gf : Geometry f)
    (h : Accept f P (x::y::T)) : ∃ a b A, P=a::b::A := by
  have hn := accepted_length f P (x::y::T) gf h
  cases P with
  | nil => simp at hn
  | cons a P =>
    cases P with
    | nil => simp at hn
    | cons b A => exact ⟨a,b,A,rfl⟩

private theorem prefix_two
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b x y : Nat) (A T : List Nat) (hf : f.targetLeft=[])
    (h : Accept f (a::b::A) (x::y::T)) :
    prefixFrame f [a,b] (exitCarry A.reverse f.highIn)=[x,y] := by
  have hp := take_window_prefix f [a,b] A
  have hw := h.2.2.1
  change frameWindow f ([a,b]++A)=f.targetLeft++(x::y::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem formula61_two (a b k : Nat) :
    prefixFrame closing61 [a,b] k =
      [a%10+(a+(b+k)/10)%10,
       (b+a/10)%10+(b+k)%10] := by
  simp [prefixFrame,closing61,closing71,digits,exitCarry]

private theorem head61_six (a q : Nat)
    (ha : a≤18) (hq : q≤1) (hgate : (a+q)/10=1)
    (hs : a%10+(a+q)%10=6) : a=13 ∧ q=0 := by
  have hd := Nat.mod_add_div a 10
  have he := Nat.mod_add_div (a+q) 10
  rw [hgate] at he
  have hqa : a/10=0 ∨ a/10=1 := by omega
  rcases hqa with hqa|hqa <;> rw [hqa] at hd <;> omega


private theorem formula38_two (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1) :
    prefixFrame closing38 [a,b] k =
      [(a+1)%10+(7+(a+(b+k)/10)/10),
       (b+(a+1)/10)%10+(a+(b+k)/10)%10] := by
  have hq : (b+k)/10≤1 := by omega
  have hp : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  rcases hp with hp|hp <;> simp [prefixFrame,closing38,digits,exitCarry,hp]

private theorem head38_thirteen (a p : Nat)
    (ha : a≤18) (hp : p≤1)
    (h0 : (a+1)%10+(7+(a+p)/10)=13) : a=5 ∨ a=14 := by
  have hq : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hg : (a+p)/10=0 ∨ (a+p)/10=1 := by omega
  have hl := Nat.mod_add_div (a+1) 10
  have hr := Nat.mod_add_div (a+p) 10
  rcases hq with hq|hq
  all_goals rcases hg with hg|hg
  all_goals rw [hq] at hl
  all_goals rw [hg] at hr h0
  all_goals omega

/-- The actual phase38 frame can output head13 only with second entry at least4.
The source remainder is arbitrary and all carries come from that same source. -/
theorem phase38_prefix13_second_lower (P T : List Nat) (y : Nat)
    (h38 : Accept closing38 P (13::y::T)) : 4≤y := by
  obtain ⟨a,b,F,rfl⟩ := source_two closing38 P T 13 y (by decide) h38
  have ha : a≤18 := h38.1 a (by simp)
  have hb : b≤18 := h38.1 b (by simp)
  have bF : bounded F := fun v hv => h38.1 v (by simp [hv])
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := prefix_two closing38 a b 13 y F T rfl h38
  change prefixFrame closing38 [a,b] (exitCarry F.reverse 1)=[13,y] at hp
  rw [formula38_two a b _ ha hb hk] at hp
  simp only [List.cons.injEq] at hp
  have hq : (b+exitCarry F.reverse 1)/10≤1 := by omega
  have haa := head38_thirteen a ((b+exitCarry F.reverse 1)/10) ha hq hp.1
  have hs := hp.2.1
  have hqc : (b+exitCarry F.reverse 1)/10=0 ∨
      (b+exitCarry F.reverse 1)/10=1 := by omega
  rcases haa with rfl|rfl
  all_goals rcases hqc with hq'|hq'
  all_goals
    simp only [hq',Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hs
    omega

private theorem phase39_six_data (P T : List Nat) (y : Nat)
    (h39 : Accept closing61 P (6::y::T)) :
    ∃ b F, P=13::b::F ∧ bounded F ∧ b≤18 ∧
      exitCarry F.reverse 0≤1 ∧ (b+exitCarry F.reverse 0)/10=0 ∧
      (b+1)%10+(b+exitCarry F.reverse 0)%10=y := by
  obtain ⟨a,b,F,rfl⟩ := source_two closing61 P T 6 y (by decide) h39
  have ha : a≤18 := h39.1 a (by simp)
  have hb : b≤18 := h39.1 b (by simp)
  have bF : bounded F := fun v hv => h39.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hfull := exit_bound (a::b::F).reverse 0 (by decide)
    (fun v hv => h39.1 v (List.mem_reverse.mp hv))
  have hne : exitCarry (a::b::F).reverse 0≠0 := by
    intro hz
    have hg := h39.2.1
    change (if exitCarry (a::b::F).reverse 0=0 then false else true)=true at hg
    rw [hz] at hg
    simp at hg
  have hg : exitCarry (a::b::F).reverse 0=1 := by omega
  rw [high_cons,high_cons] at hg
  have hp := prefix_two closing61 a b 6 y F T rfl h39
  change prefixFrame closing61 [a,b] (exitCarry F.reverse 0)=[6,y] at hp
  rw [formula61_two] at hp
  simp only [List.cons.injEq] at hp
  have hq : (b+exitCarry F.reverse 0)/10≤1 := by omega
  obtain ⟨rfl,hq0⟩ :=
    head61_six a ((b+exitCarry F.reverse 0)/10) ha hq hg hp.1
  have hs : (b+1)%10+(b+exitCarry F.reverse 0)%10=y := by
    simpa using hp.2.1
  exact ⟨b,F,rfl,bF,hb,hk,hq0,hs⟩

/-- Two consecutive actual edges force a second entry at least9 after head6.
The shared intermediate word is retained, including the width2 boundary. -/
theorem phases38_39_prefix6_second_lower (P R T : List Nat) (y : Nat)
    (h38 : Accept (tableFrame 38) P R)
    (h39 : Accept (tableFrame 39) R (6::y::T)) : 9≤y := by
  have h38' : Accept closing38 P R := by simpa only [table38] using h38
  have hf : tableFrame 39=closing61 := rfl
  have h39' : Accept closing61 R (6::y::T) := by simpa only [hf] using h39
  obtain ⟨b,F,hR,bF,hb,hk,hq,hs⟩ := phase39_six_data R T y h39'
  have he38 : Accept closing38 P (13::b::F) := by simpa only [hR] using h38'
  have hb4 := phase38_prefix13_second_lower P F b he38
  have hb9 : b≤9 := by omega
  by_cases he : b=9
  · subst b
    have hk0 : exitCarry F.reverse 0=0 := by omega
    simp only [hk0,Nat.reduceAdd,Nat.reduceMod] at hs
    omega
  · have hb8 : b≤8 := by omega
    have hp : (b+1)/10=0 := by omega
    have hd := Nat.mod_add_div (b+1) 10
    have ht := Nat.mod_add_div (b+exitCarry F.reverse 0) 10
    rw [hp] at hd
    rw [hq] at ht
    omega

/-- This necessary condition holds at phase40 of every independent original lap.
It excludes every prefix6,y with y<9 without a leading85 or width premise. -/
theorem first228_phase40_head6_second_lower
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (y : Nat)
    (h40 : Q ((76*k.val+192)%228)=6::y::T) : 9≤y := by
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
    simpa only [hm1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2,Nat.add_assoc]
      using hl (s+1) hs1
  have ht : Q (s+2)=6::y::T := by simpa only [hr] using h40
  rw [ht] at he39
  exact phases38_39_prefix6_second_lower (Q s) (Q (s+1)) T y he38 he39

#print axioms phase38_prefix13_second_lower
#print axioms phases38_39_prefix6_second_lower
#print axioms first228_phase40_head6_second_lower
end N228ClosingPrefix85
