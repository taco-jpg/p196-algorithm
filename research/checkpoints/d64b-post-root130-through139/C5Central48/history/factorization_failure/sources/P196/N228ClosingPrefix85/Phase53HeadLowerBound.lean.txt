import P196.N228ClosingPrefix856TwelveEdges.Core

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

def closing52 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,0,0,[4],[2],[],true,true,[5],[3],[],true,true,[],[5]⟩

def closing53 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,0,1,[5],[],[5],true,true,[6],[],[5],false,true,[18],[]⟩

theorem table52 : tableFrame 52=closing52 := rfl
theorem table53 : tableFrame 53=closing53 := rfl

private theorem phase52_nine_scalar (a r B y : Nat)
    (ha : a≤18) (hr : r≤1)
    (h0 : (a+1)%10+(2+(a+r)/10)=9)
    (h1 : B+(a+r)%10=y) : 5≤y := by
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hh : (a+r)/10=0 ∨ (a+r)/10=1 := by omega
  have hdl := Nat.mod_add_div (a+1) 10
  have hdh := Nat.mod_add_div (a+r) 10
  rcases hl with hl0|hl0 <;> rcases hh with hh0|hh0
  all_goals
    rw [hl0] at hdl
    rw [hh0] at hdh h0
    omega

/-- A complete phase52 edge whose target begins with9 forces its next
target cell to be at least5. No independent remainder carry is supplied. -/
theorem phase52_head9_second_ge_five (A T : List Nat) (y : Nat)
    (h52 : Accept closing52 A (9::y::T)) : 5≤y := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, A=a::b::F := by
    have hn := accepted_length closing52 A (9::y::T) (by decide) h52
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h52.1 a (by simp)
  have hb : b≤18 := h52.1 b (by simp)
  have bF : bounded F := fun z hz => h52.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (by simpa using bF)
  have hr : (b+exitCarry F.reverse 0)/10≤1 := by omega
  have he : (a+(b+exitCarry F.reverse 0)/10)/10=0 ∨
      (a+(b+exitCarry F.reverse 0)/10)/10=1 := by omega
  have hp := take_window_prefix closing52 [a,b] F
  have hw := h52.2.2.1
  change frameWindow closing52 ([a,b]++F)=[]++(9::y::T)++[5] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing52 [a,b] (exitCarry F.reverse 0)=[9,y] := by
    simpa [closing52] using hp.symm
  have hp1 :
      [(a+1)%10+(2+(a+(b+exitCarry F.reverse 0)/10)/10),
       (b+(a+1)/10)%10+(a+(b+exitCarry F.reverse 0)/10)%10]=[9,y] := by
    rcases he with he0|he0
    all_goals simpa [prefixFrame,closing52,digits,exitCarry,he0] using hp0
  simp only [List.cons.injEq] at hp1
  exact phase52_nine_scalar a ((b+exitCarry F.reverse 0)/10)
    ((b+(a+1)/10)%10) y ha hr hp1.1 hp1.2.1

/-- The full phase53 left border is18. Its actual reverse exit forces the
source head9 and zero reverse exit for the remaining source. The preceding
phase52 edge then forces every nonempty phase54 target to start at least10.
The one-cell case is retained explicitly. -/
theorem phases52_53_head_ge_ten (A P T : List Nat) (x : Nat)
    (h52 : Accept closing52 A P)
    (h53 : Accept closing53 P (x::T)) : 10≤x := by
  obtain ⟨a,F,rfl⟩ : ∃ a F, P=a::F := by
    have hn := accepted_length closing53 P (x::T) (by decide) h53
    cases P with
    | nil => simp at hn
    | cons a F => exact ⟨a,F,rfl⟩
  have ha : a≤18 := h53.1 a (by simp)
  have bF : bounded F := fun z hz => h53.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (by simpa using bF)
  have hhi : exitCarry (a::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::F).reverse 0=0
    · exact hz
    · have hg := h53.2.1
      change (if exitCarry (a::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+exitCarry F.reverse 0)/10=0 := by
    simpa only [high_cons] using hhi
  have he : exitCarry (a::F) 0≤1 := exit_bound _ 0 (by decide) h53.1
  have heCases : exitCarry (a::F) 0=0 ∨ exitCarry (a::F) 0=1 := by omega
  have hw0 := h53.2.2.1
  have hw : window (a::F) 0 0 [5+exitCarry (a::F) 0] [] [5]=18::x::T := by
    rcases heCases with he0|he0
    all_goals simpa [frameWindow,closing53,he0] using hw0
  rw [odd_window] at hw
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at hw
  have hcell : a%10+(a+exitCarry F.reverse 0)%10=18 := by
    simpa [aligned_cons] using congrArg (fun L : List Nat => L.headD 0) hw
  have ha9k0 : a=9 ∧ exitCarry F.reverse 0=0 := by
    have hlt : a+exitCarry F.reverse 0<10 := by omega
    have halt : a<10 := by omega
    rw [Nat.mod_eq_of_lt halt,Nat.mod_eq_of_lt hlt] at hcell
    omega
  obtain ⟨rfl,hk0⟩ := ha9k0
  have hdrop := congrArg (List.drop 1) hw
  have htail : aligned F 0 0++[5+exitCarry F 0+5]=x::T := by
    simpa only [aligned_cons,List.cons_append,List.drop_succ_cons,
      List.drop_zero,exitCarry,Nat.add_zero,Nat.reduceDiv] using hdrop
  cases F with
  | nil =>
    have hx : 10=x := by
      simpa [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry] using
        congrArg (fun L : List Nat => L.headD 0) htail
    omega
  | cons c G =>
    have hc5 : 5≤c := phase52_head9_second_ge_five A G c h52
    have hq0 : (c+exitCarry G.reverse 0)/10=0 := by
      simpa only [high_cons] using hk0
    have hclt : c+exitCarry G.reverse 0<10 := by omega
    have hc0 : c<10 := by omega
    have hnext : c%10+(c+exitCarry G.reverse 0)%10=x := by
      simpa [aligned_cons] using congrArg (fun L : List Nat => L.headD 0) htail
    rw [Nat.mod_eq_of_lt hc0,Nat.mod_eq_of_lt hclt] at hnext
    omega

/-- The lower bound holds for each independent original lap. Both incoming
edges use the actual same words of Q, including phase53's left border18. -/
theorem first228_phase54_head_ge_ten
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (x : Nat)
    (h54 : Q ((76*k.val+206)%228)=x::T) : 10≤x := by
  let s : Nat := (76*k.val+204)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=52 := by dsimp [s]; omega
  have hm1 : (s+1)%76=53 := by dsimp [s]; omega
  have hr2 : (76*k.val+206)%228=s+2 := by dsimp [s]; omega
  have hn1 : s+1+1=s+2 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he52 : Accept closing52 (Q s) (Q (s+1)) := by
    simpa only [hm0,table52,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he53 : Accept closing53 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table53,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht : Q (s+2)=x::T := by simpa only [hr2] using h54
  have he : Accept closing53 (Q (s+1)) (x::T) := by
    simpa only [ht] using he53
  exact phases52_53_head_ge_ten (Q s) (Q (s+1)) T x he52 he

#print axioms phase52_head9_second_ge_five
#print axioms phases52_53_head_ge_ten
#print axioms first228_phase54_head_ge_ten
end N228ClosingPrefix85
