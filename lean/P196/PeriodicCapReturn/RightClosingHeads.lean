import P196.PeriodicCapReturn.RightRootEight
import Lean

/-! Symbolic last-four-edge restriction at spatial cut1.
All rows and suffix carries are actual; the genuine683-to0 edge is retained.
No prefix table is extended and no native query is performed. -/
namespace PeriodicCapReturn.RightClosingHeads
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228SpatialThreeBulk
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

private theorem source_bounds :
    ∀ (t s x : Nat) (T Z : List Nat),
      Accept (rightFrameAt t s) (word t s++(x::T)) Z →
      x≤18 ∧ exitCarry T.reverse (rightFrameAt t s).highIn≤1 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.PeriodicCapReturn.RightRootDomain
      `PeriodicCapReturn.RightRootDomain.source_bounds
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem rows_nonempty :
    ∀ (s : Fin 3) (R : Nat → List Nat),
      RightCaps 684 (fun t=>tile t s.val) R → R 0≠[] →
      ∀ (t : Nat), t<684 → R t≠[] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.PeriodicCapReturn.RightRootDomain
      `PeriodicCapReturn.RightRootDomain.rows_nonempty
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem prefix1 (t x y : Nat) (T U : List Nat)
    (hL : (rightFrameAt t 1).targetLeft=[])
    (h : Accept (rightFrameAt t 1) (word t 1++(x::T))
      (word (t+1) 1++(y::U))) :
    prefixFrame (rightFrameAt t 1) (word t 1++[x])
      (exitCarry T.reverse (rightFrameAt t 1).highIn)=word (t+1) 1++[y] := by
  have hp := take_window_prefix (rightFrameAt t 1) (word t 1++[x]) T
  have hs : (word t 1++[x])++T=word t 1++(x::T) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [hs,h.2.2.1] at hp
  have hl : (word t 1++[x]).length=4 := rfl
  rw [hl,hL] at hp
  have ht : (([]++(word (t+1) 1++(y::U))++
      (rightFrameAt t 1).targetRight).take 4)=word (t+1) 1++[y] := rfl
  rw [ht] at hp
  exact hp.symm

private theorem prefix2 (t p q y z : Nat) (T U : List Nat)
    (hL : (rightFrameAt t 1).targetLeft=[])
    (h : Accept (rightFrameAt t 1) (word t 1++(p::q::T))
      (word (t+1) 1++(y::z::U))) :
    prefixFrame (rightFrameAt t 1) (word t 1++[p,q])
      (exitCarry T.reverse (rightFrameAt t 1).highIn)=word (t+1) 1++[y,z] := by
  have hp := take_window_prefix (rightFrameAt t 1) (word t 1++[p,q]) T
  have hs : (word t 1++[p,q])++T=word t 1++(p::q::T) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [hs,h.2.2.1] at hp
  have hl : (word t 1++[p,q]).length=5 := rfl
  rw [hl,hL] at hp
  have ht : (([]++(word (t+1) 1++(y::z::U))++
      (rightFrameAt t 1).targetRight).take 5)=word (t+1) 1++[y,z] := rfl
  rw [ht] at hp
  exact hp.symm

private theorem formula224 (x b : Nat) :
    (prefixFrame (rightFrameAt 224 1) (word 224 1++[x]) b).getD 3 0=
      x%10+(6+(x+b)/10)%10 := by
  have hw : word 224 1=[2,10,6] := rfl
  have hl : (rightFrameAt 224 1).lowIn=0 := rfl
  have h0 : (rightFrameAt 224 1).highLeft0=[6] := rfl
  have h1 : (rightFrameAt 224 1).highLeft1=[6] := rfl
  unfold prefixFrame
  rw [hw,hl,h0,h1]
  simp only [ite_self,List.nil_append] <;> rfl

private theorem formula225_guard (x b : Nat) :
    (prefixFrame (rightFrameAt 225 1) (word 225 1++[x]) b).getD 2 0=
      7+(7+(x+b)/10)%10 := by
  have hw : word 225 1=[8,3,7] := rfl
  have hl : (rightFrameAt 225 1).lowIn=0 := rfl
  have h0 : (rightFrameAt 225 1).highLeft0=[] := rfl
  have h1 : (rightFrameAt 225 1).highLeft1=[] := rfl
  unfold prefixFrame
  rw [hw,hl,h0,h1]
  simp only [ite_self,List.nil_append] <;> rfl

private theorem formula225_head (x b : Nat) :
    (prefixFrame (rightFrameAt 225 1) (word 225 1++[x]) b).getD 3 0=
      x%10+(x+b)%10 := by
  have hw : word 225 1=[8,3,7] := rfl
  have hl : (rightFrameAt 225 1).lowIn=0 := rfl
  have h0 : (rightFrameAt 225 1).highLeft0=[] := rfl
  have h1 : (rightFrameAt 225 1).highLeft1=[] := rfl
  unfold prefixFrame
  rw [hw,hl,h0,h1]
  simp only [ite_self,List.nil_append] <;> rfl

private theorem formula226_head (x b : Nat) :
    (prefixFrame (rightFrameAt 226 1) (word 226 1++[x]) b).getD 3 0=
      (x+1)%10+(14+(x+b)/10)%10 := by
  have hw : word 226 1=[16,6,14] := rfl
  have hl : (rightFrameAt 226 1).lowIn=1 := rfl
  have h0 : (rightFrameAt 226 1).highLeft0=[5] := rfl
  have h1 : (rightFrameAt 226 1).highLeft1=[5] := rfl
  unfold prefixFrame
  rw [hw,hl,h0,h1]
  simp only [ite_self,List.nil_append] <;> rfl

private theorem formula226_second (q b : Nat) :
    (prefixFrame (rightFrameAt 226 1) (word 226 1++[16,q]) b).getD 4 0=
      (q+1)%10+(16+(q+b)/10)%10 := by
  have hw : word 226 1=[16,6,14] := rfl
  have hl : (rightFrameAt 226 1).lowIn=1 := rfl
  have h0 : (rightFrameAt 226 1).highLeft0=[5] := rfl
  have h1 : (rightFrameAt 226 1).highLeft1=[5] := rfl
  unfold prefixFrame
  rw [hw,hl,h0,h1]
  simp only [ite_self,List.nil_append] <;> rfl

private theorem formula227_head (a b : Nat) :
    (prefixFrame (rightFrameAt 227 1) (word 227 1++[12,a]) b).getD 4 0=
      (a+1)%10+(a+b)%10 := by
  have hw : word 227 1=[12,13,11] := rfl
  have hl : (rightFrameAt 227 1).lowIn=1 := rfl
  have h0 : (rightFrameAt 227 1).highLeft0=[] := rfl
  have h1 : (rightFrameAt 227 1).highLeft1=[] := rfl
  unfold prefixFrame
  rw [hw,hl,h0,h1]
  simp only [ite_self,List.nil_append] <;> rfl

private theorem step224_lower (x y : Nat) (T U : List Nat)
    (h : Accept (rightFrameAt 224 1) (word 224 1++(x::T))
      (word 225 1++(y::U))) : 6≤y := by
  have hp := prefix1 224 x y T U rfl h
  have he := congrArg (fun L : List Nat=>L.getD 3 0) hp.symm
  change y=(prefixFrame (rightFrameAt 224 1) (word 224 1++[x])
    (exitCarry T.reverse (rightFrameAt 224 1).highIn)).getD 3 0 at he
  rw [formula224] at he
  have hb := source_bounds 224 1 x T _ h
  have hd : (x+exitCarry T.reverse (rightFrameAt 224 1).highIn)/10≤1 := by omega
  have hm : 6+(x+exitCarry T.reverse (rightFrameAt 224 1).highIn)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hm] at he
  omega

private theorem step225_data (x y : Nat) (T U : List Nat)
    (h : Accept (rightFrameAt 225 1) (word 225 1++(x::T))
      (word 226 1++(y::U))) :
    let b := exitCarry T.reverse (rightFrameAt 225 1).highIn
    b≤1 ∧ (x+b)/10=0 ∧ y=x%10+(x+b)%10 := by
  dsimp only
  have hp := prefix1 225 x y T U rfl h
  have hg := congrArg (fun L : List Nat=>L.getD 2 0) hp
  change (prefixFrame (rightFrameAt 225 1) (word 225 1++[x])
    (exitCarry T.reverse (rightFrameAt 225 1).highIn)).getD 2 0=14 at hg
  rw [formula225_guard] at hg
  have he := congrArg (fun L : List Nat=>L.getD 3 0) hp.symm
  change y=(prefixFrame (rightFrameAt 225 1) (word 225 1++[x])
    (exitCarry T.reverse (rightFrameAt 225 1).highIn)).getD 3 0 at he
  rw [formula225_head] at he
  have hb := source_bounds 225 1 x T _ h
  have hd : (x+exitCarry T.reverse (rightFrameAt 225 1).highIn)/10≤1 := by omega
  have hm : 7+(x+exitCarry T.reverse (rightFrameAt 225 1).highIn)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hm] at hg
  exact ⟨hb.2,by omega,he⟩

private theorem step226_head (x : Nat) (T U : List Nat)
    (h : Accept (rightFrameAt 226 1) (word 226 1++(x::T))
      (word 227 1++(12::U))) : x=7 ∨ x=16 := by
  have hp := prefix1 226 x 12 T U rfl h
  have he := congrArg (fun L : List Nat=>L.getD 3 0) hp.symm
  change 12=(prefixFrame (rightFrameAt 226 1) (word 226 1++[x])
    (exitCarry T.reverse (rightFrameAt 226 1).highIn)).getD 3 0 at he
  rw [formula226_head] at he
  have hb := source_bounds 226 1 x T _ h
  have hd : (x+exitCarry T.reverse (rightFrameAt 226 1).highIn)/10≤1 := by omega
  have hc : (x+exitCarry T.reverse (rightFrameAt 226 1).highIn)/10=0 ∨
      (x+exitCarry T.reverse (rightFrameAt 226 1).highIn)/10=1 := by omega
  rcases hc with hc|hc
  · rw [hc] at he
    change 12=(x+1)%10+4 at he
    omega
  · rw [hc] at he
    change 12=(x+1)%10+5 at he
    omega

private theorem step226_second_bound (q a : Nat) (T U : List Nat)
    (h : Accept (rightFrameAt 226 1) (word 226 1++(16::q::T))
      (word 227 1++(12::a::U))) : a≤16 := by
  have hp := prefix2 226 16 q 12 a T U rfl h
  have he := congrArg (fun L : List Nat=>L.getD 4 0) hp.symm
  change a=(prefixFrame (rightFrameAt 226 1) (word 226 1++[16,q])
    (exitCarry T.reverse (rightFrameAt 226 1).highIn)).getD 4 0 at he
  rw [formula226_second] at he
  have hq : q≤18 := h.1 q (List.mem_append_right _
    (List.mem_cons_of_mem _ List.mem_cons_self))
  have hb : exitCarry T.reverse (rightFrameAt 226 1).highIn≤1 := by
    apply exit_bound _ _ (by decide)
    intro z hz
    exact h.1 z (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_reverse.mp hz))))
  have hd : (q+exitCarry T.reverse (rightFrameAt 226 1).highIn)/10≤1 := by omega
  have hdCases : (q+exitCarry T.reverse (rightFrameAt 226 1).highIn)/10=0 ∨
      (q+exitCarry T.reverse (rightFrameAt 226 1).highIn)/10=1 := by omega
  have hm : (16+(q+exitCarry T.reverse (rightFrameAt 226 1).highIn)/10)%10≤7 := by
    rcases hdCases with hd0|hd1
    · rw [hd0]; decide
    · rw [hd1]; decide
  have hl : (q+1)%10≤9 := by omega
  omega

private theorem closing_root_bound (a x : Nat) (T U : List Nat) (ha : a≤16)
    (h : Accept (rightFrameAt 227 1) (word 227 1++(12::a::T))
      (word 0 1++(x::U))) : x≤14 := by
  have hc := (RightRootDomain.closing_source_head ⟨1,by decide⟩ 12 (a::T) (x::U) h).2
  rw [List.reverse_cons,exit_append] at hc
  change (a+exitCarry T.reverse (rightFrameAt 227 1).highIn)/10=1 at hc
  have hb : exitCarry T.reverse (rightFrameAt 227 1).highIn≤1 := by
    apply exit_bound _ _ (by decide)
    intro z hz
    exact h.1 z (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_reverse.mp hz))))
  have hp := take_window_prefix (rightFrameAt 227 1) (word 227 1++[12,a]) T
  have hs : (word 227 1++[12,a])++T=word 227 1++(12::a::T) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [hs,h.2.2.1] at hp
  have hl : (word 227 1++[12,a]).length=5 := rfl
  rw [hl] at hp
  have ht : (((rightFrameAt 227 1).targetLeft++(word 0 1++(x::U))++
      (rightFrameAt 227 1).targetRight).take 5)=[6,8,4,6,x] := rfl
  rw [ht] at hp
  have he := congrArg (fun L : List Nat=>L.getD 4 0) hp
  change x=(prefixFrame (rightFrameAt 227 1) (word 227 1++[12,a])
    (exitCarry T.reverse (rightFrameAt 227 1).highIn)).getD 4 0 at he
  rw [formula227_head] at he
  have hq : (a+1)/10=1 := by omega
  omega

private theorem two_cells (L : List Nat) (h : 2≤L.length) :
    ∃ x y T, L=x::y::T := by
  cases L with
  | nil => simp at h
  | cons x S =>
    cases S with
    | nil => simp at h
    | cons y T => exact ⟨x,y,T,rfl⟩

/-- A nonempty original cut1 cap transports its actual last four rows:
the two pre-closing heads are8 and16, and the returned root head is at most14.
The cap's width is unrestricted and the true683-to0 edge is used. -/
theorem returning_cut1_closing_heads (R : Nat → List Nat) (x : Nat) (T : List Nat)
    (hz : R 0=x::T) (h : RightCaps 684 (fun t=>tile t 1) R) :
    (R 681).headD 0=8 ∧ (R 682).headD 0=16 ∧ x≤14 := by
  have hn : R 0≠[] := by rw [hz]; simp
  obtain ⟨x680,T680,h680⟩ := List.exists_cons_of_ne_nil
    (rows_nonempty ⟨1,by decide⟩ R h hn 680 (by decide))
  obtain ⟨x681,T681,h681⟩ := List.exists_cons_of_ne_nil
    (rows_nonempty ⟨1,by decide⟩ R h hn 681 (by decide))
  obtain ⟨p683,S683,h683⟩ := List.exists_cons_of_ne_nil
    (rows_nonempty ⟨1,by decide⟩ R h hn 683 (by decide))
  have hp := RightRootDomain.returning_right_predecessor_head684
    ⟨1,by decide⟩ R p683 S683 h683 h
  have hp12 : p683=12 := hp.1
  subst p683
  have hn683 : S683≠[] := by
    intro he
    have hc := hp.2
    rw [he] at hc
    change 0=1 at hc
    omega
  obtain ⟨a,U,hU⟩ := List.exists_cons_of_ne_nil hn683
  have h683' : R 683=12::a::U := by rw [h683,hU]
  have hw682 := Dynamics.right_caps_constant_width 684 (fun t=>tile t 1)
    (fun _=>rfl) R h 682 (by decide)
  have hw683 := Dynamics.right_caps_constant_width 684 (fun t=>tile t 1)
    (fun _=>rfl) R h 683 (by decide)
  have hn682 : 2≤(R 682).length := by
    rw [h683'] at hw683
    simp only [List.length_cons] at hw683
    omega
  obtain ⟨p,q,V,h682⟩ := two_cells (R 682) hn682
  have e680 := h 680 (by decide)
  have e681 := h 681 (by decide)
  have e682 := h 682 (by decide)
  have e683 := h 683 (by decide)
  change Accept (rightFrameAt 224 1) (word 224 1++R 680) (word 225 1++R 681) at e680
  change Accept (rightFrameAt 225 1) (word 225 1++R 681) (word 226 1++R 682) at e681
  change Accept (rightFrameAt 226 1) (word 226 1++R 682) (word 227 1++R 683) at e682
  change Accept (rightFrameAt 227 1) (word 227 1++R 683) (word 0 1++R 0) at e683
  rw [h680,h681] at e680
  rw [h681,h682] at e681
  rw [h682,h683'] at e682
  rw [h683',hz] at e683
  have hlo := step224_lower x680 x681 T680 T681 e680
  have hm := step225_data x681 p T681 (q::V) e681
  dsimp only at hm
  have hcase := step226_head p (q::V) (a::U) e682
  have hsum : x681+exitCarry T681.reverse (rightFrameAt 225 1).highIn<10 := by omega
  have hxsmall : x681<10 := by omega
  have he := hm.2.2
  rw [Nat.mod_eq_of_lt hxsmall,Nat.mod_eq_of_lt hsum] at he
  have hpair : x681=8 ∧ p=16 := by
    rcases hcase with hcase|hcase <;> omega
  rcases hpair with ⟨hx681,hp682⟩
  subst x681
  subst p
  have ha := step226_second_bound q a V U e682
  have hr := closing_root_bound a x U T ha e683
  refine ⟨?_,?_,hr⟩
  · simp only [h681,List.headD_cons]
  · simp only [h682,List.headD_cons]

/-- Intersection with the accepted eight-edge head theorem, without
recomputing any of its finite certificates. -/
theorem returning_cut1_root_heads (R : Nat → List Nat) (x : Nat) (T : List Nat)
    (hz : R 0=x::T) (h : RightCaps 684 (fun t=>tile t 1) R) :
    x∈([4,6,8,9,13] : List Nat) := by
  have hc := returning_cut1_closing_heads R x T hz h
  have ho := RightRootEight.returning_right_root_head684 ⟨1,by decide⟩ R x T hz h
  have hh : x∈([4,6,8,9,13,15,17] : List Nat) := ho.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
  omega

theorem checked_cut1_root_heads (left right : List (List Nat))
    (h : PeriodicCapReturn.capsB 684 (fun t=>tile t 1) left right=true)
    (x : Nat) (T : List Nat) (hz : right.getD 0 []=x::T) :
    x∈([4,6,8,9,13] : List Nat) :=
  returning_cut1_root_heads (fun t=>right.getD t []) x T hz
    (PeriodicCapReturn.capsB_sound 684 (fun t=>tile t 1) left right h).2

#print axioms returning_cut1_closing_heads
#print axioms returning_cut1_root_heads
#print axioms checked_cut1_root_heads
end PeriodicCapReturn.RightClosingHeads
