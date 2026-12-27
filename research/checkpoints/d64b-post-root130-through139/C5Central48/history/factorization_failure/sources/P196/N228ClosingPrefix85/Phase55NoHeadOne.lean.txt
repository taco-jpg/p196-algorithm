import P196.N228ClosingPrefix85.Phase53TenSuccessor
import P196.N228ClosingPrefix85.Phase55HighBranchExclusions

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Above the phase53 lower bound, phase54 preserves the source head. -/
theorem phase54_source_head_ge_ten_preserved
    (F T : List Nat) (u x : Nat) (hu : 10≤u)
    (h54 : Accept closing54 (u::F) (x::T)) : x=u := by
  have hu18 : u≤18 := h54.1 u (by simp)
  have bF : bounded F := fun z hz => h54.1 z (by simp [hz])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (by simpa using bF)
  have hlo : (u+1)/10=1 := by omega
  have hhi : (u+exitCarry F.reverse 1)/10=1 := by omega
  have hp := take_window_prefix closing54 [u] F
  have hw := h54.2.2.1
  change frameWindow closing54 ([u]++F)=[]++(x::T)++[2] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing54 [u] (exitCarry F.reverse 1)=[x] := by
    simpa [closing54] using hp.symm
  have hp1 : [(u+1)%10+9]=[x] := by
    simpa [prefixFrame,closing54,digits,exitCarry,hhi] using hp0
  simp only [List.cons.injEq] at hp1
  have hdl := Nat.mod_add_div (u+1) 10
  rw [hlo] at hdl
  omega

private theorem phase55_head_one_source (P T : List Nat)
    (h55 : Accept closing55 P (1::T)) :
    ∃ F, P=10::F ∧ exitCarry F.reverse 0=0 := by
  obtain ⟨a,F,rfl⟩ : ∃ a F, P=a::F := by
    have hn := accepted_length closing55 P (1::T) (by decide) h55
    cases P with
    | nil => simp at hn
    | cons a F => exact ⟨a,F,rfl⟩
  have ha : a≤18 := h55.1 a (by simp)
  have bF : bounded F := fun z hz => h55.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (by simpa using bF)
  have hhi : exitCarry (a::F).reverse 0=1 := by
    have hb := exit_bound (a::F).reverse 0 (by decide)
      (fun z hz => h55.1 z (List.mem_reverse.mp hz))
    have hn : exitCarry (a::F).reverse 0≠0 := by
      intro hz
      have hg := h55.2.1
      change (if exitCarry (a::F).reverse 0=0 then false else true)=true at hg
      rw [hz] at hg
      simp at hg
    omega
  have hq : (a+exitCarry F.reverse 0)/10=1 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing55 [a] F
  have hw := h55.2.2.1
  change frameWindow closing55 ([a]++F)=[]++(1::T)++[4] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing55 [a] (exitCarry F.reverse 0)=[1] := by
    simpa [closing55] using hp.symm
  have hp1 : [(a+1)%10+(a+exitCarry F.reverse 0)%10]=[1] := by
    simpa [prefixFrame,closing55,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hdl := Nat.mod_add_div (a+1) 10
  have hdh := Nat.mod_add_div (a+exitCarry F.reverse 0) 10
  rw [hq] at hdh
  have hak : a=10 ∧ exitCarry F.reverse 0=0 := by
    rcases hl with hl0|hl0 <;> rw [hl0] at hdl <;> omega
  exact ⟨F,by simp [hak.1],hak.2⟩

/-- Complete phase54 maps the forced source prefix10,18 to target10,10.
Its remaining source and actual reverse carry are not replaced. -/
theorem phase54_prefix1018_target (F R : List Nat)
    (h54 : Accept closing54 (10::18::F) R) :
    ∃ V, R=10::10::V := by
  obtain ⟨x,y,V,rfl⟩ : ∃ x y V, R=x::y::V := by
    have hn := accepted_length closing54 (10::18::F) R (by decide) h54
    cases R with
    | nil => simp at hn
    | cons x R =>
      cases R with
      | nil => simp at hn
      | cons y V => exact ⟨x,y,V,rfl⟩
  have bF : bounded F := fun z hz => h54.1 z (by simp [hz])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (by simpa using bF)
  have hq : (18+exitCarry F.reverse 1)/10=1 := by omega
  have hp := take_window_prefix closing54 [10,18] F
  have hw := h54.2.2.1
  change frameWindow closing54 ([10,18]++F)=[]++(x::y::V)++[2] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing54 [10,18] (exitCarry F.reverse 1)=[x,y] := by
    simpa [closing54] using hp.symm
  have hp1 : [10,10]=[x,y] := by
    simpa [prefixFrame,closing54,digits,exitCarry,hq] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨V,by simp [←hp1.1,←hp1.2.1]⟩

/-- Four consecutive actual edges exclude phase56 head1. A hypothetical
head1 forces phase55 source10 with reverse remainder0, while the two
earlier edges force phase54 source10,18 and therefore phase55 source10,10. -/
theorem phases52_to55_no_head_one
    (A B P R T : List Nat)
    (h52 : Accept closing52 A B) (h53 : Accept closing53 B P)
    (h54 : Accept closing54 P R) (h55 : Accept closing55 R (1::T)) :
    False := by
  obtain ⟨F,rfl,hrev⟩ := phase55_head_one_source R T h55
  obtain ⟨u,E,rfl⟩ : ∃ u E, P=u::E := by
    have hn := accepted_length closing54 P (10::F) (by decide) h54
    cases P with
    | nil => simp at hn
    | cons u E => exact ⟨u,E,rfl⟩
  have hu : 10≤u := phases52_53_head_ge_ten A B E u h52 h53
  have hu10 : u=10 :=
    (phase54_source_head_ge_ten_preserved E F u 10 hu h54).symm
  subst u
  obtain ⟨U,rfl⟩ := phases52_53_head10_forces18 A B E h52 h53
  obtain ⟨V,hR⟩ := phase54_prefix1018_target U (10::F) h54
  have hF : F=10::V := by simpa using hR
  rw [hF,high_cons] at hrev
  omega

/-- The exclusion holds in each independent original lap. All four
incoming edges use the same actual consecutive words of Q. -/
theorem first228_phase56_no_head_one
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) :
    Q ((76*k.val+208)%228)≠1::T := by
  intro h56
  let s : Nat := (76*k.val+204)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hs4 : s+4<228 := by dsimp [s]; omega
  have hm0 : s%76=52 := by dsimp [s]; omega
  have hm1 : (s+1)%76=53 := by dsimp [s]; omega
  have hm2 : (s+2)%76=54 := by dsimp [s]; omega
  have hm3 : (s+3)%76=55 := by dsimp [s]; omega
  have hr4 : (76*k.val+208)%228=s+4 := by dsimp [s]; omega
  have hn1 : s+1+1=s+2 := by omega
  have hn2 : s+2+1=s+3 := by omega
  have hn3 : s+3+1=s+4 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he52 : Accept closing52 (Q s) (Q (s+1)) := by
    simpa only [hm0,table52,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he53 : Accept closing53 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table53,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have he54 : Accept closing54 (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table54,hn2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3]
      using hl (s+2) hs2
  have he55 : Accept closing55 (Q (s+3)) (Q (s+4)) := by
    simpa only [hm3,table55,hn3,Nat.mod_eq_of_lt hs3,Nat.mod_eq_of_lt hs4]
      using hl (s+3) hs3
  have ht : Q (s+4)=1::T := by simpa only [hr4] using h56
  have he : Accept closing55 (Q (s+3)) (1::T) := by
    simpa only [ht] using he55
  exact phases52_to55_no_head_one
    (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T he52 he53 he54 he

#print axioms phase54_source_head_ge_ten_preserved
#print axioms phase54_prefix1018_target
#print axioms phases52_to55_no_head_one
#print axioms first228_phase56_no_head_one
end N228ClosingPrefix85
