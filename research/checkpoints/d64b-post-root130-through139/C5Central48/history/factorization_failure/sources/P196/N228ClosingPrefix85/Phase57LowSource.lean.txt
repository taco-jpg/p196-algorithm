import P196.N228ClosingPrefix85.Phase58Exclusion

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Complete physical phase56, with its right border5. -/
def closing56 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,0,0,[4],[4],[],true,true,[5],[5],[],true,true,[],[5]⟩

/-- Complete physical phase57. Its prefix gate requires reverse exit0. -/
def closing57 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,0,0,[5],[],[5],true,true,[6],[],[5],false,true,[],[10]⟩

theorem table56 : tableFrame 56=closing56 := rfl
theorem table57 : tableFrame 57=closing57 := rfl

private theorem phase5657_source_head
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (P T : List Nat) (x : Nat) (gf : Geometry f)
    (h : Accept f P (x::T)) : ∃ a F, P=a::F := by
  have hn := accepted_length f P (x::T) gf h
  cases P with
  | nil => simp at hn
  | cons a F => exact ⟨a,F,rfl⟩

private theorem phase56_one_formula (a k : Nat)
    (ha : a≤18) (hk : k≤1) :
    prefixFrame closing56 [a] k = [(a+1)%10+(4+(a+k)/10)] := by
  have he : (a+k)/10=0 ∨ (a+k)/10=1 := by omega
  rcases he with he|he <;> simp [prefixFrame,closing56,digits,exitCarry,he]

/-- Every nonempty actual phase56 target has first cell at least4. -/
theorem phase56_head_ge_four (P T : List Nat) (x : Nat)
    (h56 : Accept closing56 P (x::T)) : 4≤x := by
  obtain ⟨a,F,rfl⟩ := phase5657_source_head closing56 P T x (by decide) h56
  have ha : a≤18 := h56.1 a (by simp)
  have bF : bounded F := fun v hv => h56.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := take_window_prefix closing56 [a] F
  have hw := h56.2.2.1
  change frameWindow closing56 ([a]++F)=[]++(x::T)++[5] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing56 [a] (exitCarry F.reverse 0)=[x] := by
    simpa [closing56] using hp.symm
  rw [phase56_one_formula a _ ha hk] at hp'
  have hx : (a+1)%10+(4+(a+exitCarry F.reverse 0)/10)=x := by
    simpa using hp'
  omega

/-- The actual phase57 reverse-exit gate forces source head1 when the
target starts3. The same finite suffix and its actual carry are retained. -/
theorem phase57_prefix3_source (P T : List Nat)
    (h57 : Accept closing57 P (3::T)) :
    ∃ F, bounded F ∧ P=1::F ∧ exitCarry F.reverse 0=1 := by
  obtain ⟨a,F,rfl⟩ := phase5657_source_head closing57 P T 3 (by decide) h57
  have ha : a≤18 := h57.1 a (by simp)
  have bF : bounded F := fun v hv => h57.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hgate : exitCarry (a::F).reverse 0=0 := by
    have hg := h57.2.1
    change (if exitCarry (a::F).reverse 0=0 then true else false)=true at hg
    by_cases hz : exitCarry (a::F).reverse 0=0
    · exact hz
    · rw [if_neg hz] at hg
      cases hg
  rw [high_cons] at hgate
  have ha10 : a<10 := by omega
  have hak10 : a+exitCarry F.reverse 0<10 := by omega
  have hp := take_window_prefix closing57 [a] F
  have hw := h57.2.2.1
  change frameWindow closing57 ([a]++F)=[]++(3::T)++[10] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing57 [a] (exitCarry F.reverse 0)=[3] := by
    simpa [closing57] using hp.symm
  have hz : [a%10+(a+exitCarry F.reverse 0)%10]=[3] := by
    simpa [prefixFrame,closing57,digits,exitCarry] using hp'
  have hs : a%10+(a+exitCarry F.reverse 0)%10=3 := by simpa using hz
  rw [Nat.mod_eq_of_lt ha10,Nat.mod_eq_of_lt hak10] at hs
  have ha1 : a=1 := by omega
  have hk1 : exitCarry F.reverse 0=1 := by omega
  exact ⟨F,bF,by rw [ha1],hk1⟩

/-- The preceding complete phase56 edge excludes this phase57 head3. -/
theorem phases56_57_no_prefix3 (P R T : List Nat)
    (h56 : Accept closing56 P R)
    (h57 : Accept closing57 R (3::T)) : False := by
  obtain ⟨F,bF,hR,hF⟩ := phase57_prefix3_source R T h57
  have he : Accept closing56 P (1::F) := by simpa only [hR] using h56
  have hb := phase56_head_ge_four P F 1 he
  omega

/-- Every independent original lap excludes a phase58 word starting3.
No leading85, fixed-width or equal-lap assumption is used. -/
theorem first228_phase58_no_head3
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h58 : Q ((76*k.val+210)%228)=3::T) : False := by
  let s : Nat := (76*k.val+208)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=56 := by dsimp [s]; omega
  have hm1 : (s+1)%76=57 := by dsimp [s]; omega
  have hr2 : (76*k.val+210)%228=s+2 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he56 : Accept closing56 (Q s) (Q (s+1)) := by
    simpa only [hm0,table56,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he57 : Accept closing57 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table57,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht : Q (s+2)=3::T := by simpa only [hr2] using h58
  have he : Accept closing57 (Q (s+1)) (3::T) := by
    simpa only [ht] using he57
  exact phases56_57_no_prefix3 (Q s) (Q (s+1)) T he56 he

#print axioms phase56_head_ge_four
#print axioms phase57_prefix3_source
#print axioms phases56_57_no_prefix3
#print axioms first228_phase58_no_head3
end N228ClosingPrefix85
