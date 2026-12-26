import P196.Boundaries.Seam152.CarrySeparation.PhaseThirtyFourRightEnd

namespace N76LiteralBridge
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Inversion of an aligned complete window for an arbitrary low inlet. -/
theorem odd_window_inverse_inlet (A B : List Nat) (l k : Nat)
    (h : window A l 0 [k+exitCarry A l] [] [k]=B++[2*k]) :
    NeutralRunInverse.aligned A l 0=B ∧ exitCarry A l=0 := by
  rw [odd_window] at h
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at h
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) h
  simp at hlast
  have hz : exitCarry A l=0 := by omega
  refine ⟨?_,hz⟩
  have ha : NeutralRunInverse.aligned A l 0++[2*k]=B++[2*k] := by
    simpa [hz,Nat.two_mul] using h
  exact List.append_cancel_right ha

/-- The final two outputs of a shifted window retain both actual low carries. -/
theorem shifted_window_last_two (P : List Nat) (b a l h c k : Nat) :
    window (P++[b,a]) l h [c] [k] [] =
    List.zipWith (·+·) (digits (P++[b]) l)
      ([k]++(digits P.reverse ((b+(a+h)/10)/10)).reverse) ++
      [(a+exitCarry (P++[b]) l)%10+(b+(a+h)/10)%10,c+(a+h)%10] := by
  unfold window
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,digits,List.append_nil]
  rw [show P++[b,a] = (P++[b])++[a] by simp]
  rw [digits_append]
  simp only [digits,List.append_nil,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.reverse_append]
  rw [show (digits (P++[b]) l ++ [(a+exitCarry (P++[b]) l)%10])++[c] =
      digits (P++[b]) l ++ [(a+exitCarry (P++[b]) l)%10,c] by simp]
  simp only [List.cons_append,List.nil_append,digits,List.reverse_cons,
    List.reverse_append,List.reverse_nil,List.nil_append]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  change List.zipWith (·+·)
    (digits (P++[b]) l ++ [(a+exitCarry (P++[b]) l)%10,c])
    (([k]++(digits P.reverse ((b+(a+h)/10)/10)).reverse) ++
      [(b+(a+h)/10)%10,(a+h)%10]) = _
  rw [List.zipWith_append (by simp [digits_length])]
  rfl

private def g35 : LiteralBridge.Frame :=
  ⟨0,0,0,[5],[],[5],true,true,[6],[],[5],false,true,[],[10]⟩
private def g36 : LiteralBridge.Frame :=
  ⟨0,1,0,[0],[3],[],true,true,[1],[4],[],true,true,[],[2]⟩

/-- Unlike the phase34 target5 gate, phase36 targets2. -/
theorem phase36_right_border_equation (P Z : List Nat) (a : Nat)
    (hE : mwedgeOK 10 (localEdge 36 (P++[a]) Z)=true) :
    (a+exitCarry P 0)/10+(a+1)%10=2 := by
  have e := (table_accept_iff_original 36 (by decide) (P++[a]) Z).mpr hE
  rw [show tableFrame 36=g36 from rfl] at e
  have hbQ : exitCarry (P++[a]) 0≤1 := exit_bound (P++[a]) 0 (by decide) e.1
  have hcQ : exitCarry (P++[a]) 0=0 ∨ exitCarry (P++[a]) 0=1 := by omega
  have hw : window (P++[a]) 0 1 [exitCarry (P++[a]) 0]
      [if exitCarry (P++[a]).reverse 1=0 then 3 else 4] []=Z++[2] := by
    rcases hcQ with hcQ|hcQ
    all_goals by_cases hh : exitCarry (P++[a]).reverse 1=0
    all_goals simpa only [frameWindow,g36,hcQ,hh,Nat.one_ne_zero,ite_true,ite_false,
      List.nil_append,Nat.add_zero] using e.2.2.1
  have raw : ∀ (P : List Nat) (a c k : Nat),
      (window (P++[a]) 0 1 [c] [k] []).getLastD 0=c+(a+1)%10 := by
    intro P a c k
    unfold window
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,digits,List.append_nil]
    change (List.zipWith (·+·) (digits (P++[a]) 0 ++ [c])
      (([k]++(digits P.reverse ((a+1)/10)).reverse)++[(a+1)%10])).getLastD 0=_
    rw [List.zipWith_append (by simp [digits_length,Nat.add_comm])]
    simp
  have he := congrArg (fun L : List Nat => L.getLastD 0) hw
  simpa only [raw,List.getLastD_concat,exit_append,exitCarry] using he

theorem phase36_right_end_gate (P Z : List Nat) (a : Nat)
    (hE : mwedgeOK 10 (localEdge 36 (P++[a]) Z)=true) :
    a=1 ∨ a=10 := by
  have e := (table_accept_iff_original 36 (by decide) (P++[a]) Z).mpr hE
  have ha : a≤18 := e.1 a (by simp)
  have hb : exitCarry P 0≤1 := exit_bound P 0 (by decide)
    (fun x hx => e.1 x (List.mem_append_left [a] hx))
  have he := phase36_right_border_equation P Z a hE
  have hc : (a+exitCarry P 0)/10=0 ∨ (a+exitCarry P 0)/10=1 := by omega
  rcases hc with hc|hc <;> omega

/-- Both full checks, with their common intermediate word, force the
phase35 tail port. A free inward carry is never assumed. -/
theorem phase35_to36_right_tail (P Q36 Q37 : List Nat) (a : Nat)
    (h35 : mwedgeOK 10 (localEdge 35 (P++[a]) Q36)=true)
    (h36 : mwedgeOK 10 (localEdge 36 Q36 Q37)=true) :
    (a=0 ∧ exitCarry P 0=1) ∨ (a=5 ∧ exitCarry P 0=0) := by
  have e35 := (table_accept_iff_original 35 (by decide) (P++[a]) Q36).mpr h35
  rw [show tableFrame 35=g35 from rfl] at e35
  have hbQ : exitCarry (P++[a]) 0≤1 := exit_bound (P++[a]) 0 (by decide) e35.1
  have hcQ : exitCarry (P++[a]) 0=0 ∨ exitCarry (P++[a]) 0=1 := by omega
  have hw : window (P++[a]) 0 0 [5+exitCarry (P++[a]) 0] [] [5]=Q36++[10] := by
    rcases hcQ with hcQ|hcQ
    all_goals by_cases hh : exitCarry (P++[a]).reverse 0=0
    all_goals simpa only [frameWindow,g35,hcQ,hh,Nat.one_ne_zero,ite_true,ite_false,
      List.nil_append,Nat.add_zero] using e35.2.2.1
  have inv := odd_window_inverse_inlet (P++[a]) Q36 0 5 hw
  let R := NeutralRunInverse.aligned P 0 (a/10)
  have hend : Q36=R++[(a+exitCarry P 0)%10+a%10] := by
    rw [←inv.1,aligned_append]
    rfl
  have hd := phase36_right_end_gate R Q37
    ((a+exitCarry P 0)%10+a%10) (hend ▸ h36)
  have hb : exitCarry P 0≤1 := exit_bound P 0 (by decide)
    (fun x hx => e35.1 x (List.mem_append_left [a] hx))
  have hout : (a+exitCarry P 0)/10=0 := by
    simpa only [exit_append,exitCarry] using inv.2
  have hs : a+exitCarry P 0<10 := by omega
  have ha : a<10 := by omega
  simp only [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt ha] at hd
  rcases hd with hd|hd
  · left; omega
  · right; omega


private def g33new : LiteralBridge.Frame :=
  ⟨0,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩

private def g34 : LiteralBridge.Frame :=
  ⟨1,1,0,[0],[1],[],true,true,[1],[2],[],true,true,[],[5]⟩

/-- Phases34--36 impose a joint two-cell constraint, stronger than the
single-cell phase34 gate. All three checks share their actual words. -/
theorem phase34_to36_right_pair (P Q35 Q36 Q37 : List Nat) (b a : Nat)
    (h34 : mwedgeOK 10 (localEdge 34 (P++[b,a]) Q35)=true)
    (h35 : mwedgeOK 10 (localEdge 35 Q35 Q36)=true)
    (h36 : mwedgeOK 10 (localEdge 36 Q36 Q37)=true) :
    (b=1 ∨ b=10) ∧ (a=4 ∨ a=13) := by
  have ha := phase34_right_end_gate (P++[b,a]) Q35 (P++[b]) a (by simp) h34
  have e34 := (table_accept_iff_original 34 (by decide) (P++[b,a]) Q35).mpr h34
  rw [show tableFrame 34=g34 from rfl] at e34
  have hbQ : exitCarry (P++[b,a]) 1≤1 := exit_bound (P++[b,a]) 1 (by decide) e34.1
  have hcQ : exitCarry (P++[b,a]) 1=0 ∨ exitCarry (P++[b,a]) 1=1 := by omega
  let k := if exitCarry (P++[b,a]).reverse 1=0 then 1 else 2
  have hw : window (P++[b,a]) 1 1 [exitCarry (P++[b,a]) 1] [k] []=Q35++[5] := by
    rcases hcQ with hcQ|hcQ
    all_goals by_cases hh : exitCarry (P++[b,a]).reverse 1=0
    all_goals simpa only [frameWindow,g34,k,hcQ,hh,Nat.one_ne_zero,ite_true,ite_false,
      List.nil_append,Nat.add_zero] using e34.2.2.1
  let v := (a+exitCarry (P++[b]) 1)%10+(b+(a+1)/10)%10
  let R := List.zipWith (·+·) (digits (P++[b]) 1)
      ([k]++(digits P.reverse ((b+(a+1)/10)/10)).reverse)
  have hright : exitCarry (P++[b,a]) 1+(a+1)%10=5 := by
    have hh := phase34_right_border_equation (P++[b]) Q35 a
      (show mwedgeOK 10 (localEdge 34 ((P++[b])++[a]) Q35)=true by simpa using h34)
    simpa only [exit_append,exitCarry] using hh
  rw [shifted_window_last_two] at hw
  change R++[v,exitCarry (P++[b,a]) 1+(a+1)%10]=Q35++[5] at hw
  rw [hright] at hw
  have hend : Q35=R++[v] :=
    (List.append_cancel_right (show (R++[v])++[5]=Q35++[5] by simpa using hw)).symm
  have hd := phase35_to36_right_tail R Q36 Q37 v (hend ▸ h35) h36
  have hb : b≤18 := e34.1 b (by simp)
  have hp : exitCarry P 1≤1 := exit_bound P 1 (by decide)
    (fun x hx => e34.1 x (List.mem_append_left [b,a] hx))
  have hv : v=(a+(b+exitCarry P 1)/10)%10+(b+(a+1)/10)%10 := by
    simp only [v,exit_append,exitCarry]
  have finite : ∀ b : Fin 19, ∀ c : Fin 2,
      ∀ a : Fin 19, (a.val=4 ∨ a.val=13) →
      let v := (a.val+(b.val+c.val)/10)%10+(b.val+(a.val+1)/10)%10
      (v=0 ∨ v=5) → (b.val=1 ∨ b.val=10) := by decide +kernel
  refine ⟨?_,ha⟩
  apply finite ⟨b,by omega⟩ ⟨exitCarry P 1,by omega⟩ ⟨a,by rcases ha with ha|ha <;> omega⟩ ha
  rcases hd with hd|hd
  · left; exact hv ▸ hd.1
  · right; exact hv ▸ hd.1

/-- Exact source-side repair cut for phases33--36. The penultimate
coefficient and the inward carry must be changed together. -/
theorem phase33_to36_right_pair (P Q34 Q35 Q36 Q37 : List Nat) (b a : Nat)
    (h33 : mwedgeOK 10 (localEdge 33 (P++[b,a]) Q34)=true)
    (h34 : mwedgeOK 10 (localEdge 34 Q34 Q35)=true)
    (h35 : mwedgeOK 10 (localEdge 35 Q35 Q36)=true)
    (h36 : mwedgeOK 10 (localEdge 36 Q36 Q37)=true) :
    (b=0 ∧ a=2 ∧ exitCarry P 0=1) ∨
    (b=5 ∧ a=2 ∧ exitCarry P 0=0) ∨
    (b=10 ∧ a=6 ∧ exitCarry P 0=1) ∨
    (b=15 ∧ a=6 ∧ exitCarry P 0=0) := by
  have ht := phase33_to34_right_tail (P++[b,a]) Q34 Q35 (P++[b]) a (by simp) h33 h34
  have e33 := (table_accept_iff_original 33 (by decide) (P++[b,a]) Q34).mpr h33
  rw [show tableFrame 33=g33new from rfl] at e33
  have hbQ : exitCarry (P++[b,a]) 0≤1 := exit_bound (P++[b,a]) 0 (by decide) e33.1
  have hcQ : exitCarry (P++[b,a]) 0=0 ∨ exitCarry (P++[b,a]) 0=1 := by omega
  have hw : window (P++[b,a]) 0 0 [5+exitCarry (P++[b,a]) 0] [] [5]=Q34++[10] := by
    rcases hcQ with hcQ|hcQ
    all_goals by_cases hh : exitCarry (P++[b,a]).reverse 0=0
    all_goals simpa only [frameWindow,g33new,hcQ,hh,Nat.one_ne_zero,ite_true,ite_false,
      List.nil_append,Nat.add_zero] using e33.2.2.1
  have inv := odd_window_inverse_inlet (P++[b,a]) Q34 0 5 hw
  let R := NeutralRunInverse.aligned P 0 ((b+a/10)/10)
  let B := (b+exitCarry P 0)%10+(b+a/10)%10
  let A := (a+(b+exitCarry P 0)/10)%10+a%10
  have hend : Q34=R++[B,A] := by
    rw [←inv.1,aligned_append]
    rfl
  have hpair := phase34_to36_right_pair R Q35 Q36 Q37 B A (hend ▸ h34) h35 h36
  have hb : b≤18 := e33.1 b (by simp)
  have hp : exitCarry P 0≤1 := exit_bound P 0 (by decide)
    (fun x hx => e33.1 x (List.mem_append_left [b,a] hx))
  have ht' : (a=2 ∧ (b+exitCarry P 0)/10=0) ∨
      (a=6 ∧ (b+exitCarry P 0)/10=1) := by
    simpa only [exit_append,exitCarry] using ht
  have hB : (b+exitCarry P 0)%10+(b+a/10)%10=1 ∨
      (b+exitCarry P 0)%10+(b+a/10)%10=10 := hpair.1
  rcases ht' with ⟨ha,hc⟩|⟨ha,hc⟩
  · have tiny : ∀ b : Fin 19, ∀ c : Fin 2,
        (b.val+c.val)/10=0 →
        ((b.val+c.val)%10+b.val%10=1 ∨ (b.val+c.val)%10+b.val%10=10) →
        (b.val=0 ∧ c.val=1) ∨ (b.val=5 ∧ c.val=0) := by decide +kernel
    have hout : (b+exitCarry P 0)%10+b%10=1 ∨
        (b+exitCarry P 0)%10+b%10=10 := by simpa only [ha] using hB
    have hs := tiny ⟨b,by omega⟩ ⟨exitCarry P 0,by omega⟩ hc hout
    rcases hs with ⟨hb,hc⟩|⟨hb,hc⟩
    · exact Or.inl ⟨hb,ha,hc⟩
    · exact Or.inr (Or.inl ⟨hb,ha,hc⟩)
  · have tiny : ∀ b : Fin 19, ∀ c : Fin 2,
        (b.val+c.val)/10=1 →
        ((b.val+c.val)%10+b.val%10=1 ∨ (b.val+c.val)%10+b.val%10=10) →
        (b.val=10 ∧ c.val=1) ∨ (b.val=15 ∧ c.val=0) := by decide +kernel
    have hout : (b+exitCarry P 0)%10+b%10=1 ∨
        (b+exitCarry P 0)%10+b%10=10 := by simpa only [ha] using hB
    have hs := tiny ⟨b,by omega⟩ ⟨exitCarry P 0,by omega⟩ hc hout
    rcases hs with ⟨hb,hc⟩|⟨hb,hc⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hb,ha,hc⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hb,ha,hc⟩))

#print axioms shifted_window_last_two
#print axioms phase35_to36_right_tail
#print axioms phase34_to36_right_pair
#print axioms phase33_to36_right_pair
end N76LiteralBridge
