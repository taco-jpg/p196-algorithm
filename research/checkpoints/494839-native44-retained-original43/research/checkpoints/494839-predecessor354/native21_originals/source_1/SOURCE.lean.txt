import P196.W20ScalarT240.Terminal49LowTenElevenActual
import P196.W20ScalarT240.Terminal56SixWidthSeven

namespace W20ScalarT240.Terminal53TenElevenSixSource
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

/-- This extracts the actual preimage; no new sixth-column lower-bound claim
is credited. The accepted lower bound remains available from
Terminal56SixFifteenThreeClosed.ten_six_sixth_lower. -/
private theorem saturated_preimage (x c : Nat) (hx : x≤18) (hc : c≤1)
    (image : (x+1)%10+(16+(x+c)/10)%10=6) :
    x=9 ∧ c=0 := by
  have carry : (x+c)/10≤1 := by omega
  have high : (16+(x+c)/10)%10=6+(x+c)/10 := by omega
  rw [high] at image
  have cut : (x+c)/10=0 := by omega
  have chosen : x=9 := by omega
  exact ⟨chosen,by omega⟩

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  width7 : 7≤width
  prior : ∃ u : Fin 2, ∃ x y : Fin 19, ∃ a b c d : Fin 2,
    Terminal49HistoryJoin.JoinedProfile rows base u 1 x y a b c d
  q52 : (rows.getD (base+52) []).take 6=[13,17,6,13,16,9] ∨
    (rows.getD (base+52) []).take 6=[13,17,15,13,16,9]
  cut52five : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5=0
  cut52six : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6=0

/-- The original phase56 caller supplies width internally. Both accepted
low/high49 histories remain available; no high49 hypothesis is introduced. -/
theorem caps_phase53_ten_eleven_six_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (entry53 : (rows.getD (base+53) []).take 5=[12,14,10,11,6]) :
    ActualProfile width rows base := by
  have hw7 := Terminal56SixWidthSeven.caps_phase56_six_width_seven
    width rows hc base hb entry56
  have prior := Terminal49LowSixClosed.caps_phase49_high51_profile width rows hc base hb
  have short53 : (rows.getD (base+53) []).take 4=[12,14,10,11] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry53
  have sources := Terminal49LowTenEleven.caps_phase53_ten_eleven_rows52
    width rows hc base hb short53
  have ports52 := edge_ports width (base+52) _ _
    (actual_edge width rows hc _ (by omega))
  let x := (rows.getD (base+52) []).getD 5 0
  have extended : (rows.getD (base+52) []).take 6=
      (rows.getD (base+52) []).take 5 ++ [x] :=
    take_succ_getD _ 5 (by rw [ports52.1]; omega)
  have xb : x≤18 := ports52.2.2.1 x
    (List.mem_of_mem_take (by rw [extended]; simp))
  obtain ⟨a,acut,out52⟩ := caps_forward_prefix width rows hc base hb
    52 (by decide) 6 (by decide) (by omega) 5 (by decide)
  change (rows.getD (base+53) []).take 5=
    (step 52 ((rows.getD (base+52) []).take 6) a.val).take 5 at out52
  have image : (step 52 ((rows.getD (base+52) []).take 6) a.val).getD 4 0=6 :=
    take_value _ _ 5 4 (by decide) (out52.symm.trans entry53)
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have chosen :
      ((rows.getD (base+52) []).take 6=[13,17,6,13,16,9] ∨
       (rows.getD (base+52) []).take 6=[13,17,15,13,16,9]) ∧ a.val=0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at sources
    rcases sources with source | source | source
    · have q52 : (rows.getD (base+52) []).take 6=[13,17,6,13,7,x] := by
        rw [extended,source]
        rfl
      rw [q52] at image
      change x%10+(7+(x+a.val)/10)%10=6 at image
      have carry : (x+a.val)/10≤1 := by omega
      have high : 7≤(7+(x+a.val)/10)%10 := by omega
      omega
    · have q52 : (rows.getD (base+52) []).take 6=[13,17,6,13,16,x] := by
        rw [extended,source]
        rfl
      rw [q52] at image
      change (x+1)%10+(16+(x+a.val)/10)%10=6 at image
      obtain ⟨hx,ha⟩ := saturated_preimage x a.val xb ab image
      refine ⟨Or.inl ?_,ha⟩
      simpa only [hx] using q52
    · have q52 : (rows.getD (base+52) []).take 6=[13,17,15,13,16,x] := by
        rw [extended,source]
        rfl
      rw [q52] at image
      change (x+1)%10+(16+(x+a.val)/10)%10=6 at image
      obtain ⟨hx,ha⟩ := saturated_preimage x a.val xb ab image
      refine ⟨Or.inr ?_,ha⟩
      simpa only [hx] using q52
  have cut6 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6=0 :=
    acut.symm.trans chosen.2
  have value : (rows.getD (base+52) []).getD 5 0=9 := by
    rcases chosen.1 with q | q
    all_goals exact take_value _ _ 6 5 (by decide) q
  have cut5 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5=0 := by
    rw [highCarryAt_eq _ _ 5 (by rw [ports52.1]; omega),value,cut6]
    rfl
  exact ⟨hw7,prior,chosen.1,cut5,cut6⟩

#print axioms caps_phase53_ten_eleven_six_profile
end W20ScalarT240.Terminal53TenElevenSixSource
