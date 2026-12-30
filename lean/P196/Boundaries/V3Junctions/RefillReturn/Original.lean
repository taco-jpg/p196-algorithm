import P196.Boundaries.V3Junctions.RefillReturn.Padding
import P196.Boundaries.V3Junctions.MovingRecharge.Ordinary

/-! The exact terminal13 producer cannot be the target of any preceding
phase4 original junction splice, with arbitrary bounded source, arbitrary
target prefix and arbitrary inner trim. Other refund-gauge representatives
are not excluded. The old local forbidden factor is reused through Padding. -/
namespace V3RefillReturn
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3RefillSources V3MovingRecharge.Ordinary
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem raw_length (t : Nat) (J : List Nat)
    (hJ : ∀ v ∈ J, v≤18) :
    (mwNextJ 10 (B t) (U t) J (V t) (C t)).length=J.length+23 := by
  have hr := raw_reverse t J hJ
  have hs := background_sizes t
  have hgl : growth t≤1 := by unfold growth; omega
  have hl := congrArg List.length hr
  simp only [List.length_reverse,List.length_zipWith,List.length_append,
    List.length_drop,List.length_take,norm_length,length_mwYU,
    mwXUb1,length_mwYUb,hs.1,hs.2] at hl
  omega

private theorem phase4_actual_port (t x : Nat) (A : List Nat)
    (ht : t%6=4) (hJ : ∀ v ∈ A++[x], v≤18) :
    ∃ z, evenRightPort t x (norm 10 A (mwcU 10 (B t) (U t))).2=[z,5,2] := by
  have hv : V t=[4,10,10] := by simp [V,ht,N76AssemblyMod11.innerBands]
  have hr : rightCarry t=0 := by simp [rightCarry,ht]
  have hx := hJ x (by simp)
  have hA : ∀ v ∈ A, v≤18 := by intro v hv; exact hJ v (by simp [hv])
  let c := (norm 10 A (mwcU 10 (B t) (U t))).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) A _ hA (background_hyp t _ hJ).cU_le
  have hq : (x+c)/10≤1 := by omega
  have hd : (4+(x+c)/10)/10=0 := by omega
  have hm : (4+(x+c)/10)%10=4+(x+c)/10 := by omega
  refine ⟨4+(x+c)/10+x%10,?_⟩
  change evenRightPort t x c=_
  simp [evenRightPort,hv,hr,norm_cons,hd,hm]

/-- No opposed-channel, width, nonempty-source, or target-prefix format
premise occurs. This still concerns the original W20/V3 phase4 background
and the exact displayed terminal13 producer, not all gauge sources. -/
theorem no_original_terminal13_return (t r p : Nat) (J D : List Nat)
    (ht : t%6=4) (hJ : ∀ v ∈ J, v≤18) :
    mwNextJ 10 (B t) (U t) J (V t) (C t) ≠
      U (t+1) ++ (D ++ (refillPredecessor r ++ rp (V (t+1)) p)) := by
  intro h
  have hl := congrArg List.length h
  rw [raw_length t J hJ] at hl
  have hs := background_sizes (t+1)
  simp only [List.length_append,refillPredecessor,List.length_cons,
    List.length_nil,length_rp,hs.1,hs.2] at hl
  have hn : J≠[] := by intro hz; simp only [hz,List.length_nil] at hl; omega
  have he : t%2=0 := by omega
  cases hrev : J.reverse with
  | nil =>
    have hj : J=[] := by simpa using congrArg List.reverse hrev
    exact hn hj
  | cons x S =>
    have hj : J=S.reverse++[x] := by simpa using congrArg List.reverse hrev
    rw [hj] at hJ h
    cases p with
    | zero =>
      obtain ⟨z,hport⟩ := phase4_actual_port t x S.reverse ht hJ
      have hraw := even_raw t S.reverse x he hJ
      have hh := congrArg List.getLast? (hraw.symm.trans h)
      simp [hport,refillPredecessor,rp,List.getLast?_append] at hh
    | succ p =>
      let K := D ++ (refillPredecessor r ++ rp (V (t+1)) p)
      have hsplice :
          mwNextJ 10 (B t) (U t) (S.reverse++[x]) (V t) (C t)=
            U (t+1) ++ (K ++ V (t+1)) := by
        simpa only [K,rp_succ',List.append_assoc] using h
      have hmiddle := ((even_splice_iff t S.reverse K x he hJ).mp hsplice).2
      cases D with
      | nil =>
        have hf := even_middle_tail_no_zero_fourteen_one t x S.reverse []
          ([0,12,4,15,6] ++ rp (V (t+1)) p) he hJ
        apply hf
        rw [hmiddle]
        simp [K,refillPredecessor,List.append_assoc]
      | cons d D =>
        have hf := even_middle_tail_no_zero_fourteen_one t x S.reverse (D++[r])
          ([0,12,4,15,6] ++ rp (V (t+1)) p) he hJ
        apply hf
        rw [hmiddle]
        simp [K,refillPredecessor,List.append_assoc]

/-- The unchanged original checker supplies all source bounds. No accepted
phase4 edge, for any nonnegative inner trim, ends in this producer family. -/
theorem no_accepted_terminal13_return (t r p : Nat) (J D : List Nat)
    (ht : t%6=4) :
    mwedgeOK 10 (trimEdge t p J (D++refillPredecessor r))≠true := by
  intro h
  have hb := (mwedgeOK_sound h).1.boundJ
  have hb' : ∀ v ∈ J, v≤18 := by simpa only [trimEdge,edge] using hb
  have hs := (trim_edge_iff_junction t p J (D++refillPredecessor r) hb').mp h
  apply no_original_terminal13_return t r p J D ht hb'
  simpa only [List.append_assoc] using hs

#print axioms no_original_terminal13_return
#print axioms no_accepted_terminal13_return
end V3RefillReturn
