import P196.Boundaries.V3Junctions.RefillSupply.LateCore

/-! Exact late neutral/tile cut alignment for the source-derived post-refill
core. All stock equations follow from complete cap-plus-port equalities.
The elementary trailing-tile cancellation reuses the established frame
argument; no new normalization or generic search mechanism is introduced. -/
namespace V3RefillSupply.LateCuts
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre V3RefillSources
open V3RefillCompatibility.PostRefill V3RefillSupply.Frames
open V3RefillCompatibility.SourceMatch V3RefillSupply.LateFrames
open V3RefillSupply.LateCore
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem trim_five (C R : List Nat) (e p : Nat)
    (hC : C.getLast?=some 6)
    (heq : C++rp [5,5,2] e=R++rp [5,5,2] p) :
    p≤e ∧ C++rp [5,5,2] (e-p)=R := by
  by_cases hp : p≤e
  · refine ⟨hp,?_⟩
    have hn : e=(e-p)+p := by omega
    rw [hn,MovingWall.rp_add,←List.append_assoc] at heq
    simpa only [List.append_left_inj] using heq
  · have hp' : p=(p-e)+e := by omega
    rw [hp',MovingWall.rp_add,←List.append_assoc] at heq
    have hcore : C=R++rp [5,5,2] (p-e) := by
      simpa only [List.append_left_inj] using heq
    obtain ⟨k,hk⟩ : ∃ k,p-e=k+1 := ⟨p-e-1,by omega⟩
    rw [hk,rp_succ'] at hcore
    have hlast := congrArg List.getLast? hcore
    simp [hC] at hlast

private theorem core_after_neutral_ne (C R : List Nat) (e j : Nat)
    (hC : C.getLast?=some 6)
    (heq : C++rp [5,5,2] e=List.replicate j 9++R) : R≠[] := by
  intro hz
  subst R
  cases e with
  | zero =>
    have hlast := congrArg List.getLast? heq
    cases j with
    | zero => simp [hC] at hlast
    | succ j => rw [List.replicate_succ'] at hlast; simp [hC] at hlast
  | succ e =>
    rw [rp_succ'] at heq
    have hlast := congrArg List.getLast? heq
    cases j with
    | zero => simp at hlast
    | succ j => rw [List.replicate_succ'] at hlast; simp at hlast

private theorem initial_prefix (a j : Nat) (ha : a≤7)
    (hj : j≤1) (hja : j=1 → a=2) :
    second a=List.replicate j 9++(second a).drop j := by
  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
  · simp
  · have ha2 := hja rfl
    subst a
    simp [second,x,y,z,u,v,h]

/-- No source-derived phase-four core, with any retained V-tile count,
can reach the full refill fibre through two further opposed moving cuts.
Both complete cap-plus-port equalities are required. All neutral removals
and RIGHT trims are arbitrary natural numbers; source bounds are explicit.
This does not address broken neutral channels or a longer return time. -/
theorem no_late_opposed_cuts
    (t a b e j s p k r : Nat) (m : RefillGauge) (R0 R1 : List Nat)
    (ht : t%6=4) (ha : a≤7) (hb : b≤7)
    (hj : j≤1) (hja : j=1 → a=2)
    (hshape : R0=(second a).drop j++rp (V t) e)
    (hR0 : ∀ w ∈ R0, w≤18) (hR1 : ∀ w ∈ R1, w≤18)
    (hcut0 : capNext t R0++capPort t R0=
      List.replicate s 9++(R1++rp (V (t+1)) p))
    (hcut1 : capNext (t+1) R1++capPort (t+1) R1=
      List.replicate k 9++(gaugeRefillSource b m++rp (V (t+2)) r)) : False := by
  have ht1 : (t+1)%6=5 := by omega
  have ht2 : (t+2)%6=0 := by omega
  have hv : V t=[4,10,10] := by simp [V,ht,N76AssemblyMod11.innerBands]
  have hv1 : V (t+1)=[5,5,2] := by simp [V,ht1,N76AssemblyMod11.innerBands]
  have hv2 : V (t+2)=[10,10,4] := by simp [V,ht2,N76AssemblyMod11.innerBands]
  obtain ⟨hS,hC,hClen,hClast,hDlen⟩ := core_data t a ht ha
  have hne0 : R0≠[] := by
    intro hz
    have hl := congrArg List.length hshape
    simp [hz,second,length_rp,hv] at hl
    omega
  have hsrc : second a++rp (V t) e=List.replicate j 9++R0 := by
    calc
      second a++rp (V t) e=(List.replicate j 9++(second a).drop j)++rp (V t) e :=
        congrArg (fun W => W++rp (V t) e) (initial_prefix a j ha hj hja)
      _=List.replicate j 9++R0 := by rw [hshape]; simp only [List.append_assoc]
  have hn0 := leading_neutral_transport t j R0 hR0 hne0
  have hf0 := phase4_tiles t e (second a) ht hS (Or.inl (by simp [second]))
  have hraw : third t a++rp (V (t+1)) (e+1)=
      (List.replicate (j+s) 9++R1)++rp (V (t+1)) p := by
    calc
      third t a++rp (V (t+1)) (e+1)=
          capNext t (second a++rp (V t) e)++capPort t (second a++rp (V t) e) := by
        rw [hf0.1,hf0.2,rp_succ']
        simp only [third,List.append_assoc]
      _=List.replicate j 9++(capNext t R0++capPort t R0) := by
        rw [hsrc,hn0.2.2.1,hn0.2.2.2]
        simp only [List.append_assoc]
      _=(List.replicate (j+s) 9++R1)++rp (V (t+1)) p := by
        rw [hcut0]
        simp only [←List.append_assoc,List.replicate_append_replicate]
  obtain ⟨hp,hcancel⟩ := trim_five (third t a) (List.replicate (j+s) 9++R1)
    (e+1) p hClast (by simpa only [hv1] using hraw)
  let n := e+1-p
  have hframe : third t a++rp (V (t+1)) n=List.replicate (j+s) 9++R1 := by
    simpa only [hv1,n] using hcancel
  have hne1 : R1≠[] := core_after_neutral_ne (third t a) R1 n (j+s) hClast hcancel
  have hn1 := leading_neutral_transport (t+1) (j+s) R1 hR1 hne1
  have hf1 := phase5_tiles (t+1) n (third t a) ht1 hC ⟨6,by decide,hClast⟩
  have hraw1 : fourth t a++rp (V (t+2)) (n+1)=
      (List.replicate (j+s+k) 9++gaugeRefillSource b m)++rp (V (t+2)) r := by
    calc
      fourth t a++rp (V (t+2)) (n+1)=
          capNext (t+1) (third t a++rp (V (t+1)) n)++
            capPort (t+1) (third t a++rp (V (t+1)) n) := by
        rw [hf1.1,hf1.2,rp_succ']
        simp only [fourth,List.append_assoc,Nat.add_assoc]
      _=List.replicate (j+s) 9++(capNext (t+1) R1++capPort (t+1) R1) := by
        rw [hframe,hn1.2.2.1,hn1.2.2.2]
        simp only [List.append_assoc]
      _=(List.replicate (j+s+k) 9++gaugeRefillSource b m)++rp (V (t+2)) r := by
        rw [hcut1]
        simp only [←List.append_assoc,List.replicate_append_replicate]
  have hlen := congrArg List.length hraw1
  simp only [List.length_append,List.length_replicate,length_rp,hDlen,hv2,
    gaugeRefillSource,List.length_cons,List.length_nil] at hlen
  have hr : r≤n+1 := by omega
  let N := n+1-r
  have hstrip : fourth t a++rp (V (t+2)) N=
      List.replicate (j+s+k) 9++gaugeRefillSource b m := by
    have hh : (fourth t a++rp (V (t+2)) N)++rp (V (t+2)) r=
        (List.replicate (j+s+k) 9++gaugeRefillSource b m)++rp (V (t+2)) r := by
      rw [List.append_assoc,←MovingWall.rp_add]
      simpa only [N,Nat.sub_add_cancel hr] using hraw1
    simpa only [List.append_left_inj] using hh
  have hN : N≤1 := by
    by_cases hsmall : N≤1
    · exact hsmall
    · obtain ⟨f,hf⟩ : ∃ f,N=f+2 := ⟨N-2,by omega⟩
      have hs := hstrip
      rw [hf,MovingWall.rp_add] at hs
      have htail := congrArg (fun W : List Nat => W.reverse.getD 5 0) hs
      simp [rp,hv2,List.reverse_append,gaugeRefillSource] at htail
      omega
  have hlen' := congrArg List.length hstrip
  simp only [List.length_append,List.length_replicate,length_rp,hDlen,hv2,
    gaugeRefillSource,List.length_cons,List.length_nil] at hlen'
  have hN1 : N=1 := by omega
  have hK0 : j+s+k=0 := by omega
  have htarget : gaugeRefillSource b m=fourth t a++V (t+2) := by
    rw [hN1,hK0] at hstrip
    simpa only [List.replicate_zero,List.nil_append,rp_succ,rp_zero,List.append_nil] using hstrip.symm
  have hpSource : postSource a=second a++rp (V t) 1 := by simp [postSource,hv,rp]
  have hfDirect := phase4_tiles t 1 (second a) ht hS (Or.inl (by simp [second]))
  have hoDirect := phase5_tiles (t+1) 1 (third t a) ht1 hC ⟨6,by decide,hClast⟩
  apply no_direct_post_refill_producer t a b m ht ha hb
  · rw [hpSource]
    exact hfDirect.2
  · rw [hpSource,hfDirect.1]
    simpa only [third,Nat.add_assoc] using hoDirect.2
  · rw [hpSource,hfDirect.1]
    change capNext (t+1) (third t a++rp (V (t+1)) 1)=gaugeRefillSource b m
    calc
      _=fourth t a++V (t+2) := by
        simpa only [fourth,Nat.add_assoc,rp_succ,rp_zero,List.append_nil] using hoDirect.1
      _=gaugeRefillSource b m := htarget.symm

#print axioms no_late_opposed_cuts
end V3RefillSupply.LateCuts
