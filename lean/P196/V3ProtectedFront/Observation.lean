import P196.V3ProtectedFront.PrefixPreservation
import P196.V3ProtectedFront.SourceCapture
import P196.V3LateRefill.ProtectedFrontCertificate

/-! Actual ordinary observations of the recovered protected-front map.
The finite state is attached to a full symmetric pairword frame. -/
namespace V3ProtectedFront.Observation
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield
open V3ProtectedFront.Window V3ProtectedFront.PrefixPreservation
open V3LateRefill.ProtectedFrontCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def observedPrefix (q : Nat) (s : State) : List Nat := outerPrefix s.phase q (start s)
def position (q : Nat) (s : State) : Nat := (observedPrefix q s).length+2
def actualPort (N q : Nat) (s : State) : Nat :=
  actualHigh N (observedPrefix q s).length 4

def View (N q : Nat) (s : State) : Prop :=
  ∃ E,sourceWord N=frame (observedPrefix q s++sourceWindow s) E

theorem sourceWindow_length (s : State) : (sourceWindow s).length=4 := rfl

theorem source_bounded (N : Nat) (hN : 0<N) : ∀ z ∈ sourceWord N,z≤18 :=
  MultiCounterJunction.NoGo.pairs_bound 10 (digits 10 N)
    (MultiCounterJunction.NoGo.digits_canonical 10 N (by decide) hN).1

theorem view_prefix (N q : Nat) (s : State) (hv : View N q s) :
    (sourceWord N).take (observedPrefix q s).length=observedPrefix q s := by
  obtain ⟨E,he⟩ := hv
  rw [he]
  simp only [frame,List.append_assoc,List.take_left]

theorem view_window (N q : Nat) (s : State) (hv : View N q s) :
    slice (sourceWord N) (observedPrefix q s).length 4=sourceWindow s := by
  obtain ⟨E,he⟩ := hv
  have hn := sourceWindow_length s
  rw [he]
  simp only [slice,frame,List.append_assoc,List.drop_left]
  rw [←hn,List.take_left]

theorem view_fit (N q : Nat) (s : State) (hv : View N q s) :
    (observedPrefix q s).length+4≤(digits 10 N).length/2 := by
  obtain ⟨E,he⟩ := hv
  have hlen := congrArg List.length he
  have hp := MultiCounterJunction.NoGo.pairs_length (digits 10 N)
  change (sourceWord N).length=(digits 10 N).length at hp
  simp only [frame,List.length_append,List.length_reverse,sourceWindow_length] at hlen
  omega

theorem actualPort_le (N q : Nat) (s : State) (hN : 0<N) :
    actualPort N q s≤1 := actualHigh_le N (observedPrefix q s).length 4 hN

theorem view_clock (N q : Nat) (s : State) (hN : 0<N) (hv : View N q s) :
    (norm 10 (sourceWord N) 0).2=1-s.phase.val%2 := by
  obtain ⟨E,he⟩ := hv
  let R := rp (tile s.phase) q++
    ((tile s.phase).take (start s).val++sourceWindow s)
  have hf : frame (observedPrefix q s++sourceWindow s) E=
      frame (cap s.phase) (frame R E) := by
    simp only [observedPrefix,outerPrefix,frame,R,List.reverse_append,List.append_assoc]
  have hh : sourceWord N=frame (cap s.phase) (frame R E) := he.trans hf
  have hb : ∀ z ∈ frame R E,z≤18 := frame_inner_bound (cap s.phase) (frame R E)
    (by rw [←hh]; exact source_bounded N hN)
  rw [hh]
  exact frame_clock s.phase (frame R E) hb

/-- The actual local successor is exactly the certificate's output,
with the inward carry computed from the entire original pairword. -/
theorem physical_output (N q : Nat) (s : State) (hN : 0<N) (hv : View N q s) :
    slice (sourceWord (Agent120.Neutral.step 10 N)) (observedPrefix q s).length 4=
      output s (actualPort N q s) := by
  have hw : slice (sourceWord N) (observedPrefix q s).length (sourceWindow s).length=
      sourceWindow s := by simpa only [sourceWindow_length] using view_window N q s hv
  have hf : (observedPrefix q s).length+(sourceWindow s).length≤(digits 10 N).length/2 := by
    simpa only [sourceWindow_length] using view_fit N q s hv
  have h := ordinary_rooted_window N s.phase q (start s) (sourceWindow s) hN
    (view_prefix N q s hv) hw hf (view_clock N q s hN hv)
  simpa only [sourceWindow_length,output,observedPrefix,actualPort] using h

private theorem sourceWindow_split (s : State) :
    sourceWindow s=
      [(tile s.phase).getD (start s).val 0,
        (tile s.phase).getD (((start s).val+1)%20) 0]++[s.value,s.neighbor] := by
  have hr : (s.residue+19)%20=((s.residue+18)%20+1)%20 := by omega
  simp only [sourceWindow,bulk,start,hr,List.cons_append,List.nil_append]

/-- This proves the whole predecessor-free observedPrefix in the next actual
pairword; it is stronger than a four-cell coefficient comparison. -/
theorem physical_prefix (N q : Nat) (s : State) (hN : 0<N) (hv : View N q s) :
    ∃ D,(∀ z ∈ D,z≤18) ∧
      sourceWord (Agent120.Neutral.step 10 N)=
        frame (outerPrefix (nextPhase s.phase) q (start s)) D := by
  obtain ⟨E,he⟩ := hv
  have hf : frame (observedPrefix q s++sourceWindow s) E=
      frame (paddedPrefix s.phase q (start s)) (frame [s.value,s.neighbor] E) := by
    rw [sourceWindow_split]
    simp only [observedPrefix,paddedPrefix,frame,List.reverse_append,List.append_assoc]
  have hh := he.trans hf
  have hb : ∀ z ∈ frame [s.value,s.neighbor] E,z≤18 :=
    frame_inner_bound _ _ (by rw [←hh]; exact source_bounded N hN)
  exact ordinary_prefix_preserved N s.phase q (start s)
    (frame [s.value,s.neighbor] E) hb hh

theorem position_lower (q : Nat) (s : State) : 41≤position q s := by
  unfold position observedPrefix
  rw [prefix_length]
  omega

/-- Nonpositive front displacement preserves the complete four-cell
half-word fit, even when its previous endpoint was exactly at the fold. -/
theorem next_fit (N q x : Nat) (s : State) (hN : 0<N) (hv : View N q s)
    (hx : x≤position q s) :
    x+2≤(digits 10 (Agent120.Neutral.step 10 N)).length/2 := by
  have hf := view_fit N q s hv
  have hl := MultiCounterJunction.NoGo.length_digits_step 10 N (by decide) hN
  unfold position at hx
  omega

def initialState (c : Fin 2) : State :=
  ⟨SourceCapture.phase5,19,9,8+c.val⟩

theorem initial_certified (c : Fin 2) : Certified (initialState c) 23 := by
  rcases c with ⟨c,hc⟩
  have h : c=0 ∨ c=1 := by omega
  rcases h with rfl | rfl
  · exact source_seeds.2.2.1
  · exact source_seeds.2.2.2

private theorem initial_components (c : Fin 2) :
    start (initialState c)=⟨17,by decide⟩ ∧
      sourceWindow (initialState c)=
        [(tile SourceCapture.phase5).getD 17 0,
          (tile SourceCapture.phase5).getD 18 0,9,8+c.val] := by
  have h : ∀ c : Fin 2,
      start (initialState c)=⟨17,by decide⟩ ∧
        sourceWindow (initialState c)=
          [(tile SourceCapture.phase5).getD 17 0,
            (tile SourceCapture.phase5).getD 18 0,9,8+c.val] := by
    decide +kernel
  exact h c

/-- Both original source families are now attached to the actual
ordinary pairword, the archived state, and the physical absolute position. -/
theorem original_source_view (neutral a inner : Nat) (c : Fin 2) :
    View (SourceCapture.originalValue neutral (a+1) inner c) (a+1) (initialState c) ∧
      Certified (initialState c) 23 ∧
      position (a+1) (initialState c)=58+20*(a+1) ∧
      0<SourceCapture.originalValue neutral (a+1) inner c := by
  obtain ⟨D,_,hd⟩ := SourceCapture.original_value_capture neutral a inner c
  refine ⟨?_,initial_certified c,?_,SourceCapture.original_value_positive _ _ _ _⟩
  · refine ⟨D,?_⟩
    rw [SourceCapture.protectedPrefix_split] at hd
    change sourceWord (SourceCapture.originalValue neutral (a+1) inner c)=
      frame (outerPrefix SourceCapture.phase5 (a+1) (start (initialState c))++
        sourceWindow (initialState c)) D
    rw [(initial_components c).1,(initial_components c).2]
    exact hd
  · unfold position observedPrefix
    rw [prefix_length,(initial_components c).1]
    change 39+20*(a+1)+17+2=58+20*(a+1)
    omega

#print axioms view_prefix
#print axioms view_window
#print axioms view_fit
#print axioms view_clock
#print axioms physical_output
#print axioms physical_prefix
#print axioms position_lower
#print axioms next_fit
#print axioms initial_certified
#print axioms original_source_view
end V3ProtectedFront.Observation
