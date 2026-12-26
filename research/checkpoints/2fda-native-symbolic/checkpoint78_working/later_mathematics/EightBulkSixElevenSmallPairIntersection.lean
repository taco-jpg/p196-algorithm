import P196.NeutralNineCap.EightBulkSixElevenSmallOpeningPredecessors
import P196.NeutralNineCap.EightBulkSixElevenTenThreeFivesClosing

/-! Intersect the genuine two-coefficient opening restriction with the
literal zero-padded closing window. Both actual prefix carries are kept.
The surviving original pairs have u13 with v14/15, or u18 with v0/9. -/
namespace NeutralNineCap.EightBulkSixElevenSmallPairIntersection
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkSixElevenTenThreeFivesClosing

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def PairOptions (v u c : Nat) : Prop :=
  (u=13 ∧ (v=14 ∨ v=15)) ∨
  (u=18 ∧ (v=0 ∨ (v=9 ∧ c=1)))

def ClosingBounds (v u : Nat) : Prop :=
  (u=4 → v≤3 ∨ v=9) ∧ (u=9 → 1≤v) ∧ (u=13 → 12≤v)

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem padded_window_append (S : List Nat) (t h low J : Nat) :
    window (S++[t]) 1 h [low] [J] [] =
      window S 1 ((t+h)/10) [(t+exitCarry S 1)%10] [J] []++
        [low+(t+h)%10] := by
  have hlo : digits (S++[t]) 1=digits S 1++[(t+exitCarry S 1)%10] := by
    simp [digits_append,digits]
  have hhi : (digits (S++[t]).reverse h).reverse=
      (digits S.reverse ((t+h)/10)).reverse++[(t+h)%10] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  unfold window
  rw [hlo,hhi]
  simp only [List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits S 1++[(t+exitCarry S 1)%10])
    (l₂ := [J]++(digits S.reverse ((t+h)/10)).reverse)
    (l₁' := [low]) (l₂' := [(t+h)%10]) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left] using hz

private theorem aligned_two_last (M : List Nat) (T t : Nat) :
    aligned (M++[T,t]) 0 1=
      aligned M 0 ((T+(t+1)/10)/10)++
        [(T+exitCarry M 0)%10+(T+(t+1)/10)%10,
         (t+(T+exitCarry M 0)/10)%10+(t+1)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem last_linear_options (t e u : Nat)
    (hq : (t+e)/10=0) (hu : (t+e)%10+(t+1)%10=u) :
    (t≤8 ∧ u=2*t+e+1) ∨ (t=9 ∧ e=0 ∧ u=9) := by
  have ht9 : t≤9 := by omega
  have hm : (t+e)%10=t+e := Nat.mod_eq_of_lt (by omega)
  rw [hm] at hu
  by_cases ht : t=9
  · subst t
    simp only [Nat.reduceAdd,Nat.reduceMod] at hu
    exact Or.inr ⟨rfl,by omega,by omega⟩
  · have htm : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
    rw [htm] at hu
    exact Or.inl ⟨by omega,by omega⟩

private theorem last_four (t e : Nat) (he : e≤1) (hq : (t+e)/10=0)
    (hu : (t+e)%10+(t+1)%10=4) : t=1 ∧ e=1 := by
  have hh := last_linear_options t e 4 hq hu
  rcases hh with hh|hh <;> omega

private theorem last_nine (t e : Nat) (he : e≤1) (hq : (t+e)/10=0)
    (hu : (t+e)%10+(t+1)%10=9) : (t=4 ∨ t=9) ∧ e=0 := by
  have hh := last_linear_options t e 9 hq hu
  rcases hh with hh|hh <;> omega

private theorem last_thirteen (t e : Nat) (he : e≤1) (hq : (t+e)/10=0)
    (hu : (t+e)%10+(t+1)%10=13) : t=6 ∧ e=0 := by
  have hh := last_linear_options t e 13 hq hu
  rcases hh with hh|hh <;> omega

private theorem source_last_low (w c t : Nat) (hw : w≤18) (hc : c≤1)
    (hq : (w+c)/10=1) (ht : t=w%10) (ht8 : t≤8) : w=t+10 := by
  by_cases hs : w≤9
  · have hw9 : w=9 := by omega
    subst w
    simp only [Nat.reduceMod] at ht
    omega
  · have hm : w%10=w-10 := by omega
    rw [hm] at ht
    omega

private theorem window_eleven_upper (z c T : Nat) (hc : c≤1)
    (h : T=(11+c)%10+(z+1)%10) : T≤11 := by
  have hm : (11+c)%10=1+c := by omega
  have hz : (z+1)%10≤9 := by omega
  rw [hm] at h
  omega

private theorem window_fourteen_lower (z c T : Nat) (hc : c≤1)
    (h : T=(14+c)%10+(z+1)%10) : 4≤T := by
  have hm : (14+c)%10=4+c := by omega
  rw [hm] at h
  omega

private theorem window_sixteen_lower (z c T : Nat) (hc : c≤1)
    (h : T=(16+c)%10+(z+1)%10) : 6≤T := by
  have hm : (16+c)%10=6+c := by omega
  rw [hm] at h
  omega

private theorem four_penultimate (T d v : Nat) (hT : T≤11) (hd : d≤1)
    (hq : (T+d)/10=1) (hv : (T+d)%10+T%10=v) : v≤3 ∨ v=9 := by
  by_cases hs : T≤9
  · have hT9 : T=9 := by omega
    have hd1 : d=1 := by omega
    subst T
    subst d
    simp only [Nat.reduceAdd,Nat.reduceMod] at hv
    exact Or.inr hv.symm
  · have hm1 : (T+d)%10=T+d-10 := by omega
    have hm2 : T%10=T-10 := by omega
    rw [hm1,hm2] at hv
    exact Or.inl (by omega)

private theorem zero_penultimate_lower (T d v b : Nat) (hT : b≤T)
    (hq : (T+d)/10=0) (hv : (T+d)%10+T%10=v) : 2*b≤v := by
  have hm1 : (T+d)%10=T+d := Nat.mod_eq_of_lt (by omega)
  have hm2 : T%10=T := Nat.mod_eq_of_lt (by omega)
  rw [hm1,hm2] at hv
  omega

private theorem reverse_one_positive (T d v : Nat)
    (hq : (T+d)/10=0) (hv : (T+d)%10+(T+1)%10=v) : 1≤v := by
  have ht9 : T≤9 := by omega
  have hm : (T+d)%10=T+d := Nat.mod_eq_of_lt (by omega)
  rw [hm] at hv
  by_cases h9 : T=9
  · subst T
    simp only [Nat.reduceAdd,Nat.reduceMod] at hv
    omega
  · have hm2 : (T+1)%10=T+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm2] at hv
    omega

private theorem quotient_bound (x c : Nat) (hx : x≤18) (hc : c≤1) :
    (x+c)/10≤1 := by omega

private theorem lower_eight_positive (v : Nat) (h : 8≤v) : 1≤v := by omega

private theorem intersect_pairs (v u c : Nat)
    (ho : EightBulkSixElevenSmallOpeningPredecessors.PairOptions v u c)
    (hc : ClosingBounds v u) : PairOptions v u c := by
  rcases hc with ⟨h4,h9,h13⟩
  rcases ho with ⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩
  · have hb := h4 hu
    rcases hv with h5|h6|h14|h15 <;> omega
  · have hb := h13 hu
    have hv' : v=14 ∨ v=15 := by
      rcases hv with h5|h6|h14|h15 <;> omega
    exact Or.inl ⟨hu,hv'⟩
  · have hb := h9 hu
    omega
  · exact Or.inr ⟨hu,hv⟩

private theorem actual_closing_pair_bounds
    (P W L : List Nat) (v u J : Nat)
    (hWb : bounded W) (hLb : bounded L) (hlen : 2≤W.length)
    (hone : exitCarry W 1=1) (hzero : exitCarry L 0=0)
    (hwindow : L=window W 1 0 [0] [J] [])
    (hprefix : aligned L 0 1=([9]++P)++[v,u]) :
    ClosingBounds v u := by
  rcases List.eq_nil_or_concat W with hw0|⟨U,w,hW⟩
  · have hh : 2≤0 := by simpa only [hw0,List.length_nil] using hlen
    exact False.elim ((by decide : ¬(2≤0)) hh)
  · rw [List.concat_eq_append] at hW
    have hUb : bounded U := fun a ha => hWb a (by
      rw [hW]
      exact List.mem_append_left _ ha)
    have hw18 : w≤18 := hWb w (by rw [hW]; simp)
    let c := exitCarry U 1
    have hc : c≤1 := exit_bound U 1 (by decide) hUb
    have hwend : (w+c)/10=1 := by
      simpa only [hW,exit_append,exitCarry] using hone
    rcases List.eq_nil_or_concat U with hu0|⟨Z,z,hU⟩
    · have hh : 2≤1 := by simpa only [hW,hu0,List.nil_append,List.length_cons,List.length_nil] using hlen
      exact False.elim ((by decide : ¬(2≤1)) hh)
    · rw [List.concat_eq_append] at hU
      let N := window U 1 (w/10) [(w+c)%10] [J] []
      let t := w%10
      have hLN : L=N++[t] := by
        calc
          L=window (U++[w]) 1 0 [0] [J] [] := by rw [hwindow,hW]
          _=N++[t] := by
            simpa only [N,t,c,Nat.add_zero,Nat.zero_add] using
              padded_window_append U w 0 0 J
      let M := window Z 1 ((z+w/10)/10) [(z+exitCarry Z 1)%10] [J] []
      let T := (w+c)%10+(z+w/10)%10
      have hNM : N=M++[T] := by
        calc
          N=window (Z++[z]) 1 (w/10) [(w+c)%10] [J] [] := by dsimp only [N]; rw [hU]
          _=M++[T] := padded_window_append Z z (w/10) ((w+c)%10) J
      have hLM : L=M++[T,t] := by
        simpa only [hNM,List.append_assoc,List.cons_append,List.nil_append] using hLN
      have hMb : bounded M := fun a ha => hLb a (by
        rw [hLM]
        exact List.mem_append_left _ ha)
      have hT18 : T≤18 := hLb T (by rw [hLM]; simp)
      let d := exitCarry M 0
      have hd : d≤1 := exit_bound M 0 (by decide) hMb
      let e := (T+d)/10
      have he : e≤1 := quotient_bound T d hT18 hd
      have htzero : (t+e)/10=0 := by
        simpa only [hLM,exit_append,exitCarry] using hzero
      let dv := (T+d)%10+(T+(t+1)/10)%10
      let du := (t+e)%10+(t+1)%10
      have himage :
          aligned M 0 ((T+(t+1)/10)/10)++[dv,du]=([9]++P)++[v,u] := by
        calc
          aligned M 0 ((T+(t+1)/10)/10)++[dv,du]=
              aligned (M++[T,t]) 0 1 := (aligned_two_last M T t).symm
          _=aligned L 0 1 := by rw [hLM]
          _=([9]++P)++[v,u] := hprefix
      have hue : du=u := by
        have hh : (aligned M 0 ((T+(t+1)/10)/10)++[dv])++[du]=
            (([9]++P)++[v])++[u] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using himage
        exact last_cell_eq _ _ _ _ hh
      have hve : dv=v := by
        have hh : (aligned M 0 ((T+(t+1)/10)/10)++[dv])++[u]=
            (([9]++P)++[v])++[u] := by
          simpa only [hue,List.append_assoc,List.cons_append,List.nil_append] using himage
        exact last_cell_eq _ _ _ _ (List.append_cancel_right hh)
      refine ⟨?_,?_,?_⟩
      · intro hu4
        have huimage : (t+e)%10+(t+1)%10=4 := hue.trans hu4
        obtain ⟨ht1,he1⟩ := last_four t e he htzero huimage
        have hw11 : w=11 := by
          have hh := source_last_low w c t hw18 hc hwend rfl (by rw [ht1]; decide)
          simpa only [ht1,Nat.reduceAdd] using hh
        have hT11 : T≤11 := window_eleven_upper z c T hc (by
          simp only [T,hw11,Nat.reduceDiv])
        have hvimage : (T+d)%10+T%10=v := by
          simpa only [dv,ht1,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hve
        exact four_penultimate T d v hT11 hd he1 hvimage
      · intro hu9
        have huimage : (t+e)%10+(t+1)%10=9 := hue.trans hu9
        obtain ⟨ht,he0⟩ := last_nine t e he htzero huimage
        rcases ht with ht4|ht9
        · have hw14 : w=14 := by
            have hh := source_last_low w c t hw18 hc hwend rfl (by rw [ht4]; decide)
            simpa only [ht4,Nat.reduceAdd] using hh
          have hT4 : 4≤T := window_fourteen_lower z c T hc (by
            simp only [T,hw14,Nat.reduceDiv])
          have hvimage : (T+d)%10+T%10=v := by
            simpa only [dv,ht4,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hve
          exact lower_eight_positive v (zero_penultimate_lower T d v 4 hT4 he0 hvimage)
        · have hvimage : (T+d)%10+(T+1)%10=v := by
            simpa only [dv,ht9,Nat.reduceAdd,Nat.reduceDiv] using hve
          exact reverse_one_positive T d v he0 hvimage
      · intro hu13
        have huimage : (t+e)%10+(t+1)%10=13 := hue.trans hu13
        obtain ⟨ht6,he0⟩ := last_thirteen t e he htzero huimage
        have hw16 : w=16 := by
          have hh := source_last_low w c t hw18 hc hwend rfl (by rw [ht6]; decide)
          simpa only [ht6,Nat.reduceAdd] using hh
        have hT6 : 6≤T := window_sixteen_lower z c T hc (by
          simp only [T,hw16,Nat.reduceDiv])
        have hvimage : (T+d)%10+T%10=v := by
          simpa only [dv,ht6,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hve
        exact zero_penultimate_lower T d v 6 hT6 he0 hvimage

private theorem full_prefix_two (R0 P : List Nat)
    (h : word 0++R0=P++[6,11,10,5,5,5,1,4]) : 2≤P.length := by
  cases P with
  | nil =>
      have hh := congrArg (fun L : List Nat => L.headD 0) h
      change (0 : Nat)=6 at hh
      exact False.elim ((by decide : (0 : Nat) ≠ 6) hh)
  | cons a P =>
      cases P with
      | nil =>
          have hh := congrArg (fun L : List Nat => (L.drop 1).headD 0) h
          change (16 : Nat)=6 at hh
          exact False.elim ((by decide : (16 : Nat) ≠ 6) hh)
      | cons b Q => simp

private theorem root_pair_length (w p : Nat) (h : w=p+2) : 2≤w := by omega

theorem returning_full_six_eleven_small_pair_intersection
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v u : Nat)
    (hroot : word 0++R 0=P++[v,u,6,11,10,5,5,5,1,4]) :
    PairOptions v u (exitCarry P 1) := by
  have hopen := EightBulkSixElevenSmallOpeningPredecessors.returning_full_six_eleven_small_opening_pair
    k R hk h P v u hroot
  have hroot6 : word 0++R 0=(P++[v,u])++[6,11,10,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨W,L,t,_ht,hW,hW1,hL,hL0,hwindow,hprefix,hlen⟩ :=
    returning_full_six_eleven_closing k R hk h (P++[v,u]) hroot6
  obtain ⟨hXb,hYb,_,_,_⟩ := existingOddTenActualClosingWindows k R hk h
  have hWb : bounded W := fun a ha => hXb a (by
    rw [hW]
    exact List.mem_append_left _ ha)
  have hLb : bounded L := fun a ha => hYb a (by
    rw [hL]
    exact List.mem_append_left _ ha)
  have hlen2 : 2≤W.length := root_pair_length W.length P.length (by
    simpa only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] using hlen)
  have hprefix' : aligned L 0 1=([9]++P)++[v,u] := by
    simpa only [List.append_assoc] using hprefix
  have hclose := actual_closing_pair_bounds P W L v u (highA 302)
    hWb hLb hlen2 hW1 hL0 hwindow hprefix'
  exact intersect_pairs v u (exitCarry P 1) hopen hclose

theorem returning_cap_six_eleven_small_pair_intersection
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v u : Nat)
    (hroot : R 0=P++[v,u,6,11,10,5,5,5,1,4]) :
    PairOptions v u (exitCarry (word 0++P) 1) := by
  have hfull : word 0++R 0=(word 0++P)++[v,u,6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_six_eleven_small_pair_intersection k R hk h (word 0++P) v u hfull

theorem returning_full_six_eleven_small_pair_exists
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[6,11,10,5,5,5,1,4]) :
    ∃ Q : List Nat, ∃ v u : Nat, P=Q++[v,u] ∧ PairOptions v u (exitCarry Q 1) := by
  have hlen := full_prefix_two (R 0) P hroot
  rcases List.eq_nil_or_concat P with hp0|⟨U,u,hP⟩
  · have hh : 2≤0 := by simpa only [hp0,List.length_nil] using hlen
    exact False.elim ((by decide : ¬(2≤0)) hh)
  · rw [List.concat_eq_append] at hP
    rcases List.eq_nil_or_concat U with hu0|⟨Q,v,hU⟩
    · have hh : 2≤1 := by simpa only [hP,hu0,List.nil_append,List.length_cons,List.length_nil] using hlen
      exact False.elim ((by decide : ¬(2≤1)) hh)
    · rw [List.concat_eq_append] at hU
      have hPQ : P=Q++[v,u] := by
        simpa only [hU,List.append_assoc,List.cons_append,List.nil_append] using hP
      have hfull : word 0++R 0=Q++[v,u,6,11,10,5,5,5,1,4] := by
        simpa only [hPQ,List.append_assoc,List.cons_append,List.nil_append] using hroot
      exact ⟨Q,v,u,hPQ,returning_full_six_eleven_small_pair_intersection k R hk h Q v u hfull⟩

#print axioms returning_full_six_eleven_small_pair_intersection
#print axioms returning_cap_six_eleven_small_pair_intersection
#print axioms returning_full_six_eleven_small_pair_exists
end NeutralNineCap.EightBulkSixElevenSmallPairIntersection
