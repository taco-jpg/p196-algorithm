import P196.N228RootSuffixObstruction.Bridge

/-! Correlated inverse columns for a zero-padded closing prefix. The source
and target prefixes have the same inner length; both genuine carries and
the reverse inlet T/10 remain in the conclusion. -/
namespace NeutralNineCap.EightBulkClosingSmallPairPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def TailChoice (v u : Nat) : Prop :=
  (u=13 ∧ (v=14 ∨ v=15)) ∨ (u=18 ∧ (v=0 ∨ v=9))

def InnerOptions (z c T d v u : Nat) : Prop :=
  (u=13 ∧ (v=14 ∨ v=15) ∧ T=7 ∧ 14+d=v ∧
    (z=0 ∨ (z=9 ∧ c=1))) ∨
  (u=18 ∧ v=0 ∧ T=10 ∧ d=0 ∧ (z=1 ∨ z=10)) ∨
  (u=18 ∧ v=9 ∧ T=9 ∧ d=1 ∧ (z=0 ∨ (z=9 ∧ c=1))) ∨
  (u=18 ∧ v=9 ∧ T=14 ∧ d=1 ∧ (z=5 ∨ z=14))

def PrefixProfile (P W L : List Nat) (v u J : Nat) : Prop :=
  ∃ Z M : List Nat, ∃ z w T t : Nat,
    W=Z++[z,w] ∧ L=M++[T,t] ∧
    M=window Z 1 ((z+1)/10) [(z+exitCarry Z 1)%10] [J] [] ∧
    Z.length=P.length ∧ bounded Z ∧ bounded M ∧
    aligned M 0 (T/10)=[9]++P ∧
    ((u=13 ∧ w=16 ∧ t=6) ∨ (u=18 ∧ w=18 ∧ t=8)) ∧
    InnerOptions z (exitCarry Z 1) T (exitCarry M 0) v u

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

private theorem quotient_bound (x c : Nat) (hx : x≤18) (hc : c≤1) :
    (x+c)/10≤1 := by omega

private theorem last_eighteen (t e : Nat) (he : e≤1) (hq : (t+e)/10=0)
    (hu : (t+e)%10+(t+1)%10=18) : t=8 ∧ e=1 := by
  have hh := last_linear_options t e 18 hq hu
  rcases hh with hh|hh <;> omega

private theorem zero_double (T d v : Nat) (hq : (T+d)/10=0)
    (hv : (T+d)%10+T%10=v) : 2*T+d=v := by
  have hm1 : (T+d)%10=T+d := Nat.mod_eq_of_lt (by omega)
  have hm2 : T%10=T := Nat.mod_eq_of_lt (by omega)
  rw [hm1,hm2] at hv
  omega

private theorem fourteen_fifteen_select (T d v : Nat) (hd : d≤1)
    (hv : 2*T+d=v) (hvs : v=14 ∨ v=15) : T=7 ∧ 14+d=v := by
  rcases hvs with h14|h15 <;> omega

private theorem zero_select (T d : Nat) (hT : T≤18) (hd : d≤1)
    (hq : (T+d)/10=1) (hv : (T+d)%10+T%10=0) : T=10 ∧ d=0 := by
  by_cases hs : T≤9
  · have hT9 : T=9 := by omega
    have hd1 : d=1 := by omega
    subst T
    subst d
    simp at hv
  · have hm1 : (T+d)%10=T+d-10 := by omega
    have hm2 : T%10=T-10 := by omega
    rw [hm1,hm2] at hv
    omega

private theorem nine_select (T d : Nat) (hT : T≤18) (hd : d≤1)
    (hq : (T+d)/10=1) (hv : (T+d)%10+T%10=9) :
    (T=9 ∧ d=1) ∨ (T=14 ∧ d=1) := by
  by_cases hs : T≤9
  · exact Or.inl ⟨by omega,by omega⟩
  · have hm1 : (T+d)%10=T+d-10 := by omega
    have hm2 : T%10=T-10 := by omega
    rw [hm1,hm2] at hv
    exact Or.inr ⟨by omega,by omega⟩

private theorem inner_one (z c : Nat) (hz : z≤18) (hc : c≤1)
    (h : (z+c)/10+(z+1)%10=1) : z=0 ∨ (z=9 ∧ c=1) := by
  by_cases hs : z≤8
  · have hd : (z+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    exact Or.inl (by omega)
  · by_cases hn : z=9
    · subst z
      rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
      · simp at h
      · exact Or.inr ⟨rfl,rfl⟩
    · have hd : (z+c)/10=1 := by omega
      have hm : (z+1)%10=z-9 := by omega
      rw [hd,hm] at h
      omega

private theorem inner_two (z c : Nat) (hz : z≤18) (hc : c≤1)
    (h : (z+c)/10+(z+1)%10=2) : z=1 ∨ z=10 := by
  by_cases hs : z≤8
  · have hd : (z+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    exact Or.inl (by omega)
  · by_cases hn : z=9
    · subst z
      rcases (show c=0 ∨ c=1 by omega) with rfl|rfl <;> simp at h
    · have hd : (z+c)/10=1 := by omega
      have hm : (z+1)%10=z-9 := by omega
      rw [hd,hm] at h
      exact Or.inr (by omega)

private theorem inner_six (z c : Nat) (hz : z≤18) (hc : c≤1)
    (h : (z+c)/10+(z+1)%10=6) : z=5 ∨ z=14 := by
  by_cases hs : z≤8
  · have hd : (z+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    exact Or.inl (by omega)
  · by_cases hn : z=9
    · subst z
      rcases (show c=0 ∨ c=1 by omega) with rfl|rfl <;> simp at h
    · have hd : (z+c)/10=1 := by omega
      have hm : (z+1)%10=z-9 := by omega
      rw [hd,hm] at h
      exact Or.inr (by omega)

private theorem sixteen_seven_inverse (z c : Nat) (hz : z≤18) (hc : c≤1)
    (h : (16+(z+c)/10)%10+(z+1)%10=7) : z=0 ∨ (z=9 ∧ c=1) := by
  have hq : (z+c)/10≤1 := quotient_bound z c hz hc
  have hm : (16+(z+c)/10)%10=6+(z+c)/10 := by omega
  rw [hm] at h
  exact inner_one z c hz hc (by omega)

private theorem eighteen_ten_inverse (z c : Nat) (hz : z≤18) (hc : c≤1)
    (h : (18+(z+c)/10)%10+(z+1)%10=10) : z=1 ∨ z=10 := by
  have hq : (z+c)/10≤1 := quotient_bound z c hz hc
  have hm : (18+(z+c)/10)%10=8+(z+c)/10 := by omega
  rw [hm] at h
  exact inner_two z c hz hc (by omega)

private theorem eighteen_nine_inverse (z c : Nat) (hz : z≤18) (hc : c≤1)
    (h : (18+(z+c)/10)%10+(z+1)%10=9) : z=0 ∨ (z=9 ∧ c=1) := by
  have hq : (z+c)/10≤1 := quotient_bound z c hz hc
  have hm : (18+(z+c)/10)%10=8+(z+c)/10 := by omega
  rw [hm] at h
  exact inner_one z c hz hc (by omega)

private theorem eighteen_fourteen_inverse (z c : Nat) (hz : z≤18) (hc : c≤1)
    (h : (18+(z+c)/10)%10+(z+1)%10=14) : z=5 ∨ z=14 := by
  have hq : (z+c)/10≤1 := quotient_bound z c hz hc
  have hm : (18+(z+c)/10)%10=8+(z+c)/10 := by omega
  rw [hm] at h
  exact inner_six z c hz hc (by omega)

private theorem original_pair_length (w p : Nat) (h : w=p+2) : 2≤w := by omega

private theorem inner_lengths (z p : Nat) (h : z+1+1=p+2) : z=p := by omega

theorem closing_small_pair_predecessors
    (P W L : List Nat) (v u J : Nat)
    (hchoice : TailChoice v u)
    (hWb : bounded W) (hLb : bounded L) (hlenEq : W.length=P.length+2)
    (hone : exitCarry W 1=1) (hzero : exitCarry L 0=0)
    (hwindow : L=window W 1 0 [0] [J] [])
    (hprefix : aligned L 0 1=([9]++P)++[v,u]) :
    PrefixProfile P W L v u J := by
  have hlen : 2≤W.length := original_pair_length W.length P.length hlenEq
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
      have hZb : bounded Z := fun a ha => hUb a (by
        rw [hU]
        exact List.mem_append_left _ ha)
      have hz18 : z≤18 := hUb z (by rw [hU]; simp)
      have hcZ : exitCarry Z 1≤1 := exit_bound Z 1 (by decide) hZb
      have hcvalue : c=(z+exitCarry Z 1)/10 := by
        simp only [c,hU,exit_append,exitCarry]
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
      have hWshape : W=Z++[z,w] := by
        simpa only [hU,List.append_assoc,List.cons_append,List.nil_append] using hW
      have hZlen : Z.length=P.length := inner_lengths Z.length P.length (by
        simpa only [hW,hU,List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] using hlenEq)
      have hInner : aligned M 0 ((T+(t+1)/10)/10)=[9]++P := by
        have hh : aligned M 0 ((T+(t+1)/10)/10)++[v,u]=([9]++P)++[v,u] := by
          simpa only [hve,hue] using himage
        exact List.append_cancel_right hh
      rcases hchoice with ⟨hu13,hvs⟩|⟨hu18,hvs⟩
      · have huimage : (t+e)%10+(t+1)%10=13 := hue.trans hu13
        obtain ⟨ht6,he0⟩ := last_thirteen t e he htzero huimage
        have hw16 : w=16 := by
          have hh := source_last_low w c t hw18 hc hwend rfl (by rw [ht6]; decide)
          simpa only [ht6,Nat.reduceAdd] using hh
        have hvimage : (T+d)%10+T%10=v := by
          simpa only [dv,ht6,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hve
        obtain ⟨hT7,hdv⟩ := fourteen_fifteen_select T d v hd
          (zero_double T d v he0 hvimage) hvs
        have hzopts : z=0 ∨ (z=9 ∧ exitCarry Z 1=1) :=
          sixteen_seven_inverse z (exitCarry Z 1) hz18 hcZ (by
            simpa only [T,hw16,hcvalue,Nat.reduceDiv] using hT7)
        refine ⟨Z,M,z,w,T,t,hWshape,hLM,?_,hZlen,hZb,hMb,?_,
          Or.inl ⟨hu13,hw16,ht6⟩,Or.inl ⟨hu13,hvs,hT7,hdv,hzopts⟩⟩
        · dsimp only [M]
          simp only [hw16,Nat.reduceDiv]
        · simpa only [ht6,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hInner
      · have huimage : (t+e)%10+(t+1)%10=18 := hue.trans hu18
        obtain ⟨ht8,he1⟩ := last_eighteen t e he htzero huimage
        have hw18value : w=18 := by
          have hh := source_last_low w c t hw18 hc hwend rfl (by rw [ht8]; decide)
          simpa only [ht8,Nat.reduceAdd] using hh
        have hvimage : (T+d)%10+T%10=v := by
          simpa only [dv,ht8,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hve
        have hoptions : InnerOptions z (exitCarry Z 1) T d v u := by
          rcases hvs with hv0|hv9
          · obtain ⟨hT10,hd0⟩ := zero_select T d hT18 hd he1 (hvimage.trans hv0)
            have hzopts : z=1 ∨ z=10 :=
              eighteen_ten_inverse z (exitCarry Z 1) hz18 hcZ (by
                simpa only [T,hw18value,hcvalue,Nat.reduceDiv] using hT10)
            exact Or.inr (Or.inl ⟨hu18,hv0,hT10,hd0,hzopts⟩)
          · have hToptions := nine_select T d hT18 hd he1 (hvimage.trans hv9)
            rcases hToptions with ⟨hT9,hd1⟩|⟨hT14,hd1⟩
            · have hzopts : z=0 ∨ (z=9 ∧ exitCarry Z 1=1) :=
                eighteen_nine_inverse z (exitCarry Z 1) hz18 hcZ (by
                  simpa only [T,hw18value,hcvalue,Nat.reduceDiv] using hT9)
              exact Or.inr (Or.inr (Or.inl ⟨hu18,hv9,hT9,hd1,hzopts⟩))
            · have hzopts : z=5 ∨ z=14 :=
                eighteen_fourteen_inverse z (exitCarry Z 1) hz18 hcZ (by
                  simpa only [T,hw18value,hcvalue,Nat.reduceDiv] using hT14)
              exact Or.inr (Or.inr (Or.inr ⟨hu18,hv9,hT14,hd1,hzopts⟩))
        refine ⟨Z,M,z,w,T,t,hWshape,hLM,?_,hZlen,hZb,hMb,?_,
          Or.inr ⟨hu18,hw18value,ht8⟩,hoptions⟩
        · dsimp only [M]
          simp only [hw18value,Nat.reduceDiv]
        · simpa only [ht8,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hInner

#print axioms closing_small_pair_predecessors
end NeutralNineCap.EightBulkClosingSmallPairPredecessors
