import P196.NeutralNineBoundaryClock.State

/-! The digit immediately preceding the shifted last defect.
The decomposition refines the existing TailBudget even_prefix_split by
retaining its digit bound. All target crops remain the physical ones. -/
namespace NeutralNineBoundaryClock.Neighbor

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem high_digits_checked : ∀ t : Fin 76,
    ((tableFrame t.val).highLeft0++(tableFrame t.val).highLeft1).all
      (fun x => decide (x≤9))=true := by
  decide +kernel

theorem high_prefix_digit (t j b : Nat)
    (hb : highPrefix (tableFrame (t%76)) j=[b]) : b≤9 := by
  have h := List.all_eq_true.mp (high_digits_checked ⟨t%76,Nat.mod_lt _ (by decide)⟩)
  have hm : b∈(tableFrame (t%76)).highLeft0++(tableFrame (t%76)).highLeft1 := by
    unfold highPrefix at hb
    split at hb
    · apply List.mem_append_left
      rw [hb]
      simp
    · apply List.mem_append_right
      rw [hb]
      simp
  exact of_decide_eq_true (h b hm)

/-- Existing even-window recursion, with its actual boundary digit retained.
At the empty prefix this is the physical high pad; otherwise it is mod10. -/
theorem even_prefix_split_digit (P T : List Nat) (l h L v : Nat) (hv : v≤9) :
    ∃ B b, B.length=P.length ∧ b≤9 ∧
      window (P++T) l h [L] [v] [] =
        B++window T (exitCarry P l) h [L] [b] [] := by
  induction P generalizing l v with
  | nil => exact ⟨[],v,rfl,hv,rfl⟩
  | cons a P ih =>
      obtain ⟨B,b,hl,hb,hw⟩ :=
        ih ((a+l)/10) ((a+exitCarry (P++T).reverse h)%10) (by omega)
      refine ⟨((a+l)%10+v)::B,b,by simp [hl],hb,?_⟩
      rw [List.cons_append,NeutralEvenBarrier.window_cons,hw]
      rfl

/-- For the two absorbable source defects, the preceding shifted output
lies between4 and14. The arbitrary source prefix and its true carry remain. -/
theorem even_special_window (A : List Nat) (x n l b : Nat)
    (hA : bounded A) (hx : x=4 ∨ x=14) (hl : l≤1) (hb : b≤9) :
    let Q := A++x::List.replicate n 9
    let c := exitCarry Q l
    ∃ B z, B.length=A.length ∧ 4≤z ∧ z≤14 ∧
      window Q l (1-c) [9*(1-c)] [b] [] =
        B++[z,oppositeBand x]++List.replicate n 9 := by
  dsimp only
  have ha := exit_bound A l hl hA
  have hxb : x≤18 := by omega
  have hxn : x≠9 := by omega
  let c := (x+exitCarry A l)/10
  have hs := oppositeBand_scalar x (exitCarry A l) hxb hxn ha
  have hc : c≤1 := hs.1
  have he : exitCarry (A++x::List.replicate n 9) l=c := by
    rw [exit_append]
    change exitCarry (List.replicate n 9) c=c
    exact nine_exit n c hc
  rw [he]
  obtain ⟨B,v,hB,hv,hw⟩ := even_prefix_split_digit A (x::List.replicate n 9)
    l (1-c) (9*(1-c)) b hb
  rw [even_tail_window x (exitCarry A l) c n v hc rfl,hs.2.1] at hw
  refine ⟨B,(x+exitCarry A l)%10+v,hB,by omega,by omega,?_⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using hw

/-- Expose that same coefficient inside the actual free target when its
last defect has room for a predecessor. No synthetic pad is mistaken for
a free coefficient, even when the original left crop moves. -/
theorem even_special_neighbor (P P' A : List Nat) (x r t : Nat)
    (hw : P.length=20) (hw' : P'.length=20)
    (hp : P=A++[x]++List.replicate r 9) (hx : x=4 ∨ x=14) (he : t%2=0)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9]))
    (hb' : bounded (P'++[9,9])) (hr' : tailNines P'≤18) :
    ∃ D z, 4≤z ∧ z≤14 ∧
      P'=D++[z,oppositeBand x]++List.replicate (tailNines P') 9 := by
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let j := exitCarry (P++[9,9]).reverse (1-c)
  have hn : x≠9 := by omega
  obtain ⟨A',hp',hRun,hFlip⟩ :=
    even_defect_transport P P' A x r t hw hw' hp hn he h hb'
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hH : (highPrefix f j).length=1 := by
    simpa only [he,if_pos rfl] using high_prefix_length t j
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp hH
  have hb9 : b≤9 := high_prefix_digit t j b hb
  have hHL : f.highLeft0.length=1 := by
    simpa only [parity76,he,if_pos rfl] using (table_facts t).2.1
  have hR : f.highRight0.length=0 := by
    have hs : f.highLeft0.length+f.highRight0.length=1 := hf.highSum
    omega
  have hQ : P++[9,9]=A++x::List.replicate (r+2) 9 := by
    rw [hp]
    have hn' : List.replicate r 9++[9,9]=List.replicate (r+2) 9 := by
      change List.replicate r 9++List.replicate 2 9=_
      exact List.replicate_append_replicate
    simp only [List.append_assoc,hn',List.singleton_append,List.cons_append,List.nil_append]
  have hA : bounded A := by
    intro y hy
    exact h.1 y (by rw [hQ]; exact List.mem_append_left _ hy)
  have hwin : window (P++[9,9]) f.lowIn (1-c) [9*(1-c)]
      (highPrefix f j) (List.replicate f.highRight0.length (9*c))=
        targetWord t P' := by
    simpa only [f,c,j,frameWindow,leftFrameAt,PeriodicCapGluing.leftFrame,
      highPrefix,ite_self,targetWord] using h.2.2.1
  rw [hb,hR,List.replicate_zero] at hwin
  obtain ⟨B,z,hB,hz4,hz14,hraw⟩ :=
    even_special_window A x (r+2) f.lowIn b hA hx hf.lowIn hb9
  have hcarry : exitCarry (A++x::List.replicate (r+2) 9) f.lowIn=c := by
    change _=exitCarry (P++[9,9]) f.lowIn
    rw [hQ]
  rw [hcarry] at hraw
  rw [hQ,hraw] at hwin
  have hm := move_bound t
  have htarget : targetWord t P'=
      (f.targetLeft++A'++[oppositeBand x])++
        List.replicate (tailNines P'+(3-move t)) 9 := by
    calc
      _ = f.targetLeft++(A'++[oppositeBand x]++List.replicate (tailNines P') 9)++
          List.replicate (3-move t) 9 := by
        rw [target_as_nines]
        exact congrArg (fun W : List Nat =>
          f.targetLeft++W++List.replicate (3-move t) 9) hp'
      _ = _ := by simp only [List.append_assoc,List.replicate_append_replicate]
  have hcount : tailNines P'+(3-move t)=r+2 := by omega
  have hfull : (B++[z,oppositeBand x])++List.replicate (r+2) 9=
      (f.targetLeft++A'++[oppositeBand x])++List.replicate (r+2) 9 := by
    calc
      _ = targetWord t P' := hwin
      _ = _ := by rw [htarget,hcount]
  have hprefix := (List.append_left_inj (List.replicate (r+2) 9)).mp hfull
  have hlast : (B++[z])++[oppositeBand x]=
      (f.targetLeft++A')++[oppositeBand x] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hprefix
  have hpre := (List.append_left_inj [oppositeBand x]).mp hlast
  have hlen := congrArg List.length hp'
  simp only [hw',List.length_append,List.length_cons,List.length_nil,
    List.length_replicate] at hlen
  have hex : ∃ D y, A'=D++[y] := by
    cases hrev : A'.reverse with
    | nil =>
        have hnil : A'=[] := by simpa using congrArg List.reverse hrev
        simp only [hnil,List.length_nil] at hlen
        omega
    | cons y R =>
        refine ⟨R.reverse,y,?_⟩
        simpa only [List.reverse_reverse,List.reverse_cons] using
          congrArg List.reverse hrev
  obtain ⟨D,y,hAy⟩ := hex
  rw [hAy] at hpre
  have hyz : y=z := by simpa using (congrArg List.getLast? hpre).symm
  refine ⟨D,z,hz4,hz14,?_⟩
  simpa only [hAy,hyz,List.append_assoc,List.cons_append,List.nil_append] using hp'

#print axioms high_prefix_digit
#print axioms even_special_neighbor
end NeutralNineBoundaryClock.Neighbor
