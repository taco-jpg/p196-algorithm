import P196.Boundaries.UniformCaps.UniformCapGluing.RightAlignedParity
import P196.Boundaries.UniformCaps.UniformCapGluing.RightSpatialFifthCoherence

/-! Low-frame parity through arbitrary neutral-nine runs. Carry transmission
reuses RepairedUniform.exit_rep; window extraction and non-nine carry reset
reuse accepted interfaces. The physical Right228 composition is the adapter. -/
namespace N76RightNineRunParity
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.RepairedUniform
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightAlignedParity N76RightSpatialFifthCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem physical_low_nine_run_parity
    (f : CapFrame) (P T Z : List Nat) (a b c l d v n L R : Nat)
    (hl : l≤1) (hh : f.highIn≤1) (hH : f.highLeft0.length=0)
    (hn : P.length+L+1=f.targetLeft.length+n) (hz : n+1<Z.length)
    (ha9 : a≠9) (hc9 : c≠9)
    (hcap : Accept (rightFrame f l d v)
      (P++a::(List.replicate L 9++b::(List.replicate R 9++c::T))) Z) :
    coeff Z n%2=(a/10+c/10)%2 := by
  have ha : a≤18 := hcap.1 a (by simp)
  have hc : c≤18 := hcap.1 c (by simp)
  have hP : bounded P := fun x hx => hcap.1 x (by simp [hx])
  have hT : bounded T.reverse := fun x hx => hcap.1 x (by simp [List.mem_reverse.mp hx])
  have hla := non_nine_carry_reset a (exitCarry P l) ha ha9 (exit_bound P l hl hP)
  have hrc := non_nine_carry_reset c (exitCarry T.reverse f.highIn) hc hc9
    (exit_bound T.reverse f.highIn hh hT)
  let Q := P++[a]++List.replicate L 9
  let S := List.replicate R 9++c::T
  have hleft : exitCarry Q l=a/10 := by
    simp only [Q,exit_append,exitCarry,hla]
    exact exit_rep 9 (a/10) L (by omega)
  have hright : exitCarry S.reverse f.highIn=c/10 := by
    simp only [S,List.reverse_append,List.reverse_replicate,List.reverse_cons,
      exit_append,exitCarry,hrc]
    exact exit_rep 9 (c/10) R (by omega)
  obtain ⟨q,U,hS⟩ := List.exists_cons_of_length_pos (by simp only [S,List.length_append,List.length_replicate,List.length_cons]; omega : 0<S.length)
  have hcap' : Accept (rightFrame f l d v) (Q++b::q::U) Z := by
    have hword : Q++b::S=P++a::(List.replicate L 9++b::(List.replicate R 9++c::T)) := by
      simp [Q,S,List.append_assoc]
    rw [←hword] at hcap
    simpa only [hS] using hcap
  have hQ : Q.length=f.targetLeft.length+n := by
    have hlen : Q.length=P.length+L+1 := by simp [Q]; omega
    omega
  have he := (accepted_aligned_pair f Q U Z b q l d v f.targetLeft.length n
    hH rfl hQ hz hcap').1
  rw [hleft,←hS,hright] at he
  have hm := congrArg (fun x : Nat => x%2) he
  omega

/-- Arbitrary intervening nine runs, with the original physical successor. -/
theorem right228_low_nine_run_parity
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (P T : List Nat) (a b c L K : Nat) (hH : Six.high t=false)
    (hsource : R t=P++a::(List.replicate L 9++b::(List.replicate K 9++c::T)))
    (hw : ∀ p : Fin 228, P.length+L+K+3≤(R p).length)
    (ha9 : a≠9) (hc9 : c≠9) :
    coeff (R (nextPhase t)) (if Six.moving t then P.length+L else P.length+L+1)%2=
      (a/10+c/10)%2 := by
  let tn := nextPhase t
  let f := tableFrame (t.val%76)
  let u := sixValue rotation t.val
  let v := sixValue rotation tn.val
  have hfhi : f.highIn≤1 := (table_shape _ (Nat.mod_lt _ (by decide))).highIn
  have hc0 : sixCarry rotation t.val≤1 := by
    have hs := six_bound rotation t.val
    unfold sixCarry
    omega
  have gh : f.highLeft0.length=0 := by
    simpa [f,hH] using (original_prefix_geometry t).1
  have gm := (original_prefix_geometry t).2
  have edge := h t.val t.isLt
  change Accept (rightFrame f (sixCarry rotation t.val) (sixDigit rotation t.val) v)
    ([u,u]++R t) ([v,v]++R tn) at edge
  rw [hsource] at edge
  have hPc : ([u,u]++P).length=P.length+2 := by simp
  cases hm : Six.moving t with
  | false =>
      have gm0 : f.targetLeft.length=0 := by simpa [f,hm] using gm
      have hn : ([u,u]++P).length+L+1=f.targetLeft.length+(P.length+L+3) := by omega
      have hz : P.length+L+3+1<([v,v]++R tn).length := by
        have hh := hw tn
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have he := physical_low_nine_run_parity f ([u,u]++P) T ([v,v]++R tn)
        a b c (sixCarry rotation t.val) (sixDigit rotation t.val) v (P.length+L+3) L K
        hc0 hfhi gh hn hz ha9 hc9 (by simpa only [List.append_assoc] using edge)
      simpa only [hm,Bool.false_eq_true,if_false,coeff,List.cons_append,List.nil_append,
        List.drop_succ_cons] using he
  | true =>
      have gm1 : f.targetLeft.length=1 := by simpa [f,hm] using gm
      have hn : ([u,u]++P).length+L+1=f.targetLeft.length+(P.length+L+2) := by omega
      have hz : P.length+L+2+1<([v,v]++R tn).length := by
        have hh := hw tn
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have he := physical_low_nine_run_parity f ([u,u]++P) T ([v,v]++R tn)
        a b c (sixCarry rotation t.val) (sixDigit rotation t.val) v (P.length+L+2) L K
        hc0 hfhi gh hn hz ha9 hc9 (by simpa only [List.append_assoc] using edge)
      simpa only [hm,if_true,coeff,List.cons_append,List.nil_append,List.drop_succ_cons] using he

#print axioms physical_low_nine_run_parity
#print axioms right228_low_nine_run_parity
end N76RightNineRunParity
