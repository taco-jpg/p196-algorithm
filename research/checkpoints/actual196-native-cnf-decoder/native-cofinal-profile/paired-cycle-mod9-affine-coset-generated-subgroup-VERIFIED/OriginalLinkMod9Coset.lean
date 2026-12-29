import PairedCycleMod9
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- The original literal center stores TWICE the middle digit;
    no center contributes zero. -/
def foldedCenterHalf (c : Option Nat) : Nat := c.getD 0/2

def finishMod9Gate (i z : Nat) : Bool :=
  (finishRows i z).all (fun row => decide
    ((pairedMod9Potential i+row.extra.toList.sum+foldedCenterHalf (slotCenter row.slot))%9=
      (2*foldedCenterHalf (slotCenter z))%9))
theorem finish_mod9_gate00 : ∀ a : Fin 5, ∀ z : Fin 11, finishMod9Gate (a.val+0) z.val=true := by decide +kernel
theorem finish_mod9_gate05 : ∀ a : Fin 5, ∀ z : Fin 11, finishMod9Gate (a.val+5) z.val=true := by decide +kernel
theorem finish_mod9_gate10 : ∀ a : Fin 5, ∀ z : Fin 11, finishMod9Gate (a.val+10) z.val=true := by decide +kernel
theorem finish_mod9_gate15 : ∀ a : Fin 5, ∀ z : Fin 11, finishMod9Gate (a.val+15) z.val=true := by decide +kernel
theorem finish_mod9_gate20 : ∀ a : Fin 5, ∀ z : Fin 11, finishMod9Gate (a.val+20) z.val=true := by decide +kernel
theorem finish_mod9_gate25 : ∀ a : Fin 5, ∀ z : Fin 11, finishMod9Gate (a.val+25) z.val=true := by decide +kernel
theorem finish_mod9_gate30 : ∀ a : Fin 5, ∀ z : Fin 11, finishMod9Gate (a.val+30) z.val=true := by decide +kernel
theorem finish_mod9_gate35 : ∀ a : Fin 5, ∀ z : Fin 11, finishMod9Gate (a.val+35) z.val=true := by decide +kernel
theorem finish_mod9_gate40 : ∀ a : Fin 5, ∀ z : Fin 11, finishMod9Gate (a.val+40) z.val=true := by decide +kernel

theorem finish_mod9_gate_all (i : Fin 45) (z : Fin 11) : finishMod9Gate i.val z.val=true := by
  by_cases h0 : i.val<5
  · have hi : i.val-0<5 := by omega
    have he : i.val-0+0=i.val := by omega
    simpa only [he] using finish_mod9_gate00 ⟨i.val-0,hi⟩ z
  by_cases h5 : i.val<10
  · have hi : i.val-5<5 := by omega
    have he : i.val-5+5=i.val := by omega
    simpa only [he] using finish_mod9_gate05 ⟨i.val-5,hi⟩ z
  by_cases h10 : i.val<15
  · have hi : i.val-10<5 := by omega
    have he : i.val-10+10=i.val := by omega
    simpa only [he] using finish_mod9_gate10 ⟨i.val-10,hi⟩ z
  by_cases h15 : i.val<20
  · have hi : i.val-15<5 := by omega
    have he : i.val-15+15=i.val := by omega
    simpa only [he] using finish_mod9_gate15 ⟨i.val-15,hi⟩ z
  by_cases h20 : i.val<25
  · have hi : i.val-20<5 := by omega
    have he : i.val-20+20=i.val := by omega
    simpa only [he] using finish_mod9_gate20 ⟨i.val-20,hi⟩ z
  by_cases h25 : i.val<30
  · have hi : i.val-25<5 := by omega
    have he : i.val-25+25=i.val := by omega
    simpa only [he] using finish_mod9_gate25 ⟨i.val-25,hi⟩ z
  by_cases h30 : i.val<35
  · have hi : i.val-30<5 := by omega
    have he : i.val-30+30=i.val := by omega
    simpa only [he] using finish_mod9_gate30 ⟨i.val-30,hi⟩ z
  by_cases h35 : i.val<40
  · have hi : i.val-35<5 := by omega
    have he : i.val-35+35=i.val := by omega
    simpa only [he] using finish_mod9_gate35 ⟨i.val-35,hi⟩ z
  have hi : i.val-40<5 := by have := i.isLt; omega
  have he : i.val-40+40=i.val := by omega
  simpa only [he] using finish_mod9_gate40 ⟨i.val-40,hi⟩ z


theorem finish_mod9_row (i : Fin 45) (z : Fin 11) (row : FinishRow)
    (hm : row∈finishRows i.val z.val) :
    (pairedMod9Potential i.val+row.extra.toList.sum+foldedCenterHalf (slotCenter row.slot))%9=
      (2*foldedCenterHalf (slotCenter z.val))%9 := by
  exact of_decide_eq_true (List.all_eq_true.mp (finish_mod9_gate_all i z) row hm)

/-- Actual original Walk, not a selected graph or finite-length sample.
    Terminal extra and literal center included exactly. -/
theorem original_walk_mod9 (s : State) (u v : Word)
    (hw : Walk s u v) (hs : s∈Table.states) :
    (v.pairs.sum+foldedCenterHalf v.center+pairedMod9Potential (code s))%9=
      (2*(u.pairs.sum+foldedCenterHalf u.center))%9 := by
  induction hw with
  | stop s c ht =>
    let t : Table.TerminalRow := ⟨s,c,terminalExtra s c,terminalCenter s c⟩
    have hm : t∈Table.terminals := (Table.terminal_mem_iff _ _ _ _).mpr
      ⟨hs,ht,rfl,rfl⟩
    have hc : CenterValid c := terminal_input_valid t hm
    have hv : CenterValid (terminalCenter s c) := terminal_output_valid t hm
    have hr := every_terminal t hm
    change FinishRow.mk (terminalExtra s c) (centerCode (terminalCenter s c))∈
      finishRows (code s) (centerCode c) at hr
    have hh := finish_mod9_row ⟨code s,state_bound s hs⟩ ⟨centerCode c,centerCode_lt c hc⟩ _ hr
    change (pairedMod9Potential (code s)+(terminalExtra s c).toList.sum+
      foldedCenterHalf (slotCenter (centerCode (terminalCenter s c))))%9=
        (2*foldedCenterHalf (slotCenter (centerCode c)))%9 at hh
    rw [slot_code c hc,slot_code (terminalCenter s c) hv] at hh
    simp only [List.sum_nil,Nat.zero_add]
    omega
  | more s t q u v he _ ih =>
    let e : Table.Edge := ⟨s,q,emit s q t.high,t⟩
    have hm : e∈Table.edges := (Table.edge_mem_iff _ _ _ _).mpr ⟨hs,he,rfl⟩
    have hts : t∈Table.states := (Table.edge_sound e hm).2.1
    have hr := every_edge e hm
    change (code t,emit s q t.high)∈stepRows (code s) q at hr
    have hg := List.all_eq_true.mp
      (paired_mod9_gate_all ⟨code s,state_bound s hs⟩ ⟨q,edge_input_lt e hm⟩)
      _ hr
    have hmod : (emit s q t.high+pairedMod9Potential (code s))%9=
      (2*q+pairedMod9Potential (code t))%9 :=
        (of_decide_eq_true hg).2
    have hi := ih hts
    simp only [push,List.sum_cons]
    omega

/-- Global original Link conservation for actual total digit sum
    modulo9, expressed in the folded coordinates. -/
theorem original_link_mod9_center {u v : Word} (h : Link u v) :
    (v.pairs.sum+foldedCenterHalf v.center)%9=
      (2*(u.pairs.sum+foldedCenterHalf u.center))%9 := by
  obtain ⟨k,hk,hw⟩ := (link_iff u v).1 h
  have hs : initial k∈sourceViews 0 := by
    have h : k=0 ∨ k=1 := by omega
    rcases h with rfl|rfl <;> decide
  have hi := original_walk_mod9 _ _ _ hw (native_views_mem 0 (by decide) _ hs)
  have hphi : pairedMod9Potential (code (initial k))=0 := by
    have h : k=0 ∨ k=1 := by omega
    rcases h with rfl|rfl <;> decide +kernel
  rw [hphi,Nat.add_zero] at hi
  exact hi

/-- With identical literal source and target centers, all original
    links, even from different families/anchors, obey the SAME affine
    coset of the doubled source digit-sum residue. Changing only the
    literal returning cycles or prefixes cannot remove this constraint. -/
theorem original_link_fixed_centers_coset {u v u' v' : Word}
    (hu : Link u v) (hu' : Link u' v')
    (hc : u.center=u'.center) (hd : v.center=v'.center) :
    (v.pairs.sum+2*u'.pairs.sum)%9=(v'.pairs.sum+2*u.pairs.sum)%9 := by
  have h1 := original_link_mod9_center hu
  have h2 := original_link_mod9_center hu'
  rw [hc,hd] at h1
  omega

/-- Actual occurrence residue, exact original word. -/
theorem actual714_weighted9 : weighted9Group.run weighted9Group.start (actualWord 714).pairs=7 := by
  rw [actual714_original_word]
  decide +kernel

/-- Any original Link from the actual source HC slot0 residue7
    to alternate slot4 must have target pair-sum residue2;
    this is NOT just a limitation of our four cycles. -/
theorem pred_alt_weighted9_forced {u v : Word} (hl : Link u v)
    (hu : u.center=slotCenter 0) (hv : v.center=slotCenter 4)
    (hsrc : weighted9Group.run weighted9Group.start u.pairs=7) :
    weighted9Group.run weighted9Group.start v.pairs=2 := by
  have h := original_link_mod9_center hl
  rw [hu,hv] at h
  have h0 : foldedCenterHalf (slotCenter 0)=0 := by decide
  have h4 : foldedCenterHalf (slotCenter 4)=3 := by decide
  rw [h0,h4,Nat.add_zero] at h
  have hs := weighted9_run weighted9Group.start u.pairs
  rw [hsrc] at hs
  change 7=(0+u.pairs.sum)%9 at hs
  apply Fin.ext
  rw [weighted9_run]
  change (0+v.pairs.sum)%9=2
  omega

/-- The existing alt00 direct-denial family has fixed pair-sum
    residue3, so cannot be used after such a predecessor Link when
    weighted9 is included in the observer. -/
theorem alt_direct_weighted9 (n : Nat) :
    weighted9Group.run weighted9Group.start (h3aUGZero n).pairs=3 := by
  apply Fin.ext
  rw [weighted9_run]
  have hz : (List.replicate n (0 : Nat)).sum=0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,List.sum_cons,ih,Nat.zero_add]
  change (0+(([1,10,1]++List.replicate n 0)++[]).sum)%9=3
  simp only [pair_sum_append,hz,List.sum_nil,List.sum_cons,Nat.add_zero]

theorem pred_alt_direct_weighted9_mismatch {u v : Word} (hl : Link u v)
    (hu : u.center=slotCenter 0) (hv : v.center=slotCenter 4)
    (hsrc : weighted9Group.run weighted9Group.start u.pairs=7) (n : Nat) :
    weighted9Group.run weighted9Group.start v.pairs≠weighted9Group.run weighted9Group.start (h3aUGZero n).pairs := by
  rw [pred_alt_weighted9_forced hl hu hv hsrc,alt_direct_weighted9]
  decide
#print axioms foldedCenterHalf
#print axioms finishMod9Gate
#print axioms finish_mod9_gate00
#print axioms finish_mod9_gate05
#print axioms finish_mod9_gate10
#print axioms finish_mod9_gate15
#print axioms finish_mod9_gate20
#print axioms finish_mod9_gate25
#print axioms finish_mod9_gate30
#print axioms finish_mod9_gate35
#print axioms finish_mod9_gate40
#print axioms finish_mod9_gate_all
#print axioms finish_mod9_row
#print axioms original_walk_mod9
#print axioms original_link_mod9_center
#print axioms original_link_fixed_centers_coset
#print axioms actual714_weighted9
#print axioms pred_alt_weighted9_forced
#print axioms alt_direct_weighted9
#print axioms pred_alt_direct_weighted9_mismatch
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
