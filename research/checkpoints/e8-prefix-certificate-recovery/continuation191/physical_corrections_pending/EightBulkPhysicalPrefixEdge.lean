import P196.NeutralNineCap.EightBulkObservedPhysicalTransition
import P196.NeutralNineCap.EightBulkPhysicalCollarClock

/-! A constructive physical-to-E8 prefix edge.
The original E8 normalization may replace its first emitted coefficient
by a synthetic boundary value. The remaining fourteen coefficients
come from the SAME actual physical step. Both literal collars and
their prescribed temporal crop are explicit hypotheses. -/
namespace NeutralNineCap.EightBulkPhysicalPrefixEdge

open DecimalDigits FoldedDecimal
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier
open N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixLift
open NeutralNineCap.EightBulkGapCollarCandidates
open NeutralNineCap.EightBulkObservedPhysicalTransition
open NeutralNineCap.EightBulkPhysicalCollarClock

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingPhysicalEdgePorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))
macro "existingPhysicalEdgeTileLowIn" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.tileLowIn))
macro "existingPhysicalEdgeFirstOut" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhysicalCollarClock
    `NeutralNineCap.EightBulkPhysicalCollarClock.firstOut))
macro "existingPhysicalEdgeThreeOutputs" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhysicalCollarClock
    `NeutralNineCap.EightBulkPhysicalCollarClock.actual_three_outputs))
macro "existingPhysicalEdgeInterior" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkObservedPhysicalTransition
    `NeutralNineCap.EightBulkObservedPhysicalTransition.actual_next_interior))

/-- A finite actual coefficient interval, in increasing physical order. -/
def cells (f : Nat→Nat) (s : Nat) : Nat→List Nat
  | 0 => []
  | n+1 => f s::cells f (s+1) n

def candidateTail (x y : Nat) (gap : List Nat)
    (c : Fin (gap.length+1)) : List Nat :=
  cells (gapCell x y gap) (c.val+8) 7

private theorem cells_length (f : Nat→Nat) (s n : Nat) :
    (cells f s n).length=n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [cells,List.length_cons,ih]

private theorem cells_congr (f g : Nat→Nat) (s t n : Nat)
    (h : ∀ i,i<n→f (s+i)=g (t+i)) :
    cells f s n=cells g t n := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    have hh : f s=g t := by simpa only [Nat.add_zero] using h 0 (by omega)
    have ht : ∀ i,i<n→f (s+1+i)=g (t+1+i) := by
      intro i hi
      have hs : s+1+i=s+(i+1) := by omega
      have ht : t+1+i=t+(i+1) := by omega
      rw [hs,ht]
      exact h (i+1) (by omega)
    change f s::cells f (s+1) n=g t::cells g (t+1) n
    rw [hh,ih (s+1) (t+1) ht]

private theorem cells_of_list (f : Nat→Nat) (s : Nat) (A : List Nat)
    (h : ∀ i,i<A.length→f (s+i)=A.getD i 0) :
    cells f s A.length=A := by
  induction A generalizing s with
  | nil => rfl
  | cons a A ih =>
    have hh : f s=a := by simpa only [Nat.add_zero] using h 0 (by simp)
    have ht : ∀ i,i<A.length→f (s+1+i)=A.getD i 0 := by
      intro i hi
      have he : s+1+i=s+(i+1) := by omega
      rw [he]
      exact h (i+1) (by simp only [List.length_cons];omega)
    change f s::cells f (s+1) A.length=a::A
    rw [hh,ih (s+1) ht]

private theorem cells_add (f : Nat→Nat) (s m n : Nat) :
    cells f s (m+n)=cells f s m++cells f (s+m) n := by
  induction m generalizing s with
  | zero => simp only [Nat.zero_add,cells,List.nil_append,Nat.add_zero]
  | succ m ih =>
    have he : s+1+m=s+(m+1) := by omega
    simp only [Nat.succ_add,cells,List.cons_append,ih,he]

private theorem cells_take (f : Nat→Nat) (s m n : Nat) :
    (cells f s (m+n)).take m=cells f s m := by
  rw [cells_add]
  rw [List.take_append_of_le_length (by simpa only [cells_length] using (Nat.le_refl m))]
  exact List.take_of_length_le (by simpa only [cells_length] using (Nat.le_refl m))

private theorem cells_zip (f g : Nat→Nat) (s n : Nat) :
    List.zipWith (·+·) (cells f s n) (cells g s n)=
      cells (fun i=>f i+g i) s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (f s+g s)::List.zipWith (·+·) (cells f (s+1) n)
      (cells g (s+1) n)=(f s+g s)::cells (fun i=>f i+g i) (s+1) n
    rw [ih]

private theorem cells_zip_previous (f g : Nat→Nat) (s n : Nat) :
    List.zipWith (·+·) (cells f (s+1) n) (cells g s (n+1))=
      cells (fun i=>f (i+1)+g i) s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (f (s+1)+g s)::
      List.zipWith (·+·) (cells f (s+1+1) n) (cells g (s+1) (n+1))=
      (f (s+1)+g s)::cells (fun i=>f (i+1)+g i) (s+1) n
    rw [ih]

private theorem digits_cells (q : Nat→Nat) (s n : Nat) :
    digits (cells q s n) (carry q s)=cells (output q) s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change output q s::digits (cells q (s+1) n) (carry q (s+1))=
      output q s::cells (output q) (s+1) n
    rw [ih]

private theorem reverse_cells (f H : Nat→Nat) (s n : Nat)
    (h : ∀ i,s≤i→i<s+n→H i=(f i+H (i+1))/10) :
    exitCarry (cells f s n).reverse (H (s+n))=H s ∧
    (digits (cells f s n).reverse (H (s+n))).reverse=
      cells (fun i=>(f i+H (i+1))%10) s n := by
  induction n generalizing s with
  | zero =>
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    have he : s+(n+1)=s+1+n := by omega
    have ht := ih (s+1) (by intro i hi hj;exact h i (by omega) (by omega))
    have hs := h s (by omega) (by omega)
    rw [he]
    constructor
    · simp only [cells,List.reverse_cons,exit_append,ht.1,exitCarry]
      exact hs.symm
    · simp only [cells,List.reverse_cons,digits_append,List.reverse_append,
        ht.1,ht.2,digits,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append]

private def reverseOutput (q : Nat→Nat) (L i : Nat) : Nat :=
  (q i+carry q (L-(i+1)))%10

private theorem actual_reverse_cells (L : Nat) (q : Nat→Nat)
    (hAd : Admissible L q) (s n : Nat) (hfit : s+n≤L) :
    exitCarry (cells q s n).reverse (carry q (L-(s+n)))=carry q (L-s) ∧
    (digits (cells q s n).reverse (carry q (L-(s+n)))).reverse=
      cells (reverseOutput q L) s n := by
  apply reverse_cells q (fun i=>carry q (L-i)) s n
  intro i hi hj
  have hidx : L-i=(L-(i+1))+1 := by omega
  have hs := hAd.2.2.2.1 i (by omega)
  have he : L-1-i=L-(i+1) := by omega
  rw [he] at hs
  rw [hidx]
  change (q (L-(i+1))+carry q (L-(i+1)))/10=
    (q i+carry q (L-(i+1)))/10
  rw [←hs]

/-- New initial-scan interface. This is not the already established
opposite-clock or E8 port table: the correctly placed first target
coefficient forces equality only of the two outgoing low carries.
It does not force equality of the incoming low ports themselves. -/
private theorem outgoing_low_table :
    ∀ p : Fin 2, ∀ r : Fin 8, ∀ m : Fin 2,
      ∀ lo : Fin 2, ∀ hi : Fin 2,
      let A := collar p.val r.val
      let Z := collar (1-p.val) ((r.val+m.val)%8)
      existingPhysicalEdgeFirstOut (A.getD 0 0) (A.getD 1 0)
        (A.getD 2 0) lo.val hi.val (1-p.val)=Z.getD (1-m.val) 0 →
      (A.getD 0 0+lo.val)/10=
        (A.getD 0 0+existingPhysicalEdgeTileLowIn p.val r.val)/10 := by
  decide +kernel

private theorem actual_initial_scan (L : Nat) (q : Nat→Nat)
    (j : Nat) (t : Fin 304) (hAd : Admissible L q) (hj : j+2<L)
    (hsource : ∀ i,i<3→q (j+i)=(word t.val).getD i 0)
    (htarget1 : nextColumns q L (j+1)=
      (word (next t.val)).getD (1-(rightFrameAt t.val).targetLeft.length) 0)
    (htarget2 : nextColumns q L (j+2)=
      (word (next t.val)).getD (2-(rightFrameAt t.val).targetLeft.length) 0) :
    carry q (j+1)=(q j+lowIn t.val)/10 := by
  have hs := existingPhysicalObservedSchedule t
  have hm : (rightFrameAt t.val).targetLeft.length<2 := by
    simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
      using hs.2.2.2
  let p : Fin 2 := ⟨phase t.val%2,Nat.mod_lt _ (by decide)⟩
  let r : Fin 8 := ⟨shift t.val,Nat.mod_lt _ (by decide)⟩
  let m : Fin 2 := ⟨(rightFrameAt t.val).targetLeft.length,hm⟩
  let lo : Fin 2 := ⟨carry q j,by
    have hb := carry_bounded q L hAd.2.2.1 j (by omega);omega⟩
  let hi : Fin 2 := ⟨carry q (L-(j+3)),by
    have hb := carry_bounded q L hAd.2.2.1 (L-(j+3)) (by omega);omega⟩
  have hclock := actual_e8_frame_clock L q j t hAd hj hsource htarget1 htarget2
  have hg : carry q L=1-p.val := by
    calc
      carry q L=(rightFrameAt t.val).highLeft0.length := hclock
      _=1-p.val := by
        simpa only [p,rightFrameAt,PeriodicCapGluing.rightFrame,
          List.length_replicate] using hs.2.2.1
  have hnext : word (next t.val)=collar (1-p.val) ((r.val+m.val)%8) := by
    simpa only [collar,p,r,m,rightFrameAt,PeriodicCapGluing.rightFrame,
      List.length_replicate] using existingPhysicalCollarNextWord t
  have hs0 : q j=(collar p.val r.val).getD 0 0 := by
    simpa only [Nat.add_zero,collar,p,r,word] using hsource 0 (by decide)
  have hs1 : q (j+1)=(collar p.val r.val).getD 1 0 := by
    simpa only [collar,p,r,word] using hsource 1 (by decide)
  have hs2 : q (j+2)=(collar p.val r.val).getD 2 0 := by
    simpa only [collar,p,r,word] using hsource 2 (by decide)
  have hout := (existingPhysicalEdgeThreeOutputs L q j hAd hj).1
  rw [hs0,hs1,hs2,hg] at hout
  have hmatch :
      existingPhysicalEdgeFirstOut ((collar p.val r.val).getD 0 0)
        ((collar p.val r.val).getD 1 0) ((collar p.val r.val).getD 2 0)
        lo.val hi.val (1-p.val)=
        (collar (1-p.val) ((r.val+m.val)%8)).getD (1-m.val) 0 := by
    simpa only [lo,hi,hnext,m] using hout.symm.trans htarget1
  have hlow := outgoing_low_table p r m lo hi hmatch
  have hli : existingPhysicalEdgeTileLowIn p.val r.val=lowIn t.val := rfl
  change (q j+carry q j)/10=(q j+lowIn t.val)/10
  rw [hs0]
  simpa only [lo,hli] using hlow

private theorem actual_normalized_prefix (L : Nat) (q : Nat→Nat)
    (j : Nat) (t : Fin 304) (hAd : Admissible L q)
    (hpos : 0<j) (hfit : j+15≤L)
    (hsource : ∀ i,i<8→q (j+i)=(word t.val).getD i 0)
    (hscan : carry q (j+1)=(q j+lowIn t.val)/10)
    (hclock : carry q L=(rightFrameAt t.val).highLeft0.length) :
    prefixFrame (rightFrameAt t.val) (cells q j 15)
        (carry q (L-(j+15)))=
      (if (rightFrameAt t.val).targetLeft.length=0
       then vFirst t.val else vPrev t.val)::
        cells (nextColumns q L) (j+1) 14 := by
  have hlen := (existingPhysicalEdgePorts t.val).1
  have hw8 : cells q j 8=word t.val := by
    have he := cells_of_list q j (word t.val) (by
      intro i hi;exact hsource i (by omega))
    simpa only [hlen] using he
  have hloB : (q j+lowIn t.val)%10=lowB t.val := by
    unfold lowB lowWord
    rw [←hw8]
    rfl
  have hhi8 := (actual_reverse_cells L q hAd j 8 (by omega)).2
  rw [hw8] at hhi8
  let b8 : Fin 2 := ⟨carry q (L-(j+8)),by
    have hb := carry_bounded q L hAd.2.2.1 (L-(j+8)) (by omega);omega⟩
  have hhead := ((existingPhysicalEdgePorts t.val).2.2.2.2.1 b8).2.2
  change (digits (word t.val).reverse (carry q (L-(j+8)))).reverse=
    highB t.val::((digits (word t.val).reverse (carry q (L-(j+8)))).reverse).tail
    at hhead
  rw [hhi8] at hhead
  have hhiB : reverseOutput q L j=highB t.val :=
    congrArg (fun A : List Nat=>A.headD 0) hhead
  have hlo :
      digits (cells q j 15) (lowIn t.val)=
        lowB t.val::cells (output q) (j+1) 14 := by
    change (q j+lowIn t.val)%10::
      digits (cells q (j+1) 14) ((q j+lowIn t.val)/10)=_
    rw [hloB,←hscan,digits_cells]
  have hhi := (actual_reverse_cells L q hAd j 15 hfit).2
  have hframe :
      prefixFrame (rightFrameAt t.val) (cells q j 15)
          (carry q (L-(j+15)))=
        List.zipWith (·+·) (digits (cells q j 15) (lowIn t.val))
          (List.replicate (tableFrame (t.val%76)).highLeft0.length (highA t.val)++
            (digits (cells q j 15).reverse (carry q (L-(j+15)))).reverse) := by
    simp only [prefixFrame,rightFrameAt,PeriodicCapGluing.rightFrame,ite_self]
  have hglen : (tableFrame (t.val%76)).highLeft0.length=carry q L := by
    simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
      using hclock.symm
  have hboundary :
      lowB t.val+(if carry q L=0 then highB t.val else highA t.val)=
        (if (rightFrameAt t.val).targetLeft.length=0
         then vFirst t.val else vPrev t.val) := by
    simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate,
      hglen] using original_boundary_coefficient t
  rw [hframe,hlo,hhi,hglen]
  have hb := carry_bounded q L hAd.2.2.1 L (by omega)
  have hcases : carry q L=0 ∨ carry q L=1 := by omega
  rcases hcases with hg0|hg1
  · rw [hg0]
    change (lowB t.val+reverseOutput q L j)::
      List.zipWith (·+·) (cells (output q) (j+1) 14)
        (cells (reverseOutput q L) (j+1) 14)=_
    rw [hhiB,cells_zip]
    have hh :
        lowB t.val+highB t.val=
          (if (rightFrameAt t.val).targetLeft.length=0
           then vFirst t.val else vPrev t.val) := by
      simpa only [hg0,ite_true] using hboundary
    rw [hh]
    congr 1
    apply cells_congr
    intro i hi
    have he := existingPhysicalEdgeInterior L q hAd (j+1+i) (by omega) (by omega)
    simpa only [output,reverseOutput,hg0,ite_true] using he.symm
  · rw [hg1]
    change (lowB t.val+highA t.val)::
      List.zipWith (·+·) (cells (output q) (j+1) 14)
        (cells (reverseOutput q L) j 15)=_
    rw [cells_zip_previous]
    have hh :
        lowB t.val+highA t.val=
          (if (rightFrameAt t.val).targetLeft.length=0
           then vFirst t.val else vPrev t.val) := by
      simpa only [hg1,Nat.one_ne_zero,ite_false] using hboundary
    rw [hh]
    congr 1
    apply cells_congr
    intro i hi
    have he := existingPhysicalEdgeInterior L q hAd (j+1+i) (by omega) (by omega)
    have hp : j+1+i-1=j+i := by omega
    have hs : j+i+1=j+1+i := by omega
    rw [hp] at he
    simpa only [output,reverseOutput,hs,hg1,Nat.one_ne_zero,ite_false] using he.symm

private theorem actual_target_prefix (L : Nat) (q : Nat→Nat)
    (j : Nat) (t : Fin 304)
    (htarget : ∀ i,i<8→
      nextColumns q L (j+(rightFrameAt t.val).targetLeft.length+i)=
        (word (next t.val)).getD i 0) :
    ((rightFrameAt t.val).targetLeft++
      cells (nextColumns q L) (j+(rightFrameAt t.val).targetLeft.length) 15).take 15=
      (if (rightFrameAt t.val).targetLeft.length=0
       then vFirst t.val else vPrev t.val)::
        cells (nextColumns q L) (j+1) 14 := by
  have hs := existingPhysicalObservedSchedule t
  have hc : (rightFrameAt t.val).targetLeft.length<2 := by
    simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
      using hs.2.2.2
  have hrep : (rightFrameAt t.val).targetLeft=
      List.replicate (rightFrameAt t.val).targetLeft.length (vPrev t.val) := by
    simp only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
  have hh :
      nextColumns q L (j+(rightFrameAt t.val).targetLeft.length)=vFirst t.val := by
    have hhead : (word (next t.val)).getD 0 0=(word (next t.val)).headD 0 := by
      cases word (next t.val) <;> rfl
    simpa only [Nat.add_zero,vFirst,hhead] using htarget 0 (by decide)
  have hcases : (rightFrameAt t.val).targetLeft.length=0 ∨
      (rightFrameAt t.val).targetLeft.length=1 := by omega
  have hrepl :
      ((rightFrameAt t.val).targetLeft++
        cells (nextColumns q L) (j+(rightFrameAt t.val).targetLeft.length) 15).take 15=
      (List.replicate (rightFrameAt t.val).targetLeft.length (vPrev t.val)++
        cells (nextColumns q L) (j+(rightFrameAt t.val).targetLeft.length) 15).take 15 :=
    congrArg (fun A : List Nat=>(A++
      cells (nextColumns q L) (j+(rightFrameAt t.val).targetLeft.length) 15).take 15) hrep
  rw [hrepl]
  rcases hcases with hz|ho
  · rw [hz] at hh ⊢
    simp only [List.replicate_zero,List.nil_append,Nat.add_zero,ite_true] at hh ⊢
    have ht := cells_take (nextColumns q L) j 15 0
    simp only [Nat.add_zero] at ht
    rw [ht]
    change nextColumns q L j::cells (nextColumns q L) (j+1) 14=_
    rw [hh]
  · rw [ho]
    change vPrev t.val::(cells (nextColumns q L) (j+1) 15).take 14=
      vPrev t.val::cells (nextColumns q L) (j+1) 14
    exact congrArg (List.cons (vPrev t.val))
      (cells_take (nextColumns q L) (j+1) 14 1)

/-- Two actual E8 collars with their original crop induce the exact
E8 Step on the seven following cells. The reverse inlet is the
original carry of the SAME full row. No low-port equality or
synthetic first-cell equality is imposed on the physical row. -/
theorem actual_collar_prefix_step (L : Nat) (q : Nat→Nat)
    (j : Nat) (t : Fin 304) (hAd : Admissible L q)
    (hpos : 0<j) (hfit : j+15≤L)
    (hsource : ∀ i,i<8→q (j+i)=(word t.val).getD i 0)
    (htarget : ∀ i,i<8→
      nextColumns q L (j+(rightFrameAt t.val).targetLeft.length+i)=
        (word (next t.val)).getD i 0) :
    Step t (cells q (j+8) 7)
      (cells (nextColumns q L)
        (j+(rightFrameAt t.val).targetLeft.length+8) 7)
      (carry q (L-(j+15))) := by
  have hs := existingPhysicalObservedSchedule t
  have hc : (rightFrameAt t.val).targetLeft.length<2 := by
    simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
      using hs.2.2.2
  have hsrc : ∀ i,i<3→q (j+i)=(word t.val).getD i 0 := by
    intro i hi;exact hsource i (by omega)
  have ht1 :
      nextColumns q L (j+1)=
        (word (next t.val)).getD (1-(rightFrameAt t.val).targetLeft.length) 0 := by
    have he : j+1=j+(rightFrameAt t.val).targetLeft.length+
      (1-(rightFrameAt t.val).targetLeft.length) := by omega
    rw [he]
    exact htarget _ (by omega)
  have ht2 :
      nextColumns q L (j+2)=
        (word (next t.val)).getD (2-(rightFrameAt t.val).targetLeft.length) 0 := by
    have he : j+2=j+(rightFrameAt t.val).targetLeft.length+
      (2-(rightFrameAt t.val).targetLeft.length) := by omega
    rw [he]
    exact htarget _ (by omega)
  have hclock := actual_e8_frame_clock L q j t hAd (by omega) hsrc ht1 ht2
  have hscan := actual_initial_scan L q j t hAd (by omega) hsrc ht1 ht2
  have hnorm := actual_normalized_prefix L q j t hAd hpos hfit hsource hscan hclock
  have htar := actual_target_prefix L q j t htarget
  have hlen := (existingPhysicalEdgePorts t.val).1
  have hlen' := (existingPhysicalEdgePorts (next t.val)).1
  have hw : cells q j 8=word t.val := by
    have he := cells_of_list q j (word t.val) (by
      intro i hi;exact hsource i (by omega))
    simpa only [hlen] using he
  have hz :
      cells (nextColumns q L) (j+(rightFrameAt t.val).targetLeft.length) 8=
        word (next t.val) := by
    have he := cells_of_list (nextColumns q L)
      (j+(rightFrameAt t.val).targetLeft.length) (word (next t.val)) (by
        intro i hi;exact htarget i (by omega))
    simpa only [hlen'] using he
  have hW :
      cells q j 15=word t.val++cells q (j+8) 7 := by
    exact (cells_add q j 8 7).trans (congrArg
      (fun A=>A++cells q (j+8) 7) hw)
  have hZ :
      cells (nextColumns q L) (j+(rightFrameAt t.val).targetLeft.length) 15=
        word (next t.val)++
          cells (nextColumns q L) (j+(rightFrameAt t.val).targetLeft.length+8) 7 := by
    exact (cells_add (nextColumns q L)
      (j+(rightFrameAt t.val).targetLeft.length) 8 7).trans
        (congrArg (fun A=>A++cells (nextColumns q L)
          (j+(rightFrameAt t.val).targetLeft.length+8) 7) hz)
  unfold Step
  rw [cells_length]
  simp only [Nat.reduceAdd]
  rw [←hW,List.append_assoc,←hZ]
  exact hnorm.trans htar.symm

/-- The same edge is determined entirely by the finite candidate data.
The ninth source guard supplies its reverse inlet. Both source and
target candidates, and their actual temporal placement, remain
explicit; no existence claim about a Native625 family is added. -/
theorem observed_candidate_prefix_step
    (L : Nat) (q : Nat→Nat)
    (a m n x y : Nat) (gap : List Nat)
    (a' m' n' x' y' : Nat) (gap' : List Nat)
    (t : Fin 304)
    (c : Fin (gap.length+1)) (c' : Fin (gap'.length+1))
    (hAd : Admissible L q)
    (hm : 8≤m) (hn : 9≤n) (hfit : m≤a)
    (hend : a+gap.length+n≤L)
    (hx : x=6 ∨ x=12) (hy : y=6 ∨ y=12)
    (hleft : ∀ i,a-m≤i→i<a→q i=x)
    (hgap : ∀ i,i<gap.length→q (a+i)=gap.getD i 0)
    (hright : ∀ i,a+gap.length≤i→i<a+gap.length+n→q i=y)
    (hm' : 8≤m') (hn' : 8≤n') (hfit' : m'≤a')
    (hend' : a'+gap'.length+n'≤nextWidth q L)
    (hleft' : ∀ i,a'-m'≤i→i<a'→nextColumns q L i=x')
    (hgap' : ∀ i,i<gap'.length→nextColumns q L (a'+i)=gap'.getD i 0)
    (hright' : ∀ i,a'+gap'.length≤i→i<a'+gap'.length+n'→
      nextColumns q L i=y')
    (hsource : IsCandidate x y gap t.val c)
    (htarget : IsCandidate x' y' gap' (t.val+1) c')
    (hposition : a'-1+c'.val=
      a-1+c.val+(rightFrameAt t.val).targetLeft.length) :
    Step t (candidateTail x y gap c) (candidateTail x' y' gap' c')
      (observedHigh x y gap (c.val+15)) := by
  have hs := hsource.1
  have ht := htarget.1
  have hwclock : word (next t.val)=word (t.val+1) := by
    simpa only [Nat.mod_eq_of_lt t.isLt] using existingPrefixNextWordClock t.val
  have hsrc : ∀ i,i<8→
      q (a-1+c.val+i)=(word t.val).getD i 0 := by
    intro i hi
    have he := existingPhysicalObservedGapCell q a m n x y gap
      (by omega) (by omega) hfit hleft hgap hright (c.val+i) (by omega)
    have hidx : a-1+(c.val+i)=a-1+c.val+i := by omega
    rw [hidx] at he
    exact he.trans (hsource.2 ⟨i,hi⟩)
  have htar : ∀ i,i<8→
      nextColumns q L
        (a-1+c.val+(rightFrameAt t.val).targetLeft.length+i)=
        (word (next t.val)).getD i 0 := by
    intro i hi
    rw [←hposition,hwclock]
    have he := existingPhysicalObservedGapCell (nextColumns q L)
      a' m' n' x' y' gap' (by omega) hn' hfit'
      hleft' hgap' hright' (c'.val+i) (by omega)
    have hidx : a'-1+(c'.val+i)=a'-1+c'.val+i := by omega
    rw [hidx] at he
    exact he.trans (htarget.2 ⟨i,hi⟩)
  have edge := actual_collar_prefix_step L q (a-1+c.val) t hAd
    (by omega) (by omega) hsrc htar
  have hP : cells q (a-1+c.val+8) 7=candidateTail x y gap c := by
    unfold candidateTail
    apply cells_congr
    intro i hi
    have he := existingPhysicalObservedGapCell q a m n x y gap
      (by omega) (by omega) hfit hleft hgap hright (c.val+8+i) (by omega)
    have hidx : a-1+(c.val+8+i)=a-1+c.val+8+i := by omega
    simpa only [hidx] using he
  have hQ :
      cells (nextColumns q L)
        (a-1+c.val+(rightFrameAt t.val).targetLeft.length+8) 7=
        candidateTail x' y' gap' c' := by
    rw [←hposition]
    unfold candidateTail
    apply cells_congr
    intro i hi
    have he := existingPhysicalObservedGapCell (nextColumns q L)
      a' m' n' x' y' gap' (by omega) hn' hfit'
      hleft' hgap' hright' (c'.val+8+i) (by omega)
    have hidx : a'-1+(c'.val+8+i)=a'-1+c'.val+8+i := by omega
    simpa only [hidx] using he
  have hb := (actual_observed_buffer_carries L q a m n x y gap
    hAd hm hn hfit hend hx hy hleft hgap hright) (c.val+15) (by omega)
  have hidx : a-1+(c.val+15)=a-1+c.val+15 := by omega
  have hB : carry q (L-(a-1+c.val+15))=observedHigh x y gap (c.val+15) := by
    simpa only [hidx,observedHigh] using hb.2
  rw [hP,hQ,hB] at edge
  exact edge

#print axioms actual_collar_prefix_step
#print axioms observed_candidate_prefix_step

end NeutralNineCap.EightBulkPhysicalPrefixEdge
