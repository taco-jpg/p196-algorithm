import H3SynchronizedPump
import HCParityUnaryObstruction
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J K : Nat} {A : Type}

/-- A repeated state at two exponents propagates through every later
    identical suffix length, without assumptions on the action. -/
theorem repeat_run_tail_period (G : DFA K) (s : Fin K) (q a p : Nat)
    (he : G.run s (List.replicate (a+p) q)=G.run s (List.replicate a q))
    (n : Nat) (hn : a≤n) :
    G.run s (List.replicate (n+p) q)=G.run s (List.replicate n q) := by
  calc
    G.run s (List.replicate (n+p) q) =
        G.run s (List.replicate ((a+p)+(n-a)) q) := by
          rw [show n+p=(a+p)+(n-a) by omega]
    _ = G.run s (List.replicate (a+(n-a)) q) := by
      rw [repeat_add_exact q (a+p) (n-a),repeat_add_exact q a (n-a),
        DFA.run_append,DFA.run_append,he]
    _ = G.run s (List.replicate n q) := by rw [show a+(n-a)=n by omega]

abbrev UnitActionSignature (K : Nat) := Fin 2 × Fin K × Fin K

def familyActionSignature (G : DFA K) (u v : Word) : UnitActionSignature K :=
  (parityOf u.pairs.length,G.run G.start u.pairs,G.run G.start v.pairs)

def unitActionSignature (G : DFA K) (x y : FinalCell HCStates)
    (xs zs ys ws : List Nat) (q o n : Nat) : UnitActionSignature K :=
  familyActionSignature G (unitPumpWord xs zs q n x.2) (unitPumpWord ys ws o n y.2)

/-- Full signature, not just one selected phase, is eventually periodic
    with a single positive even period for both synchronized streams.
    Applies to arbitrary finite DFA observers. -/
theorem unit_action_signature_periodic (G : DFA K) (x y : FinalCell HCStates)
    (xs zs ys ws : List Nat) (q o : Nat) :
    ∃ a p : Nat, 0<p ∧ p%2=0 ∧ ∀ n, a≤n →
      unitActionSignature G x y xs zs ys ws q o (n+p) =
        unitActionSignature G x y xs zs ys ws q o n := by
  obtain ⟨a,p,hp,hpe,_,he⟩ := synchronized_unit_repeat_period G
    (G.run G.start xs) (G.run G.start ys) q o 0
  have hpair := he 1
  simp only [Nat.mul_one] at hpair
  refine ⟨a,p,hp,hpe,?_⟩
  intro n hn
  have hs := repeat_run_tail_period G (G.run G.start xs) q a p hpair.1 n hn
  have ht := repeat_run_tail_period G (G.run G.start ys) o a p hpair.2 n hn
  apply Prod.ext
  · apply Fin.ext
    change ((xs++List.replicate (n+p) q)++zs).length%2 =
      ((xs++List.replicate n q)++zs).length%2
    simp only [List.length_append,List.length_replicate]
    omega
  · apply Prod.ext
    · change G.run G.start ((xs++List.replicate (n+p) q)++zs) =
        G.run G.start ((xs++List.replicate n q)++zs)
      simp only [DFA.run_append]
      rw [hs]
    · change G.run G.start ((ys++List.replicate (n+p) o)++ws) =
        G.run G.start ((ys++List.replicate n o)++ws)
      simp only [DFA.run_append]
      rw [ht]

/-- Exact finite-window characterization of cofinal values of any
    eventual periodic sequence. Every recurring value, not just some
    existential phase, appears in one complete verified periodic window. -/
theorem periodic_cofinal_window_iff (f : Nat → A) (a p : Nat) (hp : 0<p)
    (hper : ∀ n, a≤n → f (n+p)=f n) (v : A) :
    (∀ B, ∃ n, B≤n ∧ f n=v) ↔ ∃ j : Nat, j<p ∧ f (a+j)=v := by
  constructor
  · intro hc
    obtain ⟨n,hn,hv⟩ := hc a
    let d := n-a
    let j := d%p
    have hj : j<p := Nat.mod_lt _ hp
    have he : n=a+j+p*(d/p) := by
      have hm := Nat.mod_add_div d p
      dsimp [j,d] at *
      omega
    refine ⟨j,hj,?_⟩
    have h := eventual_period_multiple f a p (a+j) hper (by omega) (d/p)
    rw [←he] at h
    exact h.symm.trans hv
  · rintro ⟨j,hj,hv⟩ B
    refine ⟨a+j+p*B,?_,?_⟩
    · have hpB : B≤p*B := by simpa using Nat.mul_le_mul_right B (show 1≤p by omega)
      omega
    · rw [eventual_period_multiple f a p (a+j) hper (by omega) B,hv]

/-- Two eventual periodic signatures have a jointly cofinal observation
    overlap (same source parity/state, possibly different target states)
    exactly when their two finite period windows intersect in these fields. -/
theorem periodic_signature_overlap_iff (f h : Nat → UnitActionSignature K)
    (a p b d : Nat) (hp : 0<p) (hd : 0<d)
    (hf : ∀ n, a≤n → f (n+p)=f n)
    (hh : ∀ n, b≤n → h (n+d)=h n)
    (r : Fin 2) (g s t : Fin K) :
    ((∀ B, ∃ n, B≤n ∧ f n=(r,g,s)) ∧
      (∀ B, ∃ n, B≤n ∧ h n=(r,g,t))) ↔
      ∃ i j : Nat, i<p ∧ j<d ∧ f (a+i)=(r,g,s) ∧ h (b+j)=(r,g,t) := by
  rw [periodic_cofinal_window_iff f a p hp hf,
    periodic_cofinal_window_iff h b d hd hh]
  constructor
  · rintro ⟨⟨i,hi,hfi⟩,⟨j,hj,hhj⟩⟩
    exact ⟨i,j,hi,hj,hfi,hhj⟩
  · rintro ⟨i,j,hi,hj,hfi,hhj⟩
    exact ⟨⟨i,hi,hfi⟩,⟨j,hj,hhj⟩⟩

/-- A cofinal signature of an actual original family with sufficiently
    growing source widths yields an original ActionTailEdge at every
    cutoff. No restriction on observer or specific pump shape. -/
theorem cofinal_family_signature_edge (G : DFA K) (U V : Nat → Word)
    (x y : FinalCell HCStates) (hf : H3RFamily U V x y)
    (hlen : ∀ n, n≤(U n).pairs.length)
    (r : Fin 2) (g g' : Fin K)
    (hcof : ∀ B, ∃ n, B≤n ∧ familyActionSignature G (U n) (V n)=(r,g,g')) :
    ∀ B, ActionTailEdge G B (x,r,g) (y,cellParity r x.2 y.2,g') := by
  intro B
  obtain ⟨n,hn,hv⟩ := hcof B
  obtain ⟨hl,huq,huc,hvq,hvc⟩ := hf n
  have hu := Nat.le_trans hn (hlen n)
  have hvlen := Nat.le_trans hu (link_pairs_mono hl)
  have hur : (U n).pairs.length%2=r.val := congrArg Fin.val (congrArg Prod.fst hv)
  have hug : G.run G.start (U n).pairs=g := congrArg (fun a => a.2.1) hv
  have hvg : G.run G.start (V n).pairs=g' := congrArg (fun a => a.2.2) hv
  have hvr := link_mod_delta hl 2 r.val hur
  rw [huc,hvc] at hvr
  exact ⟨U n,V n,hl,hu,hvlen,huq,huc,hvq,hvc,hur,hvr,hug,hvg⟩

/-- The exact finite-window criterion provides a complete cofinal
    signature edge of that original family, at a specified phase
    from the checked periodic window. -/
theorem unit_pump_window_edge (G : DFA K) (x y : FinalCell HCStates)
    (xs zs ys ws : List Nat) (q o a p : Nat) (hp : 0<p)
    (hf : H3RFamily (fun n => unitPumpWord xs zs q n x.2)
      (fun n => unitPumpWord ys ws o n y.2) x y)
    (hper : ∀ n, a≤n → unitActionSignature G x y xs zs ys ws q o (n+p)=
      unitActionSignature G x y xs zs ys ws q o n)
    (r : Fin 2) (g g' : Fin K)
    (hw : ∃ j, j<p ∧ unitActionSignature G x y xs zs ys ws q o (a+j)=(r,g,g')) :
    ∀ B, ActionTailEdge G B (x,r,g) (y,cellParity r x.2 y.2,g') := by
  have hlen : ∀ n, n≤(unitPumpWord xs zs q n x.2).pairs.length := by
    intro n
    change n≤((xs++List.replicate n q)++zs).length
    simp only [List.length_append,List.length_replicate]
    omega
  exact cofinal_family_signature_edge G _ _ x y hf hlen r g g'
    ((periodic_cofinal_window_iff (unitActionSignature G x y xs zs ys ws q o) a p hp hper _).2 hw)

/-- Rigorous intersection contradiction for two actual physical
    families at the SAME source full-HC cell. An accepted first-family
    source at/above B with common parity and observer state conflicts
    with a second family's exact cofinal signature leading into an
    actually pointwise rejected target. Merely distinct allowed labels
    or different targets would not suffice. -/
theorem physical_family_signature_collision (G : DFA K) (M : DFA J)
    (B : Nat) (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩)
    (hobs : TailActionRefines G M B)
    (U V U' V' : Nat → Word) (x y z : FinalCell HCStates)
    (hf : H3RFamily U V x y) (hf' : H3RFamily U' V' x z)
    (hlen' : ∀ n, n≤(U' n).pairs.length)
    (a p : Nat) (hp : 0<p)
    (hper : ∀ n, a≤n → familyActionSignature G (U' (n+p)) (V' (n+p))=
      familyActionSignature G (U' n) (V' n))
    (r : Fin 2) (g s t : Fin K)
    (hw : ∃ j, j<p ∧ familyActionSignature G (U' (a+j)) (V' (a+j))=(r,g,t))
    (hbad : ActionFiberRejected G M B z (cellParity r x.2 z.2) t)
    (hacc : ∃ n, B≤(U n).pairs.length ∧ familyActionSignature G (U n) (V n)=(r,g,s) ∧ M.accepts (U n)) :
    False := by
  have hcof := (periodic_cofinal_window_iff (fun n => familyActionSignature G (U' n) (V' n)) a p hp hper (r,g,t)).2 hw
  have he := cofinal_family_signature_edge G U' V' x z hf' hlen' r g t hcof B
  have hbadSource := action_reject_back_link G M B hc hs hobs _ _ _ _ _ _ hbad he
  obtain ⟨n,hn,ho,ha⟩ := hacc
  obtain ⟨_,hq,huc,_,_⟩ := hf n
  have hur : (U n).pairs.length%2=r.val := congrArg Fin.val (congrArg Prod.fst ho)
  have hug : G.run G.start (U n).pairs=g := congrArg (fun a => a.2.1) ho
  exact hbadSource (U n) hn hq huc hur hug ha

#print axioms repeat_run_tail_period
#print axioms UnitActionSignature
#print axioms familyActionSignature
#print axioms unitActionSignature
#print axioms unit_action_signature_periodic
#print axioms periodic_cofinal_window_iff
#print axioms periodic_signature_overlap_iff
#print axioms cofinal_family_signature_edge
#print axioms unit_pump_window_edge
#print axioms physical_family_signature_collision
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
