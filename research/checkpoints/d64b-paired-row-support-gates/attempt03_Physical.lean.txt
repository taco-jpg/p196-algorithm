import P196.N228PairedRowSupport.Support
import P196.N228ClosingPrefix.Core
import P196.N76LiteralBridge.PeriodicAdapter

/-! Same accepted closing words, both physical borders, all actual exits. -/
namespace N228PairedRowSupport
open N228OddRowSupport
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

def StripWitness (P Z : List Nat) (l h p a b c z : Nat) : Prop :=
  ∃ cells : List Cell, ∃ last : Nat,
    cells.map Cell.q=P ∧ cells.map Cell.middle=Z ∧
    cells.map Cell.target=NeutralRunInverse.aligned Z a b ∧
    (∀ r∈cells,r∈pairedRows) ∧
    RowPath leftState rightState (singletonLayers cells)
      (stateCode l (exitCarry P.reverse h) a (exitCarry Z.reverse b) p)
      (stateCode (exitCarry P l) h (exitCarry Z a) b last) ∧
    c+last=z ∧ last<10

theorem actual_strip (P Z : List Nat) (l h p a b c z : Nat)
    (hP : bounded P) (hZ : bounded Z)
    (hl : l<2) (hh : h<2) (hp : p<10) (ha : a<2) (hb : b<2)
    (hw : window P l h [c] [p] []=Z++[z]) :
    StripWitness P Z l h p a b c z := by
  induction P generalizing Z l p a with
  | nil =>
    have hn := congrArg List.length hw
    have hzlen : Z.length=0 := by
      simp [window,digits] at hn
      omega
    have hz : Z=[] := List.length_eq_zero.mp hzlen
    subst Z
    have hend : c+p=z := by simpa [window,digits] using hw
    refine ⟨[],p,rfl,rfl,rfl,?_,rfl,hend,hp⟩
    intro r hr
    simp at hr
  | cons q P ih =>
    have hn := congrArg List.length hw
    have hlen : (q::P).length=Z.length := by
      simp [window,List.length_zipWith,digits_length,Nat.add_comm] at hn
      omega
    cases Z with
    | nil => simp at hlen
    | cons r Z =>
      have hq : q<19 := by have hq := hP q (by simp); omega
      have hr : r<19 := by have hr := hZ r (by simp); omega
      have hPt : bounded P := fun x hx => hP x (by simp [hx])
      have hZt : bounded Z := fun x hx => hZ x (by simp [hx])
      have hg : exitCarry P.reverse h<2 := by
        have he := exit_bound P.reverse h (by omega)
          (by intro x hx; exact hPt x (List.mem_reverse.mp hx))
        omega
      have hj : exitCarry Z.reverse b<2 := by
        have he := exit_bound Z.reverse b (by omega)
          (by intro x hx; exact hZt x (List.mem_reverse.mp hx))
        omega
      have hl' : (q+l)/10<2 := by omega
      have ha' : (r+a)/10<2 := by omega
      have hp' : (q+exitCarry P.reverse h)%10<10 := Nat.mod_lt _ (by decide)
      rw [NeutralEvenBarrier.window_cons] at hw
      simp only [List.cons_append,List.cons.injEq] at hw
      have hw' := hw.2
      have hrec : StripWitness P Z ((q+l)/10) h
          ((q+exitCarry P.reverse h)%10) ((r+a)/10) b c z := by
        apply ih <;> assumption
      obtain ⟨cells,last,hmP,hmZ,hmU,hrows,hpath,hend,hlast⟩ := hrec
      let cell := makeCell q l (exitCarry P.reverse h) p a (exitCarry Z.reverse b)
      have hcell : cell∈pairedRows :=
        (mem_pairedRows_iff_original cell).mpr
          (makeCell_original q l (exitCarry P.reverse h) p a
            (exitCarry Z.reverse b) hq hl hg hp ha hj)
      refine ⟨cell::cells,last,?_,?_,?_,?_,?_,hend,hlast⟩
      · simp only [List.map_cons,cell,makeCell,hmP]
      · simp only [List.map_cons,cell,makeCell,hmZ,hw.1]
      · simp only [List.map_cons,cell,makeCell,hmU,hw.1,aligned_cons]
      · intro v hv
        rcases List.mem_cons.mp hv with he|he
        · subst v
          exact hcell
        · exact hrows v he
      · refine ⟨cell,by simp,?_,?_⟩
        · simp only [leftState,cell,makeCell,high_cons,hw.1]
        · simpa only [rightState,cell,makeCell,hw.1,exitCarry] using hpath

def closingStarts : List Nat :=
  [stateCode 0 0 1 0 5,stateCode 0 1 1 0 6]
def closingEnds : List Nat :=
  [stateCode 0 1 0 0 2,stateCode 0 1 1 0 2,
   stateCode 1 1 0 0 1,stateCode 1 1 1 0 1]

private theorem accept74_window (P Z : List Nat) (h : Accept closingEven P Z) :
    window P 0 1 [exitCarry P 0] [5+exitCarry P.reverse 1] []=Z++[2] := by
  have hb := exit_bound P 0 (by decide) h.1
  have hg := exit_bound P.reverse 1 (by decide)
    (by intro x hx; exact h.1 x (List.mem_reverse.mp hx))
  have hl : exitCarry P 0=0 ∨ exitCarry P 0=1 := by omega
  have hh : exitCarry P.reverse 1=0 ∨ exitCarry P.reverse 1=1 := by omega
  have hw := h.2.2.1
  rcases hl with hl|hl <;> rcases hh with hh|hh <;>
    simpa [frameWindow,closingEven,hl,hh] using hw

def ClosingWitness (P Z R : List Nat) : Prop :=
  ∃ cells : List Cell, ∃ s t : Nat,
    cells.map Cell.q=P ∧ cells.map Cell.middle=Z ∧
    cells.map Cell.target++[4+stateLow2 t]=13::R ∧
    (∀ c∈cells,c∈pairedRows) ∧
    s∈closingStarts ∧ t∈closingEnds ∧
    RowPath leftState rightState (singletonLayers cells) s t

/-- Both full acceptance tests yield one shared path. -/
theorem closing_pair_witness (P Z R : List Nat)
    (h74 : Accept closingEven P Z) (h75 : Accept closingOdd Z R) :
    ClosingWitness P Z R := by
  have hw := accept74_window P Z h74
  obtain ⟨bZ,hhigh,hodd⟩ := (accept75 Z R).mp h75
  have hg := exit_bound P.reverse 1 (by decide)
    (by intro x hx; exact h74.1 x (List.mem_reverse.mp hx))
  have hl := exit_bound P 0 (by decide) h74.1
  have ha := exit_bound Z 1 (by decide) bZ
  obtain ⟨cells,last,hmP,hmZ,hmU,hrows,hpath,hend,hlast⟩ :=
    actual_strip P Z 0 1 (5+exitCarry P.reverse 1) 1 0 (exitCarry P 0) 2
      h74.1 bZ (by decide) (by decide) (by omega) (by decide) (by decide) hw
  have hraw : NeutralRunInverse.aligned Z 1 0++[4+exitCarry Z 1]=13::R := by
    simpa only [odd_window,List.zipWith_cons_cons,List.zipWith_nil_left,
      Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hodd
  have hstart : stateCode 0 (exitCarry P.reverse 1) 1 (exitCarry Z.reverse 0)
      (5+exitCarry P.reverse 1)∈closingStarts := by
    have he : exitCarry P.reverse 1=0 ∨ exitCarry P.reverse 1=1 := by omega
    rcases he with he|he <;> simp [closingStarts,he,hhigh]
  have hfinish : stateCode (exitCarry P 0) 1 (exitCarry Z 1) 0 last∈closingEnds := by
    have he : exitCarry P 0=0 ∨ exitCarry P 0=1 := by omega
    have hf : exitCarry Z 1=0 ∨ exitCarry Z 1=1 := by omega
    rcases he with he|he <;> rcases hf with hf|hf
    all_goals have hp : last=2-exitCarry P 0 := by omega
    all_goals simp [closingEnds,he,hf,hp]
  have hdecode : stateLow2 (stateCode (exitCarry P 0) 1 (exitCarry Z 1) 0 last)=
      exitCarry Z 1 :=
    stateLow2_code _ _ _ _ _ (by omega) (by decide) (by omega) (by decide)
  exact ⟨cells,_,_,hmP,hmZ,by simpa only [hmU,hdecode] using hraw,
    hrows,hstart,hfinish,hpath⟩

/-- The three roots use their actual separate incoming edge pairs. -/
theorem first228_closing_pair_witness (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) :
    let s := (76*k.val+226)%228
    ClosingWitness (Q s) (Q (s+1)) (Q (76*k.val)) := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have h74 : Accept closingEven (Q s) (Q (s+1)) := by
    simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept closingOdd (Q (s+1)) (Q (76*k.val)) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz] using he1
  exact closing_pair_witness (Q s) (Q (s+1)) (Q (76*k.val)) h74 h75

#print axioms actual_strip
#print axioms closing_pair_witness
#print axioms first228_closing_pair_witness
end N228PairedRowSupport
