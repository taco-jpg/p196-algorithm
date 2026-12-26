import P196.Boundaries.V3Junctions.RefillCompatibility.SourceMatch
import P196.Boundaries.V3Junctions.RefillSupply.Frames

/-! Exact phase-four/five V-frame transport for the source-derived late
cuts. These are specializations of the original cap normalizations and
band absorption, not a new carry mechanism or a source-return premise. -/
namespace V3RefillSupply.LateFrames
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre V3RefillSources
open V3RefillCompatibility.PostRefill V3RefillSupply.Frames
open V3RefillCompatibility.SourceMatch
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem even_append_one (t x : Nat) (P : List Nat)
    (ht : t%6=4) (hP : ∀ w ∈ P, w≤18) (hx : x=1 ∨ x=10) :
    capNext t ((P++[x])++[4,10,10])=capNext t (P++[x])++[5,5,2] := by
  have heven : t%2=0 := by omega
  have ho : ¬t%2=1 := by omega
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  let R := P++[x]
  let e := capIn t R
  let d := highCarry t R
  let g := x/10
  have he : e≤1 := by dsimp [e,capIn]; omega
  have hc : (norm 10 P e).2≤1 := norm_carry_le_one 10 (by decide) P e hP he
  have hlow : (norm 10 R e).2=g := by
    dsimp [R,g]
    rw [norm_append]
    simp only [norm_cons,norm_nil]
    rcases hx with rfl | rfl <;> omega
  have hhigh : highCarry t (R++[4,10,10])=d := by
    simp [highCarry,List.reverse_append,norm_append,norm_cons,hd,d]
  have hi : capIn t (R++[4,10,10])=e := by simp only [capIn,hhigh,e,d]
  have hn : norm 10 (R++[4,10,10]) e=((norm 10 R e).1++[4+g,0,1],1) := by
    rw [norm_append,hlow]
    rcases hx with rfl | rfl <;> simp [g,norm_cons]
  have hr : (norm 10 R.reverse 0).1.reverse=
      (norm 10 P.reverse g).1.reverse++[x%10] := by
    simp [R,List.reverse_append,norm_append,norm_cons,g]
  have hb : (norm 10 (R++[4,10,10]).reverse 0).1.reverse=
      (norm 10 P.reverse g).1.reverse++[x%10,5,1,0] := by
    simp [List.reverse_append,norm_append,norm_cons,hr]
  have hlen : (norm 10 R e).1.length=(9*(1-d)::(norm 10 P.reverse g).1.reverse).length := by
    simp [norm_length,R,Nat.add_comm]
  have hs : capNext t R=List.zipWith (·+·) (norm 10 R e).1
      (9*(1-d)::(norm 10 P.reverse g).1.reverse) := by
    simp [capNext,ho,R,List.reverse_append,capEven,hd,e,d,g]
  rw [even_cap_whole t _ heven,hi,hhigh,hn,hd,hb]
  change List.zipWith (·+·) ((norm 10 R e).1++[4+g,0,1])
    ((9*(1-d)::(norm 10 P.reverse g).1.reverse)++[x%10,5,1,0])=_
  rw [List.zipWith_append hlen,←hs]
  rcases hx with rfl | rfl <;> simp [g,R]

private theorem phase4_port (t x : Nat) (P : List Nat)
    (ht : t%6=4) (hP : ∀ w ∈ P, w≤18) (hx : x=1 ∨ x=10) :
    capPort t (P++[x])=V (t+1) := by
  have heven : t%2=0 := by omega
  have ho : ¬t%2=1 := by omega
  have hi : capIn t (P++[x])≤1 := by unfold capIn; omega
  have hc := norm_carry_le_one 10 (by decide) P _ hP hi
  have hp := (even_right_port t x (norm 10 P (capIn t (P++[x]))).2 heven
    (by omega) hc).mpr (by simpa [tailAllowed,ht] using hx)
  simpa [capPort,ho,List.reverse_append] using hp

private theorem odd_append_one (t x : Nat) (P : List Nat)
    (ht : t%6=5) (hP : ∀ w ∈ P, w≤18) (hx : x≤8) :
    capNext t ((P++[x])++[5,5,2])=capNext t (P++[x])++[10,10,4] := by
  have ho : t%2=1 := by omega
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  let R := P++[x]
  let e := capIn t R
  have he : e≤1 := by dsimp [e,capIn]; omega
  have hc := norm_carry_le_one 10 (by decide) P e hP he
  have hlow : (norm 10 R e).2=0 := by
    simp only [R,norm_append,norm_cons,norm_nil]
    omega
  have hhigh : highCarry t (R++[5,5,2])=highCarry t R := by
    simp [highCarry,List.reverse_append,norm_append,norm_cons,hd]
  have hi : capIn t (R++[5,5,2])=e := by simp only [capIn,hhigh,e]
  have hL : norm 10 (R++[5,5,2]) e=((norm 10 R e).1++[5,5,2],0) := by
    simp [norm_append,hlow,norm_cons]
  have hH : (norm 10 (R++[5,5,2]).reverse 0).1.reverse=
      (norm 10 R.reverse 0).1.reverse++[5,5,2] := by
    simp [List.reverse_append,norm_append,norm_cons]
  change capNext t (R++[5,5,2])=capNext t R++[10,10,4]
  simp only [capNext,if_pos ho,capOdd,hd]
  rw [hi]
  change List.zipWith (·+·) (norm 10 (R++[5,5,2]) e).1
    (norm 10 (R++[5,5,2]).reverse 0).1.reverse=
      List.zipWith (·+·) (norm 10 R e).1 (norm 10 R.reverse 0).1.reverse++[10,10,4]
  rw [hL,hH,List.zipWith_append (by simp [norm_length])]
  rfl

private theorem phase5_port (t x : Nat) (P : List Nat)
    (ht : t%6=5) (hP : ∀ w ∈ P, w≤18) (hx : x≤8) :
    capPort t (P++[x])=V (t+1) := by
  have ho : t%2=1 := by omega
  have hi : capIn t (P++[x])≤1 := by unfold capIn; omega
  have hc := norm_carry_le_one 10 (by decide) P _ hP hi
  have hlow : (norm 10 (P++[x]) (capIn t (P++[x]))).2=0 := by
    simp only [norm_append,norm_cons,norm_nil]
    omega
  simp only [capPort,if_pos ho,hlow]
  exact (odd_port_arithmetic t 0 0 ho (by decide) (by decide)).2.mpr rfl

private theorem rp_bound (W : List Nat) (e : Nat) (hW : ∀ w ∈ W, w≤18) :
    ∀ w ∈ rp W e, w≤18 := by
  induction e with
  | zero => simp
  | succ e ih => intro w hw; rcases List.mem_append.mp hw with hw | hw
                 · exact hW w hw
                 · exact ih w hw

private theorem append_bound (R S : List Nat)
    (hR : ∀ w ∈ R, w≤18) (hS : ∀ w ∈ S, w≤18) : ∀ w ∈ R++S, w≤18 := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact hR w hw
  · exact hS w hw

private theorem last_split (R : List Nat) (x : Nat) (hx : R.getLast?=some x) :
    ∃ P, R=P++[x] := by
  cases hr : R.reverse with
  | nil => have hz : R=[] := by simpa using congrArg List.reverse hr
           simp [hz] at hx
  | cons y S =>
    have hf : R=S.reverse++[y] := by simpa using congrArg List.reverse hr
    have hy : y=x := by simpa [hf] using hx
    exact ⟨S.reverse,by simpa [hy] using hf⟩

private theorem even_append_last (t : Nat) (R : List Nat)
    (ht : t%6=4) (hR : ∀ w ∈ R, w≤18)
    (hl : R.getLast?=some 1 ∨ R.getLast?=some 10) :
    capNext t (R++[4,10,10])=capNext t R++[5,5,2] ∧
    capPort t R=V (t+1) ∧ capPort t (R++[4,10,10])=V (t+1) := by
  have hpNew : capPort t (R++[4,10,10])=V (t+1) := by
    have hh : ∀ w ∈ R++[4,10], w≤18 := append_bound _ _ hR (by simp)
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      phase4_port t 10 (R++[4,10]) ht hh (Or.inr rfl)
  rcases hl with hl | hl
  all_goals
    obtain ⟨P,hP⟩ := last_split R _ hl
    have hb : ∀ w ∈ P, w≤18 := by intro w hw; exact hR w (by rw [hP]; simp [hw])
    constructor
    · rw [hP]
      exact even_append_one t _ P ht hb (by omega)
    · constructor
      · rw [hP]
        exact phase4_port t _ P ht hb (by omega)
      · exact hpNew

/-- Every number of genuine phase-four V tiles transports to the same
number of phase-five tiles. The actual RIGHT port remains accepted. -/
theorem phase4_tiles (t e : Nat) (R : List Nat)
    (ht : t%6=4) (hR : ∀ w ∈ R, w≤18)
    (hl : R.getLast?=some 1 ∨ R.getLast?=some 10) :
    capNext t (R++rp (V t) e)=capNext t R++rp (V (t+1)) e ∧
    capPort t (R++rp (V t) e)=V (t+1) := by
  have hv : V t=[4,10,10] := by simp [V,ht,N76AssemblyMod11.innerBands]
  have hn : V (t+1)=[5,5,2] := by
    have hm : (t+1)%6=5 := by omega
    simp [V,hm,N76AssemblyMod11.innerBands]
  rw [hv,hn]
  induction e with
  | zero => simpa only [rp_zero,List.append_nil,eq_self,true_and,hn] using
      (even_append_last t R ht hR hl).2.1
  | succ e ih =>
    have hb : ∀ w ∈ R++rp [4,10,10] e, w≤18 :=
      append_bound _ _ hR (rp_bound _ _ (by simp))
    have hlast : (R++rp [4,10,10] e).getLast?=some 1 ∨
        (R++rp [4,10,10] e).getLast?=some 10 := by
      cases e with
      | zero => simpa using hl
      | succ e => right; rw [rp_succ']; simp
    have h := even_append_last t (R++rp [4,10,10] e) ht hb hlast
    constructor
    · rw [rp_succ',←List.append_assoc,h.1,ih.1,rp_succ']
      simp only [List.append_assoc]
    · rw [rp_succ',←List.append_assoc]
      simpa only [hn] using h.2.2

private theorem odd_append_last (t : Nat) (R : List Nat)
    (ht : t%6=5) (hR : ∀ w ∈ R, w≤18)
    (hl : ∃ x, x≤8 ∧ R.getLast?=some x) :
    capNext t (R++[5,5,2])=capNext t R++[10,10,4] ∧
    capPort t R=V (t+1) ∧ capPort t (R++[5,5,2])=V (t+1) := by
  obtain ⟨x,hx,hl⟩ := hl
  obtain ⟨P,hP⟩ := last_split R x hl
  have hb : ∀ w ∈ P, w≤18 := by intro w hw; exact hR w (by rw [hP]; simp [hw])
  have hnew : ∀ w ∈ R++[5,5], w≤18 := append_bound _ _ hR (by simp)
  refine ⟨?_,?_,?_⟩
  · rw [hP]
    exact odd_append_one t x P ht hb hx
  · rw [hP]
    exact phase5_port t x P ht hb hx
  · simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      phase5_port t 2 (R++[5,5]) ht hnew (by decide)

/-- A bounded cap ending below nine retains every genuine phase-five
V tile through the odd step, with the actual accepted phase-zero port. -/
theorem phase5_tiles (t e : Nat) (R : List Nat)
    (ht : t%6=5) (hR : ∀ w ∈ R, w≤18)
    (hl : ∃ x, x≤8 ∧ R.getLast?=some x) :
    capNext t (R++rp (V t) e)=capNext t R++rp (V (t+1)) e ∧
    capPort t (R++rp (V t) e)=V (t+1) := by
  have hv : V t=[5,5,2] := by simp [V,ht,N76AssemblyMod11.innerBands]
  have hn : V (t+1)=[10,10,4] := by
    have hm : (t+1)%6=0 := by omega
    simp [V,hm,N76AssemblyMod11.innerBands]
  rw [hv,hn]
  induction e with
  | zero => simpa only [rp_zero,List.append_nil,eq_self,true_and,hn] using
      (odd_append_last t R ht hR hl).2.1
  | succ e ih =>
    have hb : ∀ w ∈ R++rp [5,5,2] e, w≤18 :=
      append_bound _ _ hR (rp_bound _ _ (by simp))
    have hlast : ∃ x, x≤8 ∧ (R++rp [5,5,2] e).getLast?=some x := by
      cases e with
      | zero => simpa using hl
      | succ e => exact ⟨2,by decide,by rw [rp_succ']; simp⟩
    have h := odd_append_last t (R++rp [5,5,2] e) ht hb hlast
    constructor
    · rw [rp_succ',←List.append_assoc,h.1,ih.1,rp_succ']
      simp only [List.append_assoc]
    · rw [rp_succ',←List.append_assoc]
      simpa only [hn] using h.2.2

#print axioms phase4_tiles
#print axioms phase5_tiles
end V3RefillSupply.LateFrames
