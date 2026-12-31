import P196.DigitCarry.TerminalNineGrowingCylinders

namespace DecimalTerminalGrowingSixthExclusion
open DecimalDigits Lychrel196 FoldedDecimal PaperSaturatedReturn
open DecimalTwoClockParity DecimalThirdClockAncestry DecimalGrowthAncestry
open DecimalGrowth11Fibers DecimalFifthClockFibers DecimalEntireGrowth11Ancestry
open DecimalRemainingGrowth11Edge DecimalExampleFamilyExclusion
open DecimalPrefixCylinderAncestry DecimalTerminalPrefixCylinderAncestry
open DecimalTerminalNineGrowingCylinders

/-- SOURCE_ONLY_UNCOMPILED. Ten six-column heads; no forward filter or cutset. -/
def growingSixthPrefixes : List (List Nat) := [[14,16,12,18,9,9],[14,16,12,18,9,10],[14,16,12,18,9,11],[14,16,12,18,9,12],[14,16,12,18,9,13],[14,16,12,18,9,14],[14,16,12,18,9,15],[14,16,12,18,9,16],[14,16,12,18,9,17],[14,16,12,18,9,18]]

def sixthLayer1 : List (List Nat) := [[7,8,6,9,4,9],[7,8,6,9,4,14],[7,8,6,9,4,15],[7,8,6,9,4,16],[7,8,6,9,4,17],[7,8,6,9,4,18]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sixthLayer1_checked : inverseLayerClosed growingSixthPrefixes=sixthLayer1 := by decide

def sixthLayer2 : List (List Nat) := [[3,14,2,9,12,4],[3,14,2,9,12,9],[3,14,2,14,11,14],[16,1,5,4,0,9],[16,1,5,4,0,18],[16,1,5,13,0,9],[16,1,5,13,0,18],[16,1,5,13,9,18],[16,1,14,4,0,9],[16,1,14,4,0,18],[16,1,14,13,0,9],[16,1,14,13,0,18],[16,1,14,13,9,18],[16,10,5,4,0,9],[16,10,5,4,0,18],[16,10,5,13,0,9],[16,10,5,13,0,18],[16,10,5,13,9,18],[16,10,14,4,0,9],[16,10,14,4,0,18],[16,10,14,13,0,9],[16,10,14,13,0,18],[16,10,14,13,9,18],[3,14,2,9,12,6],[3,14,2,14,11,16],[3,14,2,9,12,7],[3,14,2,14,11,17],[3,14,2,9,12,8],[3,14,2,14,11,18]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sixthLayer2_checked : inverseLayerClosed sixthLayer1=sixthLayer2 := by decide

def sixthLayer3 : List (List Nat) := [[1,17,0,9,16,1],[1,17,0,14,15,11],[1,17,0,9,16,4],[1,17,0,9,16,9],[1,17,0,14,15,14],[1,17,0,17,5,7],[8,0,12,11,9,14],[8,0,12,11,9,18],[8,0,12,16,4,9],[8,0,12,16,9,8],[8,0,17,1,10,4],[8,0,17,1,10,9],[8,0,17,1,10,8],[8,0,17,6,0,4],[8,0,17,6,0,9],[8,5,2,16,9,14],[8,5,2,16,9,18],[8,5,2,16,14,8],[8,5,7,2,0,4],[8,5,7,2,0,9],[8,5,7,6,10,4],[8,5,7,6,10,9],[8,5,7,6,10,8],[8,5,7,6,14,18],[1,17,0,9,16,2],[1,17,0,14,15,12],[1,17,0,17,5,8],[1,17,0,9,16,3],[1,17,0,14,15,13],[1,17,0,17,5,9]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sixthLayer3_checked : inverseLayerClosed sixthLayer2=sixthLayer3 := by decide

def sixthLayer4 : List (List Nat) := [[4,0,6,5,9,17],[4,0,6,5,14,16],[4,0,6,5,14,18],[4,0,6,8,2,4],[4,0,6,8,4,14],[4,0,8,10,14,11],[4,0,8,10,14,14],[4,0,8,10,14,13],[4,2,11,7,9,17],[4,2,11,7,14,16],[4,2,11,7,14,18],[4,2,11,7,17,3],[4,2,13,10,9,11],[4,2,13,10,9,14],[4,2,13,12,14,11],[4,2,13,12,14,14],[4,2,13,12,14,13],[4,2,13,12,16,18]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sixthLayer4_checked : inverseLayerClosed sixthLayer3=sixthLayer4 := by decide

def sixthLayer5 : List (List Nat) := [[2,0,3,2,9,18],[2,0,3,2,14,18],[2,0,3,2,17,7],[2,0,3,2,17,8],[2,0,3,4,1,2],[2,0,3,4,2,7],[2,0,4,5,7,5],[2,0,4,5,7,7],[2,0,4,5,7,6],[2,1,5,13,14,8],[2,1,5,13,16,17],[2,1,5,13,16,18],[2,1,5,13,18,1],[2,1,6,15,4,5],[2,1,6,15,9,5],[2,1,6,15,4,7],[2,1,6,15,9,6],[2,1,6,16,6,15],[2,1,6,16,6,17],[2,1,6,16,6,16]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sixthLayer5_checked : inverseLayerClosed sixthLayer4=sixthLayer5 := by decide

def sixthLayer6 : List (List Nat) := [[1,0,1,11,4,9],[1,0,1,11,9,8],[1,0,1,11,8,3],[1,0,1,11,8,4],[1,0,1,12,0,1],[1,0,1,12,0,13],[1,0,2,2,13,13],[1,0,2,2,13,12],[1,0,12,16,6,14],[1,0,12,16,7,18],[1,0,12,16,8,10],[1,0,13,7,2,2],[1,0,13,7,4,12],[1,0,13,7,2,3],[1,0,13,7,4,13],[1,0,13,7,13,8],[1,0,13,7,13,7]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sixthLayer6_checked : inverseLayerClosed sixthLayer5=sixthLayer6 := by decide

def sixthLayer7 : List (List Nat) := [[10,9,3,4,18,9],[10,9,3,13,18,9]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sixthLayer7_checked : inverseLayerClosed sixthLayer6=sixthLayer7 := by decide

def sixthLayer8 : List (List Nat) := [[5,4,11,11,18,14],[5,4,11,16,8,9],[5,4,11,16,8,14],[9,9,13,18,18,0],[9,9,13,18,18,9]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sixthLayer8_checked : inverseLayerClosed sixthLayer7=sixthLayer8 := by decide

def sixthLayer9 : List (List Nat) := [[2,12,5,8,4,4],[2,12,5,8,4,7],[4,9,16,18,18,9],[4,9,16,18,18,14]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sixthLayer9_checked : inverseLayerClosed sixthLayer8=sixthLayer9 := by decide

def sixthLayer10 : List (List Nat) := [[1,6,2,14,1,12],[1,6,2,14,1,13]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sixthLayer10_checked : inverseLayerClosed sixthLayer9=sixthLayer10 := by decide

def sixthLayer11 : List (List Nat) := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sixthLayer11_checked : inverseLayerClosed sixthLayer10=sixthLayer11 := by decide

private theorem eleven_layer_certificate : inverseLayersClosed growingSixthPrefixes 11=[] := by
  simp only [inverseLayersClosed,sixthLayer1_checked,sixthLayer2_checked,sixthLayer3_checked,sixthLayer4_checked,sixthLayer5_checked,sixthLayer6_checked,sixthLayer7_checked,sixthLayer8_checked,sixthLayer9_checked,sixthLayer10_checked,sixthLayer11_checked,sixthLayer11]

/-- Local list bridges repeat the two private T9 helpers with explicit
attribution to source092900c3. Their imported private names are unavailable.
No original finite layer or accepted provider proof is reevaluated here. -/
private theorem six_inverseLayerClosed_sound (ps : List (List Nat)) (p q : List Nat)
    (hp : p∈ps) (hq : q∈rootsInvClosed p) : q∈inverseLayerClosed ps := by
  simp only [inverseLayerClosed,mem_dedup,List.mem_flatMap]
  exact ⟨p,hp,hq⟩

private theorem six_inverseLayersClosed_first (ps : List (List Nat)) (k : Nat) :
    inverseLayersClosed (inverseLayerClosed ps) k=inverseLayersClosed ps (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [inverseLayersClosed,ih]

theorem actual196_six_prefix_ancestry_closed (t k J : Nat) (e : Nat → Nat)
    (ht : k+10≤t) (he : Canonical (orbit 196 t) e J)
    (ps : List (List Nat)) (hp : cols (columnSum e J) 0 6∈ps) :
    ∃ d K, Canonical (orbit 196 (t-k)) d K ∧
      cols (columnSum d K) 0 6∈inverseLayersClosed ps k := by
  induction k generalizing t J e ps with
  | zero => exact ⟨e,J,by simpa, hp⟩
  | succ k ih =>
    let s := t-1
    have hs : t=s+1 := by dsimp [s]; omega
    obtain ⟨d,K,hd,hlow,_⟩ := DecimalWidthGrowth.numeric196_width_bounds s
    have hK : 6≤K := by dsimp [s] at *; omega
    have hstep : Canonical (step (orbit 196 s)) e J := by rw [hs] at he; exact he
    have hInv := actual_prefix_inverse_closed (orbit 196 s) d e K J 6 hd hstep (by decide) hK
    have hmem := six_inverseLayerClosed_sound ps _ _ hp hInv
    obtain ⟨f,W,hf,hm⟩ := ih s K d (by dsimp [s]; omega) hd (inverseLayerClosed ps) hmem
    have htime : s-k=t-(k+1) := by dsimp [s]; omega
    rw [htime] at hf
    rw [six_inverseLayersClosed_first] at hm
    exact ⟨f,W,hf,hm⟩

theorem actual196_no_growing_sixth_late (t J : Nat) (e : Nat → Nat)
    (ht : 21≤t) (he : Canonical (orbit 196 t) e J) :
    cols (columnSum e J) 0 6 ∉ growingSixthPrefixes := by
  intro hp
  obtain ⟨_,_,_,hm⟩ := actual196_six_prefix_ancestry_closed t 11 J e
    (by omega) he growingSixthPrefixes hp
  rw [eleven_layer_certificate] at hm
  exact List.not_mem_nil hm

#print axioms actual196_six_prefix_ancestry_closed
#print axioms actual196_no_growing_sixth_late
end DecimalTerminalGrowingSixthExclusion
