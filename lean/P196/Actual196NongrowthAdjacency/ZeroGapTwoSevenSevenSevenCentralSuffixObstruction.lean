import P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates
/-! Complete correlated minimum-gap suffix exclusion for SAME G/NG/NG rows. -/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction
open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

private def stage1 : List StripState := [
⟨0,0,0,1,1,0,1⟩,
⟨0,0,1,1,1,0,1⟩,
⟨6,0,0,1,0,0,1⟩,
⟨6,0,1,1,0,0,1⟩,
⟨15,1,0,1,0,0,1⟩,
⟨15,1,1,1,0,0,1⟩,
⟨3,0,0,1,1,0,0⟩,
⟨3,0,1,1,1,0,0⟩,
⟨12,1,0,1,1,0,0⟩,
⟨12,1,1,1,1,0,0⟩,
⟨10,1,0,0,0,0,1⟩,
⟨10,1,1,0,0,0,1⟩,
⟨18,1,0,1,0,0,0⟩,
⟨18,1,1,1,0,0,0⟩,
⟨15,1,0,0,1,1,0⟩,
⟨15,1,1,0,1,1,0⟩,
⟨1,0,0,0,0,1,0⟩,
⟨1,0,1,0,0,1,0⟩,
⟨10,1,0,0,0,1,0⟩,
⟨10,1,1,0,0,1,0⟩,
⟨8,0,0,1,1,1,1⟩,
⟨8,0,1,1,1,1,1⟩,
⟨17,1,0,1,1,1,1⟩,
⟨17,1,1,1,1,1,1⟩,
⟨3,0,0,0,1,1,1⟩,
⟨3,0,1,0,1,1,1⟩,
⟨12,1,0,0,1,1,1⟩,
⟨12,1,1,0,1,1,1⟩,
⟨6,0,0,1,0,1,0⟩,
⟨6,0,1,1,0,1,0⟩]

private def stage2 : List StripState := [
⟨0,0,0,0,1,1,0⟩,
⟨0,0,1,0,1,1,0⟩,
⟨9,1,1,0,1,1,0⟩,
⟨8,0,0,1,1,0,0⟩,
⟨8,0,1,1,1,0,0⟩,
⟨17,1,0,1,1,0,0⟩,
⟨17,1,1,1,1,0,0⟩,
⟨6,0,0,0,0,1,0⟩,
⟨6,0,1,0,0,1,0⟩,
⟨15,1,0,0,0,1,0⟩,
⟨15,1,1,0,0,1,0⟩,
⟨5,0,0,1,1,0,1⟩,
⟨5,0,1,1,1,0,1⟩,
⟨14,1,0,1,1,0,1⟩,
⟨14,1,1,1,1,0,1⟩,
⟨0,0,0,0,1,0,1⟩,
⟨0,0,1,0,1,0,1⟩,
⟨9,1,1,0,1,0,1⟩,
⟨8,0,0,1,0,1,1⟩,
⟨8,0,1,1,0,1,1⟩,
⟨17,1,0,1,0,1,1⟩,
⟨17,1,1,1,0,1,1⟩,
⟨2,0,0,0,1,1,1⟩,
⟨2,0,1,0,1,1,1⟩,
⟨11,1,0,0,1,1,1⟩,
⟨11,1,1,0,1,1,1⟩,
⟨9,0,1,1,1,0,1⟩,
⟨8,0,0,0,0,1,1⟩,
⟨8,0,1,0,0,1,1⟩,
⟨17,1,0,0,0,1,1⟩,
⟨17,1,1,0,0,1,1⟩,
⟨8,0,0,1,0,0,0⟩,
⟨8,0,1,1,0,0,0⟩,
⟨17,1,0,1,0,0,0⟩,
⟨17,1,1,1,0,0,0⟩,
⟨3,0,0,0,0,0,0⟩,
⟨3,0,1,0,0,0,0⟩,
⟨12,1,0,0,0,0,0⟩,
⟨12,1,1,0,0,0,0⟩,
⟨9,0,1,1,1,1,0⟩]

private def stage3 : List StripState := [
⟨3,0,0,1,0,0,1⟩,
⟨3,0,1,1,0,0,1⟩,
⟨12,1,0,1,0,0,1⟩,
⟨12,1,1,1,0,0,1⟩,
⟨5,0,0,1,1,0,0⟩,
⟨5,0,1,1,1,0,0⟩,
⟨14,1,0,1,1,0,0⟩,
⟨14,1,1,1,1,0,0⟩,
⟨0,0,0,0,0,1,1⟩,
⟨0,0,1,0,0,1,1⟩,
⟨9,1,1,0,0,1,1⟩,
⟨0,0,0,0,1,1,1⟩,
⟨0,0,1,0,1,1,1⟩,
⟨9,1,1,0,1,1,1⟩,
⟨1,0,0,0,0,0,0⟩,
⟨1,0,1,0,0,0,0⟩,
⟨10,1,0,0,0,0,0⟩,
⟨10,1,1,0,0,0,0⟩]

private def stage4 : List StripState := [
⟨2,0,0,0,1,1,1⟩,
⟨2,0,1,0,1,1,1⟩,
⟨11,1,0,0,1,1,1⟩,
⟨11,1,1,0,1,1,1⟩,
⟨5,0,0,1,1,0,1⟩,
⟨5,0,1,1,1,0,1⟩,
⟨14,1,0,1,1,0,1⟩,
⟨14,1,1,1,1,0,1⟩,
⟨6,0,0,0,0,1,0⟩,
⟨6,0,1,0,0,1,0⟩,
⟨15,1,0,0,0,1,0⟩,
⟨15,1,1,0,0,1,0⟩,
⟨0,0,0,0,0,0,1⟩,
⟨0,0,1,0,0,0,1⟩,
⟨9,1,1,0,0,0,1⟩]

private def stage5 : List StripState := [
⟨9,0,0,1,0,0,1⟩,
⟨18,1,0,1,0,0,1⟩,
⟨18,1,1,1,0,0,1⟩,
⟨4,0,0,0,1,0,1⟩,
⟨4,0,1,0,1,0,1⟩,
⟨7,0,0,0,0,1,1⟩,
⟨7,0,1,0,0,1,1⟩,
⟨13,1,0,0,1,0,1⟩,
⟨13,1,1,0,1,0,1⟩,
⟨16,1,0,0,0,1,1⟩,
⟨16,1,1,0,0,1,1⟩]

private def stage6 : List StripState := [
⟨1,0,0,0,0,1,0⟩,
⟨1,0,1,0,0,1,0⟩,
⟨10,1,0,0,0,1,0⟩,
⟨10,1,1,0,0,1,0⟩]

private def stage7 : List StripState := [
⟨9,1,0,0,0,0,1⟩,
⟨1,0,0,0,1,0,0⟩,
⟨1,0,1,0,1,0,0⟩,
⟨10,1,0,0,1,0,0⟩,
⟨10,1,1,0,1,0,0⟩]

private def stepCheck (source target : List StripState) (outputs : List Nat) : Bool :=
  source.all fun s => (List.range 19).all fun x =>
    (List.range 2).all fun a => (List.range 2).all fun b =>
      (List.range 2).all fun c => outputs.all fun out =>
        decide (ValidCell out s x a b c → nextState s x a b c ∈ target)

private theorem checked_transfer
    (source target : List StripState) (outputs : List Nat)
    (hcheck : stepCheck source target outputs = true)
    (s : StripState) (x a b c : Nat) (hs : s ∈ source)
    (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (out : Nat) (hout : out ∈ outputs) :
    ValidCell out s x a b c → nextState s x a b c ∈ target := by
  have ht := hcheck
  simp only [stepCheck, List.all_eq_true] at ht
  exact of_decide_eq_true
    (ht s hs x (List.mem_range.mpr (by omega))
      a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr (by omega))
      c (List.mem_range.mpr (by omega)) out hout)

private theorem stage1_certificate :
    stepCheck liveStates stage1 [4] = true := by decide

private theorem stage2_certificate :
    stepCheck stage1 stage2 [8,17] = true := by decide

private theorem stage3_certificate :
    stepCheck stage2 stage3 [7,16] = true := by decide

private theorem stage4_certificate :
    stepCheck stage3 stage4 [5] = true := by decide

private theorem stage5_certificate :
    stepCheck stage4 stage5 [9] = true := by decide

private theorem stage6_certificate :
    stepCheck stage5 stage6 [13] = true := by decide

private theorem stage7_certificate :
    stepCheck stage6 stage7 [2,11] = true := by decide

private theorem final_centre_impossible (s : StripState) (hs : s ∈ stage7)
    (hr : s.rLow = s.rHigh) (hp : s.pLow = s.pHigh) : False := by
  have ht : stage7.all (fun t =>
      decide (t.rLow = t.rHigh → t.pLow = t.pHigh → False)) = true := by decide
  have h := of_decide_eq_true ((List.all_eq_true.mp ht) s hs)
  exact h hr hp

private theorem physical_transfer
    (source target : List StripState) (outputs : List Nat)
    (hcheck : stepCheck source target outputs = true)
    (q r p : Nat → Nat) (L W V i : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ j, j < W → nextColumns q L j = r j)
    (hV : nextWidth r W = V)
    (hrp : ∀ j, j < V → nextColumns r W j = p j)
    (hi0 : 1 ≤ i) (hi : i < L)
    (hs : actualState q r p L W V i ∈ source)
    (hout : nextColumns p V i ∈ outputs) :
    actualState q r p L W V (i+1) ∈ target := by
  let s := actualState q r p L W V i
  let a := carry q (L-(i+1))
  let b := carry r (W-(i+1))
  let c := carry p (V-(i+1))
  have hWeq : W = L+1 := by simpa [nextWidth, hqG] using hW.symm
  have hVeq : V = W := by simpa [nextWidth, hrNG] using hV.symm
  have hir : i < W := by omega
  have hip : i < V := by omega
  have hqi : L-1-i = L-(i+1) := by omega
  have hri : W-1-i = W-(i+1) := by omega
  have hpi : V-1-i = V-(i+1) := by omega
  have hsymidx : L-1-(i-1) = L-i := by omega
  have hsym : q (L-i) = q (i-1) := by
    rw [← hsymidx]
    exact (hq.2.2.2.1 (i-1) (by omega)).symm
  have hidx : L-i < L := by omega
  have hR : r i = rowR s (q i) := by
    have he := (hqr i hir).symm.trans (folded_emission_overflow q L i hi hqG)
    simpa only [rowR, s, actualState, extended, if_pos hidx, output, hsym] using he
  have hP : p i = rowP s (q i) b := by
    have he := (hrp i hip).symm.trans
      (folded_emission_no_overflow r W i hir hr.2.2.2.1 hrNG)
    change p i = (rowR s (q i)+carry r i)%10 +
      (rowR s (q i)+carry r (W-(i+1)))%10
    rw [← hR]
    simpa only [hri] using he
  have hQH : s.qHigh = (q i+a)/10 := by
    simpa only [s, actualState, a, hqi] using
      (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hRH : s.rHigh = (rowR s (q i)+b)/10 := by
    change carry r (W-i) = (rowR s (q i)+carry r (W-(i+1)))/10
    rw [← hR]
    simpa only [hri] using (folded_carry_transition r W i hir hr.2.2.2.1).2
  have hPH : s.pHigh = (rowP s (q i) b+c)/10 := by
    change carry p (V-i) = (rowP s (q i) b+carry p (V-(i+1)))/10
    rw [← hP]
    simpa only [hpi] using (folded_carry_transition p V i hip hp.2.2.2.1).2
  have hOut : nextColumns p V i =
      (rowP s (q i) b+s.pLow)%10+(rowP s (q i) b+c)%10 := by
    change nextColumns p V i = (rowP s (q i) b+carry p i)%10+
      (rowP s (q i) b+carry p (V-(i+1)))%10
    rw [← hP]
    simpa only [hpi] using
      folded_emission_no_overflow p V i hip hp.2.2.2.1 hpNG
  have valid : ∀ out, nextColumns p V i = out → ValidCell out s (q i) a b c := by
    intro out hout
    exact ⟨hQH, hRH, hPH, hOut.symm.trans hout⟩
  have hqNext : carry q (i+1) = (q i+carry q i)/10 :=
    (folded_carry_transition q L i hi hq.2.2.2.1).1
  have hrNext : carry r (i+1) = (r i+carry r i)/10 :=
    (folded_carry_transition r W i hir hr.2.2.2.1).1
  have hpNext : carry p (i+1) = (p i+carry p i)/10 :=
    (folded_carry_transition p V i hip hp.2.2.2.1).1
  have hn : nextState s (q i) a b c = actualState q r p L W V (i+1) := by
    change
      (⟨q i, (q i+carry q i)/10, a, (rowR s (q i)+carry r i)/10, b,
        (rowP s (q i) b+carry p i)/10, c⟩ : StripState) =
      ⟨q ((i+1)-1), carry q (i+1), a, carry r (i+1), b, carry p (i+1), c⟩
    rw [Nat.add_sub_cancel, hqNext, hrNext, hpNext, hR, hP]
  have ha : a ≤ 1 := carry_bounded q L hq.2.2.1 _ (by omega)
  have hb : b ≤ 1 := carry_bounded r W hr.2.2.1 _ (by omega)
  have hc : c ≤ 1 := carry_bounded p V hp.2.2.1 _ (by omega)
  have law := checked_transfer source target outputs hcheck s (q i) a b c hs
    (hq.2.2.1 i hi) ha hb hc (nextColumns p V i) hout
  rw [← hn]
  exact law (valid (nextColumns p V i) rfl)

theorem physical_central_suffix_impossible
    (q r p : Nat → Nat) (L W V : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ i, i < W → nextColumns q L i = r i)
    (hV : nextWidth r W = V)
    (hrp : ∀ i, i < V → nextColumns r W i = p i)
    (j : Nat) (hj : 1 ≤ j) (hwidth : W = 2*j+14)
    (hstart : actualState q r p L W V j ∈ liveStates)
    (hfour : nextColumns p V j = 4)
    (h1 : nextColumns p V (j+1) = 8 ∨ nextColumns p V (j+1) = 17)
    (h2 : nextColumns p V (j+2) = 7 ∨ nextColumns p V (j+2) = 16)
    (h3 : nextColumns p V (j+3) = 5)
    (h4 : nextColumns p V (j+4) = 9)
    (h5 : nextColumns p V (j+5) = 13)
    (h6 : nextColumns p V (j+6) = 2 ∨ nextColumns p V (j+6) = 11) : False := by
  have hWeq : W = L+1 := by simpa [nextWidth, hqG] using hW.symm
  have hVeq : V = W := by simpa [nextWidth, hrNG] using hV.symm
  have hs1 : actualState q r p L W V (j+1) ∈ stage1 := by
    have h := physical_transfer liveStates stage1 [4] stage1_certificate
      q r p L W V j hq hr hp hqG hrNG hpNG hW hqr hV hrp
      (by omega) (by omega) hstart
      (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hfour)
    simpa only [Nat.add_assoc] using h
  have hs2 : actualState q r p L W V (j+2) ∈ stage2 := by
    have h := physical_transfer stage1 stage2 [8,17] stage2_certificate
      q r p L W V (j+1) hq hr hp hqG hrNG hpNG hW hqr hV hrp
      (by omega) (by omega) hs1
      (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using h1)
    simpa only [Nat.add_assoc] using h
  have hs3 : actualState q r p L W V (j+3) ∈ stage3 := by
    have h := physical_transfer stage2 stage3 [7,16] stage3_certificate
      q r p L W V (j+2) hq hr hp hqG hrNG hpNG hW hqr hV hrp
      (by omega) (by omega) hs2
      (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using h2)
    simpa only [Nat.add_assoc] using h
  have hs4 : actualState q r p L W V (j+4) ∈ stage4 := by
    have h := physical_transfer stage3 stage4 [5] stage4_certificate
      q r p L W V (j+3) hq hr hp hqG hrNG hpNG hW hqr hV hrp
      (by omega) (by omega) hs3
      (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using h3)
    simpa only [Nat.add_assoc] using h
  have hs5 : actualState q r p L W V (j+5) ∈ stage5 := by
    have h := physical_transfer stage4 stage5 [9] stage5_certificate
      q r p L W V (j+4) hq hr hp hqG hrNG hpNG hW hqr hV hrp
      (by omega) (by omega) hs4
      (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using h4)
    simpa only [Nat.add_assoc] using h
  have hs6 : actualState q r p L W V (j+6) ∈ stage6 := by
    have h := physical_transfer stage5 stage6 [13] stage6_certificate
      q r p L W V (j+5) hq hr hp hqG hrNG hpNG hW hqr hV hrp
      (by omega) (by omega) hs5
      (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using h5)
    simpa only [Nat.add_assoc] using h
  have hs7 : actualState q r p L W V (j+7) ∈ stage7 := by
    have h := physical_transfer stage6 stage7 [2,11] stage7_certificate
      q r p L W V (j+6) hq hr hp hqG hrNG hpNG hW hqr hV hrp
      (by omega) (by omega) hs6
      (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using h6)
    simpa only [Nat.add_assoc] using h
  have hcenterW : W-(j+7) = j+7 := by omega
  have hcenterV : V-(j+7) = j+7 := by omega
  have hrCenter : (actualState q r p L W V (j+7)).rLow =
      (actualState q r p L W V (j+7)).rHigh := by
    change carry r (j+7) = carry r (W-(j+7))
    rw [hcenterW]
  have hpCenter : (actualState q r p L W V (j+7)).pLow =
      (actualState q r p L W V (j+7)).pHigh := by
    change carry p (j+7) = carry p (V-(j+7))
    rw [hcenterV]
  exact final_centre_impossible _ hs7 hrCenter hpCenter

theorem physical_nine_prefix_central_suffix_impossible
    (q r p : Nat → Nat) (L W V : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ i, i < W → nextColumns q L i = r i)
    (hV : nextWidth r W = V)
    (hrp : ∀ i, i < V → nextColumns r W i = p i)
    (first j : Nat) (hfirst : 1 ≤ first) (horder : first ≤ j)
    (hwidth : W = 2*j+14)
    (hstart : actualState q r p L W V first ∈ stripStates)
    (hnine : ∀ i, first ≤ i → i < j → nextColumns p V i = 9)
    (hfour : nextColumns p V j = 4)
    (h1 : nextColumns p V (j+1) = 8 ∨ nextColumns p V (j+1) = 17)
    (h2 : nextColumns p V (j+2) = 7 ∨ nextColumns p V (j+2) = 16)
    (h3 : nextColumns p V (j+3) = 5)
    (h4 : nextColumns p V (j+4) = 9)
    (h5 : nextColumns p V (j+5) = 13)
    (h6 : nextColumns p V (j+6) = 2 ∨ nextColumns p V (j+6) = 11) : False := by
  have hWeq : W = L+1 := by simpa [nextWidth, hqG] using hW.symm
  have hjL : j < L := by omega
  have live := physical_nine_prefix_four_live_states
    q r p L W V first j hq hr hp hqG hrNG hpNG hW hqr hV hrp
    hfirst horder hjL hstart hnine hfour
  exact physical_central_suffix_impossible q r p L W V
    hq hr hp hqG hrNG hpNG hW hqr hV hrp
    j (by omega) hwidth (live j horder (Nat.le_refl j))
    hfour h1 h2 h3 h4 h5 h6

#print axioms physical_central_suffix_impossible
#print axioms physical_nine_prefix_central_suffix_impossible
end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction
