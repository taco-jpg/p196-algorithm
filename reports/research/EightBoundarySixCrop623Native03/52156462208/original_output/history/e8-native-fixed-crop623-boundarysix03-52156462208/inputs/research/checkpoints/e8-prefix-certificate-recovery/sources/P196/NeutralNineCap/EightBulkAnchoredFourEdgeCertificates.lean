import P196.NeutralNineCap.EightBulkFourEdgeLocalCycles

/-!
SOURCE ONLY, UNCOMPILED.

These certificates concern a bounded local FourEdge path anchored at one
specified LEFT state and ending in one specified RIGHT predicate. They do
not establish that an arbitrary returning cap has either boundary profile
or the required alternating residue pattern over its entire width.

The two tables below are copied verbatim from the saved root result
aeaa8d0c1df0d5ed90b6c34c12d44b6c17d751a7. No new search is used.
The executable certificate checks every enumerated successor, with ordinary
kernel `decide`. Coverage is proved against the complete FourEdgeStep
relation; the shifted phase3 reverse coordinate is H3(i+1).

The reviewed nine-interval theorem has the strict margin r+n<width.
It does not supply the full-cap pattern assumed in the final conditional
adapter. Actual LEFT/RIGHT attachment and that full-cap premise remain
separate obligations. No global return or original196 exclusion is claimed.
-/
namespace NeutralNineCap.EightBulkAnchoredFourEdgeCertificates

open NeutralNineCap.EightBulkFourEdgeLocalCycles
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- Exact mixed-radix state encoding: two coefficients and eight bits. -/
def encodeState (s : FourEdgeState) : Nat :=
  4864*s.a2+2432*s.l2+1216*s.h2+64*s.a3+32*s.l3+
    16*s.h3next+8*s.l4+4*s.h4+2*s.l5+s.h5

/-- This is exactly the decoder in the existing FourEdge source. -/
def decodeState (u : Nat) : FourEdgeState :=
  ⟨u/4864,u/2432%2,u/1216%2,
    (u%1216)/64,(u%1216)/32%2,(u%1216)/16%2,
    (u%1216)/8%2,(u%1216)/4%2,(u%1216)/2%2,u%2⟩

private theorem encode_lt (s : FourEdgeState) (hs : FourEdgeBounded s) :
    encodeState s<92416 := by
  rcases s with ⟨a2,l2,h2,a3,l3,h3,l4,h4,l5,h5⟩
  rcases hs with ⟨ba2,ba3,bl2,bh2,bl3,bh3,bl4,bh4,bl5,bh5⟩
  simp only [encodeState]
  omega

/-- Every state code below the exact finite bound decodes to bounded data. -/
theorem decodeState_bounded (u : Nat) (hu : u<92416) :
    FourEdgeBounded (decodeState u) := by
  unfold FourEdgeBounded decodeState
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

/-- The decoder preserves the entire natural-number code. -/
theorem encodeState_decodeState (u : Nat) :
    encodeState (decodeState u)=u := by
  unfold encodeState decodeState
  omega

/-- No bounded state is identified with another state by the encoding. -/
theorem decodeState_encodeState (s : FourEdgeState) (hs : FourEdgeBounded s) :
    decodeState (encodeState s)=s := by
  rcases s with ⟨a2,l2,h2,a3,l3,h3,l4,h4,l5,h5⟩
  rcases hs with ⟨_ba2,ba3,bl2,bh2,bl3,bh3,bl4,bh4,bl5,bh5⟩
  simp only [encodeState,decodeState]
  congr 1 <;> omega

/-- The actual phase4 expression in the imported FourEdgeStep relation. -/
def p4 (s : FourEdgeState) : Nat :=
  (s.a3+s.l3)%10+(s.a3+s.h3next)%10

/-- The actual phase5 expression in the imported FourEdgeStep relation. -/
def p5 (s t : FourEdgeState) : Nat :=
  (p4 t+t.l4)%10+(p4 s+t.h4)%10

private def bits : List Nat := [0,1]

private theorem mem_bits (x : Nat) (hx : x≤1) : x∈bits := by
  have h : x=0 ∨ x=1 := by omega
  rcases h with rfl | rfl <;> simp [bits]

/-- The six independent successor coordinates are enumerated in the saved
JS order: h2, a2, a3, h3next, h4, h5. The four forward carries are derived.
Each original equation is tested as soon as its inputs have been chosen. -/
def successorStates (s : FourEdgeState) (d : Nat) : List FourEdgeState :=
  let l2 := (s.a2+s.l2)/10
  let l3 := (s.a3+s.l3)/10
  let l4 := (p4 s+s.l4)/10
  bits.flatMap fun h2 =>
    if s.h2=(s.a2+h2)/10 then
      (List.range 19).flatMap fun a2 =>
        if s.a3=(a2+l2)%10+(s.a2+h2)%10 then
          (List.range 19).flatMap fun a3 =>
            bits.flatMap fun h3 =>
              if s.h3next=(a3+h3)/10 then
                let q4 := (a3+l3)%10+(a3+h3)%10
                bits.flatMap fun h4 =>
                  if s.h4=(p4 s+h4)/10 then
                    let q5 := (q4+l4)%10+(p4 s+h4)%10
                    let l5 := (q5+s.l5)/10
                    bits.flatMap fun h5 =>
                      if s.h5=(q5+h5)/10 then
                        if ((q5+s.l5)%10+(q5+h5)%10)%9=d then
                          [⟨a2,l2,h2,a3,l3,h3,l4,h4,l5,h5⟩]
                        else []
                      else []
                  else []
              else []
        else []
    else []

/-- Coverage is symbolic: every bounded target satisfying the complete
imported relation is included. No reachability census is assumed here. -/
theorem bounded_step_mem_successorStates
    (s t : FourEdgeState) (d : Nat)
    (ht : FourEdgeBounded t) (hstep : FourEdgeStep s t d) :
    t∈successorStates s d := by
  rcases ht with ⟨hta2,hta3,_htl2,hth2,_htl3,hth3,_htl4,hth4,_htl5,hth5⟩
  change
    t.l2=(s.a2+s.l2)/10 ∧
    s.h2=(s.a2+t.h2)/10 ∧
    s.a3=(t.a2+t.l2)%10+(s.a2+t.h2)%10 ∧
    t.l3=(s.a3+s.l3)/10 ∧
    s.h3next=(t.a3+t.h3next)/10 ∧
    t.l4=(p4 s+s.l4)/10 ∧
    s.h4=(p4 s+t.h4)/10 ∧
    t.l5=(p5 s t+s.l5)/10 ∧
    s.h5=(p5 s t+t.h5)/10 ∧
    ((p5 s t+s.l5)%10+(p5 s t+t.h5)%10)%9=d at hstep
  rcases hstep with ⟨hl2,hh2,ha3,hl3,hh3,hl4,hh4,hl5,hh5,hlabel⟩
  unfold successorStates
  simp only [←hl2,←hl3,←hl4]
  apply List.mem_flatMap.mpr
  refine ⟨t.h2,mem_bits _ hth2,?_⟩
  rw [if_pos hh2]
  apply List.mem_flatMap.mpr
  refine ⟨t.a2,List.mem_range.mpr (by omega),?_⟩
  rw [if_pos ha3]
  apply List.mem_flatMap.mpr
  refine ⟨t.a3,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨t.h3next,mem_bits _ hth3,?_⟩
  rw [if_pos hh3]
  apply List.mem_flatMap.mpr
  refine ⟨t.h4,mem_bits _ hth4,?_⟩
  rw [if_pos hh4]
  change t∈bits.flatMap (fun h5 =>
    if s.h5=(p5 s t+h5)/10 then
      if ((p5 s t+s.l5)%10+(p5 s t+h5)%10)%9=d then
        [⟨t.a2,t.l2,t.h2,t.a3,t.l3,t.h3next,t.l4,t.h4,
          (p5 s t+s.l5)/10,h5⟩]
      else []
    else [])
  apply List.mem_flatMap.mpr
  refine ⟨t.h5,mem_bits _ hth5,?_⟩
  rw [if_pos hh5,if_pos hlabel,←hl5]
  simp

/-- The fixed LEFT tuple has state code72025 and initial parity-product
key144050. Its occurrence in an actual return is a separate premise. -/
def seed : FourEdgeState := ⟨14,1,1,4,0,1,1,0,0,1⟩

/-- Proposed full-cap RIGHT alternatives, with the shifted high3 and
both phase5 terminal bits fixed to zero. No interior boundary is assigned
these values without an explicit hypothesis. -/
def terminalState (s : FourEdgeState) : Prop :=
  s.h3next=0 ∧ s.l5=0 ∧ s.h5=0 ∧
  ((s.a2=4 ∧ s.h2=0 ∧ s.a3=5 ∧ s.l3=0 ∧ s.h4=1) ∨
   (s.a2=9 ∧ s.l2=0 ∧ s.h2=1 ∧ s.a3=0 ∧ s.l3=1 ∧ s.h4=0) ∨
   (s.a2=13 ∧ s.h2=1 ∧ s.a3=5 ∧ s.l3=0 ∧ s.h4=1))

instance (s : FourEdgeState) : Decidable (terminalState s) := by
  unfold terminalState
  infer_instance

/-- Parity is stored in the low bit. It is flipped on every edge. -/
def successorKeys (d key : Nat) : List Nat :=
  (successorStates (decodeState (key/2))
    (if key%2=0 then d else 9-d)).map
      (fun t => 2*encodeState t+(1-key%2))

private theorem bounded_step_mem_successorKeys
    (s t : FourEdgeState) (d parity : Nat)
    (hs : FourEdgeBounded s) (ht : FourEdgeBounded t) (hp : parity≤1)
    (hstep : FourEdgeStep s t (if parity=0 then d else 9-d)) :
    2*encodeState t+(1-parity)∈successorKeys d (2*encodeState s+parity) := by
  have hdiv : (2*encodeState s+parity)/2=encodeState s := by omega
  have hmod : (2*encodeState s+parity)%2=parity := by omega
  simp only [successorKeys,hdiv,hmod,decodeState_encodeState s hs]
  exact List.mem_map.mpr ⟨t,bounded_step_mem_successorStates s t _ ht hstep,rfl⟩

/-- A closed finite invariant. It checks the seed, exact product-code
bound, absence of every proposed RIGHT state, and closure under all
optimized successors. Bounds are unchanged from the original encoding. -/
def closedTable (d : Nat) (table : List Nat) : Bool :=
  decide (144050∈table) &&
    table.all (fun key =>
      decide (key<184832) &&
        (decide (¬terminalState (decodeState (key/2))) &&
          (successorKeys d key).all (fun next => decide (next∈table))))

private theorem closedTable_seed
    (d : Nat) (table : List Nat) (hc : closedTable d table=true) :
    144050∈table := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1

private theorem closedTable_not_terminal
    (d : Nat) (table : List Nat) (hc : closedTable d table=true)
    (key : Nat) (hk : key∈table) :
    ¬terminalState (decodeState (key/2)) := by
  have allRows := (Bool.and_eq_true_iff.mp hc).2
  have row := List.all_eq_true.mp allRows key hk
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp row).2).1

private theorem closedTable_successor
    (d : Nat) (table : List Nat) (hc : closedTable d table=true)
    (key next : Nat) (hk : key∈table) (hn : next∈successorKeys d key) :
    next∈table := by
  have allRows := (Bool.and_eq_true_iff.mp hc).2
  have row := List.all_eq_true.mp allRows key hk
  have allNext := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp row).2).2
  exact of_decide_eq_true (List.all_eq_true.mp allNext next hn)

/-- The generic induction bridge does not depend on either saved table.
It preserves the exact state and actual edge parity at every index. -/
theorem closed_table_path_invariant
    (d : Nat) (table : List Nat) (n : Nat) (f : Nat → FourEdgeState)
    (hc : closedTable d table=true)
    (hseed : f 0=seed)
    (hb : ∀ i, i≤n → FourEdgeBounded (f i))
    (hs : ∀ i, i<n → FourEdgeStep (f i) (f (i+1))
      (if i%2=0 then d else 9-d)) :
    ∀ i, i≤n → 2*encodeState (f i)+i%2∈table := by
  intro i
  induction i with
  | zero =>
    intro _hi
    have hstart := closedTable_seed d table hc
    simpa [hseed,seed,encodeState] using hstart
  | succ i ih =>
    intro hi
    have hi' : i<n := by omega
    have hm := ih (by omega)
    have hedge := bounded_step_mem_successorKeys (f i) (f (i+1)) d (i%2)
      (hb i (by omega)) (hb (i+1) hi) (by omega) (hs i hi')
    have hn := closedTable_successor d table hc
      (2*encodeState (f i)+i%2)
      (2*encodeState (f (i+1))+(1-i%2)) hm hedge
    have parity : (i+1)%2=1-i%2 := by omega
    simpa only [parity] using hn

/-- A checked closed table excludes a terminal path of every finite
length, without a width bound or an unproved search-completeness premise. -/
theorem closed_table_path_exclusion
    (d : Nat) (table : List Nat) (n : Nat) (f : Nat → FourEdgeState)
    (hc : closedTable d table=true)
    (hseed : f 0=seed)
    (hb : ∀ i, i≤n → FourEdgeBounded (f i))
    (hs : ∀ i, i<n → FourEdgeStep (f i) (f (i+1))
      (if i%2=0 then d else 9-d))
    (ht : terminalState (f n)) : False := by
  have hm := closed_table_path_invariant d table n f hc hseed hb hs n (by omega)
  have hn := closedTable_not_terminal d table hc (2*encodeState (f n)+n%2) hm
  have hdiv : (2*encodeState (f n)+n%2)/2=encodeState (f n) := by omega
  have hnot : ¬terminalState (f n) := by
    simpa only [hdiv,decodeState_encodeState (f n) (hb n (by omega))] using hn
  exact hnot ht

/-- The exact81-state d4 table retained by the root experiment. -/
def table4 : List Nat := [
  1338,1688,1709,1797,1978,2328,2349,6202,6552,6842,
  7192,14794,14818,15200,15434,15458,31633,32185,32273,34380,
  34404,34638,35020,35044,35278,38929,39481,39569,41789,41877,
  42429,42517,49085,49173,49725,49813,93845,94103,94485,94743,
  96186,96536,96826,97176,98618,98968,98989,99077,99258,99608,
  99629,103482,103832,104122,104472,112074,112098,112480,112714,112738,
  128913,129465,129553,131660,131684,131918,132300,132324,132558,136209,
  136761,136849,139069,139157,139709,139797,144050,146365,146453,147005,
  147093]

/-- The exact292-state d5 table retained by the root experiment. -/
def table5 : List Nat := [
  1188,1454,1542,1804,1828,2094,2182,6052,6318,6406,
  6668,6692,6958,7046,15086,15174,15726,15814,22053,22311,
  22693,22951,29349,29607,29989,30247,33000,33088,33640,33728,
  37864,37952,38504,38592,40296,40384,40936,41024,43085,43109,
  43725,43749,45160,45248,45800,45888,47949,47973,48589,48613,
  50381,50405,51021,51045,52558,52582,52844,52932,53198,53222,
  53484,55245,55269,55885,55909,57422,57446,57708,57796,58062,
  58086,58348,59854,59878,60140,60228,60494,60518,60780,61001,
  61025,61641,61665,62237,62261,62495,62519,62877,62901,63135,
  63159,64718,64742,65004,65092,65358,65382,65644,65865,65889,
  66505,66529,68297,68321,68937,68961,69533,69557,69791,69815,
  70173,70197,70431,70455,70725,70983,71365,71623,73161,73185,
  73801,73825,78021,78279,78661,78919,80376,80464,81016,81104,
  85240,85328,85880,85968,87672,87760,88312,88400,90461,90485,
  91101,91125,92474,92562,93114,93202,93847,94133,94487,94773,
  96036,96302,96390,96652,96676,96942,97030,98468,98734,98822,
  99084,99108,99374,99462,103332,103598,103686,103948,103972,104238,
  104326,112366,112454,113006,113094,119333,119591,119973,120231,126629,
  126887,127269,127527,130280,130368,130920,131008,135144,135232,135784,
  135872,137576,137664,138216,138304,140365,140389,141005,141029,142440,
  142528,143080,143168,144050,145229,145253,145869,145893,147661,147685,
  148301,148325,149838,149862,150124,150212,150478,150502,150764,152525,
  152549,153165,153189,154702,154726,154988,155076,155342,155366,155628,
  157134,157158,157420,157508,157774,157798,158060,158281,158305,158921,
  158945,159517,159541,159775,159799,160157,160181,160415,160439,161998,
  162022,162284,162372,162638,162662,162924,163145,163169,163785,163809,
  165577,165601,166217,166241,166813,166837,167071,167095,167453,167477,
  167711,167735,168005,168263,168645,168903,170441,170465,171081,171105,
  175301,175559,175941,176199,177656,177744,178296,178384,182520,182608,
  183160,183248]

theorem parameter_four_table_closed : closedTable 4 table4=true := by
  decide

theorem parameter_five_table_closed : closedTable 5 table5=true := by
  decide

/-- This is an anchored path exclusion, not a claim that the unanchored
interior relation is acyclic. Its two certificates use ordinary decide. -/
theorem anchored_four_edge_path_exclusion
    (d n : Nat) (f : Nat → FourEdgeState) (hd : d=4 ∨ d=5)
    (hseed : f 0=seed)
    (hb : ∀ i, i≤n → FourEdgeBounded (f i))
    (hs : ∀ i, i<n → FourEdgeStep (f i) (f (i+1))
      (if i%2=0 then d else 9-d))
    (ht : terminalState (f n)) : False := by
  rcases hd with rfl | rfl
  · exact closed_table_path_exclusion 4 table4 n f
      parameter_four_table_closed hseed hb hs ht
  · exact closed_table_path_exclusion 5 table5 n f
      parameter_five_table_closed hseed hb hs ht

/-- A full-cap alternating pattern ending in residue4 selects exactly
d4 at odd width or d5 at even width. This is a scalar implication only. -/
theorem terminal_residue_selects_parameter (d n : Nat) (hn : 0<n)
    (hlast : (if (n-1)%2=0 then d else 9-d)=4) :
    (d=4 ∧ n%2=1) ∨ (d=5 ∧ n%2=0) := by
  split at hlast <;> omega

theorem anchored_four_edge_last_residue_exclusion
    (d n : Nat) (f : Nat → FourEdgeState) (hn : 0<n)
    (hlast : (if (n-1)%2=0 then d else 9-d)=4)
    (hseed : f 0=seed)
    (hb : ∀ i, i≤n → FourEdgeBounded (f i))
    (hs : ∀ i, i<n → FourEdgeStep (f i) (f (i+1))
      (if i%2=0 then d else 9-d))
    (ht : terminalState (f n)) : False := by
  have hp := terminal_residue_selects_parameter d n hn hlast
  have hd : d=4 ∨ d=5 := by omega
  exact anchored_four_edge_path_exclusion d n f hd hseed hb hs ht

/-- Conditional attachment to one SAME positive304*k return. The existing
FourEdge theorem supplies bounded actual states and all actual local
steps. LEFT, RIGHT, the entire-cap alternating pattern, and the last-cell
condition are explicit premises, not consequences asserted here. -/
theorem returning_full_cap_anchored_four_edge_exclusion
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (d : Nat) (hw : 0<(R 0).length)
    (hleft : actualFourEdgeState k R 0=seed)
    (hright : terminalState (actualFourEdgeState k R (R 0).length))
    (hpattern : ∀ i, i<(R 0).length →
      cell (fullRow k R 6) (8+i)%9=(if i%2=0 then d else 9-d))
    (hlast : cell (fullRow k R 6) (8+((R 0).length-1))=4 ∨
      cell (fullRow k R 6) (8+((R 0).length-1))=13) : False := by
  let w := (R 0).length
  have hp := returning_phase_six_four_edge_steps k R hk h 0 w (by
    dsimp [w]
    omega)
  have hb : ∀ i, i≤w → FourEdgeBounded (actualFourEdgeState k R i) := by
    simpa only [Nat.zero_add] using hp.1
  have hs : ∀ i, i<w →
      FourEdgeStep (actualFourEdgeState k R i)
        (actualFourEdgeState k R (i+1)) (if i%2=0 then d else 9-d) := by
    intro i hi
    have he := hp.2 i hi
    simpa only [Nat.zero_add,Nat.add_zero,hpattern i hi] using he
  have hlastLabel : (if (w-1)%2=0 then d else 9-d)=4 := by
    have hlabel := hpattern (w-1) (by dsimp [w]; omega)
    rcases hlast with hl | hl
    · rw [hl] at hlabel
      exact hlabel.symm
    · rw [hl] at hlabel
      exact hlabel.symm
  exact anchored_four_edge_last_residue_exclusion d w
    (actualFourEdgeState k R) hw hlastLabel hleft hb hs hright

end NeutralNineCap.EightBulkAnchoredFourEdgeCertificates

#print axioms NeutralNineCap.EightBulkAnchoredFourEdgeCertificates.decodeState_bounded
#print axioms NeutralNineCap.EightBulkAnchoredFourEdgeCertificates.encodeState_decodeState
#print axioms NeutralNineCap.EightBulkAnchoredFourEdgeCertificates.decodeState_encodeState
#print axioms NeutralNineCap.EightBulkAnchoredFourEdgeCertificates.bounded_step_mem_successorStates
#print axioms NeutralNineCap.EightBulkAnchoredFourEdgeCertificates.closed_table_path_invariant
#print axioms NeutralNineCap.EightBulkAnchoredFourEdgeCertificates.closed_table_path_exclusion
#print axioms NeutralNineCap.EightBulkAnchoredFourEdgeCertificates.parameter_four_table_closed
#print axioms NeutralNineCap.EightBulkAnchoredFourEdgeCertificates.parameter_five_table_closed
#print axioms NeutralNineCap.EightBulkAnchoredFourEdgeCertificates.anchored_four_edge_path_exclusion
#print axioms NeutralNineCap.EightBulkAnchoredFourEdgeCertificates.terminal_residue_selects_parameter
#print axioms NeutralNineCap.EightBulkAnchoredFourEdgeCertificates.anchored_four_edge_last_residue_exclusion
#print axioms NeutralNineCap.EightBulkAnchoredFourEdgeCertificates.returning_full_cap_anchored_four_edge_exclusion
