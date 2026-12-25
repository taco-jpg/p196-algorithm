{
  "schema": "p196-r90-h-low-one-source-pullback-gap-and-algebra-v1",
  "status": "UNFORMALIZED_NEW_ALGEBRA; ENTRANCE_ONLY_NEWLY_ALLOCATED",
  "author": "/root/zero_gap_review",
  "examined_sources": [
    [
      "ZeroGapMarkerState21SourceExitLift",
      "131e77b6c9413127d2de7a864901ee244f9cbb46"
    ],
    [
      "ZeroGapMarkerState21SourceAlternation",
      "904e2e5ffb164039fa4b1c02b33fdda66544d053"
    ],
    [
      "ZeroGapMarkerState21SourceNeighbours",
      "1a697e7d6fec2473d9a9340e5da396d29e63c88d"
    ],
    [
      "ZeroGapSevenEightNextNine",
      "8597daf757136e093cf55c521ca057d76989a5db"
    ],
    [
      "ZeroGapSevenEightNineStrip",
      "ccc7fd7fea7ef97863b395037405b06bd1c5a2d5"
    ],
    [
      "ZeroGapSevenEightNineCentreExit",
      "82ae7db6e63b459c137e38347717dd87a1437665"
    ]
  ],
  "status_caveat": "131e/904/1a697/8597 are accepted. CCC7 and82ae are source/API reviewed and were native-pending when this algebra was written; no new result below is claimed Lean-verified.",
  "public_api_gap": [
    "Both public904 physical source-strip/centre theorems assume e(j+1)=4. The source/growth step and strip helpers are private. Its GrowthBoundary requires previousg9, low1 and inwardhigh0, which do not describe the new entrance.",
    "Public131e source_exit_lift requires previous source residue4or5 and emitted coefficient4or7or8. These are not available for a general H-low1 exit. Its physical adapter also assumes e(j+1)=4, and both actual physical lifting helpers are private.",
    "Public1a697 source_two_neighbour_restriction contains the literal equation4+10*c=G+5+b. Its physical adapter has the same e(j+1)=4 restriction.",
    "Accepted18df physical_nonempty_marker_neighbour_restrictions applies and supplies A=q(j+1) in{5,7,8,14,16,17} in the q_j4 branch; it does not expose the new exact E/A/B correlation.",
    "Accepted8597 retains the same literal q/g/e history, two-growth facts, actual joint support, H-low1 entrance and K-low1. It exposes all required Foundation/IncomingCarry/Neighbour public APIs transitively.",
    "Reuse Foundation.next_column_overflow_interior, folded_carry_transition, carry_bounded and NormalizationBridge.admissible_next, plus IncomingCarry.column_transfer_ne_iff. No accepted carry-reset theorem or H-low0 result is re-enumerated."
  ],
  "setup": {
    "assumptions": "Exactly the8597 q_j4 full-source wrapper: j>=6, q prefix9,9,10,9 and neutral collar, j<L-4, actual two growths followed by three nongrowths/global final-small; F=e(j+1) in{7,8}; e(j+2)=9.",
    "rows": "g=nextColumns q L,W=L+1;e=nextColumns g W,N=L+2;u=j+2.",
    "variables": {
      "A": "q(j+1)",
      "B": "q u",
      "G": "g(j+1)",
      "V": "g u",
      "F": "e(j+1)",
      "p": "carry q u=A/10",
      "r": "carry q(L-u)",
      "s": "carry q(L-(u+1))",
      "t": "carry q(u+1)",
      "R": "carry g(W-u)",
      "S": "carry g(W-(u+1))",
      "D": "carry g(u+1)"
    },
    "auxiliary_actual_ports": "aHigh=carry q(L-j-1)=(A+r)/10; c=carry g u=(G+1)/10; b=carry g(W-j-1)=(G+R)/10."
  },
  "exact_entrance_equations": [
    "G+10*p=A+4+(A+r)/10",
    "F+10*((G+1)/10)=G+5+(G+R)/10",
    "V+10*(t+(A+r)/10)=B+A+p+r",
    "9+10*(D+(G+R)/10)=V+G+(G+1)/10+R",
    "p=A/10; t=(B+p)/10; r=(B+s)/10; D=(V+(G+1)/10)/10; R=(V+S)/10"
  ],
  "narrow_derivation": [
    "The accepted A-set gives G9 forA5/14,G11 forA7/16,G12 forA8/17. F7/8 excludesG9, and the second actual growth equation yields F7=>A7/16,G11;F8=>A8/17,G12. In both casesc=b=1,A=F+9*p,and(A+r)/10=p.",
    "The current source equation reduces to V+10*t=B+F+r. The e-nine equation becomesV+F+R=14+10*D.",
    "V9 is impossible because it would require F+R=5+10*D. Accepted non-nine carry reset givesD=R, andV=14-F+9*D.",
    "ForF7: V7or16. The actual source equations give t=r even in the B9 branch, andB=9*(D+t), henceB0/9/18. B9 forces t=p andD+p=1. Thus A7,B9 hasV16,t=r0, whileA16,B9 hasV7,t=r1.",
    "ForF8: the apparentV6 branch is impossible. IfB!=9, resett=r forcesB+2=9*t, henceB7,t1, contradictingt=(7+p)/10=0. B9 also fails the original equation. ThereforeV15,D=R1; B!=9 then gives t=r andB=7+9*t, henceB7/16."
  ],
  "new_entrance_allocation": {
    "root_direction": 6626,
    "claim": "p196-r90-seven-eight-source-entrance-lift",
    "owner": "90/fence1",
    "module": "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift",
    "sole_import": "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine",
    "audits": [
      "seven_eight_source_entrance_support",
      "physical_four_marker_seven_eight_source_entrance"
    ],
    "physical_type": "Preserve exact8597 header and eight conclusions, append correlated SourceEntranceSupport on the same actual A/B/G/V/p/t/r/D/R.",
    "status": "Authoring authorized by root; no completed source/native result exists at this note."
  },
  "separate_not_allocated_growth_strip": {
    "phase": "r_i=if(i-(j+1))%2=0 thenF-5 else14-F.",
    "proposed_conclusion": "For j+1<=i<v with e_i9 on[j+2,v): g_i=r_i+9*carry g(i+1) and carry g(i+1)=carry g(W-i). Residues alternate2/7 inF7 and3/6 inF8.",
    "seed": "g(j+1)=F+4=(F-5)+9*carry g(j+2), andcarry g(j+2)=carry g(W-j-1)=1.",
    "step": "Previousg=a+9*p withmatchedp=carry g i=carry g(W-i+1) and1<=a<=8. e_i9 reduces toB+a+b=9+10*t. B9 would forcea+b=10*t, impossible. Accepted reset givest=b andB=(9-a)+9*t.",
    "closed_cut": "For j+2<=i<=v, carry g i=carry g(W-i+1). The reflected+1 is essential.",
    "api_gap": "904's matching helper is private and specializesa4/5. A distinct application may use the accepted public reset directly; no export-only native edit is proposed."
  },
  "separate_not_allocated_exit": {
    "same_witness": "Use the same82ae first-exit witness, never a second independently selected one.",
    "variables": "a=carry g v=carry g(W-v+1);r=r_(v-1);Gv=g v;d=carry g(v+1);b=carry g(W-v);s=carry g(W-(v+1)).",
    "equation": "e(v)+10*d=Gv+r+b, withactuald=(Gv+a)/10 andb=(Gv+s)/10.",
    "non_nine": "IfGv!=9, acceptedreset givesd=b andGv+r=e(v)+9*b.",
    "nine_exception": "IfGv9, exit>=10 andr<=7 force d=a=0, thene(v)=9+r+b. The actual high bit remains; oldGv4/7/8 cannot be assumed.",
    "odd_e_centre": "IfN=2*v+1 thenW=2*v andL=2*v-1. g symmetry givesGv=g(v-1)=r+9*a. The closed match givesa=d andb=a, hencee(v)=2*r. Intersectingr2/3/6/7 with82ae oddlabels10/12/18 leavesr6,e(v)12, soF8 and(v-j-2)%2=1,H-high0. F7 would exclude this odd e-centre and yield2*v<=L.",
    "status": "Root agrees with the algebra, but this is a separate future allocation, unformalized and dependent on proving the new g-strip."
  },
  "original_q_carry_warning": {
    "warning": "Do not infer a carry-free periodic original-q strip. At source coefficient9 the actual low/reflected carry resets may differ; later disappearance of those corrections is unproved.",
    "exact_obstruction": "With previous normalized source residuea andmatchedouterports, B9 satisfiesG+10*d=9+a+b. Unequalbitsd/b are algebraically possible whenG-a=-1or10. No complete-word witness or sufficiency claim for those later cases was investigated.",
    "safe_candidate_identity": "For i in[j+2,v), after the new matchedgstrip is proved: (q_i+2*q_(i-1)+q_(i-2)+carry q(L-i)+carry q(i-1))%9 = (carry q(i+1)+carry q(L-i+2))%9.",
    "derivation": "Add the actual q->g overflow equations at i andi-1; the matchedgstrip givesg_i+g_(i-1)=9+9*(carry g i+carry g(i+1)); reduce modulo9 while retaining all sourcecarry corrections."
  },
  "limitations": "Bounded exact-source/API review only; no all-repository novelty or ownership claim, broad table, actual196 wrapper, reachability/sufficiency, or global conjecture resolution.",
  "actions": {
    "native": 0,
    "ref_mutations": 0,
    "source_tree_edits": 0,
    "artifact_payloads": 0,
    "broad_tables": 0
  }
}
