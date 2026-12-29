# Independent review: Earlier000OneSixFourFourth

Selected source:2a116bd2160518e8f584bdc4ad69204a6c7c3101.
Selected audit:5b9eb22b367493c80bebf29e983ca424135f65db.
Original source:f15ff744adcc4f9476d2ea5d9ac8ac8aeab02a8d.
Author repair:268232c7aeafa4b925d1a18f383a980b7423b8a4.

Reviewer:/root/canonical_predecessors. The reviewer did not author this fourth-bound source or its repair. The reviewer did author canonical dependency066b201f; that involvement is disclosed. The selected source was not edited by the reviewer.

## Source API defect found and repaired

The original private width_four invoked by_contra. The selected imports resolve through the inverse and canonical modules to PrefixObstruction/Foundation and Std. The by_contra macro is provided by Batteries/Tactic/Init.lean, not the selected Std-only chain. The original defect was identified through source inspection, not a native error.

Primary versioned source evidence:
- https://github.com/leanprover/lean4/blob/v4.19.0/src/Init/Tactics.lean, Git blob9e6cd0481e279cbe64487714c4302317c99cc463.
- https://github.com/leanprover-community/batteries/blob/v4.19.0/Batteries/Tactic/Init.lean, Git blob1a959e1b32b812ab43126cf4698d5df38adfebb5.

The author replaced only the private width_four proof by a by_cases hFour split. The audit is unchanged. Both complete public theorem declarations and proof bodies are byte-identical to the original. The original source, first freeze and repair record remain in the input.

## Mathematical and API review

1. The physical theorem has exactly seven ordered inputs:q,L,ha,hL,h0,h1,h2. Its premise concerns the nextColumns prefix[1,6,4] of the SAME admissible q.
2. Its three conclusions are4<=L,5<=nextWidth(q,L),9<=nextColumns(q,L,3). It does not assume the fourth output entry is already active.
3. The full7 physical inverse is called with the same q,L,ha,hL,h0,h1,h2. Its11-conjunct result is destructured in the declared order, giving terminal carry1, widthL+1, q0=10,q1=14,q2=9 and all low/reflected carry facts.
4. The width helper's only nontrivial case is L=3. Symmetry at index0 equates q0 to q2, contradicting10 versus9. The index0 bound comes from ha.1. No center assumption is added.
5. After L>=4, both i=2 and i=3 are active source indices. The private arithmetic helpers establish these strict bounds.
6. folded_delay_update is used at index2. Its reflected carry indexL-1-2 is converted toL-3. The selected physical inverse supplies q2=9 and carry(q,L-3)=0, giving extended(q,L,L-3)=9.
7. The simplifier list reduces2+1, rewrites the reflected subtraction, substitutes q2 and the reflected carry, then removes+0. The residual literal9%10 is definitionally9.
8. folded_emission_overflow is used at index3 with the same terminal carry1. It gives nextColumns(q,L,3)=(q3+carry(q,3))%10+9. The ordinary low carry remains in the formula; it is not silently dropped.
9. Nonnegativity of the remainder yields the fourth coefficient lower bound9. The retained width equalitynextWidth=L+1 yields next width at least5.
10. The actual196 theorem has exactly nine ordered inputs:t,L,p,ht,hp,hL,h0,h1,h2. Its age premise is explicitly2<=t, matching the selected canonical two-parent provider.
11. The complete full9 canonical result supplies d,K at t-1 together with L=K+1, the active nextColumns-to-p map and the full physical q result. Its other witnesses/data are not substituted with unrelated rows.
12. canonical_admissible is applied to the SAME canonical hd. The supplied prefix at p is transported backwards through hMapQ at indices0,1,2, using their explicit active-index bounds.
13. The new physical bound applies to columnSum(d,K). Its next width is identified with L by composing hPhysicalQ.2.1 with hLK.symm.
14. The proof obtains L>=5 before invoking hMapQ at index3. Thus the final fourth-column transfer is inside the exact map's active range.
15. Both imported examples reproduce the full intended statements; arities7 and9 match. Neither adds a hidden center, tail-shape, modular, growth or occurrence premise.
16. Six private helpers occur; the largest declared Nat-parameter count is2. Neither public proof invokes omega or simp_all. Four public decide calls prove only fixed numeral inequalities.
17. No sorry, admit, custom axiom, unsafe declaration or native_decide occurs in the selected source/audit.

## Result

Independent source comparison:9/9 groups PASS on its first invocation, after the author's selected repair. No comparator was dispatched on the original source. The original static defect is retained rather than relabeled as a native failure.

Native compilation:0. Kernel replay:0. Imported-audit compilation:0. The source result remains uncompiled in this review. The review does not establish the theorem in Lean and does not resolve P196.
