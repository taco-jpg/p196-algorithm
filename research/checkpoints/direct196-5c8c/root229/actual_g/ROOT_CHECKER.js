return function(X) {
const H=new Function(X.integrity)(),C=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ck=(name,pass)=>C.push({name,pass:!!pass});
const S=X.source,F=X.full,I=X.imported,P=X.plan,T=P.targets[0],K=T.contracts[0],A=X.author_inputs;
for(const [role,body,pin] of [["source",S,T.source],["full",F,T.audit],["imported",I,T.imported_audit]])ck("whole_"+role,eq(H.pin(body),pin));
ck("exact_selected_source",T.source.git_blob==="115b8169fd5d79b531005314177c1a053b725ea4");
ck("one_target_public_theorem",(S.match(/^theorem /gm)||[]).length===1&&(S.match(/^def /gm)||[]).length===0&&T.contracts.length===1);
ck("source_complete_type",S.includes("theorem actual_ten_fifteen_one_live_parents\n    "+K.header+" := by"));
ck("full_complete_type",F.includes("example "+K.header+" :=\n  "+K.name+" "+K.arguments+"\n"));
ck("imported_literal",I==="import "+T.module+"\n#check "+K.name+"\n#print axioms "+K.name+"\n");
ck("no_escape",!(/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(S)));
ck("unconditional_caller",K.header.slice(0,K.header.indexOf(" :\n    14≤n"))==="(t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 7=[10,15,1,16,16,7,11])");
ck("only_derived_clock_width",K.header.includes("14≤n ∧ 21≤t ∧")&&S.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&S.includes("PalindromeBridge.canonical_unique can canU"));
const q=[10,15,1,16,16,7,11];
for(let n=3;n<=12;n++){const i=n<=7?0:n-7,j=n-1-i;ck("in_width_symmetry_"+n,i<n&&j<n&&i>=0&&j>=0&&i<7&&j<7&&q[i]!==q[j]&&S.includes("show n-1-"+i+"="+j+" by omega,h"+i+",h"+j));}
ck("odd_middle13",S.includes("ad.2.2.2.2 6 (by omega) (by omega)")&&q[6]%2===1);
ck("all5_predecessors",S.match(/:=\n    previous_filtered /g).length===5);
ck("oldest_clock_and_width_suffice",21-5>=2&&14-5>=8);
const rows=[["a","A",1,"n","d","n"],["b","B",2,"A","a","A"],["c","C",3,"B","b","B"],["e","E",4,"C","c","C"],["f","F",5,"E","e","E"]];
for(const [r,w,k,v,prev,pw]of rows){
 ck("same_canonical_"+k,K.header.includes("Canonical (orbit 196 (t-"+k+")) "+r+" "+w));
 ck("same_width_map_"+k,K.header.includes("nextWidth (columnSum "+r+" "+w+") "+w+"="+v));
 ck("same_full_map_"+k,K.header.includes("(∀ i,i<"+v+" → nextColumns (columnSum "+r+" "+w+") "+w+" i=columnSum "+prev+" "+pw+" i)"));
}
ck("original_previous_supplier",H.pin(A.previous).git_blob==="0627fd8413ed702cf77112898a4be969d1be6e7b"&&S.includes("previous_columns\n      t n d (by omega) can"));
ck("same_actual_clock_filter",S.includes("actual_prefix_mem_from_two\n      (t-1) K e canE (by omega)")&&S.includes("exact invariant.2"));
ck("same_full_map_to_raw",S.includes("actual_mem_prefixPredecessors (columnSum e K) K 7")&&S.includes("(columnSum d n) n 7 (by omega) maps")&&S.includes("fastPrefixPredecessors_mem_iff.mpr original"));
ck("filter_take3_exact",S.includes("((wordPrefix (columnSum e K) 7).take 3)")&&S.includes("reuseLiveParentOriginal[take_prefix]"));
ck("five_memberships_same_chain",S.includes("memberB memberC memberE memberF")&&S.includes("raw_growing_parent (wordPrefix (columnSum a A) 7) rawA"));
ck("exact_finite_source",H.pin(A.finite_source).git_blob==="a0534cbcd4b190300e26ff1b2f9e40b6998f2634");
ck("finite_full_target_literal",eq(P.pending_providers["P196.Direct196Overflow.COneAOneLiveParentFinite"],A.finite_plan.targets[0]));
ck("finite_live_heads",A.finite_source.includes("[[14,2,8,9,8,5,0],\n   [14,11,17,18,8,14,0],\n   [14,11,17,18,17,5,0]]"));
ck("actual_H_head",K.header.includes("wordPrefix (columnSum a A) 7=[5,7,10,17,17,13,5]"));
ck("actual_J_live_only",K.header.includes("wordPrefix (columnSum b B) 7 ∈ LiveParentHeads"));
ck("actual_H_non_growth",K.header.includes("carry (columnSum a A) A=0 ∧ A=n")&&S.includes("outer_small_no_overflow"));
ck("actual_J_growth",K.header.includes("carry (columnSum b B) B=1 ∧ B+1=A")&&S.includes("OverflowNormalizationNine.outer_large_overflow"));
ck("actual_H_cut",K.header.endsWith("carry (columnSum a A) 7=0 ∧ carry (columnSum a A) (A-7)=0"));
ck("same_emission_reflected_cut",S.includes("folded_emission_no_overflow (columnSum a A) A 6")&&S.includes("rw [mapA 6 (by omega),a6,low6A,g6] at emitted")&&S.includes("A-1-6=A-7"));
ck("carry_definition_qualified",S.includes("simp only [DecimalDigits.carry,firstA,a1,a2,a3,a4,a5]"));
const carries=[0];for(const x of [5,7,10,17,17,13,5])carries.push(Math.floor((x+carries[carries.length-1])/10));
ck("cut6_one_cut7_zero",carries[6]===1&&carries[7]===0);
ck("emission11_forces_far0",[0,1].filter(b=>(5+1)%10+(5+b)%10===11).join(",")==="0");
ck("no_finite_enumeration_in_actual_proof",!S.includes("decide +kernel")&&!S.includes("fastPrefixPredecessors ["));
const originalNames=Object.keys(A.originals);ck("83_literal_originals",originalNames.length===83&&originalNames.every(k=>eq(P.providers[k],X.trusted_providers[k])));
const clock=P.providers["P196.Direct196Overflow.ActualPrefixFromTwo"];
ck("clock_source_original",eq(clock.source,X.clock_source_pin)&&H.pin(A.clock_source).git_blob===X.clock_source_pin.git_blob);
ck("clock_object_original",eq(clock.object,X.clock_object));
ck("clock_not_recompiled",clock.authority.provider_replay_allowed===false);
ck("84providers1pending1target",Object.keys(P.providers).length===84&&Object.keys(P.pending_providers).length===1&&P.targets.length===1);
ck("literal_imports",eq(S.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),T.imports));
const all={...P.providers,...P.pending_providers,[T.module]:T},seen=new Set();let edges=0;for(const n of P.topological_order){const imports=P.graph[n];ck("graph_"+n,!!all[n]&&eq(all[n].imports,imports)&&imports.every(k=>!k.startsWith("P196.")||seen.has(k)));seen.add(n);edges+=imports.filter(k=>k.startsWith("P196.")).length;}
ck("86nodes150edges",seen.size===86&&Object.keys(all).length===86&&edges===150&&P.node_count===86&&P.project_import_edges===150);
ck("events1_0_2_1",eq(P.ordered_native_events,[1,0,2,1]));
ck("no_execution_credit",P.native_actions===0&&P.provider_replays===0&&P.object_acquisitions===0&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
const failed=C.filter(x=>!x.pass);return{schema:"p196.actual-g-join-root-peer-result.v1",status:failed.length?"FAIL_SOURCE_API_REVIEW":"PASS_SOURCE_API_REVIEW_UNCOMPILED",passed:C.length-failed.length,failed:failed.length,checks:C,native_calls:0};
};
