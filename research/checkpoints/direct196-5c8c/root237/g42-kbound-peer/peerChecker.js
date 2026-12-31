return function peer(I,H,refs){
 const rows=[],failures=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(name,b)=>{rows.push({name,pass:!!b});if(!b)failures.push(name);};
 for(const [k,p]of Object.entries(refs.bodies))ck("whole-pin:"+k,eq(H.pin(I[k]),p));
 const P=JSON.parse(I.plan),B=JSON.parse(I.basis),D=JSON.parse(I.data),T=P.targets[0],C=T.contracts,S=I.source,F=I.full,A=I.imported,AP=JSON.parse(I.authorPacket),AR=JSON.parse(I.authorResult);
 ck("source:unsafe-free",!(/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(S)));
 ck("public:literal-body",S.includes("def LowKHead "+C[0].header+" :=\n  "+C[0].body));
 ck("full:literal-body",F.includes("LowKHead variant = ("+C[0].body+") := rfl"));
 ck("source:literal-theorem",S.includes("theorem actual_low_k_eighth_bound\n    "+C[1].header+" := by"));
 ck("full:literal-theorem",F.includes("example "+C[1].header+" :=\n  "+C[1].name+" "+C[1].arguments));
 ck("public:only-canonical-head-premises",C[1].arguments==="variant t n d can head");
 ck("public:exact-conclusion",C[1].header.endsWith("columnSum d n 7≤3 ∨ columnSum d n 7=9"));
 const heads=[[7,1,4,4,12,1,8],[7,5,18,18,16,1,8]],parents=[[3,10,11,11,15,10,3],[3,12,18,18,17,10,3]];
 ck("data:exact-two-heads",eq(D.roots,heads));
 ck("data:four-records",D.records.length===4);
 for(let i=0;i<2;i++){ck("data:raw-singleton:"+i,eq(D.records[i].row.word,heads[i])&&eq(D.records[i].row.all,[parents[i]])&&eq(D.records[i+2].row.word,parents[i]));}
 ck("data:original-four-locators",eq(D.records.map(r=>[r.origin,r.local_index,r.global_index]),[
 ["06055b00dfcdca0565455e6398066b4ac67aa8d7",1466,15819],
 ["06055b00dfcdca0565455e6398066b4ac67aa8d7",1498,15851],
 ["63671aacfc64f812f5ac32c10ed966f7cc5d53f9",459,16312],
 ["63671aacfc64f812f5ac32c10ed966f7cc5d53f9",490,16343]]));
 let rejected=0,good=0;
 for(const [i,r]of D.records.slice(2).entries()){
   ck("data:raw-count:"+i,r.row.all.length===[65,8][i]);
   for(const w of r.row.all){const bad=eq(w.slice(0,3),[1,15,5]),ok=w[0]===12&&(w[6]===1||w[6]===10);ck("data:complete-raw-shape:"+w.join("_"),bad||ok);if(bad)rejected++;else good++;}
   ck("data:raw-partition:"+i,eq(r.row.edges.concat(r.row.blocked).map(JSON.stringify).sort(),r.row.all.map(JSON.stringify).sort()));
 }
 ck("data:73=72+1",rejected===1&&good===72&&D.raw_two_step_paths===73);
 ck("source:raw-finite-complete",S.includes("fastPrefixPredecessors (LowKHead variant)=[lowLHead variant]")&&S.includes("(fastPrefixPredecessors (lowLHead variant)).all"));
 ck("source:Bool-kernel-checks",(S.match(/cases variant <;> decide \+kernel/g)||[]).length===2);
 ck("source:raw-disjunction-retained",S.includes("rcases rawShape with bad | good")&&S.includes("· exact good"));
 ck("source:invariant-on-same-older-row",S.includes("(t-2) B b canB (by omega)")&&S.includes("rw [bad] at invariant"));
 ck("source:executable-original-membership",S.includes("SevenColumn.Certificate.wordCode [1,15,5]")&&S.includes(").isSome = true)"));
 ck("source:no-saved-mask-use",!S.includes("initial_eighth_states")&&!S.includes("liftCandidates")&&!S.includes("propagate")&&!S.includes("cachedMask"));
 const indices=[[0,2],[0,3],[0,4],[0,5],[0,6],[1,6],[2,6],[3,6],[4,6],[5,6]];
 for(let h=0;h<2;h++)for(let n=3;n<=12;n++){const [i,j]=indices[n-3];ck("width:mirror:"+h+":"+n,i<n&&j<n&&n-1-i===j&&heads[h][i]!==heads[h][j]);}
 ck("width:ten-source-branches",(S.match(/have symmetric := ad\.2\.2\.2\.1/g)||[]).length===10);
 ck("width:derived13/19",S.includes("have room : 13≤n")&&S.includes("have clock : 19≤t := by omega"));
 ck("width:original-canonical-equality",S.includes("SevenColumnKernel.PalindromeBridge.canonical_unique can canU"));
 const a=I.template.indexOf("private theorem previous_raw"),b=I.template.indexOf("theorem actual_first_live_eighth_ne_one",a);
 ck("template:literal-except-macro",S.includes(I.template.slice(a,b).replaceAll("reuseG47FirstOriginal","reuseG42LowKOriginal")));
 ck("actual:two-same-factories",(S.match(/previous_raw (t |\(t-1\))/g)||[]).length===2);
 ck("actual:clock-normalization",S.includes("show t-1-1=t-2 by omega"));
 ck("actual:flat-L-same-width",S.includes("have exactA : A=n"));
 ck("actual:growing-M-explicit",S.includes("have b0 := shapeB.1")&&S.includes("OverflowNormalizationNine.outer_large_overflow"));
 ck("api:previous_columns",I.previous.includes("theorem previous_columns (t L : Nat) (d : Nat → Nat)"));
 ck("api:prefix_congr",I.previous.includes("private theorem prefix_congr (q r : Nat → Nat) (L k : Nat)"));
 ck("api:take_prefix",I.previous.includes("private theorem take_prefix (q : Nat → Nat) (k j : Nat)"));
 ck("api:complete-raw-membership",I.actualPrefix.includes("theorem actual_mem_prefixPredecessors (q : Nat → Nat) (L k : Nat)"));
 ck("api:clock2",I.clock.includes("(can : Canonical (orbit 196 t) d L) (afterTwo : 2≤t)"));
 ck("api:growing-emission-orientation",I.lift.includes("(q i+carry q i)%10+(q (i-1)+carry q (n-i))%10"));
 ck("api:flat-emission-orientation",I.foundation.includes("(q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10"));
 ck("api:reflected-recurrence",I.foundation.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"));
 ck("growing:actual-map7",S.includes("rw [mapB 7 (by omega),show (7:Nat)-1=6 by decide] at emitted7B"));
 ck("growing:both-M6-branches",S.includes("rcases b6 with one | ten"));
 ck("growing:bounded-reflected-bit",S.includes("have farBitB := carry_bounded (columnSum b B) B adB.2.2.1 (B-7)"));
 ck("growing:bound11",S.includes("have a7Bound : columnSum a A 7≤11"));
 ck("flat:low6-from-L5",S.includes("change (columnSum a A 5+carry (columnSum a A) 5)/10=1"));
 ck("flat:low7-zero",S.includes("have low7A : carry (columnSum a A) 7=0"));
 ck("flat:coefficient6-same-map",S.includes("rw [mapA 6 (by omega),d6,a6,low6A,show A-1-6=A-7 by omega] at emitted6A"));
 ck("flat:reflected7-one",S.includes("have far7A : carry (columnSum a A) (A-7)=1"));
 ck("flat:exact-reflected8",S.includes("rw [far7A,show A-1-7=A-8 by omega] at reverse7A"));
 ck("flat:coordinate7-same-map",S.includes("rw [mapA 7 (by omega),low7A,show A-1-7=A-8 by omega] at emitted7A"));
 ck("scalar:exact-domain",S.includes("(x b out : Nat) (bounded : x≤11) (bit : b≤1)\n    (reverse : 1=(x+b)/10)"));
 ck("scalar:exhaustive-three-values",S.includes("have casesX : x=9 ∨ x=10 ∨ x=11 := by omega"));
 ck("scalar:full-premises-applied",S.includes("reverse7A emitted7A"));
 ck("source:no-mem-cons-risk",!S.includes("List.mem_cons"));
 for(const [m,r]of Object.entries(P.providers))ck("literal-qualified:"+m,eq(r,B.providers[m]));
 ck("closure:85/0",P.provider_count===85&&Object.keys(P.providers).length===85&&P.pending_provider_count===0&&Object.keys(P.pending_providers).length===0);
 ck("closure:83+2",P.original_provider_count===83&&P.accepted_followon_provider_count===2);
 const all={...P.providers,[T.module]:T},seen=new Set(),walk=m=>{if(!P.graph[m]||seen.has(m))return;seen.add(m);P.graph[m].forEach(walk);};walk(T.module);
 ck("closure:literal-import-graph",Object.entries(all).every(([m,r])=>eq(P.graph[m],r.imports)));
 const order=new Map(P.topological_order.map((m,i)=>[m,i]));
 ck("closure:topological",Object.keys(all).every(m=>P.graph[m].every(d=>!all[d]||order.get(d)<order.get(m))));
 ck("closure:86/149",seen.size===86&&P.node_count===86&&P.project_import_edges===149&&Object.values(P.graph).flat().filter(x=>x.startsWith("P196.")).length===149);
 ck("source:literal-direct-imports",eq(T.imports,[...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1])));
 for(const c of C){ck("query:full:"+c.name,F.includes("#print axioms "+c.name));ck("query:import:"+c.name,A.includes("#check "+c.name)&&A.includes("#print axioms "+c.name));}
 ck("events:2/0/4/2",eq(P.ordered_native_events,[2,0,4,2])&&(S.match(/^#print axioms /gm)||[]).length===2&&(F.match(/^#print axioms /gm)||[]).length===2&&(A.match(/^#(?:check|print axioms) /gm)||[]).length===4);
 ck("full:counts",T.full_theorem_count===1&&T.predicate_bodies===1&&T.full_literal_declarations===2);
 ck("author:recorded204/0",AP.checks===204&&AP.failures===0&&AR.checks===204&&AR.failed.length===0&&AR.comparisons.every(r=>r.pass));
 ck("status:source-only",P.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
 ck("status:no-execution",P.native_actions===0&&P.provider_replays===0&&P.new_inverse_values===0&&P.new_pruning_rounds===0);
 return{schema:"p196-g42-low-k-distinct-peer-result-v1",status:failures.length?"FINDING":"PASS_SOURCE_API_REVIEW",checks:rows.length,failed:failures.length,failures,details:rows,author_checks_recorded_not_replayed:204,qualification:I.qualification};
};
