return function(I){
 const H=new Function(I.files["hash_integrity.js"])(),J=p=>JSON.parse(I.files[p]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const records=[],ck=(name,pass,data={})=>records.push({name,pass:!!pass,...data});
 const pinOK=(b,p)=>typeof b==="string"&&H.utf8(b).length===p.bytes&&H.sha256(b)===p.sha256;
 const P=J("dependency_plan.json"),B=J("reference/prior56514_plan.json"),E=J("reference/acceptedEdge132_plan.json"),C=J("public_contracts.json").targets;
 const imports=s=>[...s.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 for(const [f,p]of Object.entries(I.subject_pins))ck("complete-file:"+f,pinOK(I.files[f],p),{pin:p});
 const heads=[[6,9,5,9],[14,10,4,5],[5,6,5,9]];
 for(let i=0;i<C.length;i++){
  const t=C[i],n=t.module.split(".").at(-1),s=I.files[n+".lean"],a=I.files[n+".full1.audit.lean"],e=t.theorem_endpoints[0],d=t.definition_endpoints[0];
  ck(n+":source",pinOK(s,t.source));ck(n+":audit",pinOK(a,t.audit));ck(n+":imports",eq(imports(s),t.imports));
  const h=[...s.matchAll(/^theorem (\S+)([\s\S]*?) := by/gm)];
  ck(n+":one-full-theorem",h.length===1&&h[0][1]===e.local_name&&h[0][2]===e.raw_type&&h[0][0].slice(0,-6)===e.header);
  ck(n+":one-predicate",(s.match(/^def /gm)||[]).length===1&&s.includes(d.full_declaration));
  const raw="\n    (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=["+heads[i].join(",")+"]) :\n    "+d.local_name+" t n d";
  ck(n+":no-public-room-clock-guard",raw===e.raw_type);
  ck(n+":full-theorem-audit",a.includes("example"+raw.replaceAll(d.local_name,"_root_."+d.name)+" :=")&&a.includes("_root_."+e.name+" t n d can head"));
  ck(n+":expanded-predicate-rfl",a.includes("("+d.body+") := rfl"));
  ck(n+":complete-axiom-prints",s.includes("#print axioms "+e.name)&&s.includes("#print axioms "+d.name)&&a.includes("#print axioms _root_."+e.name)&&a.includes("#print axioms _root_."+d.name));
  ck(n+":no-admissions-or-by-contra",!(/\b(?:sorry|admit|unsafe|by_contra|axiom)\b/.test(s)));
 }
 ck("three-full-and-three-definitions",C.length===3&&C.every(t=>t.full_theorem_count===1&&t.definition_count===1));
 ck("count153-6-3-162",Object.keys(P.providers).length===153&&Object.keys(P.pending_providers).length===6&&P.targets.length===3&&Object.keys(P.graph).length===162);
 for(const [m,r]of Object.entries(P.providers)){
  ck("literal-provider:"+m,eq(r,B.providers[m]??E.providers[m]));
  ck("exact-source-object:"+m,!!r.source.git_blob&&r.source.bytes>0&&!!r.object.git_blob&&r.object.bytes>0);
 }
 for(const [m,r]of Object.entries(B.pending_providers))ck("literal-pending:"+m,eq(r,P.pending_providers[m]));
 const bt=J("reference/Bound71110_plan.json").target;
 ck("bound-pending-target-literal",Object.entries(bt).every(([k,v])=>eq(P.pending_providers[bt.module][k],v)));
 ck("pending-object-none",Object.values(P.pending_providers).every(r=>!r.object));
 const all={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(t=>[t.module,t]))},order=new Map(P.topological_order.map((m,i)=>[m,i]));
 for(const [m,r]of Object.entries(all)){
  ck("graph-edges:"+m,eq(P.graph[m],r.imports)&&r.imports.every(d=>!d.startsWith("P196.")||(all[d]&&order.get(d)<order.get(m))));
  const body=I.files["reference/"+m+".lean.txt"];
  if(body!==undefined)ck("whole-reference-source-and-imports:"+m,pinOK(body,r.source)&&eq(imports(body),r.imports));
 }
 function close(m){const seen=new Set(),roots=new Set();function go(x){if(!x.startsWith("P196.")){roots.add(x);return;}if(seen.has(x))return;seen.add(x);all[x].imports.forEach(go);}go(m);return{nodes:[...seen].sort(),roots:[...roots].sort()};}
 const union=new Set(),expected=[[140,1,1,142],[140,2,2,144],[153,6,3,162]];
 P.targets.forEach((t,i)=>{const cl=close(t.module),q=P.per_target_closures[t.module];cl.nodes.forEach(m=>union.add(m));ck("minimal-target-closure:"+t.module,eq(q.modules,cl.nodes)&&eq([q.accepted_provider_count,q.pending_provider_count,q.target_count,q.node_count],expected[i]));});
 ck("no-unused-node",union.size===162&&Object.keys(all).every(m=>union.has(m)));ck("standard-roots",eq(P.standard_runtime_roots,["Lean","Std"]));
 const join=J("provider_metadata_join.json"),shared=Object.keys(E.providers).filter(m=>B.providers[m]);
 const triple=r=>({source:{bytes:r.source.bytes,sha256:r.source.sha256,git_blob:r.source.git_blob},object:{bytes:r.object.bytes,sha256:r.object.sha256,git_blob:r.object.git_blob},imports:r.imports});
 ck("121-shared-triples",shared.length===121&&shared.every(m=>eq(triple(E.providers[m]),triple(B.providers[m]))));
 ck("119-shared-whole-rows",shared.filter(m=>eq(E.providers[m],B.providers[m])).length===119);
 ck("two-metadata-forms-retained",join.alternate_representations.length===2&&join.alternate_representations.every(r=>eq(r.baseline_row,B.providers[r.module])&&eq(r.alternate_row,E.providers[r.module])&&!r.whole_row_equal));
 ck("unused15129-excluded",eq(join.excluded_unused_from_edge,["P196.Direct196Overflow.BFifteenTwelveNineReturn"])&&!P.providers["P196.Direct196Overflow.BFifteenTwelveNineReturn"]);
 const APIs=J("accepted_api_records.json");ck("36-complete-used-API-bodies",APIs.length===36);
 for(const r of APIs){
  const s=I.files["reference/"+r.module+".lean.txt"];
  ck("API-source:"+r.module+"."+r.name,pinOK(s,r.source));
  ck("API-declaration:"+r.module+"."+r.name,s.includes(r.whole_declaration)&&H.sha256(r.whole_declaration)===r.sha256&&H.utf8(r.whole_declaration).length===r.bytes&&r.header.startsWith(r.private?"private ":""));
 }
 const s=I.files["BSixNineFiveNineSelectedReturn.lean"],h=I.files["BFourteenTenFourFiveReturn.lean"],thin=I.files["BFiveSixFiveNineTerminalReturn.lean"],iv=J("parent_definition_inverse.json");
 const names=[...s.matchAll(/accepted6959Ten\[(\w+)\]/g),...h.matchAll(/accepted141045Ten\[(\w+)\]/g)].map(m=>m[1]);
 ck("all-Ten-aliases-private-and-qualified",names.every(n=>APIs.some(a=>a.label==="Ten"&&a.name===n&&a.private))&&s.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)")&&h.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
 ck("LastRows-private-actual-plus-nine-reuse",h.includes("accepted141045Last[growing_actual_plus_nine_balance]")&&APIs.some(a=>a.name==="growing_actual_plus_nine_balance"&&a.private));
 ck("6959-derived-own-width6",s.includes("have room6 : 6≤n")&&s.includes("(room : 6≤R)")&&s.includes("s R r canR room q0 q1"));
 ck("6959-source-corners",s.includes("R=5 ∨ R=6 ∨ R=7")&&s.includes("have roomR : 8≤R")&&s.includes("have center := adR.2.2.2.2 3"));
 ck("6959-exact-accepted-and-pending-selection",s.includes("BFifteenTwelveThirdGap.actual_fifteen_twelve_third_gap")&&s.includes("BSevenElevenTightening.actual_fifteen_three_third_le_six")&&s.includes("BSevenElevenTenFourthBound.actual_fifteen_three_two_fourth_le_fourteen"));
 ck("6959-free-actual-f",C[0].definition_endpoints[0].body.includes("carry (columnSum r R) (R-4)=f")&&C[0].definition_endpoints[0].body.includes("SevenColumn.carry 7 f=0"));
 ck("3121010-accepted-NG-exclusion",h.includes("three_twelve_nongrowing_prefix 10")&&h.includes("actual_one_large_impossible (t-1) R r olderPositive"));
 ck("3121010-raw-third1-and-reverse-D8",h.includes("actual_twelve_eighteen_small_impossible")&&h.includes("q 3=8 ∨ q 3=18")&&h.includes("change c=(q 3+f)/10 at reverse"));
 ck("all-four-full-cuts",["U","V","W","X"].every(w=>[1,2,3,4].every(i=>C[1].definition_endpoints[0].body.includes("actualState "+w+" (columnSum "+w.toLowerCase()+" "+w+") "+i+"="))));
 ck("same6959-composition",h.includes("(t-4) X x canX sourceX")&&C[1].definition_endpoints[0].body.includes("SixNineFiveNineEarlierAt (t-4) X x"));
 ck("clock-normalization-on-original-bodies",(h.match(/simpa only \[Nat.sub_sub,Nat.reduceAdd\] using body/g)||[]).length===3);
 ck("old-k0-exact-specialization",iv.specialized_parent_body===iv.original_generic_body.replace(/\bk\b/g,"0"));
 ck("old-witness-literal-conjunct",C[2].definition_endpoints[0].body.includes("("+iv.original_witness_body+")")&&iv.inverse_exact&&iv.exact_inverse_recovered_body===iv.specialized_parent_body);
 ck("thin-no-reselection",(thin.match(/BFiveSixFiveSelectedReturn\.previous_five_six_five_selected/g)||[]).length===1&&(thin.match(/BFourteenTenFourFiveReturn\.previous_fourteen_ten_four_five/g)||[]).length===1&&!thin.includes("previous_columns"));
 ck("thin-bounds-derived",thin.includes("have roomR := history.2.2.1")&&thin.includes("have clockR := history.2.2.2.1")&&C[2].definition_endpoints[0].body.endsWith("11≤n ∧ 9≤t"));
 const solve=new Function(I.files["local_scalar_program.js"])(),data=J("local_scalar_evidence.json");
 data.inputs.forEach(r=>ck("original-local-scalar:"+r.head.join(","),eq(solve(r.head),r.profiles),{profiles:r.profiles.length}));
 const raw=data.inputs.find(r=>eq(r.head,[6,9,5,9])).profiles,live=raw.filter(r=>r.mode==="G"&&r.head[1]===3&&r.head[2]<=6&&r.head[3]<=14);
 ck("raw6959-all16G",raw.filter(r=>r.mode==="G").length===16);
 ck("selected15327-both-final-bits",live.length===2&&live.every(r=>eq(r.head,[15,3,2,7]))&&eq(live.map(r=>r.far[3]).sort(),[0,1]));
 const correction=J("author/audit_generation_correction.json");
 ck("original-generated-audit-preserved",pinOK(I.files["author/initial_history_generated_audit.lean"],correction.original_audit)&&pinOK(I.files["BFourteenTenFourFiveReturn.full1.audit.lean"],correction.selected_audit)&&!correction.candidate_source_changed);
 ck("English-document",!/[\u3400-\u9fff]/.test(I.files["MATHEMATICAL_ARGUMENT.md"]));
 ck("no-native-replay-or-object-actions",["native_actions","accepted_provider_rebuilds","accepted_provider_replays","object_reads","object_acquisitions","restoration_actions","original_transition_queries"].every(k=>P[k]===0));
 const failed=records.filter(r=>!r.pass),assessments=J("mathematical_assessments.json");
 return {schema:"same5659-fresh-author-review-after-runtime-replacement-v1",status:failed.length?"AUTHOR_STATIC_FINDINGS":"AUTHOR_STATIC_PASS_SOURCE_ONLY",checks:records.length,passed:records.length-failed.length,failed:failed.length,records,assessment_count:assessments.length,assessments,independent_peer:false,native_actions:0,accepted_provider_replays:0,qualification:"Fresh author text, identity, API, graph and finite-local reproduction from exactly recovered source/audit/plan bodies. This is not Lean elaboration, native acceptance, or a reconstructed original report."};
};