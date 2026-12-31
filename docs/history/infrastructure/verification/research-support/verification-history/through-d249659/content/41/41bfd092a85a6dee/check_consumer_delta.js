const checks=[];
const need=(id,pass,details)=>checks.push({id,pass:!!pass,...(details===undefined?{}:{details})});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const S=I.selected.source,O=I.original.source,F=I.selected.full,A=I.selected.imported,E=I.expected;
const D=JSON.parse(I.selected.inverse),P=JSON.parse(I.selected.plan),OP=JSON.parse(I.original.plan);
const P0=JSON.parse(I.parents.p0.plan),P1=JSON.parse(I.parents.p1.plan),T=P.targets[0];
const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
const prints=s=>[...s.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
function decl(src,kind,name){const start=src.indexOf(kind+" "+name+"\n");if(start<0)return null;const rest=src.slice(start);const stop=/\n(?:(?:private|protected|noncomputable)\s+)*(?:def|theorem|end)\s|\n#print\b/.exec(rest);return (stop?rest.slice(0,stop.index):rest).trimEnd();}
function group(src,marker){const start=src.indexOf(marker);if(start<0)return null;let depth=0;for(let i=start;i<src.length;i++){if(src[i]==="(")depth++;if(src[i]===")"&&--depth===0)return src.slice(start,i+1);}return null;}
function binderNames(header){let depth=0,start=0;const out=[];for(let i=0;i<header.length;i++){if(header[i]==="("){if(!depth)start=i+1;depth++;}else if(header[i]===")"){depth--;if(!depth){const b=header.slice(start,i),k=b.indexOf(":");if(k>0)out.push(...b.slice(0,k).trim().split(/\s+/));}}}return out;}
function callArgs(src,marker,count){const begin=src.indexOf(marker);if(begin<0||src.indexOf(marker,begin+1)>=0)return null;let pos=begin+marker.length,args=[];const opens="([{⟨",closes=")]}⟩";while(args.length<count){while(/\s/.test(src[pos]||"")&&pos<src.length)pos++;const start=pos;if(opens.includes(src[pos])){const stack=[src[pos++]];while(stack.length&&pos<src.length){const ch=src[pos++];if(opens.includes(ch))stack.push(ch);else if(closes.includes(ch)){if(opens.indexOf(stack.pop())!==closes.indexOf(ch))throw Error("unbalanced call");}}}else{while(pos<src.length&&!/\s/.test(src[pos]))pos++;}if(pos===start)return null;args.push(src.slice(start,pos));}return args;}
for(const[k,b,p]of [["source",S,E.source],["full",F,E.full],["imported",A,E.imported],["inverse",I.selected.inverse,E.inverse],["plan",I.selected.plan,E.plan],["original",O,E.original_source]])need(k+"_pin",eq(H.pin(b),p));
need("exact_12_edits",D.edits.length===12);
let fw=O;D.edits.forEach((e,i)=>{need("forward_count_"+i,fw.split(e.before).length-1===e.count);fw=fw.split(e.before).join(e.after);});
need("whole_forward_exact",fw===S);
let inv=S;for(let i=D.edits.length-1;i>=0;i--){const e=D.edits[i];need("inverse_count_"+i,inv.split(e.after).length-1===e.count);inv=inv.split(e.after).join(e.before);}
need("whole_inverse_exact",inv===O&&D.inverse_recovers_original===true);
need("delta_pin_joins",eq(D.original,E.original_source)&&eq(D.selected,E.source));
need("no_unexpected_holes",!/(^|\W)(sorry|admit|axiom|unsafe|native_decide|by_contra)(\W|$)/m.test(S));
need("no_new_computation",!/(#eval|lookupC|decide\s*\+kernel|FwdW3)/.test(S));
need("exact_imports",eq(imports(S),["Lean","P196.Direct196Overflow.BTwelveSecondThirteenNineGrowingCuts","P196.Direct196Overflow.BFifteenZeroGrowingUpperCuts","P196.Direct196Overflow.BFifteenNineFifteenResidualCuts"]));
need("target_module_and_imports",T.module===E.module&&eq(T.imports,imports(S)));
const publicNames=[...S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
const definitionNames=[...S.matchAll(/^def ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
need("three_public_names",eq(publicNames,E.theorem_names));need("two_definition_names",eq(definitionNames,E.definition_names));
const argumentLists=[["t","n","a","u","d","history"],["t","n","u","d","history"],["t","n","u","d","room","ubit","can","head"]];
for(let i=0;i<publicNames.length;i++){const n=publicNames[i],d=decl(S,"theorem",n),head=d.slice(("theorem "+n).length,d.indexOf(" := by"));need("full_type_audit_"+i,F.includes("example"+head+" := by\n  exact "+E.namespace+"."+n+" "+argumentLists[i].join(" ")));need("public_arguments_"+i,eq(binderNames(head),argumentLists[i])&&argumentLists[i].length===E.public_argument_counts[i]);}
need("inner_input_is_original_growing_history",decl(S,"theorem",publicNames[0]).includes("_root_.Direct196Overflow.BTwelveSecondThirteenNineGrowingCuts.TwelveSecondThirteenNineGrowingCutsAt\n      t n a u d"));
need("outer_input_is_original_growing_history",decl(S,"theorem",publicNames[1]).includes("_root_.Direct196Overflow.BTwelveSecondThirteenNineGrowingCuts.ThirteenFiveNineFifteenGrowingCutsAt\n      t n u d"));
const oldEntry=decl(O,"theorem","previous_thirteen_five_nine_fifteen_growing_cuts").split(" := by")[0];
const newEntry=decl(S,"theorem",publicNames[2]).split(" := by")[0].replaceAll("_all_growing_cuts","_growing_cuts").replaceAll("ThirteenFiveNineFifteenAllGrowingCutsAt","ThirteenFiveNineFifteenGrowingCutsAt");
need("actual_public_entry_exact_premises",newEntry===oldEntry);
const pairs=[[definitionNames[0],"TwelveSecondThirteenNineGrowingCutsAt","(\n    b<2"],[definitionNames[1],"ThirteenFiveNineFifteenGrowingCutsAt","(\n    a<2"]];
for(let i=0;i<pairs.length;i++){const[n,o,marker]=pairs[i],d=decl(S,"def",n),old=decl(O,"def",o),g=group(d,marker),og=group(old,marker);need("whole_original_witness_group_"+i,g!==null&&g===og);const body=d.slice(d.indexOf(" :=\n")+4).trimEnd();need("complete_expanded_definition_audit_"+i,F.includes(body+"\n    ) := by rfl"));need("definition_has_no_helper_"+i,!/^(?:private )?theorem /m.test(body));}
const inner=decl(S,"def",definitionNames[0]),outer=decl(S,"def",definitionNames[1]);
const constraints="(p=0 → 1≤b+c) ∧\n      (p=1 → b+c≤1) ∧\n      (p=0 → j=0 → b≠c → f=1) ∧\n      (p=0 → j=1 → b=1 → c=1 → f=0) ∧\n      (p=1 → b≠c → f=0)";
need("five_constraints_in_predicate",inner.includes(constraints));
need("five_constraints_in_proof",S.split(constraints).length===3);
need("universal_same_z_R_b_u",inner.includes("∀ p j c f : Nat,")&&inner.includes("wordPrefix (columnSum z R) 5=\n        [15,9*p,6+9*j,3+5*b+9*c,7+u-5*b+9*f]"));
need("same_inner_reconstruction",S.includes("⟨can,head,aBit,uBit,width,clock,y,K,b,z,R,retained,zeroHistory,selected,cuts⟩"));
need("same_outer_reconstruction",S.includes("⟨can,head,uBit,width,clock,y,K,z,R,w,W,a,k,oldBody,refined,zeroCase⟩"));
need("outer_same_w_predicate",outer.includes("TwelveSecondThirteenNineAllGrowingCutsAt (t-3) W a u w ∧\n    (a=0 → u=0)"));
need("free_terminal_h_literal",inner.includes("h<2 ∧")&&inner.includes("carry (columnSum z R) (R-5)=h")&&inner.includes("SevenColumn.carry (7+u-5*b+9*f) h=f"));
need("old_cuts_consumed_not_reproved",S.includes("have prior := oldCuts p j c f pBit jBit cBit fBit order headZ")&&!S.includes("actual_fifteen_zero_or_nine_parameter_restrictions"));
const bindings=[
["have prior := oldCuts",["p","j","c","f","pBit","jBit","cBit","fBit","order","headZ"]],
["_root_.Direct196Overflow.BFifteenZeroGrowingUpperCuts.actual_fifteen_zero_parameter_restrictions",["(t-2)","R","j","b","u","c","f","z","(by omega)","jBit","bBit","uBit","cBit","fBit","canZ","zeroHead"]],
["_root_.Direct196Overflow.BFifteenNineFifteenResidualCuts.actual_fifteen_nine_fifteen_cross_upper_zero",["(t-2)","R","b","u","c","f","z","(by omega)","bBit","uBit","cBit","fBit","canZ","oneHead"]],
["have refined := refine_twelve_second_thirteen_nine_all_growing_cuts",["(t-3)","W","a","u","w","earlier"]],
["_root_.Direct196Overflow.BTwelveSecondThirteenNineGrowingCuts.previous_thirteen_five_nine_fifteen_growing_cuts",["t","n","u","d","room","ubit","can","head"]],
["exact refine_thirteen_five_nine_fifteen_all_growing_cuts",["t","n","u","d","history"]]
];
bindings.forEach(([m,args],i)=>need("ordered_call_"+i,eq(callArgs(S,m,args.length),args)));
need("59_ordered_arguments",bindings.reduce((n,x)=>n+x[1].length,0)===59);
need("positive_pair_both_j_cases",S.includes("rcases (show j=0 ∨ j=1 by omega) with jzero | jone")&&S.includes("exact (zeroCuts pzero).1 jzero")&&S.includes("exact prior.1 pzero jone"));
need("one_cross_uses_order",S.includes("intro pone\n      have jone : j=1 := by omega")&&S.includes("simpa [pone,jone] using headZ"));
need("same_original_five_constructor",S.includes("⟨positivePair,prior.2.1,prior.2.2,\n      (fun pzero => (zeroCuts pzero).2),oneCross⟩"));
const p0=decl(I.parents.p0.source,"theorem","actual_fifteen_zero_parameter_restrictions"),p1=decl(I.parents.p1.source,"theorem","actual_fifteen_nine_fifteen_cross_upper_zero");
need("p0_whole_API_in_full_audit",I.parents.p0.full.includes(p0.slice(p0.indexOf("\n"),p0.indexOf(" := by"))));
need("p1_whole_API_in_full_audit",I.parents.p1.full.includes(p1.slice(p1.indexOf("\n"),p1.indexOf(" := by"))));
need("p0_16_arguments",binderNames(p0.split(" := by")[0]).length===16);
need("p1_14_arguments",binderNames(p1.split(" := by")[0]).length===14);
need("p0_exact_conclusion",p0.includes("(j=0 → 1≤b+c) ∧ (j=1 → b=1 → c=1 → f=0)"));
need("p1_exact_conclusion",p1.includes("b≠c → f=0"));
need("two_parent_source_pins",eq(H.pin(I.parents.p0.source),E.p0_source)&&eq(H.pin(I.parents.p1.source),E.p1_source));
const endpoints=[...publicNames,...definitionNames].map(n=>E.namespace+"."+n);
for(const[n,b]of [["source",S],["full",F],["imported",A]])need(n+"_five_exact_queries",eq(prints(b),endpoints));
need("full_five_complete_examples",(F.match(/^example\b/gm)||[]).length===5);
need("audit_module_scope",eq(imports(F),[E.module])&&eq(imports(A),[E.module])&&F.includes("open "+E.namespace+"\n"));
need("query_contract",eq(E.gate_queries,[5,0,5,5]));
need("source_only_target",P.status==="SOURCE_ONLY_UNCOMPILED"&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
need("target_full3_pred2",T.full_theorems===3&&T.predicate_bodies===2&&eq(T.theorem_endpoints,endpoints.slice(0,3))&&eq(T.definition_endpoints,endpoints.slice(3)));
need("target_pin_joins",eq(T.source,E.source)&&eq(T.audit,E.full)&&eq(T.imported_audit,E.imported));
need("current_count_disclosure",Object.keys(P.providers).length===125&&P.retained_canonical_provider_count===124&&P.local_verified_provider_count===1&&Object.keys(P.pending_providers).length===10);
need("original124_count",Object.keys(OP.providers).length===124);
for(const[m,r]of Object.entries(OP.providers))need("literal_original_provider_"+m,eq(P.providers[m],r));
const lateModule="P196.Direct196Overflow.BThreeThreeThreeLateExclusion";
const a0Module="P196.Direct196Overflow.BThreeZeroEighteenSixTenReturn";
const originalModule="P196.Direct196Overflow.BThirteenFiveNineFifteenReturn";
const overlays=P.explicit_current_overlays;
need("exact_three_overlays",eq(Object.keys(overlays),["late333","a0","original135915"]));
for(const[k,m]of [["late333",lateModule],["a0",a0Module],["original135915",originalModule]])need("frozen_historical_row_"+k,eq(overlays[k].historical_pending_row,OP.pending_providers[m]));
const L=JSON.parse(I.current_metadata.late_row),LA=JSON.parse(I.current_metadata.late_authority);
need("whole_selected_local_row",eq(P.providers[lateModule],L));
need("local_row_pin",eq(H.pin(I.current_metadata.late_row),overlays.late333.selected_local_row));
need("actual_authority_pin",eq(H.pin(I.current_metadata.late_authority),overlays.late333.original_acceptance)&&eq(H.pin(I.current_metadata.late_authority),L.authority.component_acceptance));
need("whole_original_authority",eq(L.authority.original_acceptance_record,LA));
need("local_qualified_status",L.status==="LOCAL_FOUR_GATE_VERIFIED"&&LA.status==="LEAN_VERIFIED_LOCAL_FOUR_GATES");
need("local_object_source_imports",eq(L.object,LA.object)&&eq(L.imports,LA.imports)&&L.source.git_blob===LA.source.git_blob&&L.source.sha256===LA.source.sha256&&L.source.bytes===LA.source.bytes);
need("original_actual_stage_summary",LA.ordered_actual_stages.length===4&&LA.ordered_actual_stages.every(x=>x.status==="PASS"&&x.returncode===0&&x.protected_unchanged===true));
need("no_registry_promotion",overlays.late333.canonical_registry_promotion===false&&LA.canonical_pool_admission===false&&LA.current1053_registry_modified===false);
need("late_only_new_provider",eq(Object.keys(P.providers).filter(m=>!Object.hasOwn(OP.providers,m)),[lateModule]));
need("late_removed_from_pending",!Object.hasOwn(P.pending_providers,lateModule));
const a0=P.pending_providers[a0Module],a0peer=JSON.parse(I.current_metadata.a0_peer),a0delta=JSON.parse(I.current_metadata.a0_second_delta);
const a0base=JSON.parse(JSON.stringify(a0));delete a0base.proof_successor;a0base.source=OP.pending_providers[a0Module].source;
need("a0_exact_source_metadata_overlay",eq(a0base,OP.pending_providers[a0Module]));
need("a0_selected_source",eq(a0.source,overlays.a0.selected_source)&&eq(a0.source,a0delta.successor)&&a0.source.git_blob===a0peer.selected_source);
need("a0_still_pending",a0.status==="SOURCE_ONLY_UNCOMPILED"&&a0.object===null&&overlays.a0.status==="SOURCE_ONLY_UNCOMPILED");
need("a0_peer_exact",eq(H.pin(I.current_metadata.a0_peer),a0.proof_successor.selected_source_peer)&&a0peer.status==="PASS_SOURCE_DELTA_ONLY_UNCOMPILED"&&a0peer.checks.passed===44&&a0peer.checks.failed===0);
need("a0_delta_exact",eq(H.pin(I.current_metadata.a0_second_delta),a0.proof_successor.second_delta)&&a0delta.public_statements_unchanged===true&&a0delta.imports_unchanged===true);
need("both_consumed_originals_retained",eq(overlays.a0.consumed_sources,["3c9a58a9b06971dcd8228fa4a5c798704f44dbde","5a810e0f284330b9b08299990785dd83349735ea"])&&a0.proof_successor.original_consumed_source===overlays.a0.consumed_sources[0]&&a0.proof_successor.intermediate_consumed_source===overlays.a0.consumed_sources[1]&&overlays.a0.reentry_forbidden===true);
need("neither_failed_source_selected",![...Object.values(P.providers),...Object.values(P.pending_providers),...P.targets].some(r=>overlays.a0.consumed_sources.includes(r.source.git_blob)));
const old135=P.pending_providers[originalModule],restored135=JSON.parse(JSON.stringify(old135));delete restored135.imported_audit;delete restored135.audit_addendum;
need("135915_exact_additive_metadata",eq(restored135,OP.pending_providers[originalModule]));
need("135915_source_full_unchanged",eq(old135.source,OP.pending_providers[originalModule].source)&&eq(old135.audit,OP.pending_providers[originalModule].audit)&&overlays.original135915.source_unchanged===true&&overlays.original135915.full_audit_unchanged===true);
need("135915_imported_exact",eq(H.pin(I.current_metadata.original135915_imported),old135.imported_audit)&&eq(old135.imported_audit,overlays.original135915.selected_imported_audit));
need("135915_imported_complete_query_set",eq(imports(I.current_metadata.original135915_imported),[originalModule])&&eq(prints(I.current_metadata.original135915_imported),[...old135.theorem_endpoints,...old135.definition_endpoints]));
for(const[m,r]of Object.entries(OP.pending_providers))if(![lateModule,a0Module,originalModule].includes(m))need("literal_remaining_pending_"+m,eq(P.pending_providers[m],r));
need("old_consumer_whole_pending_row",eq(P.pending_providers[OP.targets[0].module],OP.targets[0]));
need("p0_whole_pending_row",eq(P.pending_providers[P0.targets[0].module],P0.targets[0]));
need("p1_whole_pending_row",eq(P.pending_providers[P1.targets[0].module],P1.targets[0]));
need("all_pending_uncompiled_without_object",Object.values(P.pending_providers).every(r=>r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null));
need("pending_variants_explicit",P.pending_rows_literal===false&&P.provider_rows_literal===true);
for(const[m,deps]of Object.entries(OP.graph))need("unchanged_original_graph_"+m,eq(P.graph[m],deps));
need("p0_graph_header",eq(P.graph[P0.targets[0].module],imports(I.parents.p0.source)));
need("p1_graph_header",eq(P.graph[P1.targets[0].module],imports(I.parents.p1.source)));
need("target_graph_header",eq(P.graph[E.module],imports(S)));
const roots=P.standard_roots,visited=new Set(),stack=new Set();let cyclic=false,missing=false;
function visit(m){if(roots.includes(m))return;if(stack.has(m)){cyclic=true;return;}if(visited.has(m))return;if(!Object.hasOwn(P.graph,m)){missing=true;return;}stack.add(m);for(const d of P.graph[m])visit(d);stack.delete(m);visited.add(m);}
visit(E.module);
need("exact_minimal136",!cyclic&&!missing&&visited.size===136&&Object.keys(P.graph).length===136&&P.node_count===136&&P.reachable_node_count===136);
need("exact209_project_edges",Object.values(P.graph).flat().filter(m=>!roots.includes(m)).length===209&&P.project_import_edges===209);
const positions=Object.fromEntries(P.topological_order.map((m,i)=>[m,i]));
need("complete_topological_order",P.topological_order.length===136&&new Set(P.topological_order).size===136&&P.topological_order.every(m=>visited.has(m))&&Object.entries(P.graph).every(([m,ds])=>ds.every(d=>roots.includes(d)||positions[d]<positions[m])));
need("minimal_target_closure",P.minimal_target_closures[E.module].length===136&&P.minimal_target_closures[E.module].every(m=>visited.has(m)));
need("zero_new_execution",P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0&&Object.values(I.execution_restrictions).every(x=>x===0));
need("prior_authorship_disclosed",I.authorship_disclosure.includes("authored original47c3 and p1 source5b456")&&I.authorship_disclosure.includes("authored none of this Root consumer7f88"));
const failures=checks.filter(x=>!x.pass);
return{schema:"p196-g15-all22-independent-narrow-consumer-result-v1",status:failures.length?"FAIL_NARROW_REVIEW":"PASS_NARROW_CONSUMER_DELTA_CURRENT_PLAN_SOURCE_ONLY",passed:checks.length-failures.length,failed:failures.length,checks,selected:E,reviewed_new_ordered_calls:6,reviewed_new_ordered_arguments:59,full_theorems:3,predicates:2,original_history_groups:[37,86],providers:{literal_canonical:124,local_four_gate_verified:1},pending:10,nodes:136,project_edges:209,gate_queries:[5,0,5,5],native_actions:0,kernel_actions:0,provider_replays:0,profile_enumerations:0,object_acquisitions:0,ref_mutations:0,qualification:"Distinct review of the new Root-authored consumer delta and additive metadata join only. Old source proofs and the reviewer's p1 supplier are reused, not independently re-reviewed. No target compilation is claimed."};
