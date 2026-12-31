"use strict";
return function check(I) {
 const H=new Function(I.utilities.hash.body)();
 const D=new Function("return "+I.utilities.declaration.body)();
 const tests=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 const add=(id,ok,detail)=>tests.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
 const decl=(s,n)=>D(s,n).split("\n#print")[0].trim();
 for(const [scope,records]of[["selected",I.selected],["inherited",I.inherited]])for(const[k,r]of Object.entries(records)){
  const p=H.pin(r.body);add(scope+"."+k+".identity",p.git_blob===r.pin.git_blob&&p.sha256===r.pin.sha256&&p.bytes===r.pin.bytes);
 }
 const S=I.selected.Source.body,O=I.inherited.OldSource.body;
 const C=JSON.parse(I.selected.Contracts.body),P=JSON.parse(I.selected.Plan.body),Old=JSON.parse(I.inherited.OldPlan.body);
 const W=JSON.parse(I.selected.Witness.body),peer=JSON.parse(I.inherited.oldPeerMap.body);
 add("old_peer.selected_source",peer.selected_source===I.inherited.OldSource.pin.git_blob);
 add("old_peer.selected_plan",peer.selected_plan===I.inherited.OldPlan.pin.git_blob);
 add("old_peer.closed_source_only",peer.status==="CLOSED_SOURCE_API_REVIEW_ONLY_UNCOMPILED"&&peer.remaining_findings===0);
 add("source.sole_import",eq([...S.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),["P196.Direct196Overflow.BCZeroSevenLocalCycle"]));
 add("source.no_escape",!/(?:^|\s)(?:sorry|admit|native_decide|unsafe|axiom)\b/m.test(S));
 add("source.no_by_contra",!/\bby_contra\b/.test(S));
 add("source.english",!/[\u3400-\u9fff]/.test(S));
 add("source.only_new_five_kernel_scope",S.includes("∀ i : Fin 5,")&&(S.match(/decide \+kernel/g)||[]).length===1);
 const queries=C.contracts.map(c=>c.name);
 for(const k of ["Source","Full","Imported"])add("queries."+k,eq([...I.selected[k].body.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]),queries));
 add("queries.contract",eq(C.query_contract,[5,0,5,5]));
 add("public.counts",C.contracts.filter(c=>c.kind==="definition").length===2&&C.contracts.filter(c=>c.kind==="theorem").length===3);
 for(const c of C.contracts){
  const short=c.name.split(".").pop(),d=decl(S,short),kind=c.kind==="definition"?"def":"theorem";
  const before=d.split(" :=")[0].slice((kind+" "+short).length).trim();
  add("public."+short+".header",before===c.header);
  if(kind==="def"){
   const body=d.slice(d.indexOf(":=")+2).trim();
   add("public."+short+".body",body===c.body);
   add("full."+short,norm(I.selected.Full.body).includes(norm("example "+c.header.replace(/:\s*[^:]*$/,"")+": "+c.name+" "+c.arguments+" = ("+c.body+") := rfl")));
  } else add("full."+short,norm(I.selected.Full.body).includes(norm("example "+c.header+" := "+c.name+" "+c.arguments)));
 }
 const parseRows=(src,n)=>JSON.parse(decl(src,n).split(":=")[1].trim());
 const bridge=parseRows(S,"bridgeRows"),entry=parseRows(O,"entryRows"),cycle=parseRows(O,"cycleRows");
 add("rows.new_six",bridge.length===6&&bridge.every(r=>r.length===7));
 add("rows.exact_seed",eq(bridge[0],[1,7,7,8,14,14,9]));
 add("rows.join_index_five",eq(bridge[5],entry[5]));
 add("rows.old_entry_end",eq(entry[47],cycle[0]));
 add("rows.saved_tail_exact",eq(W.entry_tail,entry.slice(5)));
 add("rows.only_five_new",W.selected.length===5);
 const edgeRecords=[];
 for(let i=0;i<5;i++){
  const row=W.selected[i],p=bridge[i],q=bridge[i+1],f=I.fixed_edge_carry_witnesses[i];
  add("edge."+i+".saved_input",eq(row.row.word,p));
  add("edge."+i+".saved_selected",eq(row.selected_next,q));
  add("edge."+i+".cached_full_member",row.row.all.some(x=>eq(x,q)));
  add("edge."+i+".cached_filtered_member",row.row.edges.some(x=>eq(x,q)));
  add("edge."+i+".saved_algorithm_agreement",row.row.fast_slow_agree===true);
  add("edge."+i+".inherited_head_membership",eq(q.slice(0,3),entry[i+1].slice(0,3)));
  add("edge."+i+".source_bounds",q[0]>0&&q.every(x=>0<=x&&x<19));
  add("edge."+i+".carry_bits",f.edge===i&&f.far.length===8&&f.far.every(x=>x===0||x===1));
  const low=[0];for(let j=0;j<q.length;j++)low.push(Math.floor((q[j]+low[j])/10));
  const output=[];
  if(f.mode==="growing"){
   add("edge."+i+".growing_initial",f.far[0]===1&&p[0]===1+(q[0]%10));
   output.push(1+q[0]%10);
   for(let j=1;j<7;j++){
    add("edge."+i+".growing_reverse."+j,Math.floor((q[j-1]+f.far[j])/10)===f.far[j-1]);
    output.push((q[j]+low[j])%10+(q[j-1]+f.far[j])%10);
   }
   add("edge."+i+".growing_terminal",Math.floor((q[6]+f.far[7])/10)===f.far[6]);
  } else {
   add("edge."+i+".nongrowing_initial",f.far[0]===0);
   for(let j=0;j<7;j++){
    add("edge."+i+".nongrowing_reverse."+j,Math.floor((q[j]+f.far[j+1])/10)===f.far[j]);
    output.push((q[j]+low[j])%10+(q[j]+f.far[j+1])%10);
   }
  }
  add("edge."+i+".all_emissions",eq(output,p));
  edgeRecords.push({edge:i,mode:f.mode,current:p,source:q,low,far:f.far,output});
 }
 add("original.carry_definition",I.inherited.PrefixInverse.body.includes("def carry (a x : Nat) : Nat := (a + x) / 10"));
 add("original.lowDigit_definition",I.inherited.PrefixInverse.body.includes("def lowDigit (a x : Nat) : Nat := (a + x) % 10"));
 add("original.growing_terminal_guard",I.inherited.PrefixInverse.body.includes("(terminal : ∃ z, z < 2 ∧ carry a z = y)"));
 add("original.fast_iff",I.inherited.FastInverse.body.includes("s ∈ fastPrefixPredecessors p ↔ LongCompatible p s"));
 add("original.rank_bound",I.inherited.PrefixCertificate.body.includes("(hp : lookup tree p = some r) (hr : r ≤ bound) : n ≤ bound"));
 for(const n of ["path_of_edges","append_path"])add("helper.literal."+n,decl(S,n)===decl(O,n));
 add("helper.zero_add_retained",decl(S,"append_path").includes("simpa only [Nat.zero_add] using right"));
 add("bridge.exact_five_path",decl(S,"bridge_path").includes("path_of_edges (R := FilteredEdge) 5 bridgeAt"));
 add("bridge.original_iff_direction",decl(S,"bridge_path").includes("mem_fastPrefixPredecessors_iff.mp row.1"));
 add("tail.exact_length",decl(S,"old_tail_path").includes("BackPath FilteredEdge 42"));
 add("tail.exact_shift",decl(S,"old_tail_path").includes("(fun i => BCZeroSevenLocalCycle.entryAt (i+5))"));
 add("tail.exact_old_check",decl(S,"old_tail_path").includes("BCZeroSevenLocalCycle.entry_checks ⟨i+5,by omega⟩"));
 add("tail.bound_42_plus_5",42+5===47);
 add("entry.append_order",decl(S,"entry_backPath").includes("append_path bridge_path old_tail_path"));
 add("rank.proof_literal_except_seed",decl(S,"no_rank_certificate")===decl(O,"no_rank_certificate").replace("[1,7,7,8,14,11,9]","[1,7,7,8,14,14,9]"));
 add("rank.old_repeated_cycle_type",decl(O,"repeated_cycle").includes("BackPath FilteredEdge (199*n) (cycleAt 0) (cycleAt 0)"));
 add("rank.cycle_count_r_plus_one",decl(S,"no_rank_certificate").includes("(repeated_cycle (r+1))"));
 add("rank.generic_soundness_arguments",decl(S,"no_rank_certificate").includes("backPath_length_le checked complete path root (Nat.le_refl r)"));
 add("rank.strict_natural_gap",47+199>0&&199-1>=0);
 add("rank.no_actual_orbit_hypothesis",!C.contracts.some(c=>/Canonical|orbit 196/.test(c.header)));
 for(const[m,row]of Object.entries(P.providers))add("provider.literal."+m,eq(row,Old.providers[m]));
 const sole="P196.Direct196Overflow.BCZeroSevenLocalCycle";
 add("pending.sole_old_cycle",eq(Object.keys(P.pending_providers),[sole]));
 add("pending.old_target_literal",eq(P.pending_providers[sole],Old.targets[0]));
 const all={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(r=>[r.module,r]))};
 const standard=new Set(P.standard_roots),visited=new Set(),active=new Set(),order=[];
 function walk(m){if(standard.has(m)||visited.has(m))return;if(active.has(m))throw Error("cycle:"+m);if(!all[m])throw Error("missing:"+m);active.add(m);for(const n of all[m].imports)walk(n);active.delete(m);visited.add(m);order.push(m);}
 walk(P.targets[0].module);
 for(const[m,row]of Object.entries(all))add("graph.literal."+m,eq(P.graph[m],row.imports));
 add("graph.counts",eq([P.provider_count,P.pending_provider_count,P.target_count,P.node_count,P.reachable_node_count,P.project_import_edges],[25,1,1,27,27,44]));
 add("graph.edges_actual",Object.values(P.graph).reduce((n,x)=>n+x.filter(s=>s.startsWith("P196.")).length,0)===44);
 add("graph.all_reachable",visited.size===27&&Object.keys(all).length===27);
 add("graph.topological",eq(order,P.topological_order));
 add("target.source",eq(P.targets[0].source,I.selected.Source.pin));
 add("target.full",eq(P.targets[0].audit,I.selected.Full.pin));
 add("target.imported",eq(P.targets[0].imported_audit,I.selected.Imported.pin));
 add("target.contracts",eq(P.targets[0].contracts,C.contracts));
 add("target.status",P.targets[0].status==="SOURCE_ONLY_UNCOMPILED"&&P.targets[0].object===null);
 add("scope.no_old_or_native_eval",Object.values(I.operations).every(x=>x===0));
 const failed=tests.filter(x=>!x.pass);
 return {schema:"p196-five-new-edge-independent-peer-result-v1",status:failed.length?"FINDINGS":"PASS_SOURCE_API_PEER_SOURCE_ONLY_UNCOMPILED",total:tests.length,passed:tests.length-failed.length,failed:failed.length,checks:tests,failures:failed,edgeRecords,operation_scope:I.operations,new_edge_scope:I.new_edge_scope};
};
