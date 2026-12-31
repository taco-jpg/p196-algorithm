function runSavedPathAuthor(input,pin){
 const {files,refs}=input, checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const add=(label,ok)=>checks.push({label,pass:!!ok});
 for(const[name,expected]of Object.entries(refs.files))add("literal bytes "+name,eq(pin(files[name]),expected));
 const s=files.source,a=files.full,i=files.imported,p=JSON.parse(files.plan),basis=JSON.parse(files.provider_basis),cs=JSON.parse(files.contracts).contracts;
 const ns="Direct196Overflow.BSavedSevenPathEighthObstructions",mod="P196."+ns;
 const names=["saved_bridge_three_edges_impossible","saved_cycle_four_edges_impossible","SevenRow","PhysicalStep"];
 add("exact single source import",eq(s.match(/^import .*$/gm),["import P196.Agent104P620Witness.ActualPrefix"]));
 add("no proof placeholders",!/\b(?:sorry|admit)\b/.test(s));
 add("no new axioms",!/^\s*(?:private\s+)?axiom\b/m.test(s));
 add("no executable or native metaprogram",!/\b(?:native_decide|run_cmd|run_tac|unsafe)\b/.test(s));
 add("only two public theorem declarations",eq(s.match(/^theorem (\w+)/gm),names.slice(0,2).map(n=>"theorem "+n)));
 add("only two public definitions",eq(s.match(/^def (\w+)/gm),names.slice(2).map(n=>"def "+n)));
 add("whole-row width equality",s.includes("nextWidth q L=M ∧ ∀ i,i<M → nextColumns q L i=r i"));
 add("whole admissibility and explicit room",s.includes("7≤n ∧ Admissible n q ∧ wordPrefix q 7=w"));
 add("room eight derived from reflection",s.includes("ad.2.2.2.1 0 (by omega)")&&s.includes("exact different same"));
 add("no free row eighth input",!/^    \([^:)]*(?:eighth|beta|gamma|h7|k8)[^)]*:/m.test(s));
 for(const c of cs){
  const name=c.name.split(".").at(-1),decl=c.kind==="theorem"?"theorem ":"def ",start=s.indexOf(decl+name),end=s.indexOf(c.kind==="theorem"?" := by":" :=",start);
  add("exact source public header "+name,s.slice(start+(decl+name).length,end).trim()===c.header);
  if(c.kind==="theorem")add("full theorem audit "+name,a.includes("example "+c.header+" := "+c.name+" "+c.arguments));
  else{
   add("full predicate audit "+name,a.includes(c.name+" "+c.arguments+" = ("+c.body+") := rfl"));
   add("exact predicate body "+name,s.slice(end+3).trimStart().startsWith(c.body+"\n"));
  }
 }
 add("full audit examples",a.match(/^example /gm)?.length===4);
 add("source query names",eq(s.match(/^#print axioms .*$/gm)?.map(x=>x.split(" ").at(-1)),names));
 add("full audit query names",eq(a.match(/^#print axioms .*$/gm)?.map(x=>x.split(" ").at(-1)),names.map(n=>ns+"."+n)));
 add("imported check names",eq(i.match(/^#check .*$/gm)?.map(x=>x.split(" ").at(-1)),names.map(n=>ns+"."+n)));
 add("imported print names",eq(i.match(/^#print axioms .*$/gm)?.map(x=>x.split(" ").at(-1)),names.map(n=>ns+"."+n)));
 add("ordered native query events 4/0/8/4",eq(p.targets[0].source_stage_query_contract,[4,0,8,4]));
 for(const name of Object.keys(basis.providers))add("literal original provider "+name,eq(p.providers[name],basis.providers[name]));
 add("exact three providers",Object.keys(p.providers).length===3&&p.provider_count===3);
 add("no pending providers",Object.keys(p.pending_providers).length===0&&p.pending_provider_count===0);
 add("target exact source/audits",eq(p.targets[0].source,pin(s))&&eq(p.targets[0].audit,pin(a))&&eq(p.targets[0].imported_audit,pin(i)));
 add("target exact contracts",eq(p.targets[0].contracts,cs));
 add("target uncompiled no object",p.targets[0].status==="SOURCE_ONLY_UNCOMPILED"&&p.targets[0].object===null);
 const seen=new Set();function walk(m){if(seen.has(m))return;seen.add(m);for(const d of p.graph[m]??[])if(!p.standard_roots.includes(d))walk(d);}walk(mod);
 const edges=Object.values(p.graph).flat().filter(m=>!p.standard_roots.includes(m)).length;
 add("four nodes all reachable",Object.keys(p.graph).length===4&&seen.size===4&&p.node_count===4&&p.reachable_node_count===4);
 add("three project edges",edges===3&&p.project_import_edges===3);
 add("topological order",p.topological_order.every((m,k)=>(p.graph[m]??[]).every(d=>p.standard_roots.includes(d)||p.topological_order.indexOf(d)<k)));
 for(const name of ["carry_bounded","folded_carry_transition","folded_emission_no_overflow","folded_emission_overflow","folded_delay_update","outer_small_no_overflow","outer_large_overflow"])add("original primitive declaration "+name,files.foundation.includes("theorem "+name+" "));
 add("original wordPrefix definition",files.actual_prefix.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"));
 const witness=JSON.parse(files.witness),bridge=JSON.parse(files.bridge),port=JSON.parse(files.port_probe_result),v=JSON.parse(files.value_probe_result);
 const bridgeBlock=[[6,0,18,14,18,1,14],[3,0,9,7,9,0,17],[1,10,9,3,4,10,8],[10,18,9,12,1,18,9]];
 const cycleBlock=[[12,16,6,7,2,18,14],[6,8,3,3,11,8,17],[15,11,10,11,18,9,7],[7,15,14,15,8,14,13],[16,17,6,18,9,4,18]];
 add("exact bridge block original old entry",eq(witness.entry.slice(10,14),bridgeBlock));
 add("exact bridge block original c1 bridge",eq(bridge.entry.slice(10,14),bridgeBlock));
 add("exact cycle block",eq(witness.cycle.slice(7,12),cycleBlock));
 add("original entry and bridge lengths",witness.entry.length===48&&bridge.entry.length===48);
 add("original cycle length",witness.cycle.length===200&&eq(witness.cycle[0],witness.cycle.at(-1)));
 add("unrestricted bridge first empty13",port.plain_root_first_empty===13);
 add("unrestricted cycle first empty11",port.cycle_first_empty===11);
 add("added history first empty15 separate",port.first_empty_layer===15&&port.layers[2].word.toString()===bridge.entry[0].toString());
 add("minimal bridge three edges",v.unrestricted_bridge.minimal.edges===3&&eq(v.unrestricted_bridge.minimal.rows,bridgeBlock));
 add("minimal cycle four edges",v.unrestricted_cycle.minimal.edges===4&&eq(v.unrestricted_cycle.minimal.rows,cycleBlock));
 add("bridge projected bounds",eq(v.unrestricted_bridge.minimal.layers.slice(1),[Array.from({length:10},(_,i)=>i),[0,1,2,3,4],[]]));
 add("cycle projected bounds",eq(v.unrestricted_cycle.minimal.layers.slice(1),[Array.from({length:10},(_,i)=>i),[0,1,2,10,11],[0,4,5],[]]));
 add("no inverse or original table calls",port.inverse_evaluations===0&&port.original_invariant_evaluations===0&&v.inverse_calls===0);
 add("computational qualification",port.status==="COMPUTATIONAL_NECESSARY_CONSTRAINT_PROBE_NOT_LEAN_VERIFIED"&&v.status==="COMPUTATIONAL_NEW_EIGHTH_CELL_PROJECTION_NOT_LEAN_VERIFIED");
 add("zero native/provider actions",p.native_actions===0&&p.provider_replays===0&&p.object_acquisitions===0&&p.ref_actions===0);
 const failed=checks.filter(c=>!c.pass);
 return{schema:"P196_SAVED_SEVEN_PATH_EIGHTH_AUTHOR_CHECK_RESULT_V1",status:failed.length?"FAIL_AUTHOR_REVIEW":"PASS_AUTHOR_SOURCE_DATA_REVIEW_NOT_LEAN_RUN",checks:checks.length,failed:failed.length,failures:failed,results:checks,lean_runs:0,inverse_evaluations:0,provider_replays:0};
}
