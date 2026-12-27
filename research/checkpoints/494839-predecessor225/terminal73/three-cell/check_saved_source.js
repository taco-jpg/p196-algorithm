function checkTerminal73Minimal(bundle,H){
 const records=[],ck=(name,p,detail=null)=>{records.push({name,passed:!!p,detail});if(!p)throw Error(name);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=t=>H.pin(t);
 const {files,api,bindings,result,original,sourceTexts}=bundle;
 files.forEach(f=>ck("source_pin:"+f.module,same(pin(f.text),f.pin)));
 ck("api_counts",api.own.length===43&&api.called.length===21&&files.length===2);
 for(const r of [...api.own,...api.called]){
  const text=sourceTexts[r.source.git_blob];ck("source_present:"+r.qualified_name,typeof text==="string");
  ck("full_pin:"+r.qualified_name,same(pin(r.full),r.full_pin));
  ck("type_pin:"+r.qualified_name,same(pin(r.type),r.type_pin));
  ck("body_pin:"+r.qualified_name,same(pin(r.body),r.body_pin));
  ck("reconstruction:"+r.qualified_name,r.type+r.separator+r.body===r.full);
  const bytes=H.utf8(text),span=r.span||{start_byte:r.start_byte,end_byte:r.end_byte},full=H.utf8(r.full);
  ck("span:"+r.qualified_name,span.end_byte-span.start_byte===full.length&&full.every((x,i)=>x===bytes[span.start_byte+i]));
 }
 const own=new Map(api.own.map(x=>[x.name,x]));
 const nodes=new Map(result.nodes.map(x=>[x.id,x])),edges=new Map(result.edges.map(x=>[x.id,x]));
 const dead=new Set(result.root_summaries.filter(x=>x.status==="DEAD").map(x=>x.root_id));
 const live=result.root_summaries.filter(x=>x.status==="SURVIVING");
 ck("source38",same(JSON.parse(own.get("source73").body.trim()),result.roots.map(x=>x.prefix)));
 ck("survivors15",live.length===15&&same(JSON.parse(own.get("surviving73").body.trim()),live.map(x=>x.prefix)));
 ck("dead23",dead.size===23);
 ck("parts10",bindings.bindings.length===10);
 let rows=0,bits=0;
 for(const b of bindings.bindings){
  ck("part_cap:"+b.name,b.node_ids.length>0&&b.node_ids.length<=16);
  ck("literal:"+b.name,same(JSON.parse(own.get(b.name).body.trim()),b.node_ids.map(id=>nodes.get(id).prefix)));
  const actualEdges=result.edges.filter(e=>b.node_ids.includes(e.source));
  ck("edge_selection:"+b.name,same(actualEdges.map(e=>e.id),b.source_edge_ids));
  for(const id of b.node_ids){
   rows++;const n=nodes.get(id),ee=actualEdges.filter(e=>e.source===id);
   ck("node_phase:"+id,n.phase===b.phase&&n.roots.some(r=>dead.has(r)));
   ck("both_bits:"+id,ee.length===2&&same(ee.map(e=>e.eta).sort(),[0,1]));
   for(const e of ee){
    bits++;ck("saved_edge_identity:"+e.id,e.phase===b.phase&&e.checker_phase===b.phase&&e.source===id);
    ck("saved_boolean_join:"+e.id,e.carried===(e.partial_edge.value&&e.target_guard_value));
    if(e.carried){const t=nodes.get(e.target);ck("saved_target:"+e.id,t.phase===b.phase+1&&same(t.prefix,e.destination)&&t.roots.some(r=>dead.has(r)));}
   }
  }
 }
 ck("135rows270bits",rows===135&&bits===270);
 const concatNames=xs=>xs.length===0?"[]":xs.length===1?xs[0]:"("+xs[0]+" ++ "+concatNames(xs.slice(1))+")";
 for(let s=73;s<=77;s++){
  const names=bindings.partsByPhase[s],ids=bindings.bindings.filter(b=>b.phase===s).flatMap(b=>b.node_ids);
  const expected=result.layers.find(l=>l.phase===s).nodes.filter(id=>nodes.get(id).roots.some(r=>dead.has(r)));
  ck("phase_complete:"+s,same(ids,expected));
  ck("right_associated_append:"+s,own.get("dead"+s).body.trim()===concatNames(names));
 }
 for(let s=73;s<=76;s++){
  const step=own.get("deadStep"+s);
  ck("aggregate_goal_first:"+s,step.body.includes("simp only [dead"+s+", List.all_append, Bool.and_eq_true, and_assoc]")&&step.body.includes("exact ⟨"));
 }
 api.own.filter(r=>r.name.startsWith("deadPart")).forEach(r=>ck("finite_full_claim:"+r.name,r.body.trim()==="by\n  unfold stepClaim\n  decide +kernel"));
 ck("empty77",bindings.partsByPhase[77].length===0);
 const alive77=[...new Set(result.layers.find(l=>l.phase===77).nodes.flatMap(id=>nodes.get(id).roots))].sort((a,b)=>a-b);
 ck("no_later_source_exclusions",same(alive77,live.map(x=>x.root_id)));
 const finite=files.find(f=>f.module.endsWith("Finite")).text,actual=files.find(f=>f.module.endsWith("Actual")).text;
 ck("finite_import",finite.split("\n")[0]==="import P196.W20ScalarT240.LatePrefixTransport");
 ck("actual_imports",same([...actual.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.W20ScalarT240.Terminal73ThreeCellFinite","P196.W20ScalarT240.Terminal73TwoCell"]));
 ck("no_wrap_dependency",!actual.includes("LatePrefixBoundary")&&!actual.includes("PrefixNextBaseTransport"));
 ck("actual_original_row_bound",actual.includes("List.all_eq_true.mp hbSrc x hx")&&actual.includes("Terminal73TwoCell.caps_pair73_exact"));
 for(const name of ["caps_source73","caps_dead73_excluded","caps_surviving73_cover","caps_third73_restriction"]){
  const r=own.get(name);ck("same_caps_width3:"+name,r.type.includes("hc : capsB width rows = true")&&r.type.includes("hb : b = 0 ∨ b = 80 ∨ b = 160")&&r.type.includes("hw : 3 ≤ width"));
 }
 ck("four_actual_steps",(actual.match(/caps_step width rows hc b hb 7[3-6]/g)||[]).length===4);
 ck("positive_guard77",actual.includes("(k-advance s) hkn")&&actual.includes("caps_late_head_guard"));
 ck("prints12",files.reduce((n,f)=>n+(f.text.match(/^#print axioms /gm)||[]).length,0)===12);
 ck("no_new_axiom_or_bypass",files.every(f=>!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(f.text.replace(/^#print axioms .*$/gm,""))));
 const inv=bundle.inverse;let fwd=inv.whole_before;for(const e of inv.regions){ck("inverse_before:"+e.start,fwd.slice(e.start,e.start+e.before.length)===e.before);fwd=fwd.slice(0,e.start)+e.after+fwd.slice(e.start+e.before.length);}
 ck("inverse_whole_current",fwd===finite&&same(pin(fwd),inv.current));
 let rev=fwd;for(const e of inv.regions.slice().reverse())rev=rev.slice(0,e.start)+e.before+rev.slice(e.start+e.after.length);
 ck("inverse_whole_original",rev===inv.whole_before&&same(pin(rev),inv.original));
 ck("native_and_predicate_zero",bundle.actions.native===0&&bundle.actions.physical_predicate===0&&bundle.actions.original_query_replays===0);
 return{schema:"p196-terminal73-minimal-author-comparison-v1",status:"PASS_SOURCE_ONLY",checks:records.length,failures:0,records,scope:{sources:2,own:43,called:21,parts:10,rows,bits,steps:4,prints:12},result:original,actions:bundle.actions,qualification:"Saved-byte/literal/API/graph checks only; no physical predicate or Lean invocation."};
}
