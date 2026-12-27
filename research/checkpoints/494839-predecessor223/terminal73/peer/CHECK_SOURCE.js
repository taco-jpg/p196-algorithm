function checkTerminal73Sources(bundle, H) {
 const out=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,ok,evidence)=>{out.push({id,pass:!!ok,evidence});if(!ok)throw Error("CHECK_FAILED:"+id);};
 const refs=new Map(bundle.suppliers.map(x=>[x.pin.git_blob,x]));
 refs.set(bundle.current.pin.git_blob,bundle.current);
 refs.set(bundle.old.pin.git_blob,bundle.old);
 const pin=(id,o)=>check(id,eq(H.pin(o.text),o.pin),o.pin);
 pin("subject-current",bundle.current);pin("subject-original",bundle.old);
 pin("retained-result",bundle.result);pin("retained-input",bundle.input);
 pin("retained-program",bundle.program);pin("root-whole-inverse",bundle.inverse);
 for(const r of bundle.suppliers)pin("supplier:"+r.module,r);
 const originals=JSON.parse(bundle.inverse.text);
 check("inverse-whole-before",originals.whole_before===bundle.old.text,originals.old);
 check("inverse-whole-after",originals.whole_after===bundle.current.text,originals.new);
 check("nine-edit-regions",originals.edits.length===9,originals.edits.length);
 let t=bundle.old.text;
 for(const [i,e]of originals.edits.entries()){
  check("inverse-forward-unique:"+i,t.split(e.before).length===2,e.label);
  t=t.replace(e.before,e.after);
 }
 check("inverse-forward-whole",t===bundle.current.text,H.pin(t));
 for(const [i,e]of originals.edits.toReversed().entries()){
  check("inverse-reverse-unique:"+i,t.split(e.after).length===2,e.label);
  t=t.replace(e.after,e.before);
 }
 check("inverse-reverse-whole",t===bundle.old.text,H.pin(t));
 function records(group,records){
  const seen=new Set();
  for(const [i,r]of records.entries()){
   const id=group+":"+i+":"+r.qualified_name,src=refs.get(r.source.git_blob);
   check(id+":unique",!seen.has(r.qualified_name),r.qualified_name);seen.add(r.qualified_name);
   check(id+":source",!!src&&eq(src.pin,r.source),r.source);
   check(id+":reconstruct",r.type+r.separator+r.body===r.full,r.separator);
   check(id+":full-pin",eq(H.pin(r.full),r.full_pin),r.full_pin);
   check(id+":type-pin",eq(H.pin(r.type),r.type_pin),r.type_pin);
   check(id+":body-pin",eq(H.pin(r.body),r.body_pin),r.body_pin);
   const bytes=H.utf8(src.text),seg=bytes.slice(r.span.start_byte,r.span.end_byte);
   check(id+":span-bounds",r.span.start_byte>=0&&r.span.end_byte<=bytes.length&&r.span.start_byte<r.span.end_byte,r.span);
   check(id+":span-bytes",eq(Array.from(seg),Array.from(H.utf8(r.full))),r.span);
   check(id+":one-declaration",([...r.full.matchAll(/^(?:private )?(?:def|theorem|structure) /gm)]).length===1,r.full.split("\n")[0]);
  }
 }
 records("own-current",bundle.api.own);records("called-current",bundle.api.called);
 records("own-source01",bundle.oldApi.own);
 check("own-count33",bundle.api.own.length===33,33);
 check("public18",bundle.api.own.filter(r=>r.visibility==="public").length===18,18);
 check("private15",bundle.api.own.filter(r=>r.visibility==="private").length===15,15);
 check("called24",bundle.api.called.length===24,24);
 const own=new Map(bundle.api.own.map(r=>[r.name,r]));
 for(const r of bundle.oldApi.own.filter(r=>r.visibility==="public"))
  check("old-public-type:"+r.name,own.get(r.name)?.type===r.type,r.type_pin);
 const oldPrints=[...bundle.old.text.matchAll(/^#print axioms (\w+)$/gm)].map(x=>x[1]);
 const prints=[...bundle.current.text.matchAll(/^#print axioms (\w+)$/gm)].map(x=>x[1]);
 check("original-seven-prints",oldPrints.length===7,oldPrints);
 check("current-eight-prints",eq(prints,["singleton76_counterexample",...oldPrints]),prints);
 for(const n of prints)check("printed-public:"+n,own.get(n)?.visibility==="public",n);
 check("direct-import-preserved",eq(bundle.current.text.match(/^import .+$/gm),bundle.old.text.match(/^import .+$/gm)),bundle.current.text.match(/^import .+$/gm));
 check("settings-preserved",eq(bundle.current.text.match(/^set_option .+$/gm),bundle.old.text.match(/^set_option .+$/gm)),bundle.current.text.match(/^set_option .+$/gm));
 check("open-namespaces-preserved",eq(bundle.current.text.match(/^open .+$/gm),bundle.old.text.match(/^open .+$/gm)),bundle.current.text.match(/^open .+$/gm));
 check("no-new-axiom-or-bypass",!/\b(?:sorry|admit|native_decide|unsafe|run_tac|axiom)\b/.test(bundle.current.text.replace(/\/\*[\s\S]*?\*\//g,"").replace(/^#print axioms .+$/gm,"")),true);
 const literals={live73:[[11,12],[11,17]],live74:[[4,6],[4,15]],live75:[[10,10]],live76:[[1,2]],live77:[[3]],weak75:[[10,10],[10,15]],weak76:[[1,2],[1,11]]};
 for(const[n,rows]of Object.entries(literals))
  check("literal:"+n,eq(JSON.parse(own.get(n).body.trim()),rows),rows);
 const body=n=>own.get(n).body;
 check("backward76-weak-domain",own.get("finite76").type.includes("q ∈ weak76")&&body("caps_weak_pair76").includes("live77 weak76"),true);
 check("backward75-weak-domains",own.get("finite75").type.includes("∈ weak76 → q ∈ weak75")&&body("caps_weak_pair75").includes("weak76 weak75"),true);
 check("backward74-weak-future",own.get("finite74").type.includes("∈ weak75 → q ∈ live74")&&body("caps_pair74").includes("weak75 live74"),true);
 check("forward74-real-head-guard",body("caps_pair75").includes("caps_late_guarded_forward_mem")&&body("caps_pair75").includes("(headGuard 75)")&&body("caps_pair75").includes("caps_late_head_guard"),true);
 check("forward75-real-weak-membership",body("caps_pair76").includes("(fun q => decide (q ∈ weak76))")&&body("caps_pair76").includes("caps_weak_pair76"),true);
 for(const n of ["caps_pair73","caps_pair74","caps_pair75","caps_pair76","caps_pair73_exact","caps_inlet73","caps_inlet75"]){
  const r=own.get(n);check("same-caps-context:"+n,r.type.includes("(hc : capsB width rows = true)")&&r.type.includes("(b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)")&&r.type.includes("(hw : 2 ≤ width)"),r.type_pin);
 }
 check("actual-original-inlet",body("actualInlet").includes("(b+s)")&&body("actualInlet").includes("drop 2")&&body("actualInlet").includes("scalarCarry (b+s)"),own.get("actualInlet").full_pin);
 check("moving-target-depth",own.get("pullback").type.includes("take (2-advance s)")&&body("caps_weak_pair76").includes(".take 1 ∈ live77"),true);
 check("source01-counterexample-preserved",own.get("singleton76_counterexample").type.includes("partialEdgeB 76 [1,11] [3] 0 = true")&&own.get("singleton76_counterexample").type.includes("[1,11] ∉ live76"),true);
 const result=bundle.result.value,nodes=result.nodes,edges=result.edges;
 check("original-complete",result.status==="COMPLETE",result.status);
 check("original-node-count",nodes.length===63,nodes.length);
 check("original-edge-count",edges.length===124,edges.length);
 check("original-root-count",result.roots.length===19,result.roots.length);
 check("original-root-partition",eq([...result.surviving_second_coefficients,...result.dead_second_coefficients].sort((a,b)=>a-b),Array.from({length:19},(_,i)=>i)),true);
 const nodeMap=new Map(nodes.map(n=>[n.id,n])),edgeMap=new Map(edges.map(e=>[e.id,e]));
 for(const n of nodes)check("saved-node-identity:"+n.id,nodeMap.get(n.id)===n&&nodes[n.id]===n,{phase:n.phase,prefix:n.prefix});
 for(const layer of result.layers)check("saved-layer:"+layer.phase,layer.nodes.every(id=>nodeMap.get(id)?.phase===layer.phase),layer.nodes.length);
 for(const e of edges){
  check("saved-edge-source:"+e.id,nodeMap.get(e.source)?.phase===e.phase,{source:e.source,eta:e.eta});
  check("saved-edge-target:"+e.id,e.carried?(nodeMap.get(e.target)?.phase===e.phase+1&&eq(nodeMap.get(e.target)?.prefix,e.destination)):e.target===null,e.target);
 }
 for(const p of bundle.backward.phases){
  check("saved-backward-layer:"+p.phase,eq(p.node_ids.map(id=>nodeMap.get(id).prefix),p.prefixes),p.node_ids);
  check("saved-backward-source-literal:"+p.phase,eq(p.prefixes,literals["live"+p.phase]),p.prefixes);
 }
 for(const e of bundle.backward.edges){
  const a=edgeMap.get(e.edge_id);
  check("saved-backward-edge:"+e.edge_id,!!a&&a.carried&&a.phase===e.phase&&a.source===e.source&&a.eta===e.eta&&a.target===e.target&&a.partial_edge.value===e.partial_edge_value&&eq(nodeMap.get(a.source).prefix,e.source_prefix)&&eq(a.destination,e.target_prefix),e);
 }
 check("no-saved-phase76-second11",!nodes.some(n=>n.phase===76&&eq(n.prefix,[1,11])),true);
 check("universal-counterexample-distinguished",own.get("finite76").type.includes("(pairs 1)")&&bundle.finding.counterexample.not_a_complete_caps_witness===true,true);
 const coneModules=new Set(bundle.cone.rows.map(r=>r.module));
 check("cone25",coneModules.size===25,25);
 check("foundation23",bundle.cone.rows.filter(r=>r.category==="FOUNDATION_ORIGINAL").length===23,23);
 for(const r of bundle.suppliers)check("namespace-import-availability:"+r.module,coneModules.has(r.module),r.pin);
 for(const r of bundle.cone.rows)check("closed-imports:"+r.module,r.imports.every(m=>m==="Std"||coneModules.has(m)),r.imports);
 check("raw-gate-preserved",bundle.cone.raw_before_install==="MANDATORY_PENDING"&&!bundle.cone.active_batches_expanded,true);
 return {schema:"p196-terminal73-independent-static-comparison-v1",status:"PASS",checks:out.length,failures:0,records:out,subject:bundle.current.pin,source01:bundle.old.pin,query_replays:0,physical_evaluations:0,native_invocations:0,qualification:"Current source/math/API review only; exact native elaboration and kernel evaluation remain pending."};
}
