function reviewFinite97(S,api,called,R,B,H){
 const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function c(label,pass){checks.push({label,pass:!!pass});}
 const bySha=new Map(S.map(x=>[x.pin.git_blob,x])),records=[...api.records,...called.records];
 for(const d of records){
  const s=bySha.get(d.source.git_blob),label=d.qualified_name;
  c("source:"+label,!!s&&eq(s.pin,d.source));
  c("type_body:"+label,d.type+d.separator+d.body===d.full);
  for(const p of ["full","type","body"])c(p+"_pin:"+label,eq(H.pin(d[p]),d[p+"_pin"]));
  if(s){const bytes=H.utf8(s.text),part=bytes.slice(d.span.start_byte,d.span.end_byte);c("interval:"+label,eq(Array.from(part),Array.from(H.utf8(d.full))));}
 }
 const ownByName=new Map(api.records.map(x=>[x.name,x]));c("unique_own_names",ownByName.size===636);
 const modules=new Map();for(const d of api.records){if(!modules.has(d.module))modules.set(d.module,[]);modules.get(d.module).push(d);}
 let printed=0;
 for(const[module,ds]of modules){
  const src=bySha.get(ds[0].source.git_blob).text;
  const names=Array.from(src.matchAll(/^(?:private\s+)?(?:def|theorem)\s+([A-Za-z0-9_]+)/gm)).map(x=>x[1]);
  c("complete_decl_names:"+module,eq(names,ds.map(x=>x.name)));
  c("no_placeholders:"+module,!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(src));
  const ps=Array.from(src.matchAll(/^#print axioms (\S+)$/gm)).map(x=>x[1]);printed+=ps.length;
  c("all_public_theorems_audited:"+module,eq(ps,ds.filter(x=>x.kind==="theorem"&&x.visibility==="public").map(x=>x.name)));
 }
 c("module_count",modules.size===36);c("print_count",printed===176);
 const cache=new Map(),active=new Set();
 function resolve(name){
  if(cache.has(name))return cache.get(name);
  if(active.has(name))throw Error("cycle "+name);
  const d=ownByName.get(name);if(!d||d.kind!=="def")throw Error("non-data reference "+name);
  active.add(name);const body=d.body.trim(),rx=/\.empty|\.node|\.leaf|\.join|\+\+|[A-Za-z_][A-Za-z0-9_'.]*|\d+|[\[\]\(\),]/g;
  if(body.replace(rx,"").trim())throw Error("unsupported data syntax "+name);
  const ts=body.match(rx)||[];let k=0;
  function atom(){
   const t=ts[k++];
   if(t==="("){const x=expr();if(ts[k++]!==")")throw Error("paren "+name);return x;}
   if(t==="["){const a=[];if(ts[k]!=="]")while(true){a.push(expr());if(ts[k]!==",")break;k++;}if(ts[k++]!=="]")throw Error("list "+name);return a;}
   if(t===".empty")return{kind:"tree",members:[]};
   if(t===".node"){const l=atom(),v=atom(),r=atom();if(l.kind!=="tree"||r.kind!=="tree"||!Array.isArray(v))throw Error("node");return{kind:"tree",members:[...l.members,v,...r.members]};}
   if(t===".leaf"){const a=atom();if(a.kind!=="tree")throw Error("leaf");return{kind:"forest",members:a.members};}
   if(t===".join"){const a=atom(),b=atom();if(a.kind!=="forest"||b.kind!=="forest")throw Error("join");return{kind:"forest",members:[...a.members,...b.members]};}
   if(t==="forestMembers"){const a=atom();if(a.kind!=="forest")throw Error("members");return a.members;}
   if(/^\d+$/.test(t))return Number(t);
   if(/^[A-Za-z_][A-Za-z0-9_]*$/.test(t))return resolve(t);
   throw Error("token "+name+":"+t);
  }
  function expr(){let x=atom();while(ts[k]==="++"){k++;const y=atom();if(!Array.isArray(x)||!Array.isArray(y))throw Error("append");x=[...x,...y];}return x;}
  const v=expr();if(k!==ts.length)throw Error("trailing "+name);active.delete(name);cache.set(name,v);return v;
 }
 const dead=R.root_summaries.filter(x=>x.status==="DEAD_BY69"),live=R.root_summaries.filter(x=>x.status==="SURVIVES_THROUGH69"),deadIDs=new Set(dead.map(x=>x.root));
 c("saved_partition_counts",dead.length===90&&live.length===7);
 for(const root of R.root_summaries)c("source_literal:"+root.root,eq(resolve("sourceRow"+String(root.root).padStart(4,"0")),root.prefix));
 c("all97_order",eq(resolve("srcs53"),R.root_summaries.map(x=>x.prefix)));
 c("dead90_order",eq(resolve("dead53"),dead.map(x=>x.prefix)));
 c("live7_order",eq(resolve("surviving53"),live.map(x=>x.prefix)));
 c("initial_dead_ids",eq(B.initial.dead_root_ids,dead.map(x=>x.root)));
 c("initial_live_ids",eq(B.initial.surviving_root_ids,live.map(x=>x.root)));
 c("all_contexts_exact",eq(B.initial.context_table,R.context_table)&&R.context_table.length===1029);
 c("root_context_groups_exact",eq(B.initial.root_context_groups,R.root_context_groups));
 c("saved_witnesses_exact",eq(B.complete_saved_witnesses,R.witnesses));
 c("early_nodes_exact",eq(B.early_window.nodes,R.nodes.filter(x=>x.phase<=56)));
 c("early_edges_exact",eq(B.early_window.edges,R.edges.filter(x=>x.phase<=56).map(x=>({edge_id:x.id,source_id:x.source_id,eta:x.eta,source_guard:x.source_guard,physical_record_id:x.physical_record_id,target_id:x.target_id}))));
 const canon=rows=>Array.from(new Set(rows.map(JSON.stringify))).sort();
 const expected=new Map();
 for(let s=57;s<=69;s++){
  const ns=R.nodes.filter(x=>x.phase===s),dm=new Map(),fm=new Map();
  for(const n of ns){const key=JSON.stringify(n.prefix);fm.set(key,n.prefix);if(n.root_ids.some(r=>deadIDs.has(r)))dm.set(key,n.prefix);
   const id=s+":"+key;if(!expected.has(id))expected.set(id,{phase:s,prefix:n.prefix,node_ids:[],root_ids:new Set(),dead:false});
   const e=expected.get(id);e.node_ids.push(n.id);for(const r of n.root_ids)e.root_ids.add(r);e.dead ||= n.root_ids.some(r=>deadIDs.has(r));
  }
  const dr=[...dm.values()],fr=[...fm.values()],er=fr.filter(x=>!dm.has(JSON.stringify(x))),ad=resolve("deadAt"+s),ae=resolve("extraAt"+s),af=resolve("fullAt"+s);
  c("dead_forest:"+s,eq(canon(ad),canon(dr))&&canon(ad).length===ad.length);
  c("extra_forest:"+s,eq(canon(ae),canon(er))&&canon(ae).length===ae.length);
  c("full_forest:"+s,eq(canon(af),canon(fr))&&canon(af).length===af.length);
  c("dead_tree_members:"+s,eq(resolve("deadForest"+s).members,ad));c("full_tree_members:"+s,eq(resolve("fullForest"+s).members,af));
  const b=B.phases.find(x=>x.phase===s);c("phase_binding:"+s,b?.dead_rows===dr.length&&b?.extra_rows===er.length);
 }
 c("dead69_empty_literal",eq(resolve("deadAt69"),[]));
 c("full69_retains12",eq(resolve("fullAt69"),[[12]]));
 for(const b of B.physical_literal_bindings){
  const e=expected.get(b.phase+":"+JSON.stringify(b.prefix));c("saved_literal:"+b.phase+":"+b.node_ids.join(","),!!e&&eq(b.node_ids,e.node_ids)&&eq(b.root_ids,[...e.root_ids].sort((a,b)=>a-b))&&b.dead===e.dead);
  c("literal_membership:"+b.phase+":"+b.node_ids.join(","),resolve(b.part).some(q=>eq(q,b.prefix))&&eq(resolve(b.forest).members,resolve(b.part)));
 }
 c("all_physical_literal_bindings",B.physical_literal_bindings.length===expected.size);
 for(const kind of ["dead","live"])for(const part of B.initial.parts[kind]){
  c("window_source_part:"+part.name,eq(resolve(part.name),part.root_ids.map(id=>R.root_summaries.find(x=>x.root===id).prefix))&&part.root_ids.length<=2);
  const theorem=ownByName.get(part.name+"Window"),dst=kind==="dead"?"deadForest57":"fullForest57";
  c("window_part_claim:"+part.name,theorem?.type.trim()===`theorem ${part.name}Window :\n    windowClaim ${part.name} ${dst}`&&theorem.body.trim()==="by\n  unfold windowClaim\n  decide +kernel");
 }
 for(const part of B.step_parts){
  const d=ownByName.get(part.theorem),desired=`theorem ${part.theorem} :\n    forestStepClaim ${part.phase} ${part.source_part} ${part.destination} (LatePrefixTransport.headGuard ${part.phase+1})`;
  c("step_part_claim:"+part.theorem,d?.type.trim()===desired&&d.body.trim()==="by\n  unfold forestStepClaim\n  decide +kernel");
  c("step_part_size:"+part.theorem,resolve(part.source_part).length<=16);
  const ids=R.nodes.filter(x=>x.phase===part.phase&&resolve(part.source_part).some(q=>eq(q,x.prefix))).map(x=>x.id);
  c("step_part_node_cover:"+part.theorem,eq([...part.node_ids].sort((a,b)=>a-b),ids.sort((a,b)=>a-b)));
 }
 for(const kind of ["dead","full"]){
  const d=ownByName.get(kind+"Certificate");
  c("concrete_certificate:"+kind,d.full===`def ${kind}Certificate : Certificate ${kind==="dead"?"dead53":"srcs53"} where\n  forests := ${kind}Forests\n  firstWindow := window${kind==="dead"?"Dead":"Full"}\n  nextSteps := ${kind}NextSteps`);
 }
 const allNames=new Set(records.map(x=>x.qualified_name));c("core_defs_and_consumers_present",["windowClaim","caps_window57_mem","Certificate","caps_endpoint69","caps_empty69_excluded"].every(n=>allNames.has("W20ScalarT240.Terminal22Selected16Remaining97Late."+n)));
 return{schema:"p196-root-finite97-source-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,counts:{checks:checks.length,failed:checks.filter(x=>!x.pass).length,own_declarations:api.records.length,called_declarations:called.records.length,modules:modules.size,print_selectors:printed,ground_definitions_resolved:cache.size,physical_literal_bindings:expected.size},original_query_calls:0,physical_predicate_evaluations:0,native_calls:0};
}