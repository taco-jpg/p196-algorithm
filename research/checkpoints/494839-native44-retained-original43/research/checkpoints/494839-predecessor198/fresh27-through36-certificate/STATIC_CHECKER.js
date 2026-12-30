/* Compare exact source literals and already-saved node/edge/context fields only. No transition, guard, membership or feasibility predicate is called. */
function checkSavedFresh27Certificate(result,input,generated,api,H){
 const checks=[];const ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 const listKey=q=>q.join(",");
 ck("complete original result",result.status==="COMPLETE");
 ck("frozen input scope",result.scope.source_phase===27&&result.scope.terminal_phase===36&&result.scope.roots===2);
 ck("same limits",eq(result.scope.limits,input.limits));
 ck("same full context table",eq(result.context_table,input.context_table));
 ck("exact counts",eq(Object.values(result.counts),[176,242,242,242,55,2,0,70]));
 const nodes=new Map(result.nodes.map(n=>[n.id,n])),edges=new Map(result.edges.map(e=>[e.id,e]));
 ck("176 dense unique node IDs",nodes.size===176&&result.nodes.every((n,i)=>n.id===i));
 ck("242 dense unique edge IDs",edges.size===242&&result.edges.every((e,i)=>e.id===i));
 ck("ten exact layer phases",eq(result.layers.map(l=>l.phase),Array.from({length:10},(_,i)=>27+i)));
 ck("exact layer sizes",eq(result.layers.map(l=>l.node_ids.length),[2,4,4,8,8,16,17,34,28,55]));
 const covered=new Set();
 const outgoing=new Map(),incoming=new Map();
 for(const edge of result.edges){
  const src=nodes.get(edge.source_id),dst=nodes.get(edge.target_id);
  ck("edge source phase "+edge.id,src&&edge.phase===src.phase&&edge.phase>=27&&edge.phase<=35);
  ck("edge target phase "+edge.id,dst&&dst.phase===src.phase+1);
  ck("edge exact saved target "+edge.id,eq(edge.destination,dst.prefix));
  ck("edge bit literal "+edge.id,edge.eta===0||edge.eta===1);
  ck("saved full physical edge pass "+edge.id,edge.partial_edge.value===true&&Object.values(edge.partial_edge.checks).every(x=>x===true));
  ck("saved full target guard pass "+edge.id,edge.target_guard.value===true&&edge.target_guard.head_ok===true&&edge.target_guard.fifth36_ok===true);
  ck("saved guard base is same destination prefix "+edge.id,eq(edge.target_guard.base,edge.destination.slice(0,-1)));
  ck("source contexts retained "+edge.id,eq(edge.source_context_ids,src.context_ids)&&eq(edge.carried_context_ids,src.context_ids)&&edge.carried_context_ids.every(x=>dst.context_ids.includes(x)));
  if(!outgoing.has(src.id))outgoing.set(src.id,[]);outgoing.get(src.id).push(edge);
  if(!incoming.has(dst.id))incoming.set(dst.id,[]);incoming.get(dst.id).push(edge);
 }
 for(const layer of result.layers){
  const phase=layer.phase,depth=input.natural_depths[phase-27];
  const layerNodes=layer.node_ids.map(id=>nodes.get(id));
  ck("phase unique rows "+phase,new Set(layerNodes.map(n=>listKey(n.prefix))).size===layerNodes.length);
  for(const n of layerNodes){
   ck("node layer and depth "+n.id,n.phase===phase&&n.prefix.length===depth);
   ck("node exact coefficient range "+n.id,n.prefix.every(x=>Number.isInteger(x)&&0<=x&&x<=18));
   ck("node context domain "+n.id,n.context_ids.length>0&&n.context_ids.every(x=>x===0||x===1)&&eq(n.context_ids,[...new Set(n.context_ids)].sort()));
   ck("node single layer "+n.id,!covered.has(n.id));covered.add(n.id);
   if(phase<36)ck("both saved Fin2 obligations "+n.id,eq((outgoing.get(n.id)||[]).map(e=>e.eta).sort(),[0,1]));
   else ck("no outgoing beyond36 "+n.id,!outgoing.has(n.id));
   if(phase>27)ck("complete saved context join "+n.id,eq(n.context_ids,[...new Set((incoming.get(n.id)||[]).flatMap(e=>e.carried_context_ids))].sort()));
  }
  const binding=generated.bindings.find(x=>x.phase===phase),sorted=layerNodes.slice().sort((a,b)=>cmp(a.prefix,b.prefix));
  ck("exact original layer binding "+phase,eq(binding.source_node_ids,layer.node_ids));
  ck("literal-only sorted nodes "+phase,eq(binding.sorted_node_ids,sorted.map(n=>n.id)));
  ck("literal-only rows "+phase,eq(generated.rows[phase],sorted.map(n=>n.prefix)));
 }
 ck("all176 nodes represented",covered.size===176);
 for(const root of input.roots){const n=nodes.get(root.id);ck("exact input entry "+root.id,n.phase===27&&eq(n.prefix,root.prefix)&&eq(n.context_ids,root.context_ids));}
 const witnessKeys=new Set();
 for(const [i,w] of result.witnesses.entries()){
  const root=input.roots[w.root];let curr=root.id;
  ck("nine-edge witness "+i,w.edge_ids.length===9&&root.context_ids.includes(w.context_id));
  for(const [j,id] of w.edge_ids.entries()){
   const e=edges.get(id);
   ck("witness saved edge join "+i+"."+j,e&&e.source_id===curr&&e.phase===27+j&&e.carried_context_ids.includes(w.context_id));curr=e.target_id;
  }
  ck("witness terminal identity "+i,curr===w.terminal_id&&eq(nodes.get(curr).prefix,w.terminal_prefix)&&nodes.get(curr).phase===36);
  ck("witness original context provenance "+i,w.source_data===input.provenance.source_data.git_blob&&w.endpoint_index===root.endpoint_index&&w.code===null&&w.code_constraint==="code.val/2=1");
  const key=w.context_id+":"+w.terminal_id;ck("unique context/terminal witness "+i,!witnessKeys.has(key));witnessKeys.add(key);
 }
 ck("exact70 context witnesses",witnessKeys.size===70);
 const terminalNodes=result.layers.at(-1).node_ids.map(id=>nodes.get(id));
 ck("every terminal/context represented",terminalNodes.every(n=>n.context_ids.every(c=>witnessKeys.has(c+":"+n.id))));
 for(const rs of result.root_summaries){
  ck("root summary exact terminal set "+rs.root,eq(rs.terminal_ids,terminalNodes.filter(n=>n.context_ids.includes(rs.root)).map(n=>n.id)));
  ck("root is unresolved after36 "+rs.root,rs.status==="SURVIVES_THROUGH36"&&rs.last_reachable_phase===36);
 }
 ck("twelve new sources",generated.files.length===12);
 ck("thirteen finite partitions",generated.partitions.length===13);
 ck("forty-six print commands",generated.files.reduce((n,f)=>n+f.prints.length,0)===46);
 const literal=generated.files.find(x=>x.module.endsWith("Literals")).text;
 function parsedList(text,name){
  const at=text.indexOf("def "+name+" : List (List Nat) := ");
  if(at<0)throw Error("missing list "+name);
  const start=text.indexOf("[",at),end=text.indexOf("\n]",start)+2;
  return JSON.parse(text.slice(start,end));
 }
 function parsedTree(text,name){
  const at=text.indexOf("def "+name+" : PrefixTree := ");if(at<0)throw Error("missing tree "+name);
  let pos=at+("def "+name+" : PrefixTree := ").length;
  const ws=()=>{while(/\s/.test(text[pos]||""))pos++;};
  function t(){ws();if(text.startsWith(".empty",pos)){pos+=6;return [];}
   if(!text.startsWith("(.node ",pos))throw Error("tree constructor "+name);pos+=7;
   const left=t();ws();const close=text.indexOf("]",pos);if(text[pos]!=="["||close<0)throw Error("tree row");
   const q=JSON.parse(text.slice(pos,close+1));pos=close+1;const right=t();ws();if(text[pos++]!==")")throw Error("tree delimiter");
   return [...left,q,...right];
  }return t();
 }
 for(let s=27;s<=36;s++){
  ck("literal rows text "+s,eq(parsedList(literal,"rows"+s),generated.rows[s]));
  ck("literal tree inorder "+s,eq(parsedTree(literal,"tree"+s),generated.rows[s]));
  ck("literal members theorem "+s,literal.includes("theorem forest_rows"+s+" : forestMembers (.leaf tree"+s+")=rows"+s+" := by\n  rfl"));
 }
 const partitionNodeIds=[];
 for(const p of generated.partitions){
  const f=generated.files.find(x=>x.module.endsWith("Step"+p.phase));
  ck("partition literal text "+p.name,eq(parsedList(f.text,p.name),p.rows));
  ck("partition size at most16 "+p.name,p.rows.length>0&&p.rows.length<=16);
  ck("partition exact saved node rows "+p.name,eq(p.node_ids.map(id=>nodes.get(id).prefix),p.rows));
  ck("partition both bits/full guard/full edge "+p.name,f.text.includes("theorem "+p.name+"_ok :\n    forestStepClaim "+p.phase+" "+p.name+" (.leaf tree"+(p.phase+1)+") (oneGuard "+(p.phase+1)+") := by\n  unfold forestStepClaim\n  decide +kernel"));
  partitionNodeIds.push(...p.node_ids);
 }
 ck("every121 source node in one leaf partition",partitionNodeIds.length===121&&new Set(partitionNodeIds).size===121&&result.nodes.filter(n=>n.phase<36).every(n=>partitionNodeIds.includes(n.id)));
 ck("all242 implications represented",partitionNodeIds.length*2===result.edges.length);
 for(let s=27;s<=35;s++){
  const f=generated.files.find(x=>x.module.endsWith("Step"+s)),parts=generated.partitions.filter(p=>p.phase===s);
  ck("whole phase source list "+s,eq(parts.flatMap(p=>p.rows),generated.rows[s]));
  ck("whole phase target type "+s,f.text.includes("forestStepClaim "+s+" rows"+s+" (.leaf tree"+(s+1)+") (oneGuard "+(s+1)+")"));
  ck("explicit source assembly "+s,f.text.includes("rw [source_rows"+s+"]")&&f.text.includes("theorem source_rows"+s));
 }
 const finite=generated.files.find(x=>x.module.endsWith("Finite")).text;
 ck("retained conditional certificate import",finite.includes("import P196.W20ScalarT240.Terminal22Selected16FreshResidual27Through36Consumer\n"));
 ck("concrete certificate constructed",finite.includes("def savedCertificate : Certificate := {")&&finite.includes("seed_cover := by")&&finite.includes("steps := by"));
 for(let s=27;s<=35;s++)ck("certificate exact phase branch "+s,finite.includes("change forestStepClaim "+s+" (forestMembers (.leaf tree"+s+")) (.leaf tree"+(s+1)+") (oneGuard "+(s+1)+")\n      rw [forest_rows"+s+"]\n      exact step"+s));
 const actual=api.own.filter(r=>r.module.endsWith("Actual"));
 const retained=api.called;
 for(const [n,oldName] of [["caps_endpoint36","caps_certificate_endpoint"],["caps_residual24_endpoint36","caps_residual24_certificate_endpoint"]]){
  const a=actual.find(x=>x.name===n),old=retained.find(x=>x.name===oldName);
  const expected=old.type.replace("theorem "+oldName+"\n    (cert : Certificate)","theorem "+n).replace("forestMembers (cert.forest 36)","rows36");
  ck("exact actual type delta "+n,a.type===expected);
  ck("same actual call "+n,a.body.includes(oldName+" savedCertificate"));
  ck("actual endpoint same row "+n,a.body.includes("change (rows.getD (b+36) []).take 10∈forestMembers (.leaf tree36) at endpoint"));
 }
 const srcMap=new Map([...api.source_map].map(x=>[x.module,x]));
 const textMap=new Map([...generated.files,...api.reference_texts].map(x=>[x.module,x.text]));
 for(const r of [...api.own,...api.called]){
  const t=textMap.get(r.module);ck("full API source exists "+r.qualified_name,typeof t==="string"&&eq(H.pin(t),r.source));
  ck("full API reconstruction "+r.qualified_name,r.type+r.separator+r.body===r.full);
  const bytes=H.utf8(t),full=H.utf8(r.full);
  ck("full API byte interval "+r.qualified_name,eq(Array.from(bytes.slice(r.start_byte,r.end_byte)),Array.from(full)));
  ck("full API pins "+r.qualified_name,eq(H.pin(r.full),r.full_pin)&&eq(H.pin(r.type),r.type_pin)&&eq(H.pin(r.body),r.body_pin));
 }
 for(const f of generated.files){
  ck("full source pin "+f.module,eq(H.pin(f.text),f.pin));
  ck("exact source limits "+f.module,f.text.includes("set_option maxHeartbeats 4000000")&&f.text.includes("set_option maxRecDepth 10000"));
  ck("no proof escape "+f.module,!/^\s*(?:axiom|opaque|unsafe|sorry)\b/m.test(f.text)&&!/\b(?:sorry|admit|native_decide|sorryAx)\b/.test(f.text));
  const names=[...f.text.matchAll(/^#print axioms (\S+)/gm)].map(x=>"W20ScalarT240.Terminal22Selected16FreshResidual27Through36."+x[1]);
  ck("exact prints "+f.module,eq(names,f.prints)&&names.every(n=>api.own.some(r=>r.qualified_name===n)));
 }
 return {schema:"p196-fresh27-through36-finite-author-comparison-v1",status:"ALL_STATIC_SOURCE_AND_SAVED_JOIN_CHECKS_PASS",count:checks.length,checks,
  counts:{nodes:176,source_nodes:121,bit_records:242,terminal_rows:55,context_witnesses:70,new_sources:12,partitions:13,prints:46,own_declarations:api.own.length,called_declarations:api.called.length},
  source_result:"575116c2000b356da641de7e17301fb1ae36bf11",source_bindings:generated.bindings,partitions:generated.partitions,
  saved_context_table:result.context_table,saved_root_summaries:result.root_summaries,saved_witnesses:result.witnesses,
  limits:"Static literal, tree-constructor and saved-field comparison only. No partialRaw/partialEdgeB/oneGuard/treeContains/recurrence/feasibility evaluation.",
  native_status:"NOT_INVOKED",independent_review:"PENDING_PARENT",old_shorter4238:"CONSUMED_OUTCOME_UNOBSERVED_UNTOUCHED"};
}
