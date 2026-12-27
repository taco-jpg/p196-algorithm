function renderRemaining87Certificate(rawText,inputText,cacheText,partitionText,boundary,H){
"use strict";
const started=Date.now(),checks=[];
const expected=boundary.inputs;
function require(ok,label){if(!ok)throw Error(label);}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function check(id,pass,evidence){checks.push({id,pass:!!pass,evidence});require(pass,id);}
for(const[name,text]of Object.entries({raw:rawText,input:inputText,cache:cacheText,partition:partitionText})){
 const pin=H.pin(text),want=expected[name];
 check("whole_input:"+name,pin.git_blob===want.git_blob&&pin.bytes===want.bytes&&pin.sha256===want.sha256,{observed:pin});
}
check("fixed_input_and_provider",expected.input.git_blob==="f556bed9d340606ec01b75b98fa4bb230404ed8c"&&expected.cache.git_blob==="f09cb43c3c4417d6119f850a1af81cfbdf2a429d"&&expected.partition.git_blob==="ee938fb41591d21add6d75591e69779477e3b621",{inputs:expected});
const R=JSON.parse(rawText),I=JSON.parse(inputText),C=JSON.parse(cacheText);
check("complete_original",R.schema==="p196-new87-phase45-through53-result-v1"&&R.status==="COMPLETE"&&eq(R.counts,boundary.counts),{schema:R.schema,status:R.status,counts:R.counts});
check("fixed_scopes",R.scope.source_phase===45&&R.scope.terminal_phase===53&&R.scope.roots===87&&R.scope.linked_contexts===338&&eq(R.scope.inlets,[0,1])&&I.roots.length===87&&I.context_table.length===338&&R.layers.length===9,{scope:R.scope});
check("same_context_provenance",eq(R.context_table,I.context_table)&&eq(R.provenance,I.provenance)&&eq(R.scope.limits,I.limits),{contexts:R.context_table.length});
const seedMatch=partitionText.match(/^def remaining45 : List \(List Nat\) := (\[[^\n]*\])$/m);
require(seedMatch,"literal remaining45 declaration");
const sourceSeeds=JSON.parse(seedMatch[1]),inputSeeds=I.roots.map(r=>r.prefix);
check("exact_source_seed_order",eq(sourceSeeds,inputSeeds)&&eq(R.layers[0].node_ids.map(id=>R.nodes[id].prefix),inputSeeds),{seeds:87});
const stem="Terminal22Selected16Forced24HeadsRemainingThrough53",ns="W20ScalarT240."+stem,pre="P196.W20ScalarT240.";
const guardNamespace="Terminal22Selected16CodeOneThirdResidualThrough53";
const rowsByPhase={},recordsByPhase={},files=[],bindings=[],partBindings=[],edgeBindings=[],witnessBindings=[];
const row=q=>"["+q.join(",")+"]",rowList=qs=>"["+qs.map(row).join(",")+"]";
function cmp(a,b){for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;}
function tree(qs){if(qs.length===0)return ".empty";const m=Math.floor(qs.length/2);return "(.node "+tree(qs.slice(0,m))+" "+row(qs[m])+" "+tree(qs.slice(m+1))+")";}
function header(imports){return imports.map(x=>"import "+pre+x).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixTreeMembership PrefixTreeForest\nopen "+guardNamespace+"\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n";}
function file(suffix,imports,body){const module=stem+suffix,text=header(imports)+body+"\nend "+ns+"\n",pin=H.pin(text);require(pin.bytes<=boundary.limits.max_source_bytes,"individual source bound");files.push({path:"source/P196/W20ScalarT240/"+module+".lean.txt",module:pre+module,text,pin,imports:imports.map(x=>pre+x),prints:[...text.matchAll(/^#print axioms (\S+)/gm)].map(m=>ns+"."+m[1]),status:"NOT_INVOKED"});}
const edgesBySource=new Map(),incomingContexts=new Map(),cacheByKey=new Map(C.records.map(r=>[r.key,r]));
for(const e of R.edges){if(!edgesBySource.has(e.source_id))edgesBySource.set(e.source_id,[]);edgesBySource.get(e.source_id).push(e);}
const ids=new Set(),keys=new Set(),depths=[7,7,7,7,6,6,6,6,5];
for(let li=0;li<R.layers.length;li++){
 const layer=R.layers[li],s=45+li;
 check("layer_identity:"+s,layer.phase===s&&layer.node_ids.length===boundary.layers[li],{count:layer.node_ids.length});
 const records=layer.node_ids.map(id=>R.nodes[id]);
 for(const n of records){
  const key=s+"|"+n.prefix.join(","),es=(edgesBySource.get(n.id)||[]).slice().sort((a,b)=>a.eta-b.eta);
  check("saved_node:"+n.id,R.nodes[n.id]===n&&n.phase===s&&!ids.has(n.id)&&!keys.has(key)&&n.prefix.length===depths[li]&&n.prefix.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)&&n.context_ids.length>0&&n.context_ids.every(x=>Number.isInteger(x)&&0<=x&&x<338)&&new Set(n.context_ids).size===n.context_ids.length&&(s===53?es.length===0:es.length===2&&es[0].eta===0&&es[1].eta===1),{id:n.id,phase:s,depth:n.prefix.length,contexts:n.context_ids,edge_ids:es.map(e=>e.id)});
  ids.add(n.id);keys.add(key);
 }
 records.sort((a,b)=>cmp(a.prefix,b.prefix));recordsByPhase[s]=records;rowsByPhase[s]=records.map(n=>n.prefix.slice());
}
check("complete_node_partition",ids.size===R.nodes.length&&R.nodes.length===R.counts.physical_nodes,{count:ids.size});
let accepted=0,rejected=0,newPairs=0,copiedPairs=0;
for(const e of R.edges){
 const a=R.nodes[e.source_id],b=e.target_id===null?null:R.nodes[e.target_id],savedAccepted=e.partial_edge.value===true&&e.target_guard.value===true,key=e.phase+"|"+a.prefix.join(",")+"|"+e.eta;
 const acceptedJoin=savedAccepted?b&&b.phase===a.phase+1&&eq(b.prefix,e.destination)&&eq(e.carried_context_ids,a.context_ids):e.target_id===null&&e.carried_context_ids.length===0;
 check("saved_edge:"+e.id,R.edges[e.id]===e&&a&&e.phase===a.phase&&(e.eta===0||e.eta===1)&&eq(e.source_context_ids,a.context_ids)&&typeof e.partial_edge.value==="boolean"&&typeof e.target_guard.value==="boolean"&&acceptedJoin,{id:e.id,source:e.source_id,target:e.target_id,phase:e.phase,inward:e.eta,accepted:savedAccepted,origin:e.record_origin});
 if(savedAccepted){accepted++;if(!incomingContexts.has(b.id))incomingContexts.set(b.id,new Set());for(const c of e.carried_context_ids)incomingContexts.get(b.id).add(c);}else rejected++;
 if(e.record_origin.kind==="SAVED_OLD87_OLD43"){
  copiedPairs++;const old=cacheByKey.get(key);
  check("copied_record:"+e.id,!!old&&e.record_origin.key===key&&e.record_origin.cache===expected.cache.git_blob&&eq(e.record_origin.origins,old.origins)&&["raw","destination","partial_edge","target_guard"].every(k=>eq(old[k],e[k])),{edge_id:e.id,key,origins:e.record_origin.origins});
 }else{check("new_record_origin:"+e.id,e.record_origin.kind==="NEW_REMAINING87_EVALUATION"&&e.record_origin.key===key&&!cacheByKey.has(key),{origin:e.record_origin});newPairs++;}
 edgeBindings.push({edge_id:e.id,phase:e.phase,source_id:e.source_id,inward:e.eta,accepted:savedAccepted,target_id:e.target_id,origin:e.record_origin});
}
for(const n of R.nodes){
 const expectedContexts=n.phase===45?I.roots[n.id].context_ids:[...(incomingContexts.get(n.id)||[])].sort((a,b)=>a-b);
 check("exact_context_union:"+n.id,eq(n.context_ids,expectedContexts),{node_id:n.id,contexts:n.context_ids});
}
check("edge_totals",accepted===R.counts.carried_edges&&accepted+rejected===R.edges.length&&newPairs===R.counts.new_evaluations_completed&&copiedPairs===R.counts.reused_saved_bit_records&&R.edges.length===R.counts.bit_obligations_completed&&R.edges.length===R.counts.bit_obligations_attempted&&newPairs===R.counts.new_evaluations_entered&&R.edges.length===2*R.nodes.filter(n=>n.phase<53).length,{accepted,rejected,newPairs,copiedPairs});
for(let root=0;root<87;root++){
 const summary=R.root_summaries[root],seed=I.roots[root],terminalIds=R.nodes.filter(n=>n.phase===53&&seed.context_ids.some(c=>n.context_ids.includes(c))).map(n=>n.id),last=Math.max(...R.nodes.filter(n=>seed.context_ids.some(c=>n.context_ids.includes(c))).map(n=>n.phase));
 check("saved_root_summary:"+root,summary.root===root&&summary.query_index===seed.query_index&&eq(summary.prefix,seed.prefix)&&eq(summary.context_ids,seed.context_ids)&&eq(summary.terminal_ids,terminalIds)&&summary.last_reachable_phase===last&&summary.status===(terminalIds.length?"SURVIVES_THROUGH53":"DEAD_BY53"),{root,terminal_ids:terminalIds,last_phase:last,status:summary.status});
}
const seenWitnesses=new Set();
for(const w of R.witnesses){
 const c=I.context_table[w.context_id],end=R.nodes[w.terminal_id],key=w.terminal_id+"|"+w.context_id;
 let current=R.layers[0].node_ids[c.root],valid=w.edge_ids.length===8;
 for(let j=0;j<w.edge_ids.length;j++){const e=R.edges[w.edge_ids[j]];valid=valid&&!!e&&e.source_id===current&&e.phase===45+j&&e.carried_context_ids.includes(w.context_id)&&e.target_id!==null;current=e?.target_id;}
 check("saved_witness:"+key,valid&&!seenWitnesses.has(key)&&current===w.terminal_id&&!!end&&end.phase===53&&end.context_ids.includes(w.context_id)&&eq(end.prefix,w.terminal_prefix)&&w.root===c.root&&w.source_lookup_query_index===c.source_lookup_query_index&&eq(w.source_binding,c),{terminal_id:w.terminal_id,context_id:w.context_id,edge_ids:w.edge_ids});
 seenWitnesses.add(key);witnessBindings.push({terminal_id:w.terminal_id,context_id:w.context_id,root:w.root,edge_ids:w.edge_ids,source_binding:w.source_binding});
}
const terminalContexts=R.nodes.filter(n=>n.phase===53).flatMap(n=>n.context_ids.map(c=>n.id+"|"+c));
check("all_terminal_context_witnesses",R.witnesses.length===R.counts.terminal_context_witnesses&&terminalContexts.length===seenWitnesses.size&&terminalContexts.every(k=>seenWitnesses.has(k)),{witnesses:R.witnesses.length});
let data="/- Literal rendering of the complete retained87-root graph.\nOriginal "+expected.raw.git_blob+". All87 initial rows and every terminal row are retained.\nNo physical predicate, guard, classifier, search or native evaluation occurs in this renderer. -/\n\n";
data+="def entryRows45 : List (List Nat) := "+rowList(inputSeeds)+"\n\n";
for(let s=45;s<=53;s++){
 data+="def tree"+s+" : PrefixTree :=\n  "+tree(rowsByPhase[s])+"\n\n";
 data+="def forest"+s+" : Forest := .leaf tree"+s+"\n\n";
 data+="abbrev at"+s+" : List (List Nat) := forestMembers forest"+s+"\n\n";
 bindings.push({phase:s,tree:"tree"+s,forest:"forest"+s,at:"at"+s,count:rowsByPhase[s].length,rows:recordsByPhase[s].map((n,position)=>({position,node_id:n.id,prefix:n.prefix,context_ids:n.context_ids,edge_ids:(edgesBySource.get(n.id)||[]).map(e=>e.id)}))});
}
file("Data",["Terminal22Selected16CodeOneThirdResidualThrough53Guards","PrefixTreeForest"],data);
function joinExpr(names){return names.length===1?names[0]:"("+names[0]+" ++ "+joinExpr(names.slice(1))+")";}
function joinProof(s,names,proofs){return names.length===1?proofs[0]:"(append_sources "+s+" "+names[0]+" "+joinExpr(names.slice(1))+" forest"+(s+1)+" (guard "+(s+1)+") "+proofs[0]+" "+joinProof(s,names.slice(1),proofs.slice(1))+")";}
for(let s=45;s<=52;s++){
 const qs=rowsByPhase[s],names=[],proofs=[];let body="";
 for(let offset=0,part=0;offset<qs.length;offset+=32,part++){
  const label=String(part).padStart(3,"0"),name="partRows"+s+"_"+label,proof="partStep"+s+"_"+label,chunk=qs.slice(offset,offset+32);
  names.push(name);proofs.push(proof);
  body+="def "+name+" : List (List Nat) := "+rowList(chunk)+"\n\n";
  body+="theorem "+proof+" :\n    forestStepClaim "+s+" "+name+" forest"+(s+1)+" (guard "+(s+1)+") := by\n  unfold forestStepClaim\n  decide +kernel\n\n";
  partBindings.push({phase:s,part,rows_name:name,theorem:proof,row_count:chunk.length,sorted_offset:offset,node_ids:recordsByPhase[s].slice(offset,offset+32).map(n=>n.id),edge_ids:recordsByPhase[s].slice(offset,offset+32).flatMap(n=>(edgesBySource.get(n.id)||[]).map(e=>e.id))});
 }
 if(names.length===0)body+="theorem step"+s+" : forestStepClaim "+s+" at"+s+" forest"+(s+1)+" (guard "+(s+1)+") := by\n  unfold forestStepClaim\n  decide +kernel\n\n";
 else body+="theorem step"+s+" : forestStepClaim "+s+" at"+s+" forest"+(s+1)+" (guard "+(s+1)+") := by\n  change forestStepClaim "+s+" "+joinExpr(names)+" forest"+(s+1)+" (guard "+(s+1)+")\n  exact "+joinProof(s,names,proofs)+"\n\n";
 body+=proofs.concat(["step"+s]).map(x=>"#print axioms "+x).join("\n")+"\n";
 file("Step"+s,[stem+"Data"],body);
}
let finite="def finiteForest (s : Nat) : Forest :=\n  match s with\n";
for(let s=45;s<=53;s++)finite+="  | "+s+" => forest"+s+"\n";
finite+="  | _ => .leaf .empty\n\n";
finite+="theorem entry_contains45 :\n    entryRows45.all (fun q => forestContains q forest45)=true := by decide +kernel\n\n";
finite+="theorem entry_cover45 (q : List Nat) (hq : q∈entryRows45) : q∈at45 := by\n  exact forest_contains_mem q forest45 (List.all_eq_true.mp entry_contains45 q hq)\n\n";
finite+="theorem finite_steps (s : Nat) (hlo : 45≤s) (hhi : s≤52) :\n    forestStepClaim s (forestMembers (finiteForest s)) (finiteForest (s+1))\n      (guard (s+1)) := by\n  have phases : "+Array.from({length:8},(_,i)=>"s="+(45+i)).join(" ∨ ")+" := by omega\n  rcases phases with "+Array(8).fill("rfl").join(" | ")+"\n";
for(let s=45;s<=52;s++)finite+="  · exact step"+s+"\n";
finite+="\ntheorem terminal_count : at53.length="+rowsByPhase[53].length+" := by decide +kernel\n\n";
finite+=["entry_contains45","entry_cover45","finite_steps","terminal_count"].map(x=>"#print axioms "+x).join("\n")+"\n";
file("Finite",Array.from({length:8},(_,i)=>stem+"Step"+(45+i)),finite);
const actual=
"theorem entry_eq_seedRows : entryRows45=seedRows := by rfl\n\n"+
"def certificate : Certificate where\n  forest := finiteForest\n  seed_cover := by\n    intro q hq\n    apply entry_cover45 q\n    simpa only [entry_eq_seedRows] using hq\n  steps := finite_steps\n\n"+
"/-- Every actual entry among the87 retained phase45 prefixes reaches the\ncomplete phase53 forest. No saved relaxed path is asserted to be realized. -/\n"+
"theorem caps_endpoint53\n"+
"    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n"+
"    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)\n"+
"    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])\n"+
"    (h36 : (rows.getD (b+36) []).getD 4 0=13)\n"+
"    (hentry : (rows.getD (b+45) []).take 7∈seedRows) :\n"+
"    (rows.getD (b+53) []).take 5∈at53 := by\n"+
"  exact caps_certificate_endpoint certificate width rows hc b hb hw15 h27 h36 hentry\n\n"+
"#print axioms entry_eq_seedRows\n#print axioms certificate\n#print axioms caps_endpoint53\n";
file("Actual",[stem+"Finite",stem+"Consumer"],actual);
check("fixed_module_count",files.length===11,{modules:files.length});
check("all_sources_bound",files.reduce((n,f)=>n+f.pin.bytes,0)<=boundary.limits.max_total_source_bytes,{source_bytes:files.reduce((n,f)=>n+f.pin.bytes,0)});
check("no_unrelated_namespace_open",files.every(f=>!f.text.includes("JointChargeSupport")),{modules:files.length});
check("render_wall_bound",Date.now()-started<=boundary.limits.wall_ms,{elapsed_ms:Date.now()-started});
return {schema:"p196-new87-through53-literal-certificate-author-v1",status:"SOURCE_GENERATED_NATIVE_NOT_INVOKED",inputs:expected,files,bindings,part_bindings:partBindings,edge_bindings:edgeBindings,witness_bindings:witnessBindings,checks,counts:{modules:files.length,parts:partBindings.length,rows:R.nodes.length,bit_obligations:R.edges.length,roots:87,contexts:338,terminals:rowsByPhase[53].length,witnesses:R.witnesses.length,prints:files.reduce((n,f)=>n+f.prints.length,0)},elapsed_ms:Date.now()-started,qualifications:{source_only:true,new_query_calls:0,old_query_replays:0,physical_guard_evaluations:0,finite_proof_evaluations:0,native_calls:0,actual_realization_claimed:false,root_exclusion_claimed:false}};
}
