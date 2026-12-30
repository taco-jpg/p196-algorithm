function renderRemaining224Certificate(rawText,projectionText,inputText,partitionText,H){
"use strict";
const started=Date.now();
const expected={
 raw:{git_blob:"0ae4fd4f30c15c47f9e5247fbfeb22af9130c70f",bytes:5955378,sha256:"f60548364ce5b3f52a430bb5c2968105fd2d98019aa484abfe83f983fb6c5f5a"},
 projection:{git_blob:"2c66772654fd959c5b404274d4873c81df74d6d5",bytes:1653637,sha256:"9c55059fadea322ef3e5d9b722c2e210f1ddbf86977e19986b870bc248e9db85"},
 input:{git_blob:"1466ce8664c46fc21198af86850b31475479d60d",bytes:2493575,sha256:"92ac6dd94ac5e94439a08153584c1f80897fff353906da201302968c8e90b1c9"},
 partition:{git_blob:"314f460476b4bd3a4cbe125a4ce27ad75e2e3c31",bytes:11423,sha256:"b331e336e568db250cf7eba00d4b68fc878e6f781a3f04641e576abaf80a2382"}
};
const checks=[];
function require(ok,label){if(!ok)throw Error(label);}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function check(id,pass,evidence){checks.push({id,pass:!!pass,evidence});require(pass,id);}
for(const [name,txt] of Object.entries({raw:rawText,projection:projectionText,input:inputText,partition:partitionText})){
 const pin=H.pin(txt),want=expected[name];
 check("whole_input:"+name,pin.git_blob===want.git_blob&&pin.bytes===want.bytes&&pin.sha256===want.sha256,{observed:pin});
}
const R=JSON.parse(rawText),P=JSON.parse(projectionText),I=JSON.parse(inputText);
const counts={nodes:4472,completed_pairs:8416,new_original_pairs:7100,copied_cache_pairs:1316,accepted:7012,rejected:1404,terminals:264,live_roots:140,dead_roots:84};
check("complete_original",R.schema==="p196-remaining224-heads36-through45-result-v1"&&R.status==="COMPLETE"&&eq(R.counts,counts),{schema:R.schema,status:R.status,counts:R.counts});
check("projection_identity",eq(P.original,expected.raw)&&P.status==="EXACT_SAVED_DATA_PROJECTION_NOT_A_NEW_QUERY",{original:P.original});
check("exact_scopes",eq(R.scope,I.scope)&&eq(P.scope,R.scope)&&eq(R.scope,{start:36,terminal:45,roots:224,inlets:[0,1],widths:[10,9,9,9,9,8,8,8,8,7]}),{scope:R.scope});
check("saved_array_lengths",R.nodes.length===4472&&R.edges.length===8416&&R.layers.length===10&&R.root_ids.length===224&&R.root_summaries.length===224,{nodes:R.nodes.length,edges:R.edges.length});
check("exact_saved_layer_projection",eq(P.layers,R.layers.map(l=>({phase:l.phase,rows:l.node_ids.map(id=>R.nodes[id])}))),{layers:P.layers.map(l=>({phase:l.phase,count:l.rows.length}))});
check("unchanged_ancestry",eq(R.root_ancestry,I.root_ancestry)&&eq(P.root_ancestry,R.root_ancestry)&&eq(R.upstream_context_table,I.upstream_context_table)&&eq(P.upstream_context_table,R.upstream_context_table),{roots:I.root_ancestry.length,upstream_contexts:I.upstream_context_table.length});
check("unchanged_summaries",eq(P.root_summaries,R.root_summaries),{count:R.root_summaries.length});
const match=partitionText.match(/^def remaining36 : List \(List Nat\) := (\[[^\n]*\])$/m);
require(match,"literal remaining36 declaration");
const sourceSeeds=JSON.parse(match[1]);
check("exact_source_seed_order",eq(sourceSeeds,I.roots)&&eq(R.root_ids.map(id=>R.nodes[id].prefix),I.roots),{seeds:I.roots.length,source:expected.partition});
const stem="Terminal22Selected16Forced24HeadsThrough45",ns="W20ScalarT240."+stem,pre="P196.W20ScalarT240.";
const rowsByPhase={},recordsByPhase={},files=[],bindings=[],partBindings=[],edgeBindings=[];
const row=q=>"["+q.join(",")+"]";
const rowList=qs=>"["+qs.map(row).join(",")+"]";
function cmp(a,b){for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;}
function tree(qs){if(qs.length===0)return ".empty";const m=Math.floor(qs.length/2);return "(.node "+tree(qs.slice(0,m))+" "+row(qs[m])+" "+tree(qs.slice(m+1))+")";}
function header(imports){return imports.map(x=>"import "+pre+x).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixTreeMembership PrefixTreeForest\nopen Terminal22Selected16ResidualThrough45\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n";}
function file(suffix,imports,body){const module=stem+suffix,text=header(imports)+body+"\nend "+ns+"\n",pin=H.pin(text);require(pin.bytes<=262144,"individual source bound");files.push({path:"source/P196/W20ScalarT240/"+module+".lean.txt",module:pre+module,text,pin,imports:imports.map(x=>pre+x),prints:[...text.matchAll(/^#print axioms (\S+)/gm)].map(m=>ns+"."+m[1]),status:"NOT_INVOKED"});}
const edgesBySource=new Map();
for(const e of R.edges){if(!edgesBySource.has(e.source_id))edgesBySource.set(e.source_id,[]);edgesBySource.get(e.source_id).push(e);}
const ids=new Set(),keys=new Set();
const expectedLayers=[224,161,316,250,492,391,749,550,1075,264];
for(let li=0;li<R.layers.length;li++){
 const layer=R.layers[li],s=36+li;
 check("layer_identity:"+s,layer.phase===s&&layer.node_ids.length===expectedLayers[li],{count:layer.node_ids.length});
 const records=layer.node_ids.map(id=>R.nodes[id]);
 for(const n of records){
  const key=s+"|"+n.prefix.join(","),es=(edgesBySource.get(n.id)||[]).slice().sort((a,b)=>a.inward-b.inward);
  check("saved_node:"+n.id,R.nodes[n.id]===n&&n.phase===s&&!ids.has(n.id)&&!keys.has(key)&&n.prefix.length===R.scope.widths[li]&&n.prefix.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)&&n.context_ids.every(x=>Number.isInteger(x)&&0<=x&&x<224)&&new Set(n.context_ids).size===n.context_ids.length&&(s===45?es.length===0:es.length===2&&es[0].inward===0&&es[1].inward===1),{id:n.id,phase:s,depth:n.prefix.length,contexts:n.context_ids,edge_ids:es.map(e=>e.id)});
  ids.add(n.id);keys.add(key);
 }
 records.sort((a,b)=>cmp(a.prefix,b.prefix));recordsByPhase[s]=records;rowsByPhase[s]=records.map(n=>n.prefix.slice());
}
check("complete_node_partition",ids.size===4472,{count:ids.size});
const cached=I.old_cache;let accepted=0,rejected=0,newPairs=0,copiedPairs=0;
for(const e of R.edges){
 const a=R.nodes[e.source_id],b=e.target_id===null?null:R.nodes[e.target_id];
 const savedAccepted=e.partial_edge.value===true&&e.target_guard.value===true;
 const acceptedJoin=e.accepted?b&&b.phase===a.phase+1&&eq(b.prefix,e.destination)&&a.context_ids.every(c=>b.context_ids.includes(c)):e.target_id===null;
 check("saved_edge:"+e.id,R.edges[e.id]===e&&a&&e.phase===a.phase&&(e.inward===0||e.inward===1)&&eq(e.source_context_ids,a.context_ids)&&typeof e.partial_edge.value==="boolean"&&typeof e.target_guard.value==="boolean"&&e.accepted===savedAccepted&&acceptedJoin,{id:e.id,source:e.source_id,target:e.target_id,phase:e.phase,inward:e.inward,accepted:e.accepted,origin:e.origin});
 if(e.accepted)accepted++;else rejected++;
 if(e.origin.kind==="EXACT_SAVED_EDGE"){
  copiedPairs++;const old=cached.edges[e.origin.edge_id],oldNode=old&&cached.nodes[old.source_id];
  check("copied_record:"+e.id,old&&oldNode&&eq(e.origin.result,{git_blob:"38e8a5a190e880b656eff60d912f2ac7968f36f1",bytes:5265929,sha256:"5a9b516dc52b258386eef4a8cf0ca72daf7b9d3493fe2d9d8acdb5d665001628"})&&old.phase===e.phase&&old.eta===e.inward&&eq(oldNode.prefix,a.prefix)&&["raw","destination","partial_edge","target_guard"].every(k=>eq(old[k],e[k]))&&e.accepted===(old.partial_edge.value===true&&old.target_guard.value===true),{edge_id:e.id,old_edge_id:e.origin.edge_id,fields:["raw","destination","partial_edge","target_guard","accepted"]});
 }else{check("new_record_origin:"+e.id,e.origin.kind==="NEW_ORIGINAL_EDGE",{origin:e.origin});newPairs++;}
 edgeBindings.push({edge_id:e.id,phase:e.phase,source_id:e.source_id,inward:e.inward,accepted:e.accepted,target_id:e.target_id,origin:e.origin});
}
check("edge_totals",accepted===7012&&rejected===1404&&newPairs===7100&&copiedPairs===1316,{accepted,rejected,newPairs,copiedPairs});
for(let root=0;root<224;root++){
 const summary=R.root_summaries[root],terminalIds=R.nodes.filter(n=>n.phase===45&&n.context_ids.includes(root)).map(n=>n.id),last=Math.max(...R.nodes.filter(n=>n.context_ids.includes(root)).map(n=>n.phase));
 check("saved_root_summary:"+root,summary.root===root&&eq(summary.prefix,I.roots[root])&&eq(summary.terminal_ids,terminalIds)&&summary.last_phase===last&&summary.status===(terminalIds.length?"SURVIVES_THROUGH45":"DEAD_BEFORE45")&&summary.original_node_id===I.root_ancestry[root].original_node_id&&eq(summary.original_context_ids,I.root_ancestry[root].original_context_ids),{root,terminal_ids:terminalIds,last_phase:last,status:summary.status});
}
let data="/- Literal rendering of the complete retained224-root graph.\nOriginal "+expected.raw.git_blob+"; saved-layer projection "+expected.projection.git_blob+".\nAll224 initial rows and all264 terminal rows are retained.\nNo physical predicate, guard, classifier, search or native evaluation occurs in this renderer. -/\n\n";
data+="def entryRows36 : List (List Nat) := "+rowList(I.roots)+"\n\n";
for(let s=36;s<=45;s++){
 data+="def tree"+s+" : PrefixTree :=\n  "+tree(rowsByPhase[s])+"\n\n";
 data+="def forest"+s+" : Forest := .leaf tree"+s+"\n\n";
 data+="abbrev at"+s+" : List (List Nat) := forestMembers forest"+s+"\n\n";
 bindings.push({phase:s,tree:"tree"+s,forest:"forest"+s,at:"at"+s,count:rowsByPhase[s].length,rows:recordsByPhase[s].map((n,position)=>({position,node_id:n.id,prefix:n.prefix,context_ids:n.context_ids,edge_ids:(edgesBySource.get(n.id)||[]).map(e=>e.id)}))});
}
file("Data",["Terminal22Selected16ResidualThrough45Guards","PrefixTreeForest"],data);
function joinExpr(names){return names.length===1?names[0]:"("+names[0]+" ++ "+joinExpr(names.slice(1))+")";}
function joinProof(s,names,proofs){return names.length===1?proofs[0]:"(append_sources "+s+" "+names[0]+" "+joinExpr(names.slice(1))+" forest"+(s+1)+" (lateOneGuard "+(s+1)+") "+proofs[0]+" "+joinProof(s,names.slice(1),proofs.slice(1))+")";}
for(let s=36;s<=44;s++){
 const qs=rowsByPhase[s],names=[],proofs=[];let body="";
 for(let offset=0,part=0;offset<qs.length;offset+=32,part++){
  const label=String(part).padStart(3,"0"),name="partRows"+s+"_"+label,proof="partStep"+s+"_"+label,chunk=qs.slice(offset,offset+32);
  names.push(name);proofs.push(proof);
  body+="def "+name+" : List (List Nat) := "+rowList(chunk)+"\n\n";
  body+="theorem "+proof+" :\n    forestStepClaim "+s+" "+name+" forest"+(s+1)+" (lateOneGuard "+(s+1)+") := by\n  unfold forestStepClaim\n  decide +kernel\n\n";
  partBindings.push({phase:s,part,rows_name:name,theorem:proof,row_count:chunk.length,sorted_offset:offset,node_ids:recordsByPhase[s].slice(offset,offset+32).map(n=>n.id),edge_ids:recordsByPhase[s].slice(offset,offset+32).flatMap(n=>(edgesBySource.get(n.id)||[]).map(e=>e.id))});
 }
 body+="theorem step"+s+" : forestStepClaim "+s+" at"+s+" forest"+(s+1)+" (lateOneGuard "+(s+1)+") := by\n  change forestStepClaim "+s+" "+joinExpr(names)+" forest"+(s+1)+" (lateOneGuard "+(s+1)+")\n  exact "+joinProof(s,names,proofs)+"\n\n";
 body+=proofs.concat(["step"+s]).map(x=>"#print axioms "+x).join("\n")+"\n";
 file("Step"+s,[stem+"Data"],body);
}
let finite="def finiteForest (s : Nat) : Forest :=\n  match s with\n";
for(let s=36;s<=45;s++)finite+="  | "+s+" => forest"+s+"\n";
finite+="  | _ => .leaf .empty\n\n";
finite+="theorem entry_contains36 :\n    entryRows36.all (fun q => forestContains q forest36)=true := by decide +kernel\n\n";
finite+="theorem entry_cover36 (q : List Nat) (hq : q∈entryRows36) : q∈at36 := by\n  exact forest_contains_mem q forest36 (List.all_eq_true.mp entry_contains36 q hq)\n\n";
finite+="theorem finite_steps (s : Nat) (hlo : 36≤s) (hhi : s≤44) :\n    forestStepClaim s (forestMembers (finiteForest s)) (finiteForest (s+1))\n      (lateOneGuard (s+1)) := by\n  have phases : "+Array.from({length:9},(_,i)=>"s="+(36+i)).join(" ∨ ")+" := by omega\n  rcases phases with "+Array(9).fill("rfl").join(" | ")+"\n";
for(let s=36;s<=44;s++)finite+="  · exact step"+s+"\n";
finite+="\ntheorem terminal_count : at45.length=264 := by decide +kernel\n\n";
finite+=["entry_contains36","entry_cover36","finite_steps","terminal_count"].map(x=>"#print axioms "+x).join("\n")+"\n";
file("Finite",Array.from({length:9},(_,i)=>stem+"Step"+(36+i)),finite);
const actual=
"theorem entry_eq_seedRows : entryRows36=seedRows := by rfl\n\n"+
"def certificate : Certificate where\n  forest := finiteForest\n  seed_cover := by\n    intro q hq\n    apply entry_cover36 q\n    simpa only [entry_eq_seedRows] using hq\n  steps := finite_steps\n\n"+
"/-- Every actual entry among the224 retained phase36 prefixes reaches the\ncomplete264-row phase45 forest. This statement does not assert that a saved\nrelaxed path is realized by actual rows. -/\n"+
"theorem caps_endpoint45\n"+
"    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n"+
"    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)\n"+
"    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])\n"+
"    (h36 : (rows.getD (b+36) []).getD 4 0=13)\n"+
"    (hentry : (rows.getD (b+36) []).take 10∈seedRows) :\n"+
"    (rows.getD (b+45) []).take 7∈at45 := by\n"+
"  exact caps_certificate_endpoint certificate width rows hc b hb hw15 h27 h36 hentry\n\n"+
"#print axioms entry_eq_seedRows\n#print axioms certificate\n#print axioms caps_endpoint45\n";
file("Actual",[stem+"Finite",stem+"Consumer"],actual);
check("fixed_part_count",partBindings.length===136,{parts:partBindings.length});
check("fixed_module_count",files.length===12,{modules:files.length});
check("all_sources_bound",files.reduce((n,f)=>n+f.pin.bytes,0)<=1048576,{source_bytes:files.reduce((n,f)=>n+f.pin.bytes,0)});
check("no_unrelated_namespace_open",files.every(f=>!f.text.includes("JointChargeSupport")),{modules:files.length});
check("render_wall_bound",Date.now()-started<=60000,{elapsed_ms:Date.now()-started});
return {schema:"p196-remaining224-through45-literal-certificate-author-v1",status:"SOURCE_GENERATED_NATIVE_NOT_INVOKED",inputs:expected,files,bindings,part_bindings:partBindings,edge_bindings:edgeBindings,checks,counts:{modules:files.length,parts:partBindings.length,rows:4472,bit_obligations:8416,roots:224,terminals:264,prints:files.reduce((n,f)=>n+f.prints.length,0)},elapsed_ms:Date.now()-started,qualifications:{source_only:true,new_query_calls:0,old_query_replays:0,physical_guard_evaluations:0,finite_proof_evaluations:0,native_calls:0,actual_realization_claimed:false,root_exclusion_claimed:false,full_original_recovered_from25_parts:true}};
}
