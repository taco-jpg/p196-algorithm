function checkRemaining224Certificate(rawText,projectionText,inputText,apiText,sourceIndexText,docs,H){
"use strict";
const started=Date.now(),checks=[],bindings=[],edgeBindings=[];
function req(b,m){if(!b)throw Error(m);}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function check(id,pass,evidence){checks.push({id,pass:!!pass,evidence});req(pass,id);}
function samePin(a,b){return a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;}
const rawPin=H.pin(rawText),projectionPin=H.pin(projectionText),inputPin=H.pin(inputText);
check("raw_pin",samePin(rawPin,{git_blob:"0ae4fd4f30c15c47f9e5247fbfeb22af9130c70f",bytes:5955378,sha256:"f60548364ce5b3f52a430bb5c2968105fd2d98019aa484abfe83f983fb6c5f5a"}),rawPin);
check("projection_pin",samePin(projectionPin,{git_blob:"2c66772654fd959c5b404274d4873c81df74d6d5",bytes:1653637,sha256:"9c55059fadea322ef3e5d9b722c2e210f1ddbf86977e19986b870bc248e9db85"}),projectionPin);
check("input_pin",samePin(inputPin,{git_blob:"1466ce8664c46fc21198af86850b31475479d60d",bytes:2493575,sha256:"92ac6dd94ac5e94439a08153584c1f80897fff353906da201302968c8e90b1c9"}),inputPin);
const R=JSON.parse(rawText),P=JSON.parse(projectionText),I=JSON.parse(inputText),A=JSON.parse(apiText),SI=JSON.parse(sourceIndexText);
check("complete_original",R.status==="COMPLETE"&&R.nodes.length===4472&&R.edges.length===8416&&R.root_ids.length===224,{status:R.status,counts:R.counts});
check("scope",eq(R.scope,I.scope)&&eq(R.scope,P.scope)&&eq(R.scope.widths,[10,9,9,9,9,8,8,8,8,7]),R.scope);
check("full_projection",eq(P.layers,R.layers.map(l=>({phase:l.phase,rows:l.node_ids.map(id=>R.nodes[id])})))&&eq(P.root_ancestry,R.root_ancestry)&&eq(P.root_summaries,R.root_summaries)&&eq(P.upstream_context_table,R.upstream_context_table),{projection:projectionPin});
check("retained_ancestry",eq(I.root_ancestry,R.root_ancestry)&&eq(I.upstream_context_table,R.upstream_context_table),{root_contexts:R.root_ancestry.length,upstream_contexts:R.upstream_context_table.length});
const edgesBySource=new Map(),incoming=new Map();
for(const e of R.edges){if(!edgesBySource.has(e.source_id))edgesBySource.set(e.source_id,[]);edgesBySource.get(e.source_id).push(e);if(e.accepted){if(!incoming.has(e.target_id))incoming.set(e.target_id,[]);incoming.get(e.target_id).push(e);}}
const ids=new Set(),phaseKeys=new Set(),sortedByPhase={},expectedCounts=[224,161,316,250,492,391,749,550,1075,264];
function cmp(a,b){for(let j=0;j<a.length;j++)if(a[j]!==b[j])return a[j]-b[j];return 0;}
for(let k=0;k<10;k++){
 const layer=R.layers[k],s=36+k;
 check("layer:"+s,layer.phase===s&&layer.node_ids.length===expectedCounts[k],{count:layer.node_ids.length});
 const rows=layer.node_ids.map(id=>R.nodes[id]);
 for(const n of rows){
  const key=s+"|"+n.prefix.join(","),es=(edgesBySource.get(n.id)||[]).slice().sort((a,b)=>a.inward-b.inward);
  const inherited=s===36?[n.id]:[...new Set((incoming.get(n.id)||[]).flatMap(e=>R.nodes[e.source_id].context_ids))].sort((a,b)=>a-b);
  check("node:"+n.id,n.id>=0&&R.nodes[n.id]===n&&n.phase===s&&!ids.has(n.id)&&!phaseKeys.has(key)&&n.prefix.length===R.scope.widths[k]&&n.prefix.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)&&eq(inherited,n.context_ids)&&(s===45?es.length===0:es.length===2&&es[0].inward===0&&es[1].inward===1),{id:n.id,phase:s,edge_ids:es.map(e=>e.id),context_count:n.context_ids.length});
  ids.add(n.id);phaseKeys.add(key);
 }
 sortedByPhase[s]=rows.slice().sort((a,b)=>cmp(a.prefix,b.prefix));
}
check("all_nodes",ids.size===4472,{count:ids.size});
let accepted=0,rejected=0,copied=0,fresh=0;
for(const e of R.edges){
 const a=R.nodes[e.source_id],b=e.target_id===null?null:R.nodes[e.target_id];
 const joined=e.accepted?b&&b.phase===a.phase+1&&eq(b.prefix,e.destination):e.target_id===null;
 check("edge:"+e.id,R.edges[e.id]===e&&a&&a.phase===e.phase&&eq(e.source_context_ids,a.context_ids)&&typeof e.partial_edge.value==="boolean"&&typeof e.target_guard.value==="boolean"&&e.accepted===(e.partial_edge.value&&e.target_guard.value)&&joined,{id:e.id,source_id:e.source_id,inward:e.inward,accepted:e.accepted,target_id:e.target_id});
 if(e.accepted)accepted++;else rejected++;
 if(e.origin.kind==="EXACT_SAVED_EDGE"){
  copied++;const old=I.old_cache.edges[e.origin.edge_id],oldSource=old&&I.old_cache.nodes[old.source_id];
  check("copied:"+e.id,old&&oldSource&&old.phase===e.phase&&old.eta===e.inward&&eq(oldSource.prefix,a.prefix)&&["raw","destination","partial_edge","target_guard"].every(k=>eq(old[k],e[k]))&&e.accepted===(old.partial_edge.value&&old.target_guard.value)&&e.origin.result.git_blob==="38e8a5a190e880b656eff60d912f2ac7968f36f1",{new_edge:e.id,old_edge:e.origin.edge_id});
 }else{fresh++;check("fresh_origin:"+e.id,e.origin.kind==="NEW_ORIGINAL_EDGE",{edge:e.id});}
 edgeBindings.push({edge_id:e.id,source_id:e.source_id,inward:e.inward,target_id:e.target_id,accepted:e.accepted,origin:e.origin.kind,cached_edge_id:e.origin.edge_id??null});
}
check("exact_edge_counts",accepted===7012&&rejected===1404&&copied===1316&&fresh===7100,{accepted,rejected,copied,fresh});
let live=0,dead=0;
for(let root=0;root<224;root++){
 const r=R.root_summaries[root],nodes=R.nodes.filter(n=>n.context_ids.includes(root)),terms=nodes.filter(n=>n.phase===45).map(n=>n.id),last=Math.max(...nodes.map(n=>n.phase));
 if(terms.length)live++;else dead++;
 check("root:"+root,r.root===root&&R.root_ids[root]===root&&eq(R.nodes[root].prefix,I.roots[root])&&eq(r.prefix,I.roots[root])&&eq(r.terminal_ids,terms)&&r.last_phase===last&&r.status===(terms.length?"SURVIVES_THROUGH45":"DEAD_BEFORE45")&&r.original_node_id===I.root_ancestry[root].original_node_id&&eq(r.original_context_ids,I.root_ancestry[root].original_context_ids),{root,status:r.status,last_phase:last,terminal_ids:terms});
}
check("root_partition",live===140&&dead===84,{live,dead});
const apiMap=new Map(A.own.map(r=>[r.name,r]));
function parseTree(body){
 let i=0;const s=body.trim();
 function skip(){while(/\s/.test(s[i]||"")&&i<s.length)i++;}
 function token(t){skip();req(s.slice(i,i+t.length)===t,"tree token "+t);i+=t.length;}
 function parse(){skip();if(s.slice(i,i+6)===".empty"){i+=6;return [];}token("(.node");const left=parse();skip();req(s[i]==="[","literal tree row");const end=s.indexOf("]",i);req(end>=0,"row end");const q=JSON.parse(s.slice(i,end+1));i=end+1;const right=parse();token(")");return left.concat([q],right);}
 const rows=parse();skip();req(i===s.length,"tree trailing text");return rows;
}
const bytesCache=new Map();
for(const map of A.full_source_map){const d=docs[map.path];check("whole_source:"+map.module,!!d&&samePin(H.pin(d.text),map.source),{module:map.module,path:map.path,pin:map.source});bytesCache.set(map.path,H.utf8(d.text));}
for(const r of A.own.concat(A.called)){
 const full=H.utf8(r.full),src=bytesCache.get(r.source_file),span=r.span;
 let sliceOk=!!src&&span.end_byte-span.start_byte===full.length;
 if(sliceOk)for(let j=0;j<full.length;j++)if(src[span.start_byte+j]!==full[j]){sliceOk=false;break;}
 check("api:"+r.qualified_name,r.type+r.separator+r.body===r.full&&sliceOk&&samePin(H.pin(r.full),r.full_pin)&&samePin(H.pin(r.type),r.type_pin)&&samePin(H.pin(r.body),r.body_pin),{qualified_name:r.qualified_name,source:r.source,span});
}
check("api_counts",A.own.length===320&&A.called.length===69&&SI.files.length===12,{own:A.own.length,called:A.called.length,sources:SI.files.length});
const entry=JSON.parse(apiMap.get("entryRows36").body.trim());
const remaining=A.called.find(r=>r.name==="remaining36"&&r.namespace==="W20ScalarT240.Terminal22Selected16Forced24HeadsPhase36");
check("entry_identity",eq(entry,I.roots)&&remaining&&eq(JSON.parse(remaining.body.trim()),entry),{entries:entry.length,remaining_source:remaining.source});
let partCount=0;
function joins(names){return names.length===1?names[0]:"("+names[0]+" ++ "+joins(names.slice(1))+")";}
function proofs(s,names,ps){return names.length===1?ps[0]:"(append_sources "+s+" "+names[0]+" "+joins(names.slice(1))+" forest"+(s+1)+" (lateOneGuard "+(s+1)+") "+ps[0]+" "+proofs(s,names.slice(1),ps.slice(1))+")";}
for(let s=36;s<=45;s++){
 const records=sortedByPhase[s],rows=records.map(n=>n.prefix),t=apiMap.get("tree"+s),forest=apiMap.get("forest"+s),at=apiMap.get("at"+s);
 check("tree:"+s,eq(parseTree(t.body),rows)&&forest.body.trim()===".leaf tree"+s&&at.body.trim()==="forestMembers forest"+s,{phase:s,count:rows.length,tree_full_pin:t.full_pin});
 const phaseParts=[];
 if(s<45){
  const names=[],ps=[];
  for(let off=0,index=0;off<rows.length;off+=32,index++){
   const n="partRows"+s+"_"+String(index).padStart(3,"0"),p="partStep"+s+"_"+String(index).padStart(3,"0"),r=apiMap.get(n),pr=apiMap.get(p),chunk=records.slice(off,off+32);
   check("part:"+p,!!r&&!!pr&&eq(JSON.parse(r.body.trim()),chunk.map(n=>n.prefix))&&pr.full==="theorem "+p+" :\n    forestStepClaim "+s+" "+n+" forest"+(s+1)+" (lateOneGuard "+(s+1)+") := by\n  unfold forestStepClaim\n  decide +kernel",{phase:s,index,rows:chunk.length,node_ids:chunk.map(n=>n.id)});
   names.push(n);ps.push(p);partCount++;
   phaseParts.push({index,rows_name:n,theorem:p,sorted_offset:off,node_ids:chunk.map(n=>n.id),edge_ids:chunk.flatMap(n=>(edgesBySource.get(n.id)||[]).map(e=>e.id))});
  }
  const step=apiMap.get("step"+s);
  const expected=" by\n  change forestStepClaim "+s+" "+joins(names)+" forest"+(s+1)+" (lateOneGuard "+(s+1)+")\n  exact "+proofs(s,names,ps);
  check("joined_step:"+s,step.body===expected,{phase:s,parts:names.length,full_pin:step.full_pin});
 }
 bindings.push({phase:s,count:records.length,tree:"tree"+s,forest:"forest"+s,at:"at"+s,node_ids_in_literal_order:records.map(n=>n.id),parts:phaseParts});
}
check("part_count",partCount===136,{parts:partCount});
const moduleNames=new Set(A.full_source_map.map(s=>s.module));let printCount=0;
for(const f of SI.files){
 const text=docs[f.path].text,imports=[...text.matchAll(/^import (\S+)/gm)].map(m=>m[1]),prints=[...text.matchAll(/^#print axioms (\S+)/gm)].map(m=>"W20ScalarT240.Terminal22Selected16Forced24HeadsThrough45."+m[1]);
 printCount+=prints.length;
 check("file_interface:"+f.module,eq(imports,f.imports)&&imports.every(x=>moduleNames.has(x))&&eq(prints,f.prints)&&!/\b(sorry|admit|native_decide|axiom)\b/.test(text)&&!text.includes("JointChargeSupport")&&text.includes("set_option autoImplicit false")&&text.includes("set_option Elab.async false"),{module:f.module,imports,prints:prints.length});
}
check("prints",printCount===152,{count:printCount});
const cert=apiMap.get("certificate"),end=apiMap.get("caps_endpoint45");
check("certificate_composition",cert.type.trim()==="def certificate : Certificate"&&cert.separator==="where"&&cert.body.includes("forest := finiteForest")&&cert.body.includes("simpa only [entry_eq_seedRows] using hq")&&cert.body.includes("steps := finite_steps")&&apiMap.get("entry_eq_seedRows").body.trim()==="by rfl",{certificate:cert.full_pin});
check("actual_endpoint",end.full.includes("(hc : capsB width rows=true)")&&end.full.includes("(hw15 : 15≤width)")&&end.full.includes("(h27 :")&&end.full.includes("(h36 :")&&end.full.includes("(hentry : (rows.getD (b+36) []).take 10∈seedRows)")&&end.full.includes("(rows.getD (b+45) []).take 7∈at45")&&end.body.trim()==="by\n  exact caps_certificate_endpoint certificate width rows hc b hb hw15 h27 h36 hentry",{endpoint:end.full_pin});
check("terminal_count_literal",apiMap.get("terminal_count").full==="theorem terminal_count : at45.length=264 := by decide +kernel",{full:apiMap.get("terminal_count").full});
check("wall_bound",Date.now()-started<=60000,{elapsed_ms:Date.now()-started});
return {schema:"p196-remaining224-certificate-recovered-source-check-v1",status:"PASS_SOURCE_AND_SAVED_DATA_ONLY_NATIVE_PENDING",checks,bindings,edge_bindings:edgeBindings,counts:{checks:checks.length,failed:checks.filter(c=>!c.pass).length,sources:12,own:320,called:69,parts:136,prints:152,nodes:4472,edges:8416,roots:224,terminals:264},elapsed_ms:Date.now()-started,inputs:{raw:rawPin,projection:projectionPin,input:inputPin,api:H.pin(apiText),source_index:H.pin(sourceIndexText)},qualifications:["Stored graph joins and complete source bytes only; no physical/guard/transition/predicate or finite proof evaluation","Exact cached record bytes reused; old ancestry is not imported","The84/140 saved partition is preserved without adding actual existence or cap claims","The renderer was not invoked by this checker; all12 Lean sources remain NOT_INVOKED"]};
}
