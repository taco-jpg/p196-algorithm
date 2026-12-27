function reviewNew87Preparation(B,H) {
  "use strict";
  const checks=[], details={roots:[],cache_origins:[],cache_keys:[],api:[],inverse:[],source_map:[],aliases:[],consumer_steps:[],bounds:[]};
  const ok=(id,value,detail=null)=>{checks.push({id,pass:value===true,...(detail===null?{}:{detail})});return value===true;};
  const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
  const eq=(a,b)=>canon(a)===canon(b);
  const pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const D=B.docs,J=p=>JSON.parse(D[p].text),I=J("INPUT.json"),C=B.cache,V=B.parent,A=J("current/COMPLETE_API.json"),boundary=J("current/BOUNDARY.json"),classification=J("reference/NEW264_CLASSIFICATION.json");
  const originals={old87:B.old87,old43:B.old43};
  const oldInputs={old87:J("history/old87/INPUT.json"),old43:J("history/old43/INPUT.json")};
  const verifyText=(id,text,pin)=>ok(id,pinEq(H.pin(text),pin),{expected:pin,actual:H.pin(text)});
  [["program","PROGRAM.js"],["input","INPUT.json"],["driver","RUN_ONCE.js"],["integrity_helper","INTEGRITY.js"],["complete_api","current/COMPLETE_API.json"]].forEach(([field,path])=>verifyText("boundary/"+field,D[path].text,boundary[field]));
  verifyText("cache/whole",B.cacheText,boundary.saved_cache);
  C.sources.forEach(s=>{verifyText("original/"+s.label,B.originalTexts[s.label],s.result);verifyText("original_input/"+s.label,D["history/"+s.label+"/INPUT.json"].text,s.input);});
  ok("scope/current_boundary",boundary.attempt==="remaining87-phase45-through53-01"&&boundary.authorized_calls===1&&boundary.old_query_replays===0&&boundary.native_calls===0&&boundary.scope.roots===87&&boundary.scope.linked_contexts===338&&boundary.scope.source_parent_roots===46&&boundary.scope.source_phase===45&&boundary.scope.terminal_phase===53);
  ok("scope/fixed_limits",eq(I.limits,{wall_ms:45000,max_nodes:44457,max_bit_obligations:44370,max_context_witnesses:86528,max_output_bytes:134217728,max_prior_records:5580,max_prior_origins:6136}));
  ok("parent/identity",pinEq(B.parentPin,I.provenance.source_result)&&classification.original.git_blob===B.parentPin.git_blob);
  ok("parent/status",V.status==="COMPLETE"&&V.counts.terminals===264&&V.scope.start===36&&V.scope.terminal===45&&V.scope.roots===224);
  ok("roots/counts",I.roots.length===87&&I.context_table.length===338&&classification.remaining45.length===87);
  ok("roots/exact_remaining_order",eq(I.roots.map(r=>r.prefix),classification.remaining45));
  const seenRoot=new Set(),seenContext=new Set(),parentRoots=new Set(),queryIndices=new Set();
  for(const r of I.roots) {
    const q=classification.rows[r.query_index],n=V.nodes[r.source_binding.source_terminal45_node_id],sb=r.source_binding;
    const flags={
      ordinal:r.id===details.roots.length,
      exact_classification:!!q&&eq(q.row,r.prefix)&&q.node_id===n?.id&&q.providers.length===0,
      exact_parent_node:!!n&&n.phase===45&&eq(n.prefix,r.prefix)&&eq(n.context_ids,sb.source_phase36_root_ids),
      exact_classification_contexts:!!q&&eq(q.context_ids,sb.source_phase36_root_ids),
      natural_shape:r.prefix.length===7&&r.prefix.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18),
      unique:!seenRoot.has(r.prefix.join(","))&&!queryIndices.has(r.query_index),
      source_binding:sb.query_index===r.query_index&&r.context_ids.length===sb.source_phase36_root_ids.length,
      no_old87:!oldInputs.old87.roots.some(o=>eq(o.prefix,r.prefix)),
      no_old43:!oldInputs.old43.roots.some(o=>eq(o.prefix,r.prefix))
    };
    for(const[k,v]of Object.entries(flags))ok("root/"+r.id+"/"+k,v);
    r.context_ids.forEach((id,j)=>{
      const c=I.context_table[id],pid=sb.source_phase36_root_ids[j];
      const v=!!c&&c.id===id&&c.root===r.id&&c.source_lookup_query_index===r.query_index&&c.source_terminal45_node_id===n.id&&c.source_phase36_root_id===pid&&c.source_result===B.parentPin.git_blob&&c.source_classification===D["reference/NEW264_CLASSIFICATION.json"].pin.git_blob&&Number.isSafeInteger(pid)&&0<=pid&&pid<224&&V.root_ids.includes(pid)&&!seenContext.has(id);
      ok("context/"+id,v);seenContext.add(id);parentRoots.add(pid);
    });
    seenRoot.add(r.prefix.join(","));queryIndices.add(r.query_index);
    details.roots.push({id:r.id,query_index:r.query_index,prefix:r.prefix,parent_node:n?.id,parent_root_ids:sb.source_phase36_root_ids,context_ids:r.context_ids,flags});
  }
  ok("contexts/exact_cover",seenContext.size===338&&I.context_table.every((c,i)=>c.id===i&&seenContext.has(i))&&parentRoots.size===46);
  const overlap=J("FROZEN_ROOT_OVERLAP.json");ok("overlap/retained_counts",overlap.counts.new_roots===87||overlap.counts.new87_roots===87||Object.values(overlap.counts).includes(87));
  for(const family of ["old87","old43"])for(const field of ["left_rows","terminal_domains","pair53_domain"])ok("constant/"+family+"/"+field,eq(I[field],oldInputs[family][field]));
  const apiNamed=name=>A.called.find(r=>r.name===name);
  const literalList=text=>{if(!/^[\s\d,\[\]]+$/.test(text))throw Error("NON_LITERAL_LIST");return JSON.parse(text);};
  const left=apiNamed("leftRows");ok("literal/leftRows",eq(I.left_rows,literalList(left.full.slice(left.full.indexOf(":=")+2))));
  const terminal=apiNamed("terminalDomain");
  for(let s=45;s<=53;s++){const m=terminal.full.match(new RegExp("\\| "+s+" => (\\[[^\\n]+\\])"));ok("literal/terminalDomain/"+s,!!m&&eq(I.terminal_domains[s],literalList(m[1])));}
  const pair=apiNamed("pairDomain");const pairText=pair.full.slice(pair.full.indexOf(":=")+2).replace(/\(/g,"[").replace(/\)/g,"]");ok("literal/pairDomain",eq(I.pair53_domain,literalList(pairText)));
  const remaining=apiNamed("remaining45");ok("literal/remaining45",eq(I.roots.map(r=>r.prefix),literalList(remaining.full.slice(remaining.full.indexOf(":=")+2))));
  for(const p of I.source_pins){const source=A.source_map.find(r=>r.git_blob===p.git_blob);ok("input_source/"+p.role,!!source&&pinEq(source,p)&&pinEq(D[source.path].pin,p));details.aliases.push({role:p.role,retained_alias:p.path,current_source_path:source?.path,module:source?.module,pin:{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256},qualification:p.path===source?.path?"EXACT_PATH":"HISTORICAL_METADATA_ALIAS_RESOLVED_BY_EXACT_WHOLE_PIN"});}
  ok("cache/source_manifest",eq(C.sources,I.provenance.prior_sources)&&C.record_count===5580&&C.origin_count===6136&&C.physical_evaluations===0&&C.guard_evaluations===0);
  const cacheByKey=new Map(),originSeen=new Set();let originCount=0,duplicateCount=0;
  const payload=x=>({raw:x.raw,destination:x.destination,partial_edge:x.partial_edge,target_guard:x.target_guard});
  for(const r of C.records){
    const flags={key:r.key===r.phase+"|"+r.prefix.join(",")+"|"+r.eta,unique:!cacheByKey.has(r.key),depth:r.prefix.length===13-Math.floor((r.phase-21)/4),range:Number.isSafeInteger(r.phase)&&45<=r.phase&&r.phase<=52&&(r.eta===0||r.eta===1)&&r.prefix.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18),origins:r.origins.length>0,complete:typeof r.partial_edge.value==="boolean"&&typeof r.target_guard.value==="boolean"};
    for(const[k,v]of Object.entries(flags))ok("cache_key/"+r.key+"/"+k,v);
    const payloadPin=H.pin(canon(payload(r)));
    for(const origin of r.origins){
      const old=originals[origin.family],e=old?.edges[origin.edge_id],n=old?.nodes[origin.source_id],id=origin.family+"/"+origin.edge_id;
      const f={unique:!originSeen.has(id),edge_identity:!!e&&e.id===origin.edge_id&&e.source_id===origin.source_id&&e.phase===r.phase&&e.eta===r.eta,node_identity:!!n&&n.id===origin.source_id&&n.phase===r.phase&&eq(n.prefix,r.prefix),full_payload:!!e&&eq(payload(e),payload(r)),record_origin:!!e&&eq(e.record_origin??null,origin.record_origin)};
      for(const[k,v]of Object.entries(f))ok("cache_origin/"+id+"/"+k,v);
      details.cache_origins.push({family:origin.family,edge_id:origin.edge_id,source_id:origin.source_id,key:r.key,payload_pin:payloadPin,flags:f});
      originSeen.add(id);originCount++;
    }
    duplicateCount+=r.origins.length-1;cacheByKey.set(r.key,r);details.cache_keys.push({key:r.key,origins:r.origins,payload_pin:payloadPin,flags});
  }
  ok("cache/exact_counts",cacheByKey.size===5580&&originCount===6136&&duplicateCount===556);
  for(const family of ["old87","old43"]){
    const old=originals[family];ok("cache/all_original_edges/"+family,old.edges.every(e=>originSeen.has(family+"/"+e.id)));
    ok("cache/no_extra_origins/"+family,[...originSeen].filter(k=>k.startsWith(family+"/")).length===old.edges.length);
  }
  for(const row of A.source_map){const doc=D[row.path];const p=H.pin(doc.text);ok("source_map/"+row.module,pinEq(p,row));details.source_map.push({module:row.module,path:row.path,expected:{git_blob:row.git_blob,bytes:row.bytes,sha256:row.sha256},actual:p});}
  const allRecords=[...A.own,...A.called],seenQualified=new Set();
  for(const r of allRecords){
    const doc=D[r.source_file],bytes=H.utf8(doc.text),span=bytes.slice(r.start_byte,r.end_byte),fullBytes=H.utf8(r.full);
    const flags={reconstruction:r.type+r.separator+r.body===r.full,full_pin:pinEq(H.pin(r.full),r.full_pin),type_pin:pinEq(H.pin(r.type),r.type_pin),body_pin:pinEq(H.pin(r.body),r.body_pin),source:pinEq(doc.pin,r.source),span:span.length===fullBytes.length&&span.every((b,i)=>b===fullBytes[i]),module:A.source_map.some(s=>s.path===r.source_file&&s.module===r.module&&pinEq(s,r.source)),name:r.qualified_name===(r.namespace??doc.text.match(/^namespace (\S+)$/m)?.[1])+"."+r.name,unique:!seenQualified.has(r.qualified_name)};
    for(const[k,v]of Object.entries(flags))ok("api/"+r.qualified_name+"/"+k,v);
    seenQualified.add(r.qualified_name);details.api.push({qualified_name:r.qualified_name,source_file:r.source_file,span:[r.start_byte,r.end_byte],flags});
  }
  ok("api/counts",A.own.length===8&&A.called.length===53&&A.source_map.length===20&&A.counts.prints===6);
  const oldA=J("history/namespace/COMPLETE_API.json"),am=J("current/API_NAMESPACE_AMENDMENT.json"),forward=JSON.parse(JSON.stringify(oldA)),reverse=JSON.parse(JSON.stringify(A));
  for(const change of am.changes){ok("amendment/before/"+change.kind+"/"+change.index,eq(forward[change.kind][change.index],change.before));ok("amendment/after/"+change.kind+"/"+change.index,eq(reverse[change.kind][change.index],change.after));forward[change.kind][change.index]=change.after;reverse[change.kind][change.index]=change.before;if(change.kind==="called")ok("amendment/whole_type_body/"+change.index,change.before.full===change.after.full&&change.before.type===change.after.type&&change.before.body===change.after.body&&change.after.start_byte===change.before.start_byte+19&&change.after.end_byte===change.before.end_byte+19);}
  ok("amendment/whole_forward",JSON.stringify(forward,null,2)+"\n"===D["current/COMPLETE_API.json"].text);ok("amendment/whole_reverse",JSON.stringify(reverse,null,2)+"\n"===D["history/namespace/COMPLETE_API.json"].text);
  for(const [name,inversePath,beforePath,afterPath]of [
    ["program","PROGRAM_WHOLE_INVERSE.json","history/old43/PROGRAM.js","PROGRAM.js"],
    ["driver","RUN_ONCE_WHOLE_INVERSE.json","history/old43/DRIVER.js","RUN_ONCE.js"]]){
    const iv=J(inversePath);let t=D[beforePath].text;
    for(let i=0;i<iv.operations.length;i++){const op=iv.operations[i],positions=[];let at=0;while((at=t.indexOf(op.before,at))!==-1){positions.push(at);at+=op.before.length;}ok("inverse/"+name+"/"+i+"/before_pin",pinEq(H.pin(t),op.before_whole));ok("inverse/"+name+"/"+i+"/positions",eq(positions,op.before_positions)&&positions.length===op.occurrences);for(const p of [...positions].reverse())t=t.slice(0,p)+op.after+t.slice(p+op.before.length);ok("inverse/"+name+"/"+i+"/after_pin",pinEq(H.pin(t),op.after_whole));details.inverse.push({family:name,ordinal:i,label:op.label,before:op.before_whole,after:op.after_whole});}
    ok("inverse/"+name+"/whole_forward",t===D[afterPath].text);
    for(let i=iv.operations.length-1;i>=0;i--){const op=iv.operations[i];for(const p of [...op.after_positions].reverse()){ok("inverse/"+name+"/"+i+"/reverse_span",t.slice(p,p+op.after.length)===op.after);t=t.slice(0,p)+op.before+t.slice(p+op.after.length);}}
    ok("inverse/"+name+"/whole_reverse",t===D[beforePath].text);
  }
  const physics=t=>{const start=t.indexOf("  const div ="),end=t.indexOf("  const nodeKey=",start);return t.slice(start,end);};
  const block=physics(D["PROGRAM.js"].text);ok("physics/exact_pin",pinEq(H.pin(block),J("PROGRAM_WHOLE_INVERSE.json").unchanged_physical_guard_depth_block));ok("physics/old43_byte_exact",block===physics(D["history/old43/PROGRAM.js"].text));ok("physics/old87_byte_exact",block===physics(D["history/old87/PROGRAM.js"].text));
  const source=D["source/P196/W20ScalarT240/Terminal22Selected16Forced24HeadsRemainingThrough53Consumer.lean.txt"].text;
  const ownNames=A.own.filter(r=>r.kind==="theorem").map(r=>r.name),prints=[...source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);ok("consumer/prints",eq(ownNames,prints));
  for(let s=45;s<=52;s++){const k=13-Math.floor((s-21)/4),next=13-Math.floor((s+1-21)/4),m=source.match(new RegExp("exact caps_forest_forward_mem width rows hc b hb\\s+"+s+" \\(by decide\\) "+k+" \\(by decide\\) \\(by omega\\)\\s+\\(forestMembers \\(cert.forest "+s+"\\)\\) \\(cert.forest "+(s+1)+"\\)"));const flag=!!m&&next===k-(s%4===0?1:0)&&s<=52&&k>0&&k<=15;ok("consumer/step/"+s,flag);details.consumer_steps.push({source_phase:s,destination_phase:s+1,source_depth:k,target_depth:next,flag});}
  ok("consumer/explicit_certificate",source.includes("structure Certificate where")&&source.includes("seed_cover : ∀ q : List Nat")&&source.includes("steps : ∀ s : Nat, 45≤s → s≤52 →")&&!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(source.replace(/^#print axioms.*$/gm,""))&&!/^instance /m.test(source));
  ok("consumer/explicit_terminal",source.includes("(hempty : forestMembers (cert.forest 53)=[])")&&source.includes("exact at53"));
  const program=D["PROGRAM.js"].text,driver=D["RUN_ONCE.js"].text;
  const controls=[
    ["exclusive_latches",driver.includes('state.consumed===true && state.driver_entered!==true')&&driver.includes('state.entered!==true')&&driver.indexOf('state.driver_entered=true')<driver.indexOf('JSON.parse(payload.boundary_text)')],
    ["single_call",((driver.match(/out=evaluate\(/g)||[]).length===1)&&driver.includes('state.entered=true;state.original_calls=1')],
    ["release_driver_binding",driver.includes('pinEq(H.pin(payload.driver_text),release.driver)')&&driver.includes('consumed.request_ordinal===1')],
    ["shared_deadline",driver.includes('started+boundary.limits.total_wall_ms')&&program.includes('Date.now()<=deadline')],
    ["pre_serialization_retention",program.indexOf('retain({stage:"PRE_SERIALIZATION"')<program.indexOf('JSON.stringify(result,null,2)')],
    ["raw_before_identity",driver.indexOf('RAW_RESULT_RETAINED_BEFORE_IDENTITY')<driver.indexOf('result_pin=H.pin(out.text)')],
    ["final_LF_bytes",program.includes('JSON.stringify(result,null,2)+"\\n"')&&driver.includes('result_pin.bytes<=boundary.limits.output_utf8_bytes')],
    ["post_retention_authoritative",driver.indexOf('const after_retention_ms=Date.now()')>driver.indexOf('record({stage:"FINAL_OUTCOME"')&&driver.includes('post_retention_checked:true')&&driver.includes('"POST_RETENTION_WALL_LIMIT"')],
    ["partial_unknown",program.includes(':"UNKNOWN_PARTIAL"')&&program.includes('adoptable:complete && finalFailure===null')],
    ["both_bits",program.includes('for(const eta of [0,1])')&&program.includes('edges.length===2*nodes.filter(n=>n.phase<53).length')],
    ["cache_before_arithmetic",program.indexOf('if(old){')<program.indexOf('raw=partialRaw(s,node.prefix,eta)')&&program.includes('physical=old.partial_edge;guard=old.target_guard')],
    ["new_ancestry_only",program.includes('const before=[...node.contexts]')&&program.includes('const carried=physical.value&&guard.value?before:[]')],
    ["full_53_guard",program.includes('const pair53_ok=t!==53 || input.pair53_domain.some')&&program.includes('value:(restriction&&profile_ok)&&pair53_ok')],
    ["no_network_or_process",!/\b(?:fetch|XMLHttpRequest|exec|spawn|require|process)\s*\(/.test(program)]
  ];
  for(const[name,flag]of controls)ok("controls/"+name,flag);
  for(const[name,actual,expected]of [["nodes",87*511,44457],["bits",2*87*255,44370],["witnesses",338*256,86528]]){ok("bounds/"+name,actual===expected);details.bounds.push({name,actual,expected});}
  return {schema:"p196-frontier-independent-new87-preparation-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"OBSERVER_OR_SUBJECT_REVIEW_REQUIRED",counts:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,roots:87,contexts:338,parent_roots:parentRoots.size,cache_records:cacheByKey.size,cache_origins:originCount,duplicate_origins:duplicateCount,own_api:8,called_api:53,whole_source_texts:20},failures:checks.filter(c=>!c.pass),checks,details,actions:{saved_data_comparisons:1,subject_program_invocations:0,driver_invocations:0,physical_evaluations:0,guard_evaluations:0,old_query_replays:0,native_invocations:0}};
}
