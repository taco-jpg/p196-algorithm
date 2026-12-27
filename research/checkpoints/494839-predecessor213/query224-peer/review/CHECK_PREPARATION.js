function reviewFixed224Preparation(E,H) {
  "use strict";
  const checks=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const same=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  function check(kind,id,ok,evidence){checks.push({kind,id,pass:!!ok,evidence});}
  function identity(kind,id,doc,pin){const actual=H.pin(doc.text);check(kind,id,same(actual,pin),{expected:pin,actual});}
  function bytesEqual(a,b){return a.length===b.length&&a.every((x,i)=>x===b[i]);}
  function replaceAt(text,positions,before,after){
    let out=text;
    for(const pos of positions.slice().sort((a,b)=>b-a)){
      if(out.slice(pos,pos+before.length)!==before)throw Error("inverse slice mismatch "+pos);
      out=out.slice(0,pos)+after+out.slice(pos+before.length);
    }
    return out;
  }
  function inverse(label,inv,oldText,currentText) {
    check("inverse",label+"/old",same(H.pin(oldText),inv.old),inv.old);
    let current=oldText;
    for(let i=0;i<inv.operations.length;i++){
      const op=inv.operations[i];
      check("inverse",label+"/"+i+"/before",same(H.pin(current),op.before_whole),op.before_whole);
      check("inverse",label+"/"+i+"/count",op.occurrences===op.before_positions.length&&op.occurrences===op.after_positions.length,{occurrences:op.occurrences});
      const next=replaceAt(current,op.before_positions,op.before,op.after);
      check("inverse",label+"/"+i+"/after",same(H.pin(next),op.after_whole),op.after_whole);
      check("inverse",label+"/"+i+"/reverse",replaceAt(next,op.after_positions,op.after,op.before)===current,{label:op.label});
      current=next;
    }
    check("inverse",label+"/whole_forward",current===currentText&&same(H.pin(current),inv.current),inv.current);
    for(const op of inv.operations.slice().reverse())current=replaceAt(current,op.after_positions,op.after,op.before);
    check("inverse",label+"/whole_reverse",current===oldText,inv.old);
  }
  const d=E.docs,a=d["COMPLETE_API.json"].value,b=d["BOUNDARY.json"].value;
  const input=E.input.value,cache=E.cache.value,parent=E.parent.value,classification=E.classification.value;
  identity("identity","input",E.input,b.input);
  identity("identity","old-cache",E.cache,b.cache.result);
  check("identity","embedded-complete-cache",eq(input.old_cache,cache),b.cache.result);
  check("identity","exact-cache-original-text",E.cache.text===JSON.stringify(input.old_cache,null,2)+"\n",b.cache.result);
  identity("identity","parent",E.parent,input.provenance.new_parent_original);
  identity("identity","classification",E.classification,input.provenance.exact_remaining224_data);
  identity("identity","program",d["PROGRAM.js"],b.program);
  identity("identity","consumer",d["source/Terminal22Selected16Forced24HeadsThrough45Consumer.lean.txt"],b.lean.conditional_consumer);
  identity("identity","typed-integrity-helper",d["reference/INTEGRITY_HELPER.js"],b.integrity_helper);
  check("input","ASCII",/^[\x00-\x7f]*$/.test(E.input.text),{bytes:E.input.pin.bytes});
  check("input","schema",input.schema==="p196-remaining224-heads36-through45-input-v1",input.schema);
  check("input","scope",eq(input.scope,{start:36,terminal:45,roots:224,inlets:[0,1],widths:[10,9,9,9,9,8,8,8,8,7]}),input.scope);
  check("input","limits",eq(input.limits,b.limits)&&eq(b.limits,{wall_ms:45000,max_nodes:229152,max_bit_obligations:228928,max_output_bytes:67108864}),b.limits);
  check("input","theoretical-node-bound",b.limits.max_nodes===224*(2**10-1),b.limits.max_nodes);
  check("input","theoretical-pair-bound",b.limits.max_bit_obligations===224*2*(2**9-1),b.limits.max_bit_obligations);
  check("input","root-array-exact",eq(input.roots,classification.remaining36),{roots:input.roots.length});
  const remaining=a.called.find(x=>x.name==="remaining36");
  check("input","Lean-root-literals",eq(JSON.parse(remaining.body.trim()),input.roots),remaining.full_pin);
  check("input","distinct-roots",new Set(input.roots.map(q=>JSON.stringify(q))).size===224,{roots:224});
  check("input","root-count",input.roots.length===224&&input.root_ancestry.length===224,{roots:input.roots.length,ancestry:input.root_ancestry.length});
  const parentById=new Map(parent.nodes.map(n=>[n.id,n]));
  const parentTerminalIds=new Set(parent.layers.find(l=>l.phase===36).node_ids);
  let incidences=0;
  input.roots.forEach((q,i)=>{
    const r=input.root_ancestry[i],n=parentById.get(r.original_node_id);
    check("root",String(i),r.root===i&&r.phase===36&&eq(r.prefix,q)&&!!n&&n.phase===36&&parentTerminalIds.has(n.id)&&eq(n.prefix,q)&&eq(n.context_ids,r.original_context_ids)&&q.length===10&&q.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18),{root:i,parent_node:r.original_node_id,contexts:r.original_context_ids});
    check("root-context",String(i),new Set(r.original_context_ids).size===r.original_context_ids.length&&r.original_context_ids.every(x=>Number.isSafeInteger(x)&&0<=x&&x<12),r.original_context_ids);
    incidences+=r.original_context_ids.length;
  });
  check("input","context-incidences",incidences===781&&incidences===b.scope.original_context_incidences,incidences);
  check("input","parent-context-count",input.upstream_context_table.length===12,{contexts:12});
  input.upstream_context_table.forEach((r,i)=>{
    const n=parentById.get(r.source_node_id);
    check("parent-context",String(i),r.context===i&&r.source_phase===25&&!!n&&n.phase===25&&n.id===i&&eq(r.prefix,n.prefix)&&eq(n.context_ids,[i])&&same(r.source_result,E.parent.pin),{context:i,parent_node:r.source_node_id});
  });
  const leftRows=a.called.find(x=>x.name==="leftRows");
  check("input","leftRows-exact",eq(JSON.parse(leftRows.body.trim()),input.left_rows),leftRows.full_pin);
  const terminal=a.called.find(x=>x.name==="terminalDomain");
  const terminal45=/\|\s*45\s*=>\s*(\[[^\n]*\])/.exec(terminal.body);
  check("input","terminalDomain45-exact",!!terminal45&&eq(JSON.parse(terminal45[1]),input.terminal_domain45)&&input.terminal_domain45.length===97,terminal.full_pin);
  check("cache","complete-identity-status",cache.schema==="p196-fresh-residual36-through45-result-v1"&&cache.status==="COMPLETE"&&cache.nodes.length===1814&&cache.edges.length===3460&&cache.progress.failure===null,{status:cache.status,nodes:cache.nodes.length,edges:cache.edges.length});
  const oldPeer=d["reference/OLD51_SAVED_DATA_HANDOFF.json"].value;
  check("cache","prior-saved-data-peer",same(oldPeer.original_result,E.cache.pin)&&oldPeer.counts.checks===36788&&oldPeer.counts.failed===0&&!oldPeer.qualification.mathematical_predicate_replay,{review:oldPeer.review,checks:oldPeer.counts.checks});
  const cacheKeys=new Set(),sourceBits=new Map(),cacheNodes=new Map(cache.nodes.map(n=>[n.id,n]));
  cache.nodes.forEach((n,i)=>check("cache-node",String(i),n.id===i&&36<=n.phase&&n.phase<=45&&n.prefix.length===input.scope.widths[n.phase-36]&&n.prefix.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18),{id:n.id,phase:n.phase,depth:n.prefix.length}));
  cache.edges.forEach((e,i)=>{
    const n=cacheNodes.get(e.source_id),key=e.phase+"|"+(n?n.prefix.join(","):"MISSING")+"|"+e.eta;
    const sk=e.phase+"|"+(n?n.prefix.join(","):"MISSING");
    check("cache-interface",String(i),e.id===i&&!!n&&n.phase===e.phase&&36<=e.phase&&e.phase<=44&&(e.eta===0||e.eta===1)&&!cacheKeys.has(key)&&Array.isArray(e.raw)&&Array.isArray(e.destination)&&e.raw.length===n.prefix.length&&e.destination.length===input.scope.widths[e.phase+1-36]&&typeof e.partial_edge.value==="boolean"&&typeof e.target_guard.value==="boolean",{edge_id:i,key,stored_target:e.target_id});
    cacheKeys.add(key);sourceBits.set(sk,(sourceBits.get(sk)||0)|(1<<e.eta));
    const target=e.target_id===null?null:cacheNodes.get(e.target_id);
    check("cache-target-join",String(i),e.target_id===null?!(e.partial_edge.value&&e.target_guard.value):!!target&&target.phase===e.phase+1&&eq(target.prefix,e.destination)&&e.partial_edge.value&&e.target_guard.value,{edge_id:i,target_id:e.target_id});
  });
  for(const [key,bits] of sourceBits)check("cache-both-inlets",key,bits===3,{bits});
  check("cache","exact-key-counts",cacheKeys.size===3460&&sourceBits.size===1730,{keys:cacheKeys.size,sources:sourceBits.size});
  const mapByModule=new Map(a.full_source_map.map(r=>[r.module,r]));
  check("API","decl-counts",a.own.length===7&&a.called.length===60&&a.full_source_map.length===22,a.counts);
  for(const row of a.full_source_map){
    const doc=d[row.path];identity("source",row.module,doc,row.source);
    const imports=[...doc.text.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(m=>m[1]);
    check("source-imports",row.module,eq(imports,row.imports),imports);
  }
  for(const [kind,records] of [["own",a.own],["called",a.called]]){
    for(const r of records){
      const sm=mapByModule.get(r.module),doc=sm&&d[sm.path],fullBytes=H.utf8(r.full);
      const span=doc&&H.utf8(doc.text).slice(r.start_byte,r.end_byte);
      check("API-"+kind,r.namespace+"."+r.name,!!doc&&same(r.source,sm.source)&&r.type+r.separator+r.body===r.full&&bytesEqual(span,fullBytes)&&same(H.pin(r.full),r.full_pin)&&same(H.pin(r.type),r.type_pin)&&same(H.pin(r.body),r.body_pin),{module:r.module,name:r.name,start_byte:r.start_byte,end_byte:r.end_byte,full_pin:r.full_pin,type_pin:r.type_pin,body_pin:r.body_pin});
    }
  }
  const ownSource=d["source/Terminal22Selected16Forced24HeadsThrough45Consumer.lean.txt"];
  const ownNames=[...ownSource.text.matchAll(/^(?:abbrev|structure|theorem)\s+(\S+)/gm)].map(m=>m[1]);
  check("API","all-own-declarations",eq(ownNames,a.own.map(r=>r.name)),ownNames);
  const prints=[...ownSource.text.matchAll(/^#print axioms ([^\s]+)/gm)].map(m=>m[1]);
  check("API","print-list",eq(prints,["caps_certificate_endpoint","caps_twelve_heads_certificate_endpoint","caps_forced24_code0_certificate_endpoint","caps_code3_certificate_endpoint","caps_entry_excluded_of_empty"]),prints);
  check("API","no-new-axioms",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(ownSource.text.replace(/^#print axioms .*$/gm,"")),{native:"NOT_INVOKED"});
  const oldEndpoint=a.called.find(r=>r.name==="caps_certificate_endpoint"),newEndpoint=a.own.find(r=>r.name==="caps_certificate_endpoint");
  check("actual","nine-step-endpoint-byte-identical",newEndpoint.full===oldEndpoint.full,{old_source:oldEndpoint.source,new_source:newEndpoint.source,full:newEndpoint.full_pin});
  const oldCertificate=a.called.find(r=>r.name==="Certificate"),newCertificate=a.own.find(r=>r.name==="Certificate");
  check("actual","finite-certificate-contract-exact",newCertificate.full===oldCertificate.full,newCertificate.full_pin);
  for(let s=36;s<=44;s++){
    const k=input.scope.widths[s-36],next=input.scope.widths[s+1-36];
    check("actual-step",String(s),k>0&&k<=15&&s<=52&&next===k-(s%4===0?1:0)&&newEndpoint.body.includes("(cert.steps "+s+" (by decide) (by decide))")&&newEndpoint.body.includes("lateOneGuard "+(s+1))&&newEndpoint.body.includes("take "+next),{phase:s,source_depth:k,target_depth:next,actual_base:"SAME b",actual_rows:"SAME rows"});
  }
  const newWrappers=[["caps_twelve_heads_certificate_endpoint","caps_twelve_heads_remaining36"],["caps_forced24_code0_certificate_endpoint","caps_forced24_code0_remaining36"],["caps_code3_certificate_endpoint","caps_code3_remaining36"]];
  for(const [name,callee] of newWrappers){
    const r=a.own.find(x=>x.name===name),c=a.called.find(x=>x.name===callee);
    check("actual-wrapper",name,!!c&&r.body.includes("Terminal22Selected16Forced24HeadsPhase36."+callee)&&r.body.includes("width rows hc b hb hw15 h27 h36")&&r.body.includes("caps_certificate_endpoint cert width rows hc b hb hw15 h27 h36 entry"),{callee,full:r.full_pin});
  }
  const empty=a.own.find(x=>x.name==="caps_entry_excluded_of_empty");
  check("actual","empty-endpoint-explicit",empty.type.includes("(cert : Certificate)")&&empty.type.includes("(hempty : forestMembers (cert.forest 45)=[])")&&empty.type.includes("hentry"),empty.type_pin);
  const program=d["PROGRAM.js"].text,driver=d["RUN_ONCE.js"].text;
  inverse("program",d["PROGRAM_WHOLE_INVERSE.json"].value,E.baselineDocs["PROGRAM.js"].text,program);
  inverse("driver",d["DRIVER_WHOLE_INVERSE.json"].value,E.baselineDocs["DRIVER.js"].text,driver);
  const start=program.indexOf("  const getD="),end=program.indexOf("  function oneGuard(");
  const oldStart=E.baselineDocs["PROGRAM.js"].text.indexOf("  const getD="),oldEnd=E.baselineDocs["PROGRAM.js"].text.indexOf("  function oneGuard(");
  const math=program.slice(start,end),oldMath=E.baselineDocs["PROGRAM.js"].text.slice(oldStart,oldEnd);
  check("program","whole-physics-block",math===oldMath&&same(H.pin(math),b.physics.full_math_block),b.physics.full_math_block);
  const programRequirements=[
    ["both-bits","for(const inward of [0,1])"],
    ["phases","for(let phase=36;phase<=44;phase++)"],
    ["cache-key",'cache.get(phase+"|"+source.prefix.join(",")+"|"+inward)'],
    ["copy-raw","raw=cached.raw.slice();destination=cached.destination.slice();"],
    ["copy-booleans","physical=cached.partial_edge;guard=cached.target_guard;"],
    ["new-contexts","source_context_ids:source.context_ids.slice()"],
    ["new-target-contexts","addNode(phase+1,destination,source.context_ids)"],
    ["guard-lower-bound",'require(37<=s&&s<=45,"guard domain")'],
    ["restriction45","const restriction_terminal_ok=s!==45||input.terminal_domain45.some(p=>eq(prefix4,p));"],
    ["exclusion45","const excluded_prefix_ok=s!==45||!eq(prefix4,[4,5,10,9]);"],
    ["target45","const target_terminal_ok=s!==45||input.terminal_domain45.some(p=>eq(prefix4,p));"],
    ["all-terminals","const terminalIds=layers[9].node_ids.slice();"],
    ["partial-not-negative",'status:status!=="COMPLETE"?"UNKNOWN_PARTIAL":terminal_ids.length?"SURVIVES_THROUGH45":"DEAD_BEFORE45"'],
    ["output-reserve","retainedBytes>=limits.max_output_bytes-4194304"],
    ["bounded-edge","require(traceLength<8192,"],
    ["result-size","require(JSON.stringify(result).length<=limits.max_output_bytes,"]
  ];
  for(const [name,snippet] of programRequirements)check("program",name,program.includes(snippet),snippet);
  const copyBranch=program.slice(program.indexOf("        if(cached) {"),program.indexOf("        } else {",program.indexOf("        if(cached) {")));
  check("program","cache-branch-no-predicate-no-ancestry",!/\b(?:partialRaw|partialEdge|oneGuard)\s*\(/.test(copyBranch)&&!/(?:cached\.source_context|cached\.carried_context|cached\.context)/.test(copyBranch),{block:H.pin(copyBranch)});
  const stages=[
    ['store("fixed224_query_execution_latch",{stage:"CONSUMING"',driver.indexOf('const cr=await tools.')],
    ["const cr=await tools.",driver.indexOf('const fn=eval(')],
    ['store("fixed224_original_result_value",produced)',driver.indexOf('serialized=JSON.stringify(produced)')],
    ['store("fixed224_original_result_text",serialized)',driver.indexOf('resultPin=H.pin(serialized)')],
    ['store("fixed224_original_result",{text:serialized',driver.indexOf('const finalizedElapsed=Date.now()-started')]
  ];
  stages.forEach(([snippet,after],i)=>check("control-order",String(i),driver.indexOf(snippet)>=0&&driver.indexOf(snippet)<after,{before:snippet,after_offset:after}));
  check("control","single-subject-call",(driver.match(/produced=fn\(/g)||[]).length===1&&!/\bsetInterval\b|\bsetTimeout\b/.test(driver),{calls:1});
  check("control","absent-latch-check",driver.includes('check(!load("fixed224_query_execution_latch"),"original attempt already consumed");'),"Permanent external release/consumed history also required after runtime reset.");
  check("control","release-driver-binding",driver.includes('check(same(H.pin(load("fixed224_query_driver").text),release.value.driver),"exact released driver");'),"Exact current driver bound by release.");
  check("control","original-cache-check",driver.includes("check(same(H.pin(cache.text),boundary.value.cache.result)")&&driver.includes('JSON.stringify(JSON.parse(input.text).old_cache)===JSON.stringify(JSON.parse(cache.text))'),b.cache.result);
  check("control","failure-data-retention",driver.includes('produced_value:produced!==null')&&driver.includes('serialized_text:serialized!==null')&&driver.includes('result_pin:resultPin')&&driver.includes('adoptable:false')&&driver.includes('retry_allowed:false'),"Value, text, pin and partial receipts retained; no retry.");
  check("control","final-wall-inclusive",driver.includes("const finalizedElapsed=Date.now()-started;")&&driver.includes('FINALIZATION_WALL_LIMIT_UNADOPTED'),b.limits.wall_ms);
  check("control-defect","raw-LF-byte-limit",driver.includes("resultPin.bytes<=boundary.value.limits.max_output_bytes")||driver.includes("resultPin.bytes <= boundary.value.limits.max_output_bytes"),{finding:"Compact result is checked before RUN_ONCE appends LF; authoritative raw-byte gate is absent in SOURCE01.",driver:d["RUN_ONCE.js"].pin});
  const norm=a.called.find(r=>r.name==="norm");
  check("metadata","norm-signature",norm.type==="def norm : List Nat → Nat → List Nat × Nat"&&norm.separator==="\n"&&norm.body.startsWith("  | [], c"),norm.full_pin);
  const amendment=d["API_NORM_SPLIT_AMENDMENT.json"].value,oldApi=JSON.parse(d["COMPLETE_API.json"].text);
  const changed=amendment.changed_records[0],ix=oldApi.called.findIndex(r=>r.module===changed.module&&r.name===changed.name);
  oldApi.called[ix]=changed.before;
  check("metadata","norm-whole-inverse",same(H.pin(JSON.stringify(oldApi,null,2)+"\n"),amendment.old_api),amendment.old_api);
  const categories={};for(const c of checks){categories[c.kind]??={checks:0,passed:0,failed:0};categories[c.kind].checks++;categories[c.kind][c.pass?"passed":"failed"]++;}
  return {schema:"p196-fixed224-independent-static-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"CONCRETE_CONTROL_REPAIR_PENDING",counts:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length},categories,failures:checks.filter(c=>!c.pass),checks,
    qualification:{subject_invocations:0,physical_predicate_evaluations:0,cache_edge_replays:0,original4238:"UNTOUCHED",native_invocations:0,source_status:"NOT_INVOKED",finite_certificate_instance:"NOT_SUPPLIED"}};
}
