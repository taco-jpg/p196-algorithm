(function qualifyFinalF(I,H){
 const checks=[],ok=(id,pass,detail=null)=>checks.push({id,passed:!!pass,detail});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=p=>({git_blob:p.git_blob||p.blob,sha256:p.sha256,bytes:p.bytes}),ids=(a,b)=>same(norm(a),norm(b));
 const verify=(id,body,pin)=>ok("identity:"+id,typeof body==="string"&&ids(H.pin(body),pin));
 const imports=s=>Array.from(s.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm),m=>m[1]);
 const sorted=a=>[...a].sort();
 function axiomMap(s){const a={};for(const m of s.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]|'([^']+)' does not depend on any axioms/g)){const n=m[1]||m[3],v=m[2]?m[2].split(",").map(x=>x.trim()).filter(Boolean):[];if(a[n]&&!same(sorted(a[n]),sorted(v)))throw Error("Conflicting axiom output "+n);a[n]=v;}return a;}
 for(const [name,v]of Object.entries(I))if(v&&typeof v.body==="string"&&v.pin)verify(name,v.body,v.pin);
 const P=JSON.parse(I.original_plan.body),C=JSON.parse(I.original_config.body),B=JSON.parse(I.retained124_plan.body),pairs={};
 for(const [path,pin]of Object.entries(P.input_files)){
  const m=path.match(/\/(?:sources|lib)\/(P196\/.*)\.(lean|olean)$/);ok("original-input-path:"+path,!!m);if(!m)continue;
  const mod=m[1].replaceAll("/",".");pairs[mod]??={module:mod};pairs[mod][m[2]==="lean"?"source":"object"]={...pin,path};
 }
 ok("original143-pair-count",Object.keys(pairs).length===143&&Object.keys(P.input_files).length===286);
 ok("retained124-count",Object.keys(B.providers).length===124);
 const parentBy=Object.fromEntries(C.parents.map(x=>[x.module,x])), graph={},overlap=[],additional=[];
 for(const [m,row]of Object.entries(pairs)){
  const cp=parentBy[m];ok("original-config-source:"+m,!!cp&&ids(row.source,cp.source));ok("original-config-object:"+m,!!cp&&ids(row.object,cp.object));
  graph[m]=cp.imports;
  if(B.providers[m]){const b=B.providers[m];overlap.push(m);ok("retained-source:"+m,ids(row.source,b.source));ok("retained-object:"+m,ids(row.object,b.object));ok("retained-project-imports:"+m,same(sorted(cp.imports.filter(x=>x.startsWith("P196."))),sorted(b.imports.filter(x=>x.startsWith("P196.")))));}
  else {additional.push(m);const s=I.sources[m];ok("additional-whole-source:"+m,!!s&&ids(H.pin(s.body),row.source));ok("additional-source-header:"+m,!!s&&same(imports(s.body),cp.imports));}
 }
 ok("overlap121-additional22",overlap.length===121&&additional.length===22);
 const final="P196.Actual196FiveFamilyFinalFReuse";graph[final]=imports(I.final_source.body);
 ok("final-source-plan",ids(I.final_source.pin,P.source));ok("final-imports-plan",same(graph[final],P.imports));ok("final-six-original-exports",P.endpoints.length===6);
 const seen=new Set(),active=new Set(),order=[];function visit(m){if(seen.has(m))return;if(active.has(m))throw Error("cycle "+m);if(!graph[m])throw Error("missing module "+m);active.add(m);for(const n of graph[m])if(n.startsWith("P196."))visit(n);active.delete(m);seen.add(m);order.push(m);}visit(final);
 ok("graph144-reachable",Object.keys(graph).length===144&&seen.size===144);
 const edgeCount=Object.values(graph).reduce((s,a)=>s+a.filter(x=>x.startsWith("P196.")).length,0);ok("graph216-project-edges",edgeCount===216);
 const nativeRows=[];
 for(const item of I.records){
  verify("record:"+item.module,item.body,{git_blob:item.pin,sha256:H.pin(item.body).sha256,bytes:H.pin(item.body).bytes});
  const R=JSON.parse(item.body),T=Array.isArray(R.targets)?R.targets.find(x=>x.module===item.module):R;
  ok("selected-original-target:"+item.module,!!T);
  const src=T.source_pin||(typeof T.source==="object"?T.source:null)||R.target?.source,obj=T.object_pin||T.object||R.object;
  const e=pairs[item.module]||{source:P.source,object:R.object};
  ok("record-source:"+item.module,ids(src,e.source));ok("record-object:"+item.module,ids(obj,e.object));
  let stages=T.stages||R.stages,strictReceipt=null;
  if(T.strict_result){
   const id=T.strict_result.blob||T.strict_result.git_blob,E=I.evidence[id];verify("prior-strict:"+item.module,E.body,T.strict_result);const S=JSON.parse(E.body);strictReceipt=S;
   ok("prior-strict-status:"+item.module,S.status==="STRICT_PASS_ONLY"&&S.official_replay_performed===false&&S.imported_endpoint_audit_performed===false);
   ok("prior-strict-same-source:"+item.module,ids(S.source,src));ok("prior-strict-same-object:"+item.module,ids(S.object,obj));ok("continuation-exactly-two:"+item.module,stages.length===2&&R.strict_compilation_repeated===0);
   stages=[{...S,name:"original-strict",log_pin:S.log},...stages];
  }
  ok("original-three-stage-count:"+item.module,stages.length===3);
  ok("original-stage-kinds:"+item.module,/strict|build/.test(stages[0].name)&&/replay/.test(stages[1].name)&&/audit|axiom/.test(stages[2].name));
  for(let i=0;i<stages.length;i++){const s=stages[i];ok("stage-exit:"+item.module+":"+i,s.exit_code===0);ok("stage-no-timeout:"+item.module+":"+i,s.wall_timeout===false);ok("stage-time:"+item.module+":"+i,typeof s.elapsed_seconds==="number"&&s.elapsed_seconds>=0);
   const ep=s.log_pin,ev=I.evidence[ep.blob||ep.git_blob];ok("stage-log-descriptor:"+item.module+":"+i,!!ev&&ids(ev.original_descriptor,ep));if(ev.body!==null)verify("stage-log:"+item.module+":"+i,ev.body,ep);
   else ok("exact-disclosed-log-gap:"+item.module+":"+i,item.module.endsWith("FiveFiveThree")&&[0,2].includes(i)&&ev.status==="GITHUB_BLOB_404");
  }
  const sameObj=R.same_object_unchanged===true||R.same_object_replay_and_audit===true||T.same_object_after_replay_and_audit===true;
  const unchanged=R.inputs_unchanged===true||R.input_files_unchanged===true||R.input_objects_unchanged===true||R.all_parent_objects_unchanged===true&&R.all_source_texts_unchanged===true||T.accepted_inputs_unchanged===true;
  ok("same-object-marker:"+item.module,sameObj);ok("unchanged-input-marker:"+item.module,unchanged);
  if(R.terminal_identity_errors)ok("original-terminal-no-errors:"+item.module,R.terminal_identity_errors.length===0);
  for(const k of ["terminal_object","terminal_import_object"])if(R[k])ok(k+":"+item.module,ids(R[k],obj));
  const build=T.build_axioms||T.strict_axioms||R.build_axioms||R.strict_axioms,imp=T.imported_axioms||R.imported_axioms;
  ok("nonempty-axiom-maps:"+item.module,build&&imp&&Object.keys(build).length>0&&Object.keys(imp).length>0);
  for(const [kind,map,stage]of [["strict",build,stages[0]],["imported",imp,stages[2]]]){
   const ev=I.evidence[stage.log_pin.blob||stage.log_pin.git_blob],parsed=ev.body===null?null:axiomMap(ev.body);
   for(const [n,a]of Object.entries(map||{})){ok("allowed-axioms:"+item.module+":"+kind+":"+n,a.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
    if(parsed)ok("original-axiom-output:"+item.module+":"+kind+":"+n,parsed[n]!==undefined&&same(sorted(parsed[n]),sorted(a)));
   }
  }
  nativeRows.push({module:item.module,source:src,object:obj,imports:graph[item.module],authority:{kind:"ORIGINAL_HISTORICAL_THREE_STAGE_RECEIPT",original_record_pin:item.pin,original_status:R.status,selected_target_status:T.status,prior_strict_result:T.strict_result||null,original_three_stages:stages,raw_log_body_custody:stages.every(s=>I.evidence[s.log_pin.blob||s.log_pin.git_blob].body!==null)?"COMPLETE":"TWO_ORIGINAL_LOG_BLOBS_RETURNED_404",current_canonical_registry_promotion:false},original_record:R});
 }
 ok("23-original-records",nativeRows.length===23&&new Set(nativeRows.map(x=>x.module)).size===23&&additional.every(m=>nativeRows.some(x=>x.module===m))&&nativeRows.some(x=>x.module===final));
 const gaps=Object.entries(I.evidence).filter(([k,v])=>v.body===null).map(([k,v])=>k).sort();ok("exact-two-log-custody-gaps",same(gaps,["cc1a25caf0d834018812d545a9fb6aae736d68a2","dc0261f2bfae5ca0394b06390b6120bad67f0469"].sort()));
 const prefix=I.records.find(x=>x.module.endsWith("NineNineSixteenIncomingModes"));ok("partial-prefix-scope-preserved",JSON.parse(prefix.body).status==="PASS_COMPLETED_PREFIX_ONLY");
 const bit=JSON.parse(I.records.find(x=>x.module.endsWith("NextBit")).body);ok("recovery-only-scope-preserved",bit.status==="RECOVERY_ONLY_STRICT_REPLAY_IMPORTED8_PASS"&&bit.new_mathematical_credit===false&&bit.new_admission_claimed===false);
 ok("five553-alias-identical-json",same(JSON.parse(I.observed_gate_alias.body),JSON.parse(I.records.find(x=>x.module.endsWith("FiveFiveThree")).body)));
 ok("no-native-object-provider-actions",I.no_new_native_actions===0&&I.no_object_reads===0&&I.no_provider_replays===0);
 return {schema:"p196-finalf-original143-authority-check-v1",checks,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,overlap,additional,graph,topological_order:order,project_edges:edgeCount,native_rows:nativeRows,raw_log_custody_gaps:gaps,claim:"Original metadata and available raw-log verification only. No fresh native or current-registry admission.",status:checks.some(x=>!x.passed)?"CHECK_FAILURE":"PASS_METADATA_WITH_TWO_DISCLOSED_RAW_LOG_GAPS"};
})