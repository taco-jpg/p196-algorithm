"use strict";
return function checkHistoricalMetadata(I,H){
  const checks=[];
  const check=(condition,label,detail=null)=>checks.push({label,pass:condition===true,...(detail===null?{}:{detail})});
  const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":
    x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
  const eq=(a,b)=>stable(a)===stable(b);
  const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const safe=p=>typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!/[\x00-\x1f]/.test(p)&&p.split("/").every(v=>v!==""&&v!=="."&&v!=="..");
  const B="research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter",T=B+"/transport-evidence";
  const expected={
    "research/checkpoints/frozen-native44/CUSTODY_MANIFEST.json":"ae3e9e665c6060550c2c2231964209306f5c2108",
    "research/checkpoints/frozen-native44/CANCELLED_ACTIVATION_MANIFEST.json":"b2548a81e1773d8024b0587ae456d1c41706603c",
    [B+"/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]:"37031d44789d405567b2a497a11a42dba8e04271",
    [T+"/MANIFEST.json"]:"a11bc86df80d7808f2681b80980c2de2edd475ae"
  };
  check(I.original_failed_head==="65521c1032c7b0bd1d9aafb038c76923264d5cab","Exact original failure head");
  const f=Object.fromEntries(I.files.map(x=>[x.path,x]));
  check(Object.keys(f).length===I.files.length&&I.files.length===18,"Complete unique18 retained metadata/source inputs");
  for(const row of I.files){
    check(safe(row.path),"Safe retained text path "+row.path);
    check(eq(H.pin(row.body),row.pin),"Whole UTF8 identity "+row.path);
  }
  for(const [path,sha] of Object.entries(expected))check(f[path]?.pin.git_blob===sha,"Fixed actual manifest pin "+path);
  for(const [name,o]of Object.entries(I.observations))check(eq(H.pin(o.body),o.pin),"Whole observed metadata identity "+name);
  for(const [name,o]of Object.entries(I.candidate))check(eq(H.pin(o.body),o.pin),"Whole authored text identity "+name);
  const doc=p=>JSON.parse(f[p].body),obs=k=>JSON.parse(I.observations[k].body);
  const table=doc(B+"/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),plan=doc(B+"/SELECTED129_DEPENDENCY_PLAN.json");
  const manifest=doc(T+"/MANIFEST.json"),aliases=doc(T+"/carrier_aliases.proposed.json"),descriptor=doc(T+"/NORMALIZED_DESCRIPTOR.json");
  check(f[B+"/SELECTED129_DEPENDENCY_PLAN.json"].body===f[T+"/reference/source_plan.json"].body,"Duplicate selected plan whole bytes");
  check(eq(table.selected_plan,f[B+"/SELECTED129_DEPENDENCY_PLAN.json"].pin),"Closed table selected-plan full identity");
  check(table.provider_count===129&&table.rows.length===129&&Object.keys(plan.providers).length===129,"Exact129 selected providers");
  check(plan.accepted_provider_count===129&&plan.pending_provider_count===0&&plan.node_count===130,"Original plan source-only counts");
  check(plan.status==="SOURCE_ONLY_UNCOMPILED"&&manifest.target.native_status==="UNINVOKED","Historical creation statuses retained");
  const rows=table.rows,mods=rows.map(r=>r.module),graph=plan.graph,order=plan.topological_order,target=plan.target;
  check(new Set(mods).size===129&&eq([...mods].sort(),Object.keys(plan.providers).sort()),"Complete provider set");
  check(Object.keys(graph).length===130&&new Set(order).size===130&&eq([...order].sort(),Object.keys(graph).sort()),"Complete130-node graph and order");
  check(eq(table.topological_order,order.filter(m=>m!==target.module)),"Literal transport topological order");
  let edges=0;
  for(const [module,parents]of Object.entries(graph)){
    const rec=module===target.module?target:plan.providers[module];
    check(eq(parents,rec.imports),"Full imports "+module);
    for(const p of parents){
      if(p.startsWith("P196."))edges++;
      check(p in graph||p==="Lean"||p==="Std","Bound import "+module+" -> "+p);
      if(p in graph)check(order.indexOf(p)<order.indexOf(module),"Topological import "+module+" -> "+p);
    }
  }
  check(edges===200,"Exact200 project edges");
  check(target.module==="P196.Direct196Overflow.BThreeFourTenSaturated"&&target.full_theorem_count===5&&target.definition_count===0,"Original full5/zero-definition target");
  check(eq(pin(manifest.target.source),target.source)&&eq(pin(manifest.target.audit),target.audit),"Original target source/audit tuples");
  const counts={},physical=new Map();
  function add(p,label){
    const r=pin(p),old=physical.get(r.git_blob);
    check(old===undefined||eq(old,r),"Consistent physical locator "+label);
    physical.set(r.git_blob,r);
  }
  let sourceBytes=0,objectBytes=0;
  for(const r of rows){
    const p=plan.providers[r.module],stem=r.module.replaceAll(".","/"),s=r.source_transport,o=r.object_transport;
    check(eq(r.selected_record,p),"Whole inherited record "+r.module);
    check(eq(r.imports,p.imports),"Row imports "+r.module);
    check(eq(r.raw_source,pin(p.source))&&eq(r.raw_object,pin(p.object)),"Source/object triple "+r.module);
    check(eq(r.destination,{source:"stage/sources/"+stem+".lean",object:"stage/lib/"+stem+".olean"}),"Owned hierarchical layout "+r.module);
    check(r.current_receiver_bytes_verified===false,"Original unread receiver status "+r.module);
    check(eq(pin(o.raw_pin),r.raw_object),"Object route raw identity "+r.module);
    counts[o.kind]=(counts[o.kind]||0)+1;sourceBytes+=r.raw_source.bytes;objectBytes+=r.raw_object.bytes;
    if(s.kind==="git_utf8_blob"){
      check(eq(pin(s.physical),r.raw_source)&&s.whole_readback_equal===true,"Original source physical identity "+r.module);
      check(s.url==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+r.raw_source.git_blob,"Source blob locator "+r.module);
      add(s.physical,r.module+" source");
    }
    if(o.kind==="historical_encoded_object"){
      check(["json-zlib-base64-file","base64-gzip","concat-base64-gzip","json-zlib-base64-payload"].includes(o.codec)&&o.fresh_decode===false,"Historical decoder metadata "+r.module);
      for(const x of o.physical)add(x,r.module+" carrier");
    }
    if(o.kind==="actions_artifact_member"){
      check(s.kind==="actions_artifact_member"&&s.archive===o.archive&&o.archive==="original334_actions","Original artifact pair "+r.module);
      for(const [x,ext]of [[s,".lean"],[o,".olean"]]){
        check(safe(x.member)&&safe(x.alternate_member)&&x.member.endsWith(stem+ext),"Exact logical archive member "+r.module+ext);
        check(x.member_status==="EXACT_PRODUCER_PATH_NOT_FRESHLY_EXTRACTED","No fresh artifact extraction "+r.module+ext);
      }
      check(eq(pin(s.raw_pin),r.raw_source),"Artifact source tuple "+r.module);
    }
    if(o.kind==="accepted_zip_member")check(o.fresh_decode===false&&eq(pin(table.archives[o.archive].object_member),r.raw_object),"Original individual ZIP binding "+r.module);
    if(o.kind==="ordinary_git_file"){
      for(const x of [s,o])check(x.ref==="01d0d35da774b830313f7a4b0f15cb5c2c220a06"&&safe(x.path)&&x.raw_object_download_performed_in_this_handoff===false,"Exact original ordinary-file locator "+r.module+" "+x.path);
    }
  }
  check(eq(counts,{actions_artifact_member:84,historical_encoded_object:38,accepted_zip_member:2,ordinary_git_file:5}),"84/38/2/5 original route split");
  check(eq(table.raw_totals,{provider_sources:sourceBytes,provider_objects:objectBytes,target_source:target.source.bytes,target_audit:target.audit.bytes}),"Expected byte counts derived from literal metadata");
  const m203=rows.find(r=>r.module==="P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming").original_authority;
  check(eq(m203.original_stages,["compile","replay","audit"])&&m203.full_public_types===6&&m203.kind==="EXISTING_ORIGINAL_THREE_STAGE_FULL6_ACCEPTANCE","Original M203 full6 three-stage authority only");
  check(table.authority_policy.historical_fourth_gate_imputed===false&&table.authority_policy.receiver_current_availability_established===false,"Historical authority and current availability separation");
  for(const key of ["349","1018"]){
    const a=table.archives[key];check(a.fresh_archive_decode===false&&a.archive_identity_is_logical_not_a_download_url===true,"Original logical ZIP "+key);
    a.parts.forEach((p,i)=>{check(p.path==="archive.part"+String(i).padStart(3,"0")+".b64","Ordered original ZIP part "+key+"/"+i);add(p.pin,key+"/"+i);});
  }
  check(table.archives["349"].parts.length===5&&table.archives["1018"].parts.length===10,"15 original ZIP-part metadata entries");
  check(table.archives["349"].qualification==="BYTE_IDENTICAL_POST_HOST_LOSS_FOUR_GATE_REPRODUCTION_NOT_A_NEW_ORIGINAL","349 reproduction not new original");
  check(table.archives["1018"].qualification==="ORIGINAL_FOUR_GATE_ACCEPTANCE","1018 original four gates retained");
  const art=table.archives.original334_actions;
  check(art.run_id===52100455722&&art.artifact_id===17973092001&&art.bytes===472674181&&art.sha256==="37e63e87654d43afbbe8aca517ea96f6b974f16fd799321ea52e5460935013dc","Original baseline artifact identity only");
  check(art.fresh_archive_download===false&&art.fresh_raw_member_verification===false,"No fresh artifact custody claim");
  check(physical.size===90&&table.physical_git_inputs.length===90,"90 unique physical input locators");
  for(const x of table.physical_git_inputs){
    check(eq(physical.get(x.pin.git_blob),pin(x.pin)),"Complete physical input tuple "+x.pin.git_blob);
    check(x.path==="blobs/"+x.pin.git_blob+".txt","Physical input retained name "+x.pin.git_blob);
  }
  const carrier=obs("carrier_tree");
  check(carrier.sha==="1c3ca192537be4b3f09be997782da3faa81d878d"&&carrier.truncated===false,"Complete actual carrier tree");
  const carrierFiles=carrier.tree.filter(x=>x.type==="blob");
  check(carrierFiles.length===90&&aliases.entries.length===90,"Actual90 carrier aliases present as Git-tree entries");
  for(const x of aliases.entries){
    const p=pin(x.expected_pin),e=carrierFiles.find(e=>"carriers/"+e.path===x.path);
    check(physical.has(p.git_blob)&&eq(physical.get(p.git_blob),p),"Alias physical identity "+x.path);
    check(!!e&&e.mode===x.mode&&e.sha===x.sha&&e.sha===p.git_blob&&e.size===p.bytes&&e.mode==="100644","Actual alias mode/blob/size "+x.path);
  }
  const route=manifest.ordinary_m203_routes,mt=obs("m203_tree");
  check(mt.sha===route.tree&&mt.truncated===false,"Complete actual original M203 tree");
  let pairEntries=0;
  for(const r of rows.filter(r=>r.object_transport.kind==="ordinary_git_file")){
    for(const key of ["source_transport","object_transport"]){
      const x=r[key],e=mt.tree.find(e=>route.prefix+"/"+e.path===x.path);
      check(!!e&&e.type==="blob"&&e.mode==="100644"&&e.sha===x.raw_pin.git_blob&&e.size===x.raw_pin.bytes,"Original M203 source/object tree identity "+x.path);pairEntries++;
    }
  }
  check(pairEntries===10,"Only ten original M203 pair entries inspected");
  check(mt.tree.some(e=>e.path==="ROUTES.json"&&e.sha===table.m203_original_routes.git_blob),"Original M203 route document tree identity");
  check(eq(H.pin(I.observations.original_routes.body),table.m203_original_routes),"Whole original ROUTES metadata identity");
  check(eq(pin(descriptor.manifest),f[T+"/MANIFEST.json"].pin)&&eq(pin(descriptor.complete_provider_table),f[B+"/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"].pin),"Descriptor full manifest/table pin joins");
  check(eq(pin(descriptor.selected_source_plan),f[B+"/SELECTED129_DEPENDENCY_PLAN.json"].pin),"Descriptor source plan pin join");
  check(descriptor.modules.length===129,"All129 descriptor modules");
  descriptor.modules.forEach((d,i)=>{
    const r=rows[i];check(d.module===r.module&&d.row_pointer==="/rows/"+i&&d.source_relative_path===r.destination.source.slice(6)&&d.object_relative_path===r.destination.object.slice(6),"Descriptor exact row/destination "+i);
  });
  check(descriptor.fetch_map.new_commit===null&&aliases.commit===null&&aliases.packet_repository_prefix===null,"Historical proposed aliases not relabeled");
  const original=f[T+"/reference/original_transport.json"].body,cor=doc(T+"/route_corrections.json");
  let rebuilt=original;
  check(cor.changes.length===2,"Only two original locator corrections");
  for(const c of cor.changes){
    const a=JSON.stringify(c.original),b=JSON.stringify(c.selected);
    check(rebuilt.split(a).length===2,"Unique original correction "+c.module);
    rebuilt=rebuilt.replace(a,b);
  }
  check(rebuilt===f[B+"/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"].body,"Exact whole forward locator correction");
  for(const c of [...cor.changes].reverse())rebuilt=rebuilt.replace(JSON.stringify(c.selected),JSON.stringify(c.original));
  check(rebuilt===original,"Exact whole correction inverse");
  for(const field of ["provider_table","source_plan","original_transport","reused_metadata_review","route_corrections","metadata_observations","codec_note"]){
    const x=manifest[field],p=T+"/"+x.path,got=field==="provider_table"?f[B+"/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]:f[p];
    check(safe(x.path)&&!!got&&eq(pin(x),got.pin),"Full retained support pin "+field);
  }
  const policy=manifest.policy_separation;
  check(policy.historical_entrypoint_stage_seconds===1200&&policy.fresh_requested_stage_seconds===600&&policy.fresh_requested_memory_bytes===8589934592,"Historical1200/fresh600 resource separation");
  check(policy.workflow_activation===false&&policy.execution_permission_granted_by_manifest===false&&policy.accepted_provider_execution_count===0,"No activation or provider execution authority");
  check(manifest.raw_totals_are_expected_not_receiver_measurements===true&&Object.values(manifest.receiver_observations).every(x=>x===null),"Expected bytes and unknown current receiver status");
  check(manifest.historical_limitations.unrelated_attempts["30107"]==="Terminal UNKNOWN; not rerun.","Original unknown30107 preserved");
  const disabled=doc(B+"/ACTIVATION.disabled.json");
  check(disabled.enabled===false&&disabled.task===null&&disabled.activation_id===null&&disabled.approved_task_id===null&&disabled.approved_preparation_commit===null,"Original disabled file remains explicitly disabled");
  const diagnostics=obs("original_schema_diagnostics").manifest_failures;
  for(const [name,count]of [["CUSTODY_MANIFEST.json",3],["CANCELLED_ACTIVATION_MANIFEST.json",1]]){
    const r=diagnostics.find(x=>x.path==="research/checkpoints/frozen-native44/"+name);
    check(r?.status==="needs-schema-review"&&r.error===count+" frozen snapshot paths remain tracked live","Preserved original strict failure "+name);
  }
  const oldDir=obs("native311_original_directory"),nDir=obs("directory:research/checkpoints/494839-native311");
  const liveDir=obs("live:native311_directory");
  check(oldDir.length===2&&nDir.length===3&&liveDir.length===3,"Exact native311 original/N/current directory entries");
  const knownOriginal={RESTORE_MANIFEST:"ec6a508f866695c40e5b7ecfbe2f0530e8a29b60",controller:"2178f26508ec9843628be5cc89765ee6d09c6d72"};
  for(const e of oldDir){
    const n=nDir.find(x=>x.path===e.path),now=liveDir.find(x=>x.path===e.path);
    check(!!n&&!!now&&n.sha!==e.sha&&now.sha!==n.sha,"Same tracked owner path with distinct later blobs "+e.path);
  }
  const cancelled=obs("original_cancelled_activation"),nAct=obs("file:research/checkpoints/494839-native311/ACTIVATE.json"),current=obs("live:activation");
  check(cancelled.schema==="P196_ROOT_NATIVE44_TERMINAL_CONTINUATION_ACTIVATION_V1"&&nAct.schema==="P196_ROOT_NATIVE53_ACTIVATION_V1"&&current.schema==="P196_ROOT_NATIVE59_ACTIVATION_V1","Actual reused44/53/59 activation lineage");
  check(current.root_authorized_original===true&&obs("live:native311_workflow").state==="active","Current owner workflow enabled, not an inert historical copy");
  for(const key of ["active_in_progress","active_queued","active_pending","active_waiting"]){
    const r=obs("live:"+key),runs=r.workflow_runs||[];
    check(r.total_count===runs.length,"Complete current status observation "+key);
    check(!runs.some(x=>x.workflow_id===472486473),"No matching workflow in observed status "+key);
  }
  const code=I.candidate.source.body,tests=I.candidate.tests.body;
  check(!code.includes("import git_snapshot_reuse")&&!code.includes("def snapshot_control(")&&!code.includes("def verify_not_live("),"Selected B3410-only handler leaves original snapshot implementation untouched");
  check(Object.keys(I.bindings).length===2&&code.includes('return None'),"Exact two-schema dispatch leaves existing snapshot handling available");
  check(!/requests\.|urllib|git.*push|subprocess\.(?:run|Popen)/.test(code),"No new network/execute/push primitive");
  check(!code.includes("evidence.payload("),"No payload-byte helper call");
  check((tests.match(/^    def test_/gm)||[]).length===27,"27 prepared Python fixture methods, not executed");
  check(f["tools/git_snapshot_reuse.py"].body.includes("verify_not_live(root, records)")&&tests.includes('another-snapshot.json'),"Original strict failure path retained and unrelated-snapshot dispatch fixture supplied");
  check(I.qualification.python==="NOT_RUN"&&I.qualification.native===false&&I.qualification.snapshot_inventory_recomputed_in_this_author_check===false,"No Python/native/inventory execution claim");
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196.frozen44-b3410.actual-author-metadata-check.v1",status:failed.length?"FAIL":"PASS_METADATA_ONLY_WITH_TWO_ORIGINAL_FROZEN44_FAILURES_PRESERVED",passed:checks.length-failed.length,failed:failed.length,checks,qualification:I.qualification,observed_original_manifest_status:{frozen44_custody:"FAILED_3_LIVE_PATHS",cancelled_activation:"FAILED_1_LIVE_PATH",b3410_closed:"PREPARED_TYPED_HANDLER_PYTHON_NOT_RUN",b3410_transport:"PREPARED_TYPED_HANDLER_PYTHON_NOT_RUN"}};
};