function checkRouteInventory(I) {
  const checks=[],add=(id,ok,detail=null)=>checks.push({id,passed:!!ok,detail});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const p=x=>({bytes:x?.bytes,sha256:x?.sha256,git_blob:x?.git_blob||x?.blob});
  const peq=(a,b)=>eq(p(a),p(b));
  const valid=x=>Number.isInteger(x?.bytes)&&x.bytes>=0&&/^[0-9a-f]{64}$/.test(x.sha256||"")&&/^[0-9a-f]{40}$/.test(x.git_blob||x.blob||"");
  const V=I.inventory,B=I.base.providers,S=I.selected.providers,K=I.custody.providers;
  add("counts:124+8=132",Object.keys(B).length===124&&Object.keys(S).length===132&&V.additions.length===8&&new Set(V.additions.map(x=>x.module)).size===8);
  for(const[m,r]of Object.entries(B)){
    add("base-source:"+m,peq(r.source,S[m]?.source)&&peq(r.source,K[m]?.raw_source));
    add("base-object:"+m,peq(r.object,S[m]?.object)&&peq(r.object,K[m]?.raw_object));
    add("base-imports:"+m,eq(r.imports,S[m]?.imports)&&eq(r.imports,K[m]?.imports));
    add("base-literal-record:"+m,eq(r,S[m]));
  }
  add("base:route-counts",V.baseline.category_counts.baseline_actions===84&&V.baseline.category_counts.historical_index120===36&&V.baseline.category_counts.historical_additional7===2&&V.baseline.category_counts.accepted_export===2);
  add("base:all-original-routes",Object.keys(K).length===124&&I.custody.missing_physical_routes.length===0);
  add("base:runtime-identity",eq(I.selected.runtime,I.custody.runtime)&&peq(I.selected.runtime_manifest,I.custody.runtime_manifest));
  const actualExtras=Object.keys(S).filter(m=>!B[m]).sort();
  add("extras:exact-set",eq(actualExtras,V.additions.map(x=>x.module).sort()));
  const cp=new Map(I.cp343.additional_providers.map(x=>[x.module,x]));
  const n=new Map(I.new128.targets.map(x=>[x.module,x]));
  for(const r of V.additions){
    const s=S[r.module];add("extra-source:"+r.module,peq(r.source,s.source));
    add("extra-object:"+r.module,peq(r.object,s.object));
    add("extra-imports:"+r.module,eq(r.imports,s.imports));
    add("extra-source-route:"+r.module,r.source_route.kind==="physical_git_utf8_blob"&&peq(r.source_route.pin,r.source));
    add("extra-raw-route:"+r.module,peq(r.object_route.raw,r.object));
    if(cp.has(r.module)){
      const c=cp.get(r.module);
      add("cp-original-tuple:"+r.module,peq(c.source,r.source)&&peq(c.object,r.object)&&eq(c.imports,r.imports));
      add("cp-physical-carrier:"+r.module,peq(c.carrier,r.object_route.pin)&&r.object_route.codec===c.codec&&c.codec==="GZIP_BASE64_LITERAL_ONE_TERMINAL_LF");
      add("cp-original-three-gates:"+r.module,c.original_authority.stages.length===3&&c.original_authority.stages.every(a=>a.status==="passed"&&a.exit_code===0&&a.limits.wall_seconds===1210)&&c.original_authority.fourth_gate_imputed===false&&c.original_authority.canonical_status_imputed===false);
    } else if(n.has(r.module)){
      const a=n.get(r.module),d=I.descriptors[a.short];
      add("new128-original-tuple:"+r.module,peq(a.source,r.source)&&peq(a.object,r.object)&&peq(d.raw,r.object));
      add("new128-original-authority:"+r.module,peq(a.outcome,r.authority.outcome)&&peq(I.new128.accepted_registry,r.authority.registry)&&peq(I.new128.completion,r.authority.completion)&&I.new128.successful_required_actions===12);
      add("new128-physical-route:"+r.module,peq(a.object_descriptor,r.object_route.descriptor)&&eq(d.parts,r.object_route.parts)&&d.codec===r.object_route.codec);
    } else if(r.module==="P196.Direct196Overflow.BSixEightSevenFourthBound"){
      const f=I.accepted687.files.find(x=>x.relative_path==="carriers/BSixEightSevenFourthBound.object.json");
      add("687-original-physical-route",peq(f,r.object_route.pin)&&f.physical_whole_readback_exact===true&&I.accepted687.raw687.physical_carrier===f.git_blob&&I.accepted687.raw687.logical_git===r.object.git_blob);
      add("687-original-qualification",I.accepted687.original_fixed3_session===43538&&I.accepted687.original_fixed3_exit_code===1&&I.accepted687.no_completion_for_partial_contexts===true&&r.authority.required_passes===4&&r.authority.cohort_completion===null);
      add("687-metadata-header",I.carrier_header.includes('"encoding": "base64(zlib(raw))"')&&I.carrier_header.includes('"schema": "p196.original-accepted-object.v1"')&&I.carrier_header.length<1024);
    } else if(r.module==="P196.Direct196Overflow.BOneFiveNineFifteenReturn"){
      add("generic-physical-route",peq(I.generic_descriptor.raw,r.object)&&eq(I.generic_descriptor.parts,r.object_route.parts)&&r.object_route.codec===I.generic_descriptor.codec);
      add("generic-partial-qualification",r.authority.original_session===51536&&r.authority.required_passes===4&&r.authority.cohort_exit_code===1&&r.authority.cohort_completion===null);
    } else add("extra-known-authority:"+r.module,false);
    if(r.object_route.parts){
      add("part-pins:"+r.module,r.object_route.parts.length>0&&r.object_route.parts.every(valid)&&new Set(r.object_route.parts.map(x=>x.git_blob)).size===r.object_route.parts.length);
      add("part-order:"+r.module,r.object_route.parts.every((x,i)=>x.relative_path==="object_parts/"+String(i).padStart(3,"0")+".b64.txt"));
    } else add("single-carrier-pin:"+r.module,valid(r.object_route.pin));
  }
  const runtime=V.runtime.current_artifact_metadata,baseline=V.baseline.current_artifact_metadata;
  add("runtime-current-artifact",runtime.id===17786433755&&runtime.workflow_run.id===51633588102&&runtime.size_in_bytes===563141676&&runtime.digest==="sha256:5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8"&&runtime.expired===false);
  add("baseline-current-artifact",baseline.id===17973092001&&baseline.workflow_run.id===52100455722&&baseline.size_in_bytes===472674181&&baseline.digest==="sha256:37e63e87654d43afbbe8aca517ea96f6b974f16fd799321ea52e5460935013dc"&&baseline.expired===false);
  add("runtime-exact-binaries",V.runtime.compiler.bytes===8880&&V.runtime.checker.bytes===154840392&&V.runtime.official_manifest.git_blob==="d392341c9f9b15cef158bac0b339345a934ddbd8"&&V.runtime.official_file_count===4617);
  add("no-unresolved-routes",V.missing_physical_routes.length===0);
  add("no-object-or-native-action",Object.values(V.activity).every(x=>x===0));
  return{schema:"p196.remaining-three-v3.route-inventory-checks.v1",status:checks.every(x=>x.passed)?"PASS_METADATA_ONLY":"FINDINGS",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,findings:checks.filter(x=>!x.passed),artifact_downloads:0,native_actions:0,provider_replays:0};
}
