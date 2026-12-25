function prepareSavedSixCohort(cfg,base,ctx,bindings,texts,commonRows,H) {
  const j=v=>JSON.stringify(v,null,2)+"\n";
  function assert(v,m){if(!v)throw Error(m);}
  function transform(name,old,operations){
    let s=old;const ops=[];
    for(const [before,after] of operations){const count=s.split(before).length-1;assert(count===1,name+" replacement count "+count+" "+before.slice(0,70));s=s.replace(before,after);ops.push({before,after,count:1});}
    let rev=s;for(const op of [...ops].reverse()){assert(rev.split(op.after).length-1===1,name+" reverse count");rev=rev.replace(op.after,op.before);}
    assert(rev===old,name+" reverse");
    return{raw:s,delta:{name,baseline:H(old),result:H(s),operations:ops,reverse_exact:true}};
  }
  function part(s,name){const start=s.indexOf("def "+name+"(");assert(start>=0,"missing def "+name);const e=s.indexOf("\ndef ",start+1);return s.slice(start,e<0?s.length:e);}
  const oldCfg=bindings.oldConfig;
  const oldMap=s=>JSON.parse(s.slice(s.indexOf(" = ")+3));
  const srcStart=texts.gate.indexOf("TARGET_SOURCE_PINS = "),srcEnd=texts.gate.indexOf("\ndef sha(");
  const mapBefore=texts.gate.slice(srcStart,srcEnd);
  const sourcePins=Object.fromEntries(cfg.targets.map(t=>[t.module,t.source.sha256]));
  const endpoints=Object.fromEntries(cfg.targets.map(t=>[t.module,t.endpoints]));
  const order=cfg.targets.map(t=>t.module);
  const mapAfter="TARGET_SOURCE_PINS = "+JSON.stringify(sourcePins,null,2)+"\nTARGET_ENDPOINTS = "+JSON.stringify(endpoints,null,2)+"\nLANE_TARGETS = "+JSON.stringify({[cfg.lane]:order},null,2)+"\n";
  const gate=transform("gate.py",texts.gate,[
    ['"""Original saved-six literal data and first four proof blocks; all264 accepted dependencies are restored by exact copy only."""',
     '"""Original saved-six '+cfg.id+' proof cohort; all269 accepted dependencies are restored by exact copy only."""'],
    ["DIR = REPO / '"+oldCfg.package+"'","DIR = REPO / '"+cfg.package+"'"],
    ["CONTEXT_SHA = '"+base.accepted_context.sha256+"'","CONTEXT_SHA = '"+bindings.context.sha256+"'"],
    [mapBefore,mapAfter],
    ["c['verified_dependency_count'] == 264","c['verified_dependency_count'] == 269"],
    ["('"+oldCfg.output_prefix+"' + lane)","('"+cfg.output_prefix+"' + lane)"],
    ["run_name='copy_only_accepted264'","run_name='copy_only_accepted269'"],
    ["accepted264_recovery=recovery","accepted269_recovery=recovery"],
    ["'verified_dependency_count': 264","'verified_dependency_count': 269"]
  ]);
  const report=transform("make_report.py",texts.report,[
    ["assert lane in ('initial',)","assert lane in ('"+cfg.lane+"',)"],
    ["('"+oldCfg.output_prefix+"' + lane)","('"+cfg.output_prefix+"' + lane)"],
    ["relative = '"+oldCfg.report_prefix+"/' + key","relative = '"+cfg.report_prefix+"/' + key"],
    ["repo / '"+oldCfg.package+"'","repo / '"+cfg.package+"'"],
    ["'accepted264-recovery.json', 'legacy-five-recovery.json'","'accepted264-recovery.json', 'accepted269-recovery.json', 'legacy-five-recovery.json'"]
  ]);
  const publisher=transform("publish_lane.py",texts.publisher,[
    ["== '"+oldCfg.branch+"'","== '"+cfg.branch+"'"],
    ["lane in ('initial',)","lane in ('"+cfg.lane+"',)"],
    ["prefix = '"+oldCfg.report_prefix+"/'","prefix = '"+cfg.report_prefix+"/'"],
    ["for n in ('initial',)","for n in ('"+cfg.lane+"',)"],
    ["'Record actual original saved-six initial certificate '","'Record actual original saved-six "+cfg.id+" certificate '"],
    ["('"+oldCfg.output_prefix+"' + lane)","('"+cfg.output_prefix+"' + lane)"]
  ]);
  const proofNames=["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"];
  const unchanged=proofNames.map(name=>{const a=part(texts.gate,name),b=part(gate.raw,name);assert(a===b,"proof fn changed "+name);return{name,...H(a),exact:true};});
  const av=part(texts.gate,"validate_plan"),bv=part(gate.raw,"validate_plan");
  assert(av.replace("c['verified_dependency_count'] == 264","c['verified_dependency_count'] == 269")===bv,"validate_plan broader change");
  const targets={};
  for(const t of cfg.targets){
    assert(!ctx.modules[t.module],"accepted target selected");
    targets[t.module]={source:t.source_path,object:"lib/"+t.module.replaceAll(".","/")+".olean",source_sha256:t.source.sha256,source_bytes:t.source.bytes,source_blob:t.source.blob,imports:t.imports,endpoints:t.endpoints,public_source_path:cfg.package+"/"+t.source_path};
  }
  const publicRows=[...commonRows];
  for(const t of cfg.targets){
    publicRows.push({path:cfg.package+"/"+t.source_path,...t.source});
    publicRows.push({path:cfg.package+"/"+t.audit_path,...t.audit});
  }
  const p=JSON.parse(JSON.stringify(base));
  p.schema="p196-original-saved-six-block-cohort-pins.v1";
  p.status="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT";
  p.branch=cfg.branch;p.parent_commit=bindings.parent;p.verified_dependency_count=269;
  p.lane=cfg.lane;p.target_order=order;p.targets=targets;
  p.target_reachable_project_dependencies=cfg.accepted_closure;
  p.target_reachable_project_dependency_count=cfg.accepted_closure.length;
  p.scope="Compile only the unchanged original saved-six "+cfg.id+" proof sources. Restore all269 accepted pairs by exact original copy. This cohort proves only its named row blocks; full SixCertificate assembly and physical Entry remain separate.";
  p.prior_original_saved_six_initial_preparation=p.new_target_preparation;
  p.new_target_preparation={path:cfg.package+"/SOURCE_PREPARATION.json"};
  p.base264_context=base.accepted_context;
  p.base264_restoration_helper=base.restoration_helper;
  p.accepted_context={path:bindings.commonPrefix+"/accepted_context269.json",...bindings.context};
  p.accepted_after264_groups=[bindings.group];
  p.modules=JSON.parse(JSON.stringify(ctx.modules));
  p.files=JSON.parse(JSON.stringify(ctx.files));
  p.restoration_helper={path:bindings.commonPrefix+(cfg.target_count===2?"/restore_accepted269_two.py":"/restore_accepted269_four.py"),...(cfg.target_count===2?bindings.wrapper2:bindings.wrapper4)};
  for(const t of cfg.targets){assert(!p.files[t.source_path],"target source exists");p.files[t.source_path]={sha256:t.source.sha256,bytes:t.source.bytes};}
  assert(Object.keys(p.modules).length===269&&Object.keys(p.files).length===718+cfg.target_count,"counts");
  for(const[n,row]of Object.entries(base.modules))assert(JSON.stringify(p.modules[n])===JSON.stringify(row),"old module changed "+n);
  for(const[n,row]of Object.entries(bindings.oldAcceptedFiles))assert(JSON.stringify(p.files[n])===JSON.stringify(row),"old file changed "+n);
  const deps=new Set();
  function visit(n){if(deps.has(n))return;const r=p.modules[n];assert(r,"missing dep "+n);deps.add(n);for(const d of r.imports)if(d.startsWith("P196."))visit(d);}
  for(const t of cfg.targets)for(const d of t.imports)if(d.startsWith("P196."))visit(d);
  assert(JSON.stringify([...deps].sort())===JSON.stringify(cfg.accepted_closure),"closure mismatch");
  return{config:cfg,gate,report,publisher,pins:p,new_public_rows:publicRows,unchanged,validate_plan:{only_change:"verified_dependency_count264 ->269",baseline:H(av),result:H(bv)},source_preparation:{
    schema:"p196-original-saved-six-block-cohort-source-preparation.v1",status:"SOURCE_BYTES_UNCHANGED_NATIVE_PENDING",
    cohort:cfg.id,parent_commit:bindings.parent,accepted_context:bindings.context,
    source_index:bindings.sourceIndex,target_order:order,targets:cfg.targets,
    accepted_import_count:deps.size,audit_count:cfg.audit_count,
    literal_data_regenerated:false,formatting_calls:0,query_calls:0,proof_calls:0,old_object_decodes:0,
    full_certificate_assembly_included:false,
    all_original_source_and_audit_bytes_preserved:true
  },controller_delta:{
    schema:"p196-original-saved-six-block-cohort-controller-delta.v1",status:"EXACT_FORWARD_AND_REVERSE_STATIC_ONLY",
    baseline_source_commit:bindings.baselineSource,baseline_package:oldCfg.package,new_package:cfg.package,
    files:[gate.delta,report.delta,publisher.delta],ten_proof_functions_unchanged:unchanged,
    validate_plan:{only_change:"verified_dependency_count264 ->269",baseline:H(av),result:H(bv)},
    limits_unchanged:bindings.limits,proof_calls:0,query_calls:0
  }};
}
