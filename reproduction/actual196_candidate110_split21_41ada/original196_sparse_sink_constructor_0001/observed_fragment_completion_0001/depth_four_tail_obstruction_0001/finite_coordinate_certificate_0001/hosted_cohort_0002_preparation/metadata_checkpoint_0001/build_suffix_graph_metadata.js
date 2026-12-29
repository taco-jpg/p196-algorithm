function buildSuffixGraphMetadata(donor,cfg,programPins,binding,describe){
  const clone=x=>JSON.parse(JSON.stringify(x)), enc=x=>JSON.stringify(x,null,2)+"\n";
  const replacements=binding.scope_replacements;
  const norm=x=>{
    if(typeof x==="string"){for(const [a,b] of replacements)x=x.split(a).join(b);return x;}
    if(Array.isArray(x))return x.map(norm);
    if(x&&typeof x==="object"){const y={};for(const [k,v]of Object.entries(x))y[k]=norm(v);return y;}
    return x;
  };
  const finite={bytes:11894,sha256:"4bbb20f9c3253c4c9dd69b456dc855b88834812e497d486ac57095a336563f3d",git_blob:"af0a855745073ebf62187043778818c3ae3f176d"};
  const oldFinite=donor["stage_manifest.json"].stages[2].source;
  const patchFinite=x=>{
    if(Array.isArray(x))return x.map(patchFinite);
    if(x&&typeof x==="object"){
      const y={};for(const [k,v]of Object.entries(x))y[k]=patchFinite(v);
      if(x.sha256===oldFinite.sha256&&x.bytes===oldFinite.bytes){y.bytes=finite.bytes;y.sha256=finite.sha256;if("git_blob"in y)y.git_blob=finite.git_blob;}
      return y;
    }return x;
  };
  const fstage=donor["stage_manifest.json"].stages[1], filter=fstage.module;
  const filterObject=binding.filter?clone(binding.filter.object):null;
  const filterAuthority=binding.filter?{path:"reference/Root_prefix01_02_FULL.json",...binding.filter.record}:null;
  const external=norm(donor["external_inputs.json"]);
  const filterRow={
    module:filter,declared_direct_imports:clone(fstage.all_direct_imports),
    status:binding.filter?"GENUINE_ROOT_FULL_ACCEPTED_CURRENT_SOURCE_OBJECT_PAIR":"PENDING_GENUINE_FILTER_ROOT_FULL",
    source:clone(fstage.source),object:filterObject,authority_kind:binding.filter?"ROOT_FULL":"PENDING_ROOT_FULL",
    acceptance_record:filterAuthority,
    acceptance_selectors:binding.filter?clone(binding.filter.selectors):[],
    source_binding:{bytes_pointer:"/modules/1/source/bytes",sha256_pointer:"/modules/1/source/sha256"},
    object_binding:{bytes_pointer:"/modules/1/object/bytes",sha256_pointer:"/modules/1/object/sha256"},
    FULL_acceptance_assertion:{pointer:"/FULL_evidence_accepted",equals:true},
    source_payload:{kind:"git_blob",repository:cfg.repository,blob:fstage.source.git_blob,bytes:fstage.source.bytes,sha256:fstage.source.sha256,authority_commit:binding.filter?.commit||null},
    object_payload:binding.filter?{kind:"git_blob",repository:cfg.repository,blob:filterObject.git_blob,bytes:filterObject.bytes,sha256:filterObject.sha256,authority_commit:binding.filter.commit}:null,
    source_API_or_proof_checks_replayed:0
  };
  external.modules.push(filterRow);external.external_count=26;external.accepted_evidence_modules=binding.filter?26:25;
  external.pending=binding.filter?[]:[filter];external.status=binding.filter?"BOUND_EXACT_EXTERNAL_ROOT_ACCEPTED_INPUTS":"PENDING_FILTER_ROOT_FULL";
  external.current_dependency_overrides.push({module:filter,Root_FULL_commit:binding.filter?.commit||null,source:clone(fstage.source),object:filterObject});
  const externalNames=external.modules.map(x=>x.module), exBy=new Map(external.modules.map(x=>[x.module,x]));
  const stageMeta=norm(donor["stage_manifest.json"]);
  stageMeta.stage_count=9;stageMeta.external_modules=externalNames;stageMeta.project_union=35;delete stageMeta.factor_target_closure;
  stageMeta.stages=donor["stage_manifest.json"].stages.slice(2).map((old,i)=>{
    const s=patchFinite(norm(old)),n=i+1,dd=String(n).padStart(2,"0");
    s.cohort=2;s.ordinal=n;s.cohort_id=cfg.scope;s.source_API_accepted=i===0?!!binding.finite:true;
    s.external_imports=s.project_import_closure.filter(x=>exBy.has(x));
    s.same_cohort_imports=s.project_import_closure.filter(x=>!exBy.has(x));
    s.fresh_audit_template.path="queries/cohort_02/stage_"+dd+".lean";
    const rel=s.module.replaceAll(".","/"),vr=cfg.work+"/stage_work/"+dd+"/lean",cr=cfg.work+"/custody/stages/"+dd;
    s.source_verification_path=vr+"/"+rel+".lean";s.object_verification_path=vr+"/"+rel+".olean";s.custody_root=cr;
    s.import_overlay.ordinal=n;s.import_overlay.copy_receipt=cr+"/import_overlay.json";
    return s;
  });
  const targetBy=new Map(stageMeta.stages.map(x=>[x.module,x]));
  const overlay=norm(donor["import_overlay_contract.json"]);
  overlay.stage_count=9;overlay.accepted_external_modules=binding.filter?26:25;
  overlay.source_program=clone(programPins["programs/run_cohort.py"]);overlay.process_program=clone(programPins["programs/process_once.py"]);
  overlay.ordered_stages=stageMeta.stages.map((s,i)=>{
    const old=donor["import_overlay_contract.json"].ordered_stages[i+2],r=patchFinite(norm(old)),vr=s.source_verification_path.slice(0,-(s.module.replaceAll(".","/")+".lean").length-1);
    r.ordinal=s.ordinal;r.verification_root=vr;r.source=clone(s.source);r.target_source_path=s.source_verification_path;r.target_object_path=s.object_verification_path;r.project_search_roots=[vr];r.copy_receipt=s.import_overlay.copy_receipt;
    r.rows=s.project_import_closure.map(module=>{
      const prior=old.rows.find(x=>x.module===module);if(!prior)throw Error("Missing donor overlay module");
      const z=patchFinite(norm(prior)),local=targetBy.get(module),ext=exBy.get(module);
      if(ext){z.source=clone(ext.source);z.object=ext.object?clone(ext.object):null;z.origin_kind=binding.filter||module!==filter?"PRIOR_GENUINE_EXTERNAL_ACCEPTANCE":"PENDING_GENUINE_EXTERNAL_ACCEPTANCE";z.accepted_external_authority=ext.acceptance_record?{kind:ext.authority_kind,record:clone(ext.acceptance_record)}:null;z.local_stage=null;z.local_object_binding=null;}
      else {if(!local||local.ordinal>=s.ordinal)throw Error("Forward or missing local import");z.source=clone(local.source);z.object=null;z.origin_kind="LOCAL_STAGE_VALIDATED_PENDING_INDEPENDENT_ACCEPTANCE";z.accepted_external_authority=null;z.local_stage=local.ordinal;}
      const rel=module.replaceAll(".","/");z.overlay_source=vr+"/"+rel+".lean";z.overlay_object=vr+"/"+rel+".olean";return z;
    });
    r.project_compile_path_count=2*(26+i)+2*s.project_import_count+2;r.project_official_path_count=r.project_compile_path_count+2;
    return r;
  });
  overlay.per_stage_overlay_paths=overlay.ordered_stages.map(x=>x.path_count);
  overlay.snapshot_accounting.external_pair_bytes_per_stage=stageMeta.stages.map(s=>s.external_imports.reduce((n,m)=>n+exBy.get(m).source.bytes+(exBy.get(m).object?.bytes||0),0));
  if(!binding.filter)overlay.snapshot_accounting.external_pair_bytes_per_stage=null;
  overlay.snapshot_accounting.source_bytes_per_overlay=overlay.ordered_stages.map(s=>s.rows.reduce((n,r)=>n+r.source.bytes,0));
  const op=describe(enc(overlay)),physical=norm(donor["physical_protection_maps.json"]);
  physical.stages=stageMeta.stages.map((s,i)=>{
    const p=norm(donor["physical_protection_maps.json"].stages[i+2]),o=overlay.ordered_stages[i],before=stageMeta.stages.slice(0,i).map(x=>x.module);
    p.cohort=2;p.ordinal=i+1;p.module=s.module;p.immutable_external_modules=clone(externalNames);p.immutable_earlier_local_modules=before;
    const origin=[...externalNames,...before].flatMap(m=>[".lean",".olean"].map(ext=>cfg.base+"/"+m.replaceAll(".","/")+ext));
    const overlayPaths=o.rows.flatMap(r=>[r.overlay_source,r.overlay_object]);
    p.project_paths_before_compile=[...origin,...overlayPaths,s.source_verification_path,s.custody_root+"/source.lean"];
    p.project_paths_before_official=[...p.project_paths_before_compile,s.object_verification_path,s.custody_root+"/object.olean"];
    p.project_compile_path_count=p.project_paths_before_compile.length;p.project_official_path_count=p.project_paths_before_official.length;
    p.immutable_stage_import_overlay_paths=overlayPaths;p.overlay_receipt=s.import_overlay.copy_receipt;p.import_overlay_contract=op;
    if(new Set(p.project_paths_before_official).size!==p.project_paths_before_official.length)throw Error("Duplicate physical protection path");
    return p;
  });
  const sourceAuthority=norm(donor["source_authority_contract.json"]);
  sourceAuthority.status=binding.finite?"BOUND_TWO_CURRENT_SOURCE_API_GROUPS":"PENDING_REPAIRED_FINITE_SOURCE_API";
  sourceAuthority.source_modules=9;sourceAuthority.pending=binding.finite?[]:[stageMeta.stages[0].module];sourceAuthority.ordered_targets=stageMeta.stages.map(x=>x.module);
  const fg=clone(sourceAuthority.groups[2]);fg.source_commit="aa0f1c21e097f270b994b7e6ef8be392d096cd05";fg.modules=patchFinite(fg.modules);
  fg.peer=binding.finite?clone(binding.finite.peer):null;fg.Root=binding.finite?clone(binding.finite.Root):null;
  sourceAuthority.groups=[fg,sourceAuthority.groups[3]];
  return{external_inputs:external,stage_manifest:stageMeta,import_overlay_contract:overlay,physical_protection_maps:physical,source_authority_contract:sourceAuthority};
}
