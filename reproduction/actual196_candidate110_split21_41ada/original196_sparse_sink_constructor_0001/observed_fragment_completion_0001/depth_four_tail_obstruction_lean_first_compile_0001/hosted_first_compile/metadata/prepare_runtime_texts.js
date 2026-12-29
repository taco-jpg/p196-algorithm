function buildDepthFourTailRuntimeMetadata(donorTexts, cfg, describe) {
  const clone=x=>JSON.parse(JSON.stringify(x)), json=x=>JSON.stringify(x,null,2)+"\n";
  const old=JSON.parse(donorTexts["metadata/preparation_config.json"]), oldPlan=JSON.parse(donorTexts["plan.json"]);
  if(!cfg.Root_source_authority||!cfg.independent_source_authority)throw Error("Genuine source authorities remain pending");
  const words=[
    [old.package,cfg.package],
    ["sparse_repair_alias_separation_lean_first_compile_0001","depth_four_tail_obstruction_lean_first_compile_0001"],
    ["original196_sparse_repair_alias_separation_0001","original196_depth_four_tail_obstruction_0001"],
    ["original196-sparse-repair-alias-separation-0001","original196-depth-four-tail-obstruction-0001"],
    ["compile-original196-sparse-repair-alias-separation","compile-original196-depth-four-tail-obstruction"],
    ["original196_sparse_repair_alias_separation0001","original196_depth_four_tail_obstruction0001"],
    ["ORIGINAL196_SPARSE_REPAIR_ALIAS_SEPARATION0001","ORIGINAL196_DEPTH_FOUR_TAIL_OBSTRUCTION0001"],
    ["ORIGINAL196_SPARSE_REPAIR_ALIAS_SEPARATION","ORIGINAL196_DEPTH_FOUR_TAIL_OBSTRUCTION"],
    ["finalizeOriginal196SparseRepairAliasSeparationFirstCompile","finalizeOriginal196DepthFourTailObstructionFirstCompile"],
    ["Original196SparseRepairAliasSeparation0001","Original196DepthFourTailObstruction0001"],
    [old.proof_scope,cfg.proof_scope],
    [old.source_commit,cfg.source_commit],
    [old.Root_source_authority.commit,cfg.Root_source_authority.commit],
    [old.Root_source_authority.tree,cfg.Root_source_authority.tree],
    [old.independent_source_authority.commit,cfg.independent_source_authority.commit],
    [old.independent_source_authority.tree,cfg.independent_source_authority.tree]
  ];
  const pins=new Map(),texts={},programRecords=[],controlRecords=[];
  function pinMap(before,after){pins.set(before.sha256,{before,after});}
  pinMap(old.source,cfg.source);
  pinMap(old.Root_source_authority,cfg.Root_source_authority);
  pinMap(old.independent_source_authority,cfg.independent_source_authority);
  function string(s){for(const[a,b]of words)if(a!==b)s=s.split(a).join(b);for(const{before,after}of pins.values()){s=s.split(before.sha256).join(after.sha256);s=s.split(before.git_blob).join(after.git_blob);}return s;}
  function tx(x,key=""){
    if(Array.isArray(x)){
      if(JSON.stringify(x)===JSON.stringify(old.ordered_endpoints))return clone(cfg.ordered_endpoints);
      if(x.length===old.ordered_endpoints.length&&x.every((v,i)=>v&&v.qualified_name===old.ordered_endpoints[i]))
        return cfg.ordered_endpoints.map((name,i)=>({...clone(x[0]),index:i,qualified_name:name}));
      return x.map(v=>tx(v));
    }
    if(x&&typeof x==="object"){
      if(x.commit===old.Root_source_authority.commit&&x.schema===old.Root_source_authority.schema&&x.selectors)return clone(cfg.Root_source_authority);
      if(x.commit===old.independent_source_authority.commit&&x.schema===old.independent_source_authority.schema&&x.selectors)return clone(cfg.independent_source_authority);
      const y={};const mapped=typeof x.sha256==="string"?pins.get(x.sha256):null;
      for(const[k,v]of Object.entries(x)){
        const nk=string(k);
        if(mapped&&["bytes","sha256","git_blob"].includes(k)&&Object.prototype.hasOwnProperty.call(mapped.after,k))y[nk]=mapped.after[k];
        else y[nk]=tx(v,k);
      }
      return y;
    }
    if(typeof x==="string"){if(x===old.namespace)return cfg.namespace;return string(x);}
    if(typeof x==="number"&&x===old.source.bytes&&["source_bytes","source_byte_cap","target_source_bytes"].includes(key))return cfg.source.bytes;
    if(typeof x==="number"&&x===old.ordered_endpoints.length&&["endpoint_count","required_endpoint_count","expected_endpoint_count"].includes(key))return cfg.ordered_endpoints.length;
    return x;
  }
  function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function diff(a,b,p=""){
    if(equal(a,b))return[];
    if(a&&b&&!Array.isArray(a)&&!Array.isArray(b)&&typeof a==="object"&&typeof b==="object"&&equal(Object.keys(a),Object.keys(b)))
      return Object.keys(a).flatMap(k=>diff(a[k],b[k],p+"/"+k.replaceAll("~","~0").replaceAll("/","~1")));
    return [{pointer:p,before:a,after:b,before_exists:true,after_exists:true}];
  }
  function program(path){
    const before=donorTexts[path];if(typeof before!=="string")throw Error("Missing donor "+path);
    let raw=before;const operations=[];
    function edit(label,a,b,required=false){
      const count=raw.split(a).length-1;if(!count){if(required)throw Error("Missing literal "+path+" / "+label);return;}
      const offsets=[];let at=0;while((at=raw.indexOf(a,at))!==-1){offsets.push(at);at+=a.length;}
      const rec={label,before:a,after:b,occurrences:count,before_offsets_utf16:offsets,after_offsets_utf16:offsets.map((p,i)=>p+i*(b.length-a.length)),before_pin:describe(raw)};
      raw=raw.split(a).join(b);rec.after_pin=describe(raw);operations.push(rec);
    }
    if(path==="AxiomAudit.lean.template"){
      edit("exact_six_endpoint_audit_template",raw,"import "+cfg.module+"\n\n"+cfg.ordered_endpoints.map(e=>"#print axioms "+e).join("\n")+"\n",true);
    }else{
      edit("exact_six_qualified_endpoint_literals",JSON.stringify(old.ordered_endpoints),JSON.stringify(cfg.ordered_endpoints));
      for(const[a,b]of words)if(a!==b)edit("current_scope_identity",a,b);
      for(const{before:b,after:a}of pins.values()){
        if(b.sha256!==a.sha256)edit("current_dependency_SHA256",b.sha256,a.sha256);
        if(b.git_blob!==a.git_blob)edit("current_dependency_Git",b.git_blob,a.git_blob);
      }
      edit("exact_target_source_byte_count",String(old.source.bytes),String(cfg.source.bytes));
      if(path==="official/replay_owned_module.py")
        edit("explicit_common_namespace_name_assembly","names=['Agent104.DFASafety.'+space+'.'+e for e in eps]","names=[space+'.'+e for e in eps]",true);
      if(path==="official/run_same_object.py"){
        edit("six_endpoint_plan_guard",'plan["endpoint_count"] == 2','plan["endpoint_count"] == 6 and plan["namespace"] == "Agent104.DFASafety"',true);
        edit("six_endpoint_exact_audit_count","len(names) == 2","len(names) == 6",true);
        edit("common_namespace_in_official_helper",'helper.TARGETS = {NAME: ("Original196DepthFourTailObstruction0001",','helper.TARGETS = {NAME: ("Agent104.DFASafety",',true);
        edit("strip_only_common_endpoint_prefix",'n.removeprefix("Agent104.DFASafety.Original196DepthFourTailObstruction0001.")','n.removeprefix("Agent104.DFASafety.")',true);
      }
      if(path==="require_dependency_FULL.py"){
        edit("exact_Root_source_namespace_prefix",'    for name, value in expected.items():','    need(pointer(record, "/endpoint_namespace_prefix") == "Agent104.DFASafety", "Exact current common endpoint namespace prefix")\n    for name, value in expected.items():',true);
      }
      if(path==="metadata/finalize_candidate.js"){
        const sourceLiteral="  const SOURCE = "+JSON.stringify(cfg.source)+";";
        const manifestSource={commit:cfg.source_commit,module:cfg.module,...cfg.source};
        edit("separate_exact_five_field_manifest_locator",sourceLiteral,sourceLiteral+"\n  const MANIFEST_SOURCE = "+JSON.stringify(manifestSource)+";",true);
        edit("strict_five_field_manifest_source_guard","same(manifest.source,SOURCE)","same(manifest.source,MANIFEST_SOURCE)",true);
        edit("six_endpoint_finalizer_plan_guard","plan.endpoint_count===2","plan.endpoint_count===6 && plan.namespace===\"Agent104.DFASafety\"",true);
        edit("six_endpoint_finalizer_shared_guard","plan.review_contracts.required_shared_values.endpoint_count===2","plan.review_contracts.required_shared_values.endpoint_count===6",true);
        edit("six_endpoint_guard_description","Exact two-endpoint and audit contract","Exact six-endpoint, common-prefix and audit contract",true);
      }
    }
    let inverse=raw;
    for(const op of [...operations].reverse()){
      for(const offset of [...op.after_offsets_utf16].reverse()){
        if(inverse.slice(offset,offset+op.after.length)!==op.after)throw Error("Exact inverse span "+path+"/"+op.label);
        inverse=inverse.slice(0,offset)+op.before+inverse.slice(offset+op.after.length);
      }
    }
    if(inverse!==before)throw Error("Program inverse "+path);
    texts[path]=raw;pinMap(describe(before),describe(raw));
    programRecords.push({path,donor_commit:cfg.donor_commit,before:describe(before),current:describe(raw),changed:before!==raw,operations,exact_forward:true,exact_inverse:true,contains_pending_binding_tokens:raw.includes("__SOURCE_API_PENDING__")});
  }
  const namespaceContract={common_prefix:"Agent104.DFASafety",namespace_is_module_basename:false,author_source_API_namespace_fields:["universal_namespace","tail_namespace","composition_namespace"],Root_namespace_prefix_selector:"/endpoint_namespace_prefix",Root_namespace_prefix_value:"Agent104.DFASafety",endpoint_owner_namespaces:cfg.owner_namespaces,ordered_qualified_endpoints:cfg.ordered_endpoints,endpoint_count:6,helper_name_rule:"space + '.' + endpoint_suffix, with explicit space Agent104.DFASafety",suffix_rule:"Remove only the exact Agent104.DFASafety. prefix from the already bound six full names",complete_fresh_ordered_audit_required:true};
  function control(path){
    const before=donorTexts[path];if(typeof before!=="string")throw Error("Missing control "+path);
    let value=tx(JSON.parse(before));
    if(path==="endpoint_plan.json"){value.namespace_contract=clone(namespaceContract);value.proof_scope=cfg.proof_scope;}
    if(path==="source_only_boundary.json"){
      value.mathematical_claim="Every successful original196 Sink certificate separates one of two exact length-five alias pairs. The combined legal-word tail composition rules out successful certificates only under explicit depth-four absorption/rank, reconstruction and filter-equality premises. No concrete graph, factorization, filter table or positive certificate is certified.";
      value.namespace_contract=clone(namespaceContract);
    }
    if(path==="metadata/finalization_API.json"){
      value.endpoint_contract_change="2_TO_6_ACROSS_THREE_NAMESPACES";
      value.namespace_contract=clone(namespaceContract);
      value.manifest_source_exact_fields=["commit","module","bytes","sha256","git_blob"];
      value.plan_source_exact_fields=["bytes","sha256","git_blob"];
      value.manifest_source_guard_corrected_before_first_invocation=true;
      value.metadata_finalizer_invocations=0;
    }
    if(path==="plan.json"){
      value.proof_scope=cfg.proof_scope;value.namespace_contract=clone(namespaceContract);
      Object.assign(value.review_contracts.required_shared_values,{endpoint_namespace_prefix:cfg.namespace,endpoint_namespace_count:cfg.owner_namespaces.length,endpoint_namespaces:clone(cfg.owner_namespaces)});
      value.accepted_immediate_donor=clone(cfg.adopted_donor);
    }
    if(path==="materialization_contract.json"){
      Object.assign(value.required_genuine_reviews.required_shared_values,{endpoint_namespace_prefix:cfg.namespace,endpoint_namespace_count:cfg.owner_namespaces.length,endpoint_namespaces:clone(cfg.owner_namespaces)});
      value.metadata_finalizer.expected_source_locator_fields=["commit","module","bytes","sha256","git_blob"];
      value.metadata_finalizer.endpoint_count=6;
    }
    const raw=json(value),ops=diff(JSON.parse(before),value);
    texts[path]=raw;pinMap(describe(before),describe(raw));
    controlRecords.push({path,donor_commit:cfg.donor_commit,before:describe(before),current:describe(raw),changed:before!==raw,operations:ops,forward_exact:true,inverse_exact:true});
  }
  const programPaths=JSON.parse(donorTexts["metadata/program_source_derivations.json"]).records.map(r=>r.path);
  const order=JSON.parse(donorTexts["metadata/dependency_binding_order.json"]).ordered_paths;
  for(const p of programPaths.filter(p=>!order.includes(p)))program(p);
  for(const p of order){if(programPaths.includes(p))program(p);else control(p);}
  return {texts,programRecords,controlRecords,namespaceContract,dependencyOrder:order,config:cfg};
}
