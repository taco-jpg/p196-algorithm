function reviewOriginRetry(I,H) {
  const C=[]; const add=(name,p)=>C.push({name,passed:p===true});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const P=x=>typeof x==="string"?JSON.parse(x):x;
  const pick=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const old=P(I.oldScope),scope=P(I.scope),oldC=P(I.oldContract),contract=P(I.contract),binding=P(I.binding);
  const frames=(name,before,after,fs)=>{
    let f=before;for(const x of fs){add(name+" forward occurrence "+x.id,(f.split(x.before).length-1)===x.count);f=f.split(x.before).join(x.after);}
    add(name+" complete forward",f===after);
    let r=after;for(const x of [...fs].reverse()){add(name+" reverse occurrence "+x.id,(r.split(x.after).length-1)===x.count);r=r.split(x.after).join(x.before);}
    add(name+" complete inverse",r===before);
  };
  add("baseline499 accepted source review",I.prior.checks_passed===499&&I.prior.checks_failed===0);
  add("baseline source identified",I.prior.reviewed_commit==="6f38b726cd8eaa09500261faf3c41c7da612aa6c");
  add("fresh source identified",binding.source_commit==="1c563ded8eb9dec4df7e18e48133a8aaad196852"&&contract.reviewed_commit===binding.source_commit);
  add("actual binding complete hash",eq(H(I.binding),pick(I.bindingPin)));
  add("actual controller complete hash",eq(H(I.controller),pick(binding.controller)));
  add("actual scope complete hash",eq(H(I.scope),pick(binding.source_scope)));
  add("actual contract complete hash",eq(H(I.contract),binding.current_control_contract_pin));
  frames("controller",I.oldController,I.controller,P(I.delta).frames);
  add("controller exactly two measured frames",P(I.delta).frames.length===2);
  const d=P(I.delta).frames[1];
  const oldPins=JSON.parse(d.before.slice("INPUT_PINS=".length)),newPins=JSON.parse(d.after.slice("INPUT_PINS=".length));
  const changed=Object.keys(newPins).filter(k=>!eq(oldPins[k],newPins[k])).sort();
  add("controller changed input metadata only three cache files",eq(changed,["GIT_ORIGIN_CACHE_MANIFEST.json","ORIGIN_CACHE_BINDING.json","git_origin_cache.py"]));
  add("current105 input pins exact",eq(newPins,binding.input_pins)&&Object.keys(newPins).length===105);
  frames("cache adapter",I.oldCache,I.cache,P(I.cacheDelta).frames.map(x=>({...x,id:"counts"})));
  add("cache exact measured hash",eq(H(I.cache),pick(contract.roles.origin_cache_adapter)));
  add("cache binding exact measured hash",eq(H(I.cacheBinding),pick(contract.roles.origin_cache_binding)));
  add("cache manifest exact documentary pin",eq(pick(P(I.cacheBinding).manifest_origin),pick(contract.roles.origin_cache_manifest)));
  add("cache count 843/229/70",binding.cache.address_count===843&&binding.cache.original_commit_count===229&&binding.cache.opaque_members===70);
  const roleChanged=Object.keys(contract.roles).filter(k=>!eq(contract.roles[k],oldC.roles[k])).sort();
  add("only four current role pins changed",eq(roleChanged,["controller","origin_cache_adapter","origin_cache_binding","origin_cache_manifest"]));
  add("all108 roles exact current binding",eq(contract.roles,binding.roles)&&Object.keys(contract.roles).length===108);
  for(const [key,pin]of Object.entries(contract.roles)){
    const leaf=binding.actual_role_leaves[key];
    add("actual bound role "+key,leaf&&leaf.sha===pin.git_blob&&leaf.size===pin.bytes&&leaf.type==="blob");
  }
  add("contract literals unchanged",eq(contract.required_literals,oldC.required_literals));
  add("contract count and stage semantics unchanged",[contract.new_module_count,contract.new_endpoint_count,contract.old_module_count,contract.new_native_stages].join("/")==="9/22/148/27");
  add("contract target descriptor exact",contract.target_descriptor_sha256==="90143ee371b0ee3139ce9f512fb277b1f4e33b5d4d361f1bf5a35233491bdd02");
  add("scope target count",scope.targets.length===9);
  add("other eight targets literal",eq(scope.targets.slice(1),old.targets.slice(1)));
  let first={...scope.targets[0],original_source_review:old.targets[0].original_source_review};
  add("first target only genuine documentary origin changed",eq(first,old.targets[0]));
  const back={...scope,targets:[first,...scope.targets.slice(1)],source_intake_final:old.source_intake_final,actual_data_snapshot:old.actual_data_snapshot,current_source_genuine_reports:old.current_source_genuine_reports};
  add("whole scope exactly four documentary fields",eq(back,old));
  add("other eight genuine identities literal",eq(scope.current_source_genuine_reports.slice(1),old.current_source_genuine_reports.slice(1)));
  const norm=P(I.normalized),oldNorm={...norm,source_origin:norm.source_origin_record,audit_origin:norm.audit_origin_record};
  delete oldNorm.source_origin_record;delete oldNorm.audit_origin_record;delete oldNorm.documentary_origin_normalization;
  add("sole normalized genuine whole hash exact",eq(H(I.normalized),pick(scope.current_source_genuine_reports[0])));
  add("normalization exactly reverses to entire original genuine",eq(H(JSON.stringify(oldNorm,null,2)+"\n"),pick(norm.documentary_origin_normalization.previous_genuine)));
  add("normalized source aliases strict scalar",norm.source_origin===norm.source_origin_commit&&norm.source_origin===scope.targets[0].source_origin_commit);
  add("normalized audit aliases strict scalar",norm.audit_origin===norm.audit_origin_commit&&norm.audit_origin===scope.targets[0].audit_origin_commit);
  let total=0;
  for(const t of scope.targets){const pair=I.targetBodies[t.module];for(const kind of ["source","audit"]){const s=pair[kind];total+=H(s).bytes;add("unchanged "+t.module+" "+kind,eq(H(s),{bytes:t[kind+"_bytes"],sha256:t[kind+"_sha256"],git_blob:t[kind+"_git_blob"]}));}}
  add("all nine source audit bytes202570",total===202570);
  add("all22 endpoints literal",scope.targets.reduce((n,t)=>n+t.endpoints.length,0)===22);
  add("all five activation fields unarmed",scope.status==="PREPARED"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
  add("workflow role literal",eq(contract.roles.workflow,oldC.roles.workflow));
  add("native stage role literal",eq(binding.strict_native_stage,P(I.oldBinding).strict_native_stage));
  add("source helper literal",eq(contract.roles.source_review_contract,oldC.roles.source_review_contract));
  add("full types literal",eq(contract.roles.full_type_inventory,oldC.roles.full_type_inventory));
  add("provider union literal",eq(contract.roles.complete_provider_union,oldC.roles.complete_provider_union));
  add("local contract actual result records9/22 with negative retained",binding.source_check_summary.literal_Python_contract_modules_passed===9&&binding.source_check_summary.literal_Python_contract_endpoints===22&&binding.source_check_summary.historical_negative_control_reproduced===true);
  return {checks:C,checks_passed:C.filter(x=>x.passed).length,checks_failed:C.filter(x=>!x.passed).length};
}
module.exports={reviewOriginRetry};
