
function checkRestoration(F,actual,H,B,program,baselineResultText,descriptors) {
 const checks=[];const ck=(name,ok)=>{checks.push({name,ok:!!ok});if(!ok)throw Error(name);};
 const oldInputs=pythonJSON(program.oldPrograms["prepare_next_history_gate.py"],"INPUT_PINS"),contract=JSON.parse(F["RESTORATION_CONTRACT.json"]),blocks=receiverBlocks(F["prepare_next_history_gate.py"]);
 const leaves=Object.fromEntries(actual["core-recursive"].tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 ck("restoration prepare complete literal",blocks.prepare===receiverBlocks(program.oldPrograms["prepare_next_history_gate.py"]).prepare&&same(H(blocks.prepare),contract.prepare_body));
 ck("all14 inherited restoration programs",Object.keys(contract.restorers).length===14);
 for(const [name,pin]of Object.entries(contract.restorers))ck("literal complete restorer "+name,same(H(F[name]),pin)&&same(pin,oldInputs[name]));
 ck("literal strict received validator",same(H(F["validate_received_originals.py"]),contract.validator)&&same(contract.validator,oldInputs["validate_received_originals.py"]));
 const grafts=JSON.parse(F["ORIGINAL_GIT_BINDINGS.json"]);
 ck("111 inherited graft authority literal",grafts.grafts.length===111&&same(H(F["ORIGINAL_GIT_BINDINGS.json"]),oldInputs["ORIGINAL_GIT_BINDINGS.json"]));
 for(const g of grafts.grafts){const leaf=leaves[g.path];ck("physical retained graft metadata "+g.path,leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===g.git_blob&&leaf.size===g.bytes);}
 const counts=[91,94,98,104,110,111,114,117,118,119,122,123,124],unions={};let previous=null;
 for(const n of counts){
  const name=n===91?"PROVIDER_UNION.json":"PROVIDER_UNION"+n+".json",u=JSON.parse(F[name]);unions[n]=u;
  ck("literal historical union "+n,same(H(F[name]),oldInputs[name])&&u.provider_count===n&&u.providers.length===n&&u.order.length===n&&new Set(u.order).size===n);
  ck("historical union complete order "+n,same(u.providers.map(p=>p.module),u.order)&&(n===91||u.source_object_files===2*n));
  if(previous){const map=Object.fromEntries(u.providers.map(p=>[p.module,p]));ck("historical union retains all prior rows "+n,previous.providers.every(p=>same(p,map[p.module])));if(n===104)ck("historical104 interleaving retained",!same(u.providers.slice(0,98),previous.providers));}
  previous=u;
 }
 ck("final124 exact import-only invariant",same(H(F["PROVIDER_UNION124.json"]),contract.provider_union)&&contract.provider_count===124&&contract.source_object_files===248&&contract.new_receiver_required===false&&contract.old_module_builds===0&&contract.old_module_replays===0);
 const baselineResult=JSON.parse(baselineResultText);
 ck("separately saved baseline execution supports inherited restoration",baselineResult.source_core===B.baseline&&baselineResult.transcript_valid===true&&baselineResult.checks_failed===0&&baselineResult.retained_provider_count===124&&same(baselineResult.provider_union_pin,H(F["PROVIDER_UNION124.json"]))&&baselineResult.accepted_module_count===1&&baselineResult.accepted_endpoint_count===4);
 const planNames=Object.keys(F).filter(n=>/^EXTRA.*PLAN\.json$/.test(n));
 ck("twelve complete inherited restoration plans",planNames.length===12);
 const cacheEntries=JSON.parse(F["GIT_ORIGIN_CACHE_MANIFEST.json"]).entries,entryMap=Object.fromEntries(cacheEntries.map(e=>[e.original_commit+":"+e.original_path,e]));
 const checkOrigin=(origin,label)=>{const e=entryMap[origin.commit+":"+origin.path];ck(label,e&&e.expected.bytes===origin.bytes&&e.expected.sha256===origin.sha256&&e.expected.git_blob_sha1===origin.git_blob);};
 for(const name of planNames){
  const p=JSON.parse(F[name]);
  ck("literal plan and caps "+name,same(H(F[name]),oldInputs[name])&&p.provider_count_after>p.provider_count_before&&p.source_object_files_before===2*p.provider_count_before&&p.source_object_files_after===2*p.provider_count_after&&p.source_object_files_added===2*(p.provider_count_after-p.provider_count_before));
  ck("plan original/proof operations closed "+name,p.original_endpoint_requests===0&&p.accepted_proof_replays===0&&p.native_processes===0&&p.canonical_keys_created===0);
  if(p.base_union_pin)ck("plan historical base pin "+name,unions[p.provider_count_before]&&H(F[p.provider_count_before===91?"PROVIDER_UNION.json":"PROVIDER_UNION"+p.provider_count_before+".json"]).sha256===p.base_union_pin.sha256);
  if(p.complete_union_pin)ck("plan result union pin "+name,H(F["PROVIDER_UNION"+p.provider_count_after+".json"]).sha256===p.complete_union_pin.sha256);
  if(p.validator_pin)ck("plan literal validator pin "+name,H(F["validate_received_originals.py"]).sha256===p.validator_pin.sha256);
  for(const g of p.groups||[]){
   ck("group full case pin "+g.case_id,same(H(F[g.case_file]),g.case_pin));
   const c=JSON.parse(F[g.case_file]),d=JSON.parse(descriptors[g.descriptor_origin.commit+":"+g.descriptor_origin.path].content);
   ck("whole received descriptor CASE binding "+g.case_id,d.status==="VERIFIED"&&same(d.case_origin,g.case_origin)&&same(d.expected_old_objects,c.expected_old_objects)&&d.historical_context_provider_count===c.original_old_module_count&&d.dependency_context_sha256===c.dependency_context_sha256&&d.selected_member_count===c.selected_member_count);
   ck("whole received descriptor original authority "+g.case_id,same(d.original,c.original)&&same(d.original_partition,c.original_partition)&&d.accepted_records.length===c.providers.length&&d.accepted_records.every(r=>same(r,c.providers.find(p=>p.module===r.module)?.accepted_record)&&c.original_accepted_records.some(o=>same(o,r)))&&d.original_stage_receipts===3*c.providers.length);
   for(const cp of c.providers)ck("descriptor source/object provider "+g.case_id+"/"+cp.module,["source","object"].every(role=>["bytes","sha256"].every(k=>d.providers[cp.module][role][k]===cp[role][k]))&&same(d.providers[cp.module].imports,cp.imports));

   ck("group original historical context "+g.case_id,c.original_old_module_count===g.historical_context_provider_count&&Object.keys(c.expected_old_objects).length===g.historical_context_provider_count&&c.selected_member_count===g.selected_member_count&&same(c.original_partition,g.original_partition)&&same(c.original,g.original));
   checkOrigin(g.descriptor_origin,"group exact descriptor mapping "+g.case_id);
   ck("group exact local CASE authority "+g.case_id,same(Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,g.case_origin[k]])),g.case_pin));
   ck("group complete-context digest authority "+g.case_id,d.carrier.members.dependency_context.sha256===c.dependency_context_sha256&&d.carrier.members.dependency_context.original_member===c.shared_member_paths.dependency_context);
   ck("group exact selected carrier members "+g.case_id,Object.keys(d.carrier.members).length===c.selected_member_count&&c.selected_member_count===3+7*c.providers.length);
   for(const [role,origin]of Object.entries(d.carrier.members))checkOrigin(origin,"carrier member metadata "+g.case_id+"/"+role);
   for(const provider of c.providers){
    const records=provider.saved_stage_records,accepted=provider.accepted_record;
    ck("three retained original receipts "+g.case_id+"/"+provider.module,(records.length===0||(records.length===3&&same(records.map(s=>s.kind),["compile","replay","audit"])&&records.every(s=>s.status==="PASS"&&s.returncode===0&&s.module===provider.module&&s.dependency_context_sha256===c.dependency_context_sha256)))&&accepted.stage_receipts.length===3&&["compile","replay","audit"].every((kind,i)=>d.carrier.members[provider.module+"/"+kind+"_receipt"].sha256===accepted.stage_receipts[i].sha256&&d.carrier.members[provider.module+"/"+kind+"_receipt"].original_member===provider.member_paths[kind+"_receipt"]));
    const row=unions[p.provider_count_after].providers.find(x=>x.module===provider.module);
    ck("group original source/object authority "+g.case_id+"/"+provider.module,row.source.sha256===provider.source.sha256&&row.source.bytes===provider.source.bytes&&row.object.sha256===provider.object.sha256&&row.object.bytes===provider.object.bytes);
    for(const [dep,dp]of Object.entries(provider.direct_dependency_pins))ck("retained direct object pin "+g.case_id+"/"+provider.module+"/"+dep,same(dp.object,c.expected_old_objects[dep])||c.providers.some(v=>v.module===dep&&same(dp.object,v.object)));
   }
  }
 }
 ck("historical aggregate cap names preserved",JSON.parse(F["EXTRA_PROVIDER_RESTORATION_PLAN.json"]).limits.max_selected_total_bytes===8388608&&JSON.parse(F["EXTRA_EXISTING_HISTORY3_PLAN.json"]).limits.max_total_selected_bytes===8388608);
 ck("preappend123 remains246 and final124 remains248",blocks.prepare.includes('restoration123={"status":"VERIFIED","provider_count":123,"source_object_files":246,')&&blocks.prepare.includes('assert len(old)==124 and len(old)*2==248')&&F["restore_received_task32.py"].includes('base_result["source_object_files"] == 246'));
 const execute=methods(blocks.NativeGate).execute;
 ck("only three selected modules compiled replayed audited",execute.includes('for index,target in enumerate(self.scope["targets"],1):')&&execute.includes('len(self.receipts)==9 and len(self.accepted)==3')&&execute.includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9'));
 ck("full fourteen-endpoint and retained248 output contract",execute.includes('"endpoint_count":14,"explicit_imported_types":14')&&execute.includes('"old_source_object_files_unchanged":248,"old_module_builds":0,"old_module_replays":0'));
 ck("same-object strict5290 stage literal",H(methods(blocks.NativeGate).stage).bytes===5290&&H(methods(blocks.NativeGate).stage).sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
 return {schema:"p196-v1-independent-next3-restoration-protocol-checks-v1",checks_passed:checks.length,checks_failed:0,checks,qualification:"Static ordinary-data and literal-program review only. The saved successful baseline result is reused without reading or parsing its original transcript. No original receipt, object, archive, proof or native process is executed."};
}
