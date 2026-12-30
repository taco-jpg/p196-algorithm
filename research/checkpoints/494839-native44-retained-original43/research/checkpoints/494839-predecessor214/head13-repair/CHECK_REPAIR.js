function compareHead13Native33Repair(load,H) {
  const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
  const same=(a,b)=>stable(a)===stable(b),rows=[],check=(name,ok,detail)=>rows.push({name,pass:Boolean(ok),...(detail===undefined?{}:{detail})});
  const manifest=load("head13/restoration").value,baseline=load("head13/core1_restoration").value;
  const prior=load("head13/metadata/RECENT_NATIVE33_RESTORATION.json").value;
  const api=load("head13/metadata/RECENT_ORIGINALS_API.json").value;
  const forwardAPI=load("head13/forward_api").value,binding=load("head13/metadata/FORWARD_PROVENANCE_BINDING.json").value;
  const all=[...manifest.original_objects,...manifest.foundation_bundle.selected],old=[...baseline.original_objects,...baseline.foundation_bundle.selected];
  const historical=[...prior.original_objects,...prior.foundation_bundle.selected];
  const curr=new Map(all.map(x=>[x.module,x])),base=new Map(old.map(x=>[x.module,x])),prev=new Map(historical.map(x=>[x.module,x]));
  const added=["P196.W20ScalarT240.ActualPrefixGuardedForward","P196.W20ScalarT240.PrefixTreeMembership"],fwd="P196.W20ScalarT240.ActualPrefixForward";
  const recent=new Map(api.original_objects.map(x=>[x.module,x]));
  check("current full57 unique",all.length===57&&curr.size===57);
  check("complete historical153 unique",historical.length===153&&prev.size===153);
  check("baseline55 unique",old.length===55&&base.size===55);
  check("exact new legacy names",same([...curr.keys()].filter(m=>!base.has(m)).sort(),[...added].sort()));
  check("only Forward current baseline row changed",same([...curr.keys()].filter(m=>base.has(m)&&!same(curr.get(m),base.get(m))),[fwd]));
  for(const [module,row]of curr){
    if(recent.has(module))check("selected Native33 whole current row "+module,same(row,recent.get(module))&&same(row,base.get(module)));
    else if(added.includes(module))check("added legacy whole prior153 row "+module,same(row,prev.get(module)));
    else if(module===fwd)check("official Forward full approved row",same(row,forwardAPI.original_objects[0])&&same(row,binding.current_official_original_row));
    else check("retained complete prior row "+module,same(row,prev.get(module))&&same(row,base.get(module)));
  }
  check("historical Forward whole row preserved",same(base.get(fwd),prev.get(fwd))&&same(base.get(fwd),forwardAPI.historical_original_row)&&same(base.get(fwd),binding.historical_original_row));
  check("Forward exact source identity",same(curr.get(fwd).source,base.get(fwd).source));
  check("Forward exact raw identity",same(curr.get(fwd).object,base.get(fwd).object));
  check("official Forward qualification remains current",curr.get(fwd).qualification==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS");
  check("GuardedForward qualification remains current",curr.get(added[0]).qualification==="QUALIFIED_LOCAL_PASS");
  check("Membership qualification remains current",curr.get(added[1]).qualification==="QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING");
  const projectedOther=manifest.original_objects.filter(r=>!added.includes(r.module)).map(r=>r.module===fwd?base.get(fwd):r);
  const projected=[...projectedOther,...manifest.foundation_bundle.selected],pm=new Map(projected.map(r=>[r.module,r]));
  check("projected authentication-only view55",projectedOther.length===5&&projected.length===55&&pm.size===55);
  check("projected foundation unchanged",same(manifest.foundation_bundle,baseline.foundation_bundle));
  for(const [module,row]of pm)check("projected full baseline row "+module,same(row,base.get(module)));
  const projectedPrior=projected.filter(r=>!recent.has(r.module));
  check("unchanged exact53 prior predicate",projectedPrior.length===53&&projectedPrior.every(r=>same(r,prev.get(r.module))));
  check("all57 current originals accounted",new Set([...pm.keys(),...added]).size===57&&[...curr.keys()].every(m=>pm.has(m)||added.includes(m)));
  const source=load("head13/controller_compat").raw,oldSource=load("head13/controller").raw,inv=load("head13/controller_compat_inverse").value,desc=load("head13/controller_compat_api").value;
  let forward=oldSource,back=source;for(const op of inv.operations)forward=forward.replace(op.before,op.after);for(const op of [...inv.operations].reverse())back=back.replace(op.after,op.before);
  check("exact two-region forward",inv.operations.length===2&&forward===source);
  check("exact two-region inverse",back===oldSource);
  check("complete source pin",same(H.pin(source),load("head13/controller_compat").pin));
  check("39 unchanged prior full blocks",desc.unchanged_complete_blocks.length===39&&desc.changed_complete_blocks.join()==="main");
  const bm=new Map(desc.before_blocks.map(b=>[b.name,b.complete_text])),am=new Map(desc.after_blocks.map(b=>[b.name,b.complete_text]));
  for(const name of desc.unchanged_complete_blocks)check("unchanged complete body "+name,bm.get(name)===am.get(name));
  check("old Native33 inner55/53 contract exact",am.get("authenticate_native33_originals")===bm.get("authenticate_native33_originals")&&am.get("authenticate_native33_originals").includes("len(current_objects) == 55 and len(selected_prior) == 53"));
  check("old recent wrapper exact",am.get("authenticate_recent_originals")===bm.get("authenticate_recent_originals"));
  check("official Forward authenticator exact",am.get("authenticate_forward_official_originals")===bm.get("authenticate_forward_official_originals"));
  const main=am.get("main"),helper=am.get("authenticate_head13_native33_originals");
  check("sole main call-name correction",bm.get("main").replace(inv.operations[1].before,inv.operations[1].after)===main);
  check("correct wrapper is sole main caller",main.split("authenticate_head13_native33_originals(").length===2);
  check("separate official auth still before any foundation restoration",main.indexOf('result["authenticated_forward_official_originals"] =')<main.indexOf('result["foundation"] = restore_foundation('));
  check("full current manifest still drives restore",main.includes('for original_module in manifest["original_order"]:')&&main.includes('original_rows = {row["module"]: row for row in manifest["original_objects"]}'));
  check("mandatory decode and copy retained",main.includes('original = decode_object(row["transport"], data, row["module"], row["object"], row["source"])')&&main.includes('copy_original(original, old_library / module_file(row["module"], ".olean"), row["object"])'));
  check("new helper preserves full current partition",helper.includes('len(current_list) == len(current) == 57')&&helper.includes('len(prior_list) == len(prior) == 153'));
  check("both added rows compared whole to prior",helper.includes('all(prior.get(module) == current[module] for module in added)'));
  check("historical replacement bound to same source and raw",helper.includes('current[module]["source"] == HISTORICAL_FORWARD_ROW["source"]')&&helper.includes('current[module]["object"] == HISTORICAL_FORWARD_ROW["object"]'));
  check("projection uses shallow copy and separate list",helper.includes('projected = dict(manifest)')&&helper.includes('projected["original_objects"] = ['));
  check("projection not an installation view",helper.includes('"projection_for_authentication_only": True')&&helper.includes('"projected_rows_installed": False'));
  for(const forbidden of ["decode_object(","copy_original(","run_process(","git_blob(",".read_bytes(",".write_bytes(","subprocess.","urllib."])
    check("new helper no payload/process access "+forbidden,!helper.includes(forbidden));
  return{schema:"p196-head13-native33-compatibility-repair-static-comparison-v1",status:rows.every(x=>x.pass)?"PASS_SOURCE_AND_METADATA_ONLY":"FAILED",
    baseline_controller:load("head13/controller").pin,current_controller:load("head13/controller_compat").pin,
    restoration:load("head13/restoration").pin,whole_inverse:load("head13/controller_compat_inverse").pin,
    complete_API:load("head13/controller_compat_api").pin,checks:rows,
    counts:{checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length},
    projected_authentication_view:{originals55:projected,extra_current_legacy_rows:added.map(m=>curr.get(m)),current_official_Forward:curr.get(fwd),historical_Forward:base.get(fwd),current_scope_originals:57},
    qualification:"This comparison checks complete stored metadata and source strings. It does not invoke Python, either authentication function, a fixture, a payload decoder or a compiler.",
    original_head13_invocations:0,fixture_invocations:0,controller_invocations:0,Python_AST_invocations:0,raw_payload_actions:0};
}
