function reviewHead13Compatibility(H,D){
  const checks=[],check=(label,pass,detail)=>checks.push({label,pass:!!pass,...(detail===undefined?{}:{detail})}),canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),pin=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  for(const[k,o]of Object.entries(D))check("complete source "+k,pin(H.pin(o.text),o.pin));
  const inv=D.inverse.value,api=D.api.value,old=D.old.text,current=D.current.text;let f=old,r=current;
  for(const[i,o]of inv.operations.entries()){check("forward region "+i,f.split(o.before).length-1===o.count);f=f.split(o.before).join(o.after);}
  for(const[i,o]of [...inv.operations].reverse().entries()){check("inverse region "+i,r.split(o.after).length-1===o.count);r=r.split(o.after).join(o.before);}
  check("complete two-region inverse",inv.operations.length===2&&f===current&&r===old);
  const blocks=s=>{const m=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)];return m.map((x,i)=>({name:x[1],text:s.slice(x.index,i+1<m.length?m[i+1].index:s.length).trimEnd()}));},ob=blocks(old),nb=blocks(current);
  check("complete40-to41 blocks",ob.length===40&&nb.length===41&&api.before_blocks.length===40&&api.after_blocks.length===41);
  for(const[phase,records,sourceBlocks]of [["before",api.before_blocks,ob],["after",api.after_blocks,nb]])for(const x of records)check(phase+" full block "+x.name,pin(H.pin(x.complete_text),x.pin)&&sourceBlocks.find(b=>b.name===x.name)?.text===x.complete_text.trimEnd());
  for(const name of api.unchanged_complete_blocks)check("unchanged complete block "+name,ob.find(x=>x.name===name)?.text===nb.find(x=>x.name===name)?.text);
  check("only main changed and wrapper added",api.unchanged_complete_blocks.length===39&&eq(api.changed_complete_blocks,["main"])&&eq(api.added_complete_blocks,["authenticate_head13_native33_originals"]));
  const main=nb.find(x=>x.name==="main").text,oldMain=ob.find(x=>x.name==="main").text;
  check("sole main call-name change",main.replace("authenticate_head13_native33_originals(","authenticate_recent_originals(")===oldMain);
  const wrapper=nb.find(x=>x.name==="authenticate_head13_native33_originals").text;
  for(const literal of ['len(current_list) == len(current) == 57','len(prior_list) == len(prior) == 153','prior.get(module) == current[module]','prior.get(module) == HISTORICAL_FORWARD_ROW','current[module]["source"] == HISTORICAL_FORWARD_ROW["source"]','current[module]["object"] == HISTORICAL_FORWARD_ROW["object"]','projected = dict(manifest)','len(projected["original_objects"]) == 5','authenticated = authenticate_recent_originals(projected, api, metadata)','"projected_rows_installed": False','"raw_verification_completed": False'])check("wrapper explicit obligation "+literal,wrapper.includes(literal));
  const m=D.restoration.value,priorManifest=D.prior153.value,apiForward=D.forward.value,native=D.native.value;
  const priorRows=[...priorManifest.original_objects,...priorManifest.foundation_bundle.selected],prior=new Map(priorRows.map(x=>[x.module,x])),currentRows=[...m.original_objects,...m.foundation_bundle.selected],currentMap=new Map(currentRows.map(x=>[x.module,x]));
  check("actual complete prior153",priorRows.length===153&&prior.size===153);
  check("actual complete current57",currentRows.length===57&&currentMap.size===57&&m.original_objects.length===7&&m.foundation_bundle.selected.length===50);
  const extra=["P196.W20ScalarT240.ActualPrefixGuardedForward","P196.W20ScalarT240.PrefixTreeMembership"];
  for(const x of extra)check("complete extra historical row "+x,m.original_objects.filter(r=>r.module===x).length===1&&eq(prior.get(x),currentMap.get(x)));
  const fwd="P196.W20ScalarT240.ActualPrefixForward",historical=apiForward.historical_original_row,now=currentMap.get(fwd);
  check("historical Forward complete record",eq(prior.get(fwd),historical));
  check("official Forward same source/raw",pin(now.source,historical.source)&&pin(now.object,historical.object));
  check("separate official overlay complete record",eq(m.selected_forward_official_modules,[fwd])&&m.forward_official_originals.length===1&&eq(m.forward_official_originals[0],now)&&eq(apiForward.original_objects[0],now)&&now.qualification==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS");
  const projectedOriginals=m.original_objects.filter(x=>!extra.includes(x.module)).map(x=>x.module===fwd?historical:x),projection=[...projectedOriginals,...m.foundation_bundle.selected],proj=new Map(projection.map(x=>[x.module,x])),selected=new Set(native.selected_modules),selectedPrior=projection.filter(x=>!selected.has(x.module));
  check("actual exact projected55/53",projectedOriginals.length===5&&projection.length===55&&proj.size===55&&selected.size===2&&selectedPrior.length===53);
  for(const row of selectedPrior)check("projected complete prior record "+row.module,eq(prior.get(row.module),row));
  for(const row of native.original_objects)check("selected Native33 record unchanged "+row.module,eq(proj.get(row.module),row)&&!prior.has(row.module));
  for(const row of currentRows){const basis=extra.includes(row.module)?"complete added historical row":row.module===fwd?"separate official overlay with identical source/raw":"projected original record";check("complete current accounting "+row.module,extra.includes(row.module)?eq(prior.get(row.module),row):row.module===fwd?pin(row.source,historical.source)&&pin(row.object,historical.object):eq(proj.get(row.module),row),basis);}
  check("no original57 manifest modification",wrapper.includes('projected["original_objects"] = [')&&!/^\s*manifest\[[^\n]+\]\s*=(?!=)/m.test(wrapper)&&main.includes('for original_module in manifest["original_order"]:'));
  check("history view never installed",!main.includes("projected")&&main.includes('data = git_blob(row["transport"]["pin"], token)')&&main.includes('copy_original(original, old_library'));
  const pos=main.indexOf('process = run_process([str(lean)');
  for(const s of ['authenticate_head13_native33_originals(','authenticate_forward_official_originals(manifest, gate, output)','selected official Forward raw identity mandatory before any subject invocation','both selected Native33 raw original identities verified','exact57 restored import files'])check("original pre-native gate "+s,main.indexOf(s)>=0&&main.indexOf(s)<pos);
  check("retained inherited55/53/153 predicate",nb.find(x=>x.name==="authenticate_native33_originals").text.includes('len(current_objects) == 55 and len(selected_prior) == 53')&&nb.find(x=>x.name==="authenticate_native33_originals").text===ob.find(x=>x.name==="authenticate_native33_originals").text);
  return{schema:"p196-head13-root-compatibility-repair-review-v1",status:checks.every(x=>x.pass)?"COMPLETE_CALLER_COMPATIBILITY_SOURCE_PASS_FIXTURE_AND_FINAL_STAGE_PENDING":"REVIEW_FAILED",current:D.current.pin,baseline:D.old.pin,restoration:D.restoration.pin,prior153:D.prior153.pin,checks,failed:checks.filter(x=>!x.pass),reopens_and_resolves:"Measured scope obstruction8e22bea8. All57 actual records are explicitly accounted for; the exact historical55 view satisfies the unchanged53-prior contract. Actual original restoration is still57.",qualification:"Static metadata/source proof. No Python helper, fixture, controller, original payload or Lean invocation. Concrete updated templates, independent fixed37 review and final candidate binding remain required.",release:false};
}
