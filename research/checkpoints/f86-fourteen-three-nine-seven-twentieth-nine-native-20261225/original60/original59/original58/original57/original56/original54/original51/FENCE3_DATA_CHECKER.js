function verifyFence3Authority(files,H) {
 const records=[],failed=[],ids=new Set(),eq=(a,b)=>H.canon(a)===H.canon(b),cache={};
 const ck=(id,p)=>{if(ids.has(id))throw Error("duplicate "+id);ids.add(id);const passed=!!p;records.push({id,passed});if(!passed)failed.push(id);};
 const J=p=>JSON.parse(files[p]),P=p=>cache[p]||(cache[p]=H.pins(files[p])),old=p=>"history/fence2_reviewed/"+p;
 try {
  const A=J("FENCE3_AUTHORITY_AMENDMENT.json"),pin=J("gate_pins.json"),req=J("CONTROL_REVIEW_REQUIREMENTS.json");
  const claim={taskId:"p196-r64-fourteen-fourth-pruning-fifth-native-51-3-3",agentNumber:64,owner:"bowen",fence:3,expiresAt:1798320124690,status:"active",resultEventId:null,updatedAt:1798319224690};
  ck("exact_f3_issuance",eq(J("ACTUAL_NATIVE_CLAIM.json"),{task:claim})&&eq(A.claim,claim));
  ck("disabled_exact_scope",pin.enabled===false&&pin.native_task_fence===3&&eq(pin.new_scope,{accepted_inputs:51,new_modules:3,new_endpoints:3,native_stages:9}));
  ck("current_approval_pending",J("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW");
  const before=J(old("BODY_BINDINGS.json")).rows.slice(),current=J("BODY_BINDINGS.json").rows.slice();
  for(const n of ["BODY_BINDINGS.json","SOURCE_MANIFEST.json","gate_pins.json"]){before.push({path:n,mode:"100644",...P(old(n))});current.push({path:n,mode:"100644",...P(n)});}
  const B=Object.fromEntries(before.map(r=>[r.path,r])),C=Object.fromEntries(current.map(r=>[r.path,r])),changed=A.modified_paths;
  ck("exact_old_packet",before.length===2364&&Object.keys(B).length===2364&&H.treeFromFiles(before).sha==="e4b44b64c0c1923f293f27ebd8eb4fa1c156de8d");
  ck("exact_current_counts",current.length===Object.keys(C).length&&current.length===req.current_file_count&&req.pin_count===current.length-1&&req.immutable_approval_count===current.length-2);
  ck("exact17_modified_paths",changed.length===17&&eq(before.filter(r=>!eq(r,C[r.path])).map(r=>r.path).sort(),changed.slice().sort()));
  for(const r of before)if(changed.includes(r.path)){ck("whole_before_"+r.path,eq(P(old(r.path)),{bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1}));ck("retained_before_row_"+r.path,eq(C[old(r.path)],{...r,path:old(r.path)}));}else ck("unchanged_prior_row_"+r.path,eq(C[r.path],r));
  const f=s=>s.replace('claim["fence"] == 2','claim["fence"] == 3').replace('pins["native_task_fence"] == 2','pins["native_task_fence"] == 3');
  const inv=s=>s.replace('claim["fence"] == 3','claim["fence"] == 2').replace('pins["native_task_fence"] == 3','pins["native_task_fence"] == 2');
  for(const n of ["run_gate.py","PREFLIGHT_ADAPTER.py.txt"]){ck("two_literals_forward_"+n,f(files[old(n)])===files[n]);ck("two_literals_inverse_"+n,inv(files[n])===files[old(n)]);
   for(const t of ['claim["fence"] == ','pins["native_task_fence"] == '])ck("strict_single_"+n+"_"+t,files[old(n)].split(t+"2").length===2&&files[n].split(t+"3").length===2);}
  let full=files[old("AUTHOR_DATA_CHECKER.js")];for(const[a,b]of [["claim.fence===2","claim.fence===3"],["pins.native_task_fence===2","pins.native_task_fence===3"],['claim["fence"] == 2','claim["fence"] == 3'],['pins["native_task_fence"] == 2','pins["native_task_fence"] == 3']]){ck("unique_author_selector_"+a,full.split(a).length===2);full=full.replace(a,b);}ck("only_author_fence_selectors",full===files["AUTHOR_DATA_CHECKER.js"]);
  const op=J(old("gate_pins.json")),strip=x=>Object.fromEntries(Object.entries(x).filter(([k])=>!["files","native_task_fence"].includes(k)));
  ck("all_other_nonfile_config_exact",eq(strip(op),strip(pin)));
  const cd=J(old("CONTROLLER_DELTA.json"));cd.after=P("run_gate.py");cd.groups=cd.groups.map(g=>({...g,after:f(g.after)}));ck("eight_current_baseline_inverse_groups",cd.groups.length===8&&eq(cd,J("CONTROLLER_DELTA.json")));
  const pd=J(old("CONFIG_DELTA.json"));pd.groups=pd.groups.map(g=>g.key==="native_task_fence"?{...g,after:3}:g);ck("sixteen_nonfile_inverse_groups",pd.groups.length===16&&eq(pd,J("CONFIG_DELTA.json")));
  for(const n of ["AUTHOR_BASELINE_BINDINGS.json","BUILD_INPUT_LOCATORS.json"]){const b=J(old(n));b.config.task_fence=3;b.claim={task:claim};ck("only_actual_claim_metadata_"+n,eq(b,J(n)));}
  const native=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])'));
  ck("exact_native3921",native(files["run_gate.py"])===native(files[old("run_gate.py")])&&H.pins(native(files["run_gate.py"])).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
  ck("all_five_code_hashes",req.code_files.length===5&&eq(req.approved_code_sha256,Object.fromEntries(req.code_files.map(n=>[n,pin.files[n]])))&&req.code_files.filter(n=>pin.files[n]!==op.files[n]).join()==="run_gate.py");
  ck("exact_current_claim_readiness",eq(req.current_claim,claim)&&eq(J("READINESS.json").claim,claim)&&J("READINESS.json").native_acceptance===null);
  ck("same_body_map_alias",files["BODY_BINDINGS.json"]===files["SOURCE_MANIFEST.json"]);
  ck("all_pins_current",Object.keys(pin.files).length===current.length-1&&Object.entries(pin.files).every(([p,h])=>C[p]?.sha256===h));
  const rp="prior/fence2_full_control_review/INDEPENDENT_CONTROL_REVIEW.json",review=J(rp);
  ck("genuine_previous_whole_review",P(rp).sha256==="1c5cce7c1220f6e289a76cd268905109ffcc2da17046b734da73363d20c479b2"&&review.candidate.commit==="7649e7468c3899cb787968d7bfd46286de097e38"&&review.status==="PASS_FOURTEEN_FOURTH_PRUNING_FIFTH51_SOURCE_CONTROL_REVIEW_INACTIVE");
  ck("previous_complete_approved_map",eq(review.approved_immutable_input_sha256,Object.fromEntries(Object.entries(op.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
  ck("previous_whole_readback",P("prior/fence2_full_control_review/SOURCE_READBACK.json").sha256==="750eb795d4af738484ef643a8e07cc5a9270278a3f141a312b7004c06c21c661");
  const recipe=J("FENCE3_DATA_INPUT_RECIPE.json");for(const n of recipe.current_files)ck("whole_current_amendment_"+n,eq(P(n),{bytes:C[n].bytes,sha256:C[n].sha256,git_blob_sha1:C[n].git_blob_sha1}));
  ck("old_full_report_historical",J("AUTHOR_DATA_CHECKS.json").check_count===14207&&J("AUTHOR_DATA_CHECKS.json").failed.length===0&&J("AUTHOR_DATA_INPUT_RECIPE.json").report===null&&A.previous_full_report_is_historical===true);
  ck("future_full_recipe_order",J("AUTHOR_DATA_INPUT_RECIPE.json").current_files[0]==="gate_pins.json"&&eq(J("AUTHOR_DATA_INPUT_RECIPE.json").current_files.slice(1),J("AUTHOR_DATA_INPUT_RECIPE.json").current_files.slice(1).sort()));
  const model=J("PIN_EXPORT_DATA_MODEL.json"),omitted=Object.keys(C).filter(n=>n.endsWith(".olean")).sort();
  ck("same_four_bound_omissions",omitted.length===4&&eq(omitted,model.omitted_paths)&&model.all_pin_rows_checked===current.length-1&&model.present_pin_rows===current.length-5);
  ck("no_prior_active_workflow_adoption",A.unlaunched_prior_finalization.commit==="add9f7cc7a463ca0c0e3c9ffd595368624d68dfb"&&A.active_workflow_adopted===false&&eq(B["WORKFLOW.yml"],C["WORKFLOW.yml"]));
  ck("snapshot_only_root_activation",A.live_lease_verification==="Root alone before activation"&&A.native_acceptance===null&&A.actions.Lean===0&&A.actions.ref===0&&A.actions.original_provider===0);
 }catch(e){ck("unexpected_DATA_exception:"+String(e),false);}
 return {schema:1,status:failed.length?"FAIL_FENCE3_AUTHORITY_DATA_ONLY":"PASS_FENCE3_AUTHORITY_DATA_ONLY",check_count:records.length,failed,records,actions:{controller:0,helper:0,Python_AST:0,Lean:0,replay:0,mathematical_model:0,original_provider:0,ref:0}};
}