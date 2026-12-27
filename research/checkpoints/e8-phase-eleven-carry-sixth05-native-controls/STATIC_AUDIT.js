function auditPhase11Alpha05Controls(){
 const G=eval(load("RootGitObjectIntegrityUtilitiesSource")),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),cp=x=>JSON.parse(JSON.stringify(x));
 const checks=[];const ck=(name,condition,evidence)=>{checks.push({id:checks.length+1,name,pass:!!condition,evidence});};
 const id=load("pg_phase11alpha05_identity"),old=load("pg_phase11alpha05_baseline_outer"),o=load("pg_phase11alpha05_new_outer"),p=load("pg_phase11alpha05_actual_plan"),op=load("pg_phase11alpha05_baseline_actual_plan"),r=load("pg_phase11alpha05_actual_source_root"),f=load("pg_phase11alpha05_actual_freeze"),d=load("pg_phase11alpha05_complete102"),accepted=load("pg_phase11alpha05_accepted622_map"),peer=load("pg_phase11alpha05_alpha_source_peer"),wf=load("pg_phase11alpha05_new_workflow_text");
 ck("fixed parent100",id.parent==="7d3f66d0f832f546d7b1fdd7633687fa4eadc39b"&&id.parent_tree==="ddb6e196c51cc8dc8ea51a41c8c21beff9d90b18",{commit:id.parent,tree:id.parent_tree});
 ck("executed baseline head",load("pg_phase11alpha05_baseline").head==="00c180a9b30996bd6b7a51fbe2a254c26c205217",{head:load("pg_phase11alpha05_baseline").head,plan:load("pg_phase11alpha05_baseline_outer_pin"),workflow:load("pg_phase11alpha05_baseline_workflow_pin")});
 ck("3 modules 10 endpoints",eq(p.target_order,o.proof.target_order)&&p.target_order.length===3&&eq(o.proof.endpoint_counts,[3,6,1])&&o.proof.endpoint_count===10,p.target_order);
 ck("actual source tuple root",o.proof.source_commit===r.source_commit&&o.proof.source_tree===r.source_tree&&o.proof.plan_sha256===r.actual_plan.sha256&&o.proof.plan_bytes===r.actual_plan.bytes,{source:r.source_commit,tree:r.source_tree,plan:r.actual_plan});
 ck("actual source tuple freeze",f.source_commit===r.source_commit&&f.source_tree===r.source_tree&&f.source_input_plan_sha256===r.actual_plan.sha256&&eq(f.source_plan,{bytes:r.actual_plan.bytes,path:o.proof.plan_path,sha256:r.actual_plan.sha256}),load("pg_phase11alpha05_actual_freeze_pin"));
 ck("actual bundle root and receipt",eq(o.proof.source_bundle,{path:r.bundle.path,sha256:r.bundle.sha256,bytes:r.bundle.bytes})&&f.bundle.sha256===r.bundle.sha256&&f.bundle.bytes===r.bundle.bytes,r.bundle);
 ck("source custody passed only",r.status==="PASS_ACTUAL_FROZEN_SOURCE_EXACT_FOR_FIRST_NATIVE_PROOF_ONLY"&&r.first_native===null&&r.new_mathematical_acceptance===0,{status:r.status,first_native:r.first_native,checks:r.check_count});
 ck("original source archives consumed",r.original_archive_status==="CONSUMED_PERMANENTLY",{state:r.original_archive_status,collector:r.original_source_collector.head,run:r.original_run,job:r.original_job});
 ck("unchanged resource envelope",eq(o.limits,old.limits)&&eq(p.limits,op.limits)&&eq(p.limits,o.limits.original_proof_stage_limits),o.limits);
 ck("unchanged accepted input",eq(o.accepted_input,old.accepted_input)&&eq(p.native_input,old.accepted_input)&&eq(p.native_input,op.native_input),o.accepted_input);
 ck("input622 full map",Object.keys(accepted).length===622,load("pg_phase11alpha05_accepted622_map_pin"));
 ck("required102 count",d.count===102&&Object.keys(d.records).length===102&&eq(p.phase_eleven_carry_staging.complete_original_dependencies,load("pg_phase11alpha05_complete102_pin")),load("pg_phase11alpha05_complete102_pin"));
 for(const [m,record]of Object.entries(d.records))ck("full accepted dependency "+m,eq(record,accepted[m]),{module:m,record_sha256:G.textPin(JSON.stringify(record)).sha256});
 const sourceKeys=["alpha_source","carry_source","sixth_source"],closureDetails=[];
 for(let i=0;i<3;i++){
  const m=p.target_order[i],s=load("pg_phase11alpha05_"+sourceKeys[i]+"_text"),pin=load("pg_phase11alpha05_"+sourceKeys[i]+"_pin"),im=[...s.matchAll(/^import\s+([^\n\r]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/)).filter(x=>x.startsWith("P196."));
  ck("selected source pin "+m,p.modules[m].sha256===pin.sha256&&p.modules[m].bytes===pin.bytes&&o.scope.mathematical_sources[i].git_blob===pin.git_blob,{module:m,source:pin});
  ck("actual imports "+m,eq(im,p.modules[m].imports),im);
  ck("public endpoint count "+m,p.modules[m].endpoints.length===[3,6,1][i],p.modules[m].endpoints);
  ck("new target absent accepted map "+m,!Object.hasOwn(accepted,m)&&!Object.hasOwn(d.records,m),{module:m});
  const visited=new Set(),pending=new Set(),external=new Set(),visit=n=>{if(visited.has(n)||pending.has(n)||external.has(n))return;if(p.target_order.includes(n)){pending.add(n);for(const dep of p.modules[n].imports)visit(dep);return;}if(!n.startsWith("P196.")){external.add(n);return;}if(!accepted[n])throw Error("Missing accepted "+n);visited.add(n);for(const dep of accepted[n].imports)visit(dep);};for(const n of im)visit(n);
  const names=[...visited].sort(),expected=[...d.per_target[m].names].sort();
  ck("transitive original closure "+m,eq(names,expected)&&names.length===102,{module:m,accepted_count:names.length,pending:[...pending],external:[...external]});
  closureDetails.push({module:m,actual_project_imports:im,accepted_names:names,pending_prior_modules:[...pending],standard_imports:[...external]});
  ck("same cohort only prior modules "+m,[...pending].every(n=>p.target_order.indexOf(n)<i),[...pending]);
  ck("unchanged module public options "+m,eq(p.modules[m].options,op.modules[m].options),p.modules[m].options);
  if(i>0)ck("unchanged complete consumer binding "+m,eq(p.modules[m],op.modules[m]),{module:m,source:pin});
 }
 ck("exact two cohort edges",eq(p.scope.same_cohort_imports,d.same_cohort_imports)&&eq(p.scope.same_cohort_imports,op.scope.same_cohort_imports)&&p.scope.same_cohort_imports.length===2,p.scope.same_cohort_imports);
 ck("pending providers not admitted",p.scope.pending_provider_accepted_input===false&&p.scope.same_batch_predecessors_require_successful_strict_gates===true,{pending_provider_accepted_input:p.scope.pending_provider_accepted_input});
 ck("original465 evidence dictionaries",eq(p.evidence.slice(0,465),op.evidence.slice(0,465)),{count:465,original:G.textPin(JSON.stringify(op.evidence.slice(0,465))),current:G.textPin(JSON.stringify(p.evidence.slice(0,465)))});
 ck("original input installations exact",eq(p.phase_eleven_carry_staging.source_control_installations,op.phase_eleven_carry_staging.source_control_installations),{count:p.phase_eleven_carry_staging.source_control_installations.length});
 ck("c01 input and ebb result distinct",p.intake_sha256==="c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231"&&p.required_result_intake.sha256==="ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",{input:p.intake_sha256,result:p.required_result_intake});
 ck("genuine alpha peer",peer.schema==="e8-phase-eleven-tail-strict-alpha-repair05-independent-source-review-v1"&&peer.status==="PASS_SOURCE_API_ALPHA_REPAIR_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED"&&peer.blockers.length===0&&peer.source_changes_requested.length===0,load("pg_phase11alpha05_alpha_source_peer_pin"));
 ck("genuine alpha peer selected source",eq(peer.source,load("pg_phase11alpha05_alpha_source_pin"))&&eq(p.phase_eleven_carry_staging.strict_alpha_source_peer,load("pg_phase11alpha05_alpha_source_peer_pin")),peer.source);
 const inv=load("pg_phase11alpha05_alpha_inverse");let forward=load("pg_phase11alpha05_old_source_text"),reverse=load("pg_phase11alpha05_alpha_source_text");
 for(const a of inv.regions){ck("alpha old slice "+a.id,forward.slice(a.old_start_utf16,a.old_end_utf16)===a.old_text,{id:a.id});ck("alpha new slice "+a.id,reverse.slice(a.new_start_utf16,a.new_end_utf16)===a.new_text&&a.new_text==="_"+a.old_text,{id:a.id});}
 for(const a of [...inv.regions].reverse())forward=forward.slice(0,a.old_start_utf16)+a.new_text+forward.slice(a.old_end_utf16);
 for(const a of [...inv.regions].reverse())reverse=reverse.slice(0,a.new_start_utf16)+a.old_text+reverse.slice(a.new_end_utf16);
 ck("42 exact alpha forward inverse",inv.regions.length===42&&forward===load("pg_phase11alpha05_alpha_source_text")&&reverse===load("pg_phase11alpha05_old_source_text"),{regions:42,bytes_added:42});
 const funcs=load("pg_phase11alpha05_baseline_functions");
 ck("5 entire helpers exact",Object.entries(funcs.helpers).every(([k,pin])=>eq(G.textPin(load("pg_phase11alpha05_helper_"+k+"_text")),pin)||G.textPin(load("pg_phase11alpha05_helper_"+k+"_text")).git_blob===pin.git_blob),{helpers:5});
 for(const q of funcs.functions){const text=load("pg_phase11alpha05_helper_"+q.helper+"_text").slice(q.start_utf16,q.end_utf16),pin=G.textPin(text);ck("unchanged function "+q.helper+"."+q.name,pin.git_blob===q.git_blob&&pin.sha256===q.sha256&&pin.bytes===q.bytes,{helper:q.helper,name:q.name,start_utf16:q.start_utf16,end_utf16:q.end_utf16,pin});}
 ck("65 helper function spans",funcs.functions.length===65,{count:funcs.functions.length});
 const api=load("pg_phase11alpha05_baseline_api"),headers=[];
 for(const h of api.public_type_excerpts){const module=h.endpoint.split(".").slice(0,2).join("."),i=p.target_order.findIndex(x=>x.endsWith(module)),s=load("pg_phase11alpha05_"+sourceKeys[i]+"_text"),pos=s.indexOf(h.text);ck("unchanged public header "+h.endpoint,pos>=0&&s.indexOf(h.text,pos+1)<0&&eq(G.textPin(h.text),h.pin),{endpoint:h.endpoint,original_source:h.source,current_source:r.sources[i],start_utf16:pos,end_utf16:pos+h.text.length});headers.push({...h,source:load("pg_phase11alpha05_"+sourceKeys[i]+"_pin"),start_utf16:pos,end_utf16:pos+h.text.length});}
 ck("10 exact public headers",headers.length===10,{count:headers.length});
 for(const q of api.exact_utility_supplier_excerpts)ck("unchanged provider gate "+q.name,load("pg_phase11alpha05_utility_text").slice(q.offset_utf16,q.offset_utf16+q.text.length)===q.text,q);
 const js=load("pg_phase11alpha05_json_changes");let j=cp(o);
 for(const c of [...js].reverse()){const ks=c.path.split("/").filter(Boolean);let x=j;for(const k of ks.slice(0,-1))x=x[k];ck("JSON changed root "+c.id,eq(x[ks.at(-1)],c.after),{path:c.path});if(c.before_present)x[ks.at(-1)]=cp(c.before);else delete x[ks.at(-1)];}
 ck("JSON full inverse",JSON.stringify(j,null,2)+"\n"===load("pg_phase11alpha05_baseline_outer_text"),{groups:js.length});
 let w=wf;
 for(const e of [...load("pg_phase11alpha05_workflow_edits")].reverse())for(const pos of [...e.after_offsets].reverse()){ck("WF designated inverse "+e.id+"@"+pos,w.slice(pos,pos+e.after.length)===e.after,{label:e.label,offset:pos});w=w.slice(0,pos)+e.before+w.slice(pos+e.after.length);}
 ck("WF full inverse",w===load("pg_phase11alpha05_baseline_workflow_text"),{groups:5});
 ck("original first attempt guard",wf.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'"),{unchanged:true});
 ck("original optimization guard",wf.includes("if not __debug__: raise RuntimeError('Python optimization is not permitted')")&&wf.includes("PYTHONOPTIMIZE: '0'"),{unchanged:true});
 ck("fresh root and exclusive no cancellation",wf.includes('test ! -e "$JOB_ROOT"')&&wf.includes("cancel-in-progress: false")&&wf.includes("group: e8-hosted-phase-eleven-carry-sixth05-exclusive"),{cohort:id.cohort_id});
 ck("job360 steps359",wf.includes("timeout-minutes: 360")&&[...wf.matchAll(/^        timeout-minutes: (\d+)$/gm)].reduce((n,x)=>n+Number(x[1]),0)===359,{job:360,step_sum:359});
 ck("only actual plan digest in workflow",wf.includes(load("pg_phase11alpha05_new_outer_pin").sha256)&&!wf.includes(load("pg_phase11alpha05_baseline_outer_pin").sha256),load("pg_phase11alpha05_new_outer_pin"));
 ck("native result fields remain null",eq(o.scope.actual_native_result,old.scope.actual_native_result)&&Object.values(o.scope.actual_native_result).every(x=>x===null)&&o.scope.future_accepted_context===null&&o.scope.new_targets_verified===false&&o.scope.new_gate_invoked===false,{actual_native_result:o.scope.actual_native_result,future_accepted_context:o.scope.future_accepted_context,new_targets_verified:o.scope.new_targets_verified});
 for(const row of load("pg_phase11alpha05_sparse_rows"))ck("sparse exact "+row.path,row.expected.git_blob&&row.expected.mode==="100644"&&row.expected.type==="blob"&&(row.parent_entry.missing||row.parent_entry.sha===row.expected.git_blob),{path:row.path,expected:row.expected,parent_present:!row.parent_entry.missing,origin:row.origin});
 const receipt=load("pg_phase11alpha05_actual_collector_receipt");
 for(const k of ["source","plan","bundle","freeze"]){
  const pth=k==="source"?"/changed_files/"+p.modules[p.target_order[0]].path:k==="plan"?"/phase_eleven_carry_sixth_source_pins.json":k==="bundle"?"/phase_eleven_carry_sixth_source.bundle":"/FREEZE_RECEIPT.json";
  const q=receipt.files.find(x=>x.path===id.source_prefix+"/original_output/freeze"+pth),want=k==="source"?peer.source:k==="plan"?r.actual_plan:k==="bundle"?r.bundle:load("pg_phase11alpha05_actual_freeze_pin");
  ck("collected original "+k,!!q&&q.git_blob_sha===want.git_blob&&q.sha256===want.sha256&&q.bytes===want.bytes,{path:q?.path,pin:want});
 }
 store("pg_phase11alpha05_current_headers",headers);store("pg_phase11alpha05_derived_closure",closureDetails);
 const report={schema:"e8-phase-eleven-carry-sixth05-native-static-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_CONTROLS_ONLY_NOT_INVOKED":"BLOCKED",checks,check_count:checks.length,all_pass:checks.every(x=>x.pass),no_runtime:true,no_original_acquisition:true};
 store("pg_phase11alpha05_static_checks",report);return {checks:checks.length,all_pass:report.all_pass,failed:checks.filter(x=>!x.pass)};
}
