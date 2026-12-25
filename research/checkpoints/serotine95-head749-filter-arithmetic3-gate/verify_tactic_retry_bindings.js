function verifyScalarTacticRetry(input,U,G){
 const checks=[]; const assert=(id,ok,detail=null)=>{checks.push({id,status:ok?"PASS":"FAIL",detail});if(!ok)throw Error(id);};
 const pin=s=>{const b=U.utf8encode(s);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 const stable=x=>Array.isArray(x)?x.map(stable):x!==null&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const same=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const canon=x=>JSON.stringify(stable(x)).replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const hash=x=>U.sha256(U.utf8encode(canon(x)));
 const cp=input.controllerPatch,old=input.oldController,now=input.controller;
 assert("controller.original.actual_pin",same(pin(old),cp.before));
 assert("controller.new.actual_pin",same(pin(now),cp.after));
 assert("controller.one_literal.unique",old.split(cp.old_text).length===2&&now.split(cp.new_text).length===2);
 assert("controller.whole.forward",old.replace(cp.old_text,cp.new_text)===now);
 assert("controller.whole.inverse",now.replace(cp.new_text,cp.old_text)===old);
 assert("controller.same_size",pin(now).bytes===47310&&pin(old).bytes===47310);
 const blocks=s=>{const ms=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)];return ms.map((m,k)=>({name:m[1],text:s.slice(m.index,k+1<ms.length?ms[k+1].index:s.length)}));};
 const a=blocks(old),b=blocks(now);assert("controller.top_level_names",same(a.map(x=>x.name),b.map(x=>x.name)));
 const protectedBlocks=[];for(let k=0;k<a.length;k++){assert("protected."+a[k].name+".byte_exact",a[k].text===b[k].text);protectedBlocks.push({name:a[k].name,...pin(a[k].text)});}
 const nc=a.find(x=>x.name==="NativeGate").text,nn=b.find(x=>x.name==="NativeGate").text;
 const methods=s=>{const ms=[...s.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)];return ms.map((m,k)=>({name:m[1],text:s.slice(m.index,k+1<ms.length?ms[k+1].index:s.length)}));};
 const ma=methods(nc),mb=methods(nn);assert("native.seven_methods",ma.length===7&&mb.length===7);
 for(let k=0;k<ma.length;k++)assert("native."+ma[k].name+".byte_exact",ma[k].name===mb[k].name&&ma[k].text===mb[k].text);
 assert("workflow.byte_exact",input.workflow===input.oldWorkflow);
 assert("workflow.pin",same(pin(input.workflow),input.workflowPin));
 assert("runtime.cap_cpu_budget_flags",now.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&now.includes("CAP=8*1024**3")&&now.includes("BUDGET=1200")&&input.workflow.includes("ulimit -v 8388608")&&input.workflow.includes("taskset -c")&&input.workflow.includes("1200 python3"));
 assert("runtime.Std_exact_pinned_object",ma.find(x=>x.name==="direct_dependencies").text===mb.find(x=>x.name==="direct_dependencies").text&&now.includes('"7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1"'));
 assert("runtime.original_source_object_count",now.includes('"old_source_object_files_unchanged":14'));
 assert("scope.old_target_descriptor",hash(input.oldScope.targets)===input.oldHash);
 assert("scope.new_target_descriptor",hash(input.scope.targets)===input.newHash);
 assert("scope.controller_descriptor",now.includes('TARGET_DESCRIPTOR_SHA="'+input.newHash+'"'));
 const sc=input.scope;assert("scope.fixed_counts",sc.new_module_count===2&&sc.new_endpoint_count===3&&sc.new_native_stages===6&&sc.old_module_count===7);
 assert("scope.unfrozen",sc.status==="UNFROZEN");
 assert("scope.real_source_snapshot",sc.source_commit===input.snapshot&&/^[0-9a-f]{40}$/.test(input.snapshot));
 assert("scope.root_base_peer_null",sc.activation_base===null&&sc.root_control_review===null&&sc.independent_control_review===null);
 assert("scope.old_native_zero",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>sc[k]===0));
 assert("scope.Finite34_entire_descriptor_exact",same(sc.targets[1],input.oldScope.targets[1]));
 const allowedTop=new Set(["status","source_commit","activation_base","root_control_review","independent_control_review","targets"]);
 assert("scope.other_fields_exact",same(Object.fromEntries(Object.entries(sc).filter(([k])=>!allowedTop.has(k))),Object.fromEntries(Object.entries(input.oldScope).filter(([k])=>!allowedTop.has(k)))));
 const allowedTarget=new Set(["source_origin_commit","source_origin_path","source_bytes","source_sha256","source_git_blob","audit_origin_commit","audit_origin_path","original_source_review"]);
 assert("scalar.nonbinding_fields_exact",same(Object.fromEntries(Object.entries(sc.targets[0]).filter(([k])=>!allowedTarget.has(k))),Object.fromEntries(Object.entries(input.oldScope.targets[0]).filter(([k])=>!allowedTarget.has(k)))));
 assert("scalar.exact_repaired_source",input.sources[0]===input.repairedSource);
 assert("scalar.audit_unchanged",input.audits[0]===input.oldScalarAudit);
 assert("scalar.exact_two_fragment_source_delta",input.oldScalarSource.replace("by rw [hx9]; rfl","by rw [hx9]").replace("by rw [hx9, hb1]; rfl","by rw [hx9, hb1]")===input.sources[0]);
 assert("scalar.actual_independent_report",input.reviewTexts[0]===input.genuineReviewText);
 assert("source.api.full_type_inventory_unchanged",input.typeInventoryText===input.oldTypeInventoryText);
 for(let k=0;k<2;k++){
  const t=sc.targets[k],r=JSON.parse(input.reviewTexts[k]);
  for(const role of ["source","audit"]){
   const body=role==="source"?input.sources[k]:input.audits[k],p=pin(body);
   assert("target."+k+"."+role+".local_pin",p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&p.git_blob===t[role+"_git_blob"]);
   const rp=r[role];assert("target."+k+"."+role+".review_origin",rp.commit===t[role+"_origin_commit"]&&rp.path===t[role+"_origin_path"]&&rp.bytes===p.bytes&&rp.sha256===p.sha256&&rp.git_blob_sha1===p.git_blob);
  }
  const rr=t.original_source_review,rp=pin(input.reviewTexts[k]);
  assert("target."+k+".review_pin",rp.bytes===rr.bytes&&rp.sha256===rr.sha256&&rp.git_blob===rr.git_blob);
  assert("target."+k+".review_schema",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===t.source_origin_commit&&r.module===t.module&&same(r.endpoints,t.endpoints));
  assert("target."+k+".review_no_acceptance",r.native_acceptance===false&&r.checks_failed===0&&same(r.blockers,[])&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
  const publicTypes={};for(const m of input.sources[k].matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const start=m.index+m[0].length;publicTypes[t.module+"."+m[1]]=input.sources[k].slice(start,input.sources[k].indexOf(":=",start)).trim();}
  const examples=[...input.audits[k].matchAll(/^example\b/gm)].map(m=>{const start=m.index+m[0].length;return input.audits[k].slice(start,input.audits[k].indexOf(":=",start)).trim();});
  assert("target."+k+".complete_types",same(publicTypes,r.full_public_types)&&same(t.endpoints.map(e=>publicTypes[e]),examples)&&same(r.full_public_types,r.full_expanded_types));
  assert("target."+k+".query_inventory",same([...input.sources[k].matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints)&&same([...input.audits[k].matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints));
 }
 const leafMap=new Map(input.coreLeaves.map(x=>[x.path,x]));
 assert("snapshot.exact_four_changed_paths",same(input.coreDiff.map(x=>x.filename).sort(),input.corePaths.slice().sort())&&input.coreDiff.every(x=>x.status==="modified"));
 for(const g of input.originalGrafts){const a=leafMap.get(g.path);assert("original_graft."+g.path,!!a&&a.git_blob===g.git_blob&&a.bytes===g.bytes);}
 assert("original_grafts.count59",input.originalGrafts.length===59);
 const archives=input.coreLeaves.filter(x=>/\.(zip|tar\.gz)$/.test(x.path));assert("original_archives.count3",archives.length===3);
 assert("original.failure.retained",leafMap.get("evidence/run-51813272164-1/ORIGINAL_FAILURE.json")?.git_blob===input.failurePin.git_blob_sha1);
 assert("original.failure.no_acceptance",input.failure.status==="FIRST_COMPILE_FAILED_REDUNDANT_RFL_NO_ACCEPTANCES"&&input.failure.accepted_modules.length===0&&input.failure.source_objects_emitted===0&&input.failure.completed_target_acceptances===0);
 assert("original.finite34.unattempted",same(input.failure.unattempted_modules,[sc.targets[1].module]));
 assert("preparation.no_activator",input.workflowNames.filter(n=>/^research-serotine95-/.test(n)).every(n=>n==="research-serotine95-metadata.yml"));
 return{schema:"p196-r140-scalar-tactic-retry-static-v1",status:"STATIC_PASS_NATIVE_PENDING",baseline:input.baseline,source_snapshot:input.snapshot,checks_passed:checks.length,checks_failed:0,checks,controller_patch:cp,protected_top_level_count:a.length,protected_top_level:protectedBlocks,native_method_count:ma.length,workflow_unchanged:true,full_type_inventory_unchanged:true,new_target_descriptor_sha256:input.newHash,old_target_descriptor_sha256:input.oldHash,counts:{new_modules:2,new_endpoints:3,new_native_stages:6,old_modules:7},original_graft_count:59,archive_count:3,native_calls:0,accepted_proof_reruns:0,original_validator_calls:0,artifact_payload_reads:0,root_owned_ref_mutations:0};
}
