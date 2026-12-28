function verifyLeading716Native02Controls(input,G,H){
 const T=input.texts,J=k=>JSON.parse(T[k]),P=k=>G.textPin(T[k]);
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),checks=[];
 const ck=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
 for(const[key,p]of Object.entries(input.pins))ck("complete current ordinary input "+key,eq(P(key),p),p);
 const c=J("config"),o=J("current_outer"),old=J("baseline_outer"),plan=J("frozen_plan"),f=J("freeze"),api=J("API"),iv=J("inverse"),rt=J("runtime"),a=J("actual_admission"),publication=J("actual_publication"),whole=J("actual_original_whole"),contract=J("contract");
 ck("fixed ROOT159",c.fixed_parent.commit==="94723a897214b7340c2a12bdad8d52e01f45889a"&&c.fixed_parent.tree==="ea5a4b827e1659cb3cd35a31ebcd13b6b65f6ec1",c.fixed_parent);
 ck("exact current SOURCE02",c.actual_source.source.git_blob==="33ef4d12451c2064fc0b31e7c9c15c88109afb9d"&&eq(c.actual_source.source,P("source")),P("source"));
 ck("exact root source admission selected",eq(c.actual_source_admission,P("actual_admission"))&&eq(o.scope.actual_source_root_acceptance,P("actual_admission")),P("actual_admission"));
 for(const b of input.admission_bindings){let value=a;for(const key of b.path)value=value[key];ck("exact root authority field "+b.path.join("."),eq(value,b.expected),b.expected);}
 ck("admission root pin not provisional",/^[a-f0-9]{40}$/.test(c.actual_source_admission.git_blob)&&c.status==="ACTUAL_SOURCE02_ADMITTED_READY_FOR_CURRENT_CONTROL_REVIEW",c.status);
 const generated=eval("("+T.generator+")")({config:c,outer_text:T.baseline_outer,workflow_text:T.baseline_workflow,wrapper_text:T.baseline_wrapper,frozen_plan:plan},G);
 for(const [role,key]of [["outer","outer_text"],["workflow","workflow_text"],["wrapper","wrapper_text"]])ck("complete exact generated "+role,generated[key]===T["current_"+role],P("current_"+role));
 ck("complete exact generated inverse",eq(generated.inverse,iv),P("inverse"));
 function change(obj,groups,reverse){
  obj=JSON.parse(JSON.stringify(obj));
  for(const g of reverse?[...groups].reverse():groups){
   const path=g.path.split("."),last=path.pop();let at=obj;for(const k of path)at=at[k];
   ck("JSON "+(reverse?"reverse ":"forward ")+g.path,reverse?eq(at[last],g.after):(g.before_exists?eq(at[last],g.before):!Object.prototype.hasOwnProperty.call(at,last)),g.reason);
   if(reverse&&!g.before_exists)delete at[last];else at[last]=JSON.parse(JSON.stringify(reverse?g.before:g.after));
  }return obj;
 }
 ck("whole exact JSON forward",JSON.stringify(change(old,iv.outer_groups,false),null,2)+"\n"===T.current_outer,iv.outer_groups.length);
 ck("whole exact JSON inverse",JSON.stringify(change(o,iv.outer_groups,true),null,2)+"\n"===T.baseline_outer,iv.outer_groups.length);
 let wf=T.baseline_workflow;
 for(const g of iv.workflow_groups){
  ck("workflow literal group count "+g.reason,wf.split(g.before).length-1===g.occurrences,g.occurrences);
  ck("workflow intermediate before identity "+g.reason,eq(G.textPin(wf),g.before_pin),g.before_pin);
  const offsets=[];let at=wf.indexOf(g.before);while(at>=0){offsets.push(at);at=wf.indexOf(g.before,at+g.before.length);}
  ck("exact workflow group offsets "+g.reason,eq(offsets,g.offsets_utf16),offsets);
  wf=wf.split(g.before).join(g.after);ck("workflow intermediate after identity "+g.reason,eq(G.textPin(wf),g.after_pin),g.after_pin);
 }
 ck("whole exact workflow forward",wf===T.current_workflow,iv.workflow_groups.length);
 for(const g of [...iv.workflow_groups].reverse())wf=wf.split(g.after).join(g.before);
 ck("whole exact workflow inverse",wf===T.baseline_workflow,3);
 ck("three workflow groups only",iv.workflow_groups.length===3,3);
 ck("entire executed wrapper unchanged",T.current_wrapper===T.baseline_wrapper&&eq(P("current_wrapper"),c.baseline.wrapper),P("current_wrapper"));
 const extract=eval("("+T.header_extractor+")");let count=0;
 for(const file of api.function_files){
  const text=T[file.role==="wrapper"?"current_wrapper":"helper_"+file.role],spans=extract(text,G);
  ck("both complete function files "+file.role,eq(G.textPin(text),file.before)&&eq(file.before,file.after)&&file.whole_file_unchanged===true,file.after);
  ck("complete function count "+file.role,spans.length===file.declaration_count,spans.length);
  for(const span of spans){
   const row=api.functions.find(x=>x.role===file.role&&x.name===span.name);
   ck("full unchanged API function "+file.role+"."+span.name,!!row&&eq(row.before,span)&&eq(row.after,span)&&row.header_unchanged===true&&row.whole_body_unchanged===true,span.pin);
   ck("exact signature and containment "+file.role+"."+span.name,text.slice(span.start_utf16,span.header_end_utf16)===span.header&&span.header_end_utf16<=span.end_utf16&&span.header_end_utf16===span.start_utf16+span.header.length,span.header);
   ck("exact definition body "+file.role+"."+span.name,text.slice(span.start_utf16,span.end_utf16)===span.text&&eq(G.textPin(span.text),span.pin),span.pin);count++;
  }
 }
 ck("all65 executable bodies and headers unchanged",count===65&&api.function_count===65&&api.unchanged_function_count===65&&api.all_headers_unchanged===true,65);
 for(const[role,p]of Object.entries(api.unchanged_helpers))ck("unchanged complete helper "+role,eq(P("helper_"+role),p),p);
 ck("all resource ceilings unchanged",eq(o.limits,old.limits)&&eq(o.limits,api.limits)&&eq(plan.limits,old.limits.original_proof_stage_limits),o.limits);
 ck("accepted input transport runtime unchanged",eq(o.accepted_input,old.accepted_input)&&eq(o.intake_transport,old.intake_transport)&&eq(o.runtime_artifact,old.runtime_artifact),o.accepted_input);
 ck("actual freeze and plan input exact",eq(f.actual_input,o.accepted_input)&&eq(plan.native_input,o.accepted_input),f.actual_input);
 ck("actual one target two endpoints",plan.target_order.length===1&&eq(plan.target_order,o.proof.target_order)&&o.proof.target_count===1&&o.proof.endpoint_count===2&&eq(o.proof.endpoint_counts,[2])&&f.printed_endpoints===2&&f.target_count===1,plan.target_order);
 const target=plan.target_order[0],mod=plan.modules[target];
 ck("all target bytes endpoints imports options frozen",mod.sha256===P("source").sha256&&mod.bytes===P("source").bytes&&eq(mod.endpoints,api.source.endpoints)&&eq(mod.imports,api.source.source_direct_imports)&&eq(mod.options,api.source.source_options),mod);
 ck("no raw forbidden source token",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(T.source),"Existing strict gate unchanged.");
 ck("actual complete source declarations bound",eq(api.source.source_declarations,J("source_API").declarations)&&eq(api.source.public_types,J("source_API").public_types)&&api.source.source_text===T.source,"Source mathematics not re-reviewed.");
 ck("source and both public type records unchanged",eq(api.source.source,P("source"))&&J("source_API").public_types.length===2,"Current genuine reused.");
 ck("exact actual LOCAL commit/tree",o.proof.source_commit===f.source_commit&&o.proof.source_tree===f.source_tree&&c.actual_source.commit===f.source_commit&&c.actual_source.tree===f.source_tree,"No remote LOCAL GET.");
 ck("exact actual frozen plan",eq(P("frozen_plan"),c.actual_source.source_plan)&&o.proof.plan_bytes===P("frozen_plan").bytes&&o.proof.plan_sha256===P("frozen_plan").sha256&&o.proof.plan_path===f.source_plan.path&&f.source_input_plan_sha256===P("frozen_plan").sha256,P("frozen_plan"));
 ck("exact current freeze receipt",eq(P("freeze"),c.actual_source.freeze)&&eq(api.source.actual_freeze,f)&&eq(o.scope.original_freeze_receipt,P("freeze")),P("freeze"));
 ck("exact opaque bundle metadata",o.proof.source_bundle.bytes===f.bundle.bytes&&o.proof.source_bundle.sha256===f.bundle.sha256&&c.actual_source.bundle.git_blob==="793ff124cec648d57fada3233c03d54f16f7cdc3"&&f.bundle.bytes===5384605,c.actual_source.bundle);
 ck("same101 exact accepted supplier records",Object.keys(J("required101").records).length===101&&eq(api.source.required_records,J("required101").records)&&eq(J("source_dependencies").records,J("required101").records)&&eq(c.required101,P("required101")),101);
 const map=J("crop_map");
 for(const[name,record]of Object.entries(J("required101").records))ck("current complete accepted record "+name,eq(record,map[name]),record.object_sha256);
 ck("same623 map and root input",Object.keys(map).length===623&&P("crop_map").sha256===o.accepted_input.modules_sha256&&P("crop_receipt").sha256===o.accepted_input.intake_receipt_sha256&&P("crop_plan").sha256===o.accepted_input.source_plan_sha256,623);
 ck("one pending target absent from accepted map",!(target in map),target);
 ck("root original full audit reused exactly",whole.status==="PASS"&&whole.check_count===438&&whole.checks.every(x=>x.pass===true)&&whole.file_count===393&&whole.graft===c.original_source.subtree.tree,P("actual_original_whole"));
 ck("complete original publication retained",publication.files.length===393&&eq(c.original_source.publication,P("actual_publication"))&&publication.original_run===52240269960&&publication.publisher_run===52247252233,393);
 ck("SOURCE02 producer ownlog unrequested",c.original_source.producer.ownlog==="UNREQUESTED_UNNECESSARY"&&o.scope.original_preparation.own_log==="UNREQUESTED_UNNECESSARY","Producer log was not acquired.");
 ck("collector ownlog and original source archives consumed",c.original_source.collector.ownlog==="CONSUMED_FOREVER"&&c.original_source.artifacts.length===2&&c.original_source.artifacts.every(x=>x.disposition==="CONSUMED_FOREVER"),c.original_source.artifacts);
 ck("actual source-only before native",f.compiler_invocations===0&&f.checker_invocations===0&&f.all_new_targets_uncompiled===true&&o.scope.new_gate_invoked===false&&o.scope.new_targets_verified===0&&o.scope.actual_native_result===null&&c.actual_native_result===null,"No native acceptance.");
 ck("same pinned compiler and official checker",o.proof.compiler_sha256===old.proof.compiler_sha256&&o.proof.checker_sha256===old.proof.checker_sha256&&o.proof.checker_source_commit===old.proof.checker_source_commit,"Inherited exact toolchain.");
 for(const[field,key]of [["controller_sha256","gate"],["utility_sha256","utility"],["intake_sha256","validator"]])ck("exact proof helper "+field,o.proof[field]===P("helper_"+key).sha256,P("helper_"+key));
 const selectors=[...T.current_workflow.matchAll(/^            \/([^\n]+)$/gm)].map(x=>x[1]).sort();
 ck("87 complete runtime selectors",rt.count===87&&rt.paths.length===87&&eq(selectors,rt.paths.map(x=>x.path).sort()),87);
 const prior=new Map(J("baseline_runtime").paths.map(x=>[x.path,x]));
 let inherited=0;
 for(const row of rt.paths){
  ck("runtime descriptor complete "+row.path,/^[a-f0-9]{40}$/.test(row.pin.git_blob)&&/^[a-f0-9]{64}$/.test(row.pin.sha256)&&Number.isSafeInteger(row.pin.bytes)&&row.mode==="100644"&&row.type==="blob",row.pin);
  if(row.origin==="UNCHANGED_EXACT_ROOT159_LEAF"){inherited++;ck("complete inherited runtime identity "+row.path,!!prior.get(row.path)&&eq(row.pin,prior.get(row.path).pin),row.pin);}
 }
 ck("78 inherited and nine current leaves",inherited===78&&rt.new_controls===9&&rt.inherited===78,78);
 ck("current direct source aliases",o.proof.source_bundle.path===c.control_directory+"/assets/seven_sixteen_crop623_source.bundle"&&rt.paths.some(x=>x.path===o.proof.source_bundle.path&&x.pin.git_blob===c.actual_source.bundle.git_blob&&x.opaque===true)&&rt.paths.some(x=>x.path===c.control_directory+"/assets/FREEZE_RECEIPT.json"&&eq(x.pin,P("freeze"))),"Direct checked-out source leaves.");
 for(const alias of o.scope.runtime_source_materialization.aliases){
  const row=rt.paths.find(x=>x.path===alias.path),original=publication.files.find(x=>x.path===alias.origin_path);
  ck("current direct alias origin "+alias.path,!!row&&row.origin_path===alias.origin_path,alias.origin_path);
  ck("complete published original alias identity "+alias.path,!!original&&original.git_blob_sha===row.pin.git_blob&&original.sha256===row.pin.sha256&&original.bytes===row.pin.bytes,original);
  ck("current SOURCE02 alias origin is inside audited graft "+alias.path,alias.origin_path.startsWith(c.original_source.subtree.path+"/original_output/freeze/"),c.original_source.subtree.path);
 }
 ck("current branch workflow cohort binding",o.branch===c.branch&&o.workflow_path===c.workflow&&o.cohort_id==="seven_sixteen02"&&o.scope.dispatch.branch===c.branch&&o.scope.dispatch.workflow===c.workflow&&o.scope.native_prefix==="e8-native-fixed-crop623-seven_sixteen02-",c.branch);
 ck("workflow current outer digest",T.current_workflow.includes("WRAPPER_PLAN_SHA256: '"+P("current_outer").sha256+"'"),P("current_outer"));
 ck("workflow unchanged wrapper size digest guard",T.current_workflow.includes("plan['wrapper']['sha256']=='"+P("current_wrapper").sha256+"'")&&T.current_workflow.includes("plan['wrapper']['bytes']=="+P("current_wrapper").bytes),P("current_wrapper"));
 ck("first-attempt workflow and limits",T.current_workflow.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'")&&T.current_workflow.includes("    timeout-minutes: 360")&&[...T.current_workflow.matchAll(/^        timeout-minutes: (\d+)$/gm)].reduce((n,m)=>n+Number(m[1]),0)===359,{job:360,steps:359});
 ck("contract selects current source actual input",eq(contract.source,P("source"))&&eq(contract.actual_source_admission,P("actual_admission"))&&eq(contract.required101,P("required101"))&&contract.accepted_dependencies_recompiled===0&&contract.accepted_dependencies_replayed===0&&contract.actual_native_result===null,"Input-only accepted suppliers.");
 ck("complete API source authority",eq(api.source.actual_freeze_admission,P("actual_admission"))&&eq(api.source.frozen_plan,P("frozen_plan"))&&eq(api.source.source_API,P("source_API"))&&eq(api.source.source_genuine,P("source_genuine_report")),api.source.actual_freeze_admission);
 ck("all forbidden author actions zero",Object.values(c.actions).every(x=>x===0),c.actions);
 const b=J("baseline_preflight_checks"),r=J("collected_binding_checks");
 ck("retained baseline checks explicitly qualified",b.status==="PASS_EXECUTED_BASELINE_AND_PLANNED_SOURCE_BINDINGS_ACTUAL_FREEZE_PENDING"&&b.check_count===1605&&b.checks.every(x=>x.pass),1605);
 ck("retained original-binding checks explicitly qualified",r.check_count===119&&r.checks.every(x=>x.pass)&&r.actual_source_admission===null,119);
 return{schema:"p196.e8.leading716-native02.author-static-checks.v1",status:"PASS_CURRENT_SOURCE_CONTROL_AND_INPUT_BINDINGS",current_check_count:checks.length,checks,reused_baseline_checks:1605,reused_original_binding_checks:119,total_author_static_checks:checks.length+1605+119,source_compiled:false,native_result:null,original_requests:0,opaque_body_reads:0,LOCAL_remote_gets:0,ref_actions:0,runtime_actions:0};
}
