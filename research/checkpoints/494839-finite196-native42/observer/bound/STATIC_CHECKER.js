/* Deterministic static binding review only. No observeFinite196Native42 invocation or member acquisition. */
function checkNative42BoundObserver(d,H){
 const checks=[],findings=[],eq=H.equal,enc=v=>JSON.stringify(v,null,2)+"\n";
 const ok=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)findings.push({check:name});};
 const same=(name,a,b)=>ok(name,eq(a,b)),parse=k=>JSON.parse(d[k].raw),pin=k=>d[k].pin;
 for(const k of Object.keys(d).sort())same("Whole immutable input "+k,H.textPin(d[k].raw),pin(k));
 const p=parse("plan"),u=parse("unbound_plan"),m=parse("manifest"),v=parse("inverse"),input=parse("input");
 const c=parse("custody"),r=parse("run"),jobs=parse("jobs"),res=parse("result"),inv=parse("inventory"),a=parse("activation"),sa=parse("saved_activation");
 const rb=parse("member_readback"),pb=parse("path_readback"),stage=parse("stage_readback"),pe=parse("publisher_entry"),pr=parse("publisher_result");
 const peer=parse("control_peer"),release=parse("release"),z=parse("zero41"),tr=parse("transport_receipt"),gr=parse("predicate_receipt"),hj=parse("root_history_join"),ui=parse("unbound_interface");
 same("Exact bound plan schema",p.schema,"P196_FINITE196_NATIVE42_OBSERVER_PLAN_V1");
 same("Exact bound preparation status",p.status,"BOUND_CURRENT_NATIVE42_ORIGINAL_EVIDENCE_PENDING_ROOT_OBSERVATION");
 same("Exact six-document input schema",input.schema,"P196_FINITE196_NATIVE42_OBSERVER_INPUT_V1");
 same("Input exact document key set",Object.keys(input.documents).sort(),["activation","custody","inventory","jobs","result","run"]);
 for(const k of ["run","jobs","result","inventory","activation","custody"]){same("Exact input wrapper "+k,input.documents[k],d[k]);same("Plan current document "+k,p.current_original_evidence.documents[k],pin(k));}
 same("Source inverse old pin",v.source.before,pin("unbound_source"));same("Source inverse current pin",v.source.after,pin("source"));
 same("One exact source region",v.source.regions.length,1);
 const region=v.source.regions[0];
 same("Old source pin literal",region.before,"const EXPECTED_PLAN="+JSON.stringify(pin("unbound_plan"))+";");
 same("Current source pin literal",region.after,"const EXPECTED_PLAN="+JSON.stringify(pin("plan"))+";");
 same("One old source occurrence",d.unbound_source.raw.split(region.before).length,2);
 same("One current source occurrence",d.source.raw.split(region.after).length,2);
 same("Complete source forward inverse",d.unbound_source.raw.replace(region.before,region.after),d.source.raw);
 same("Complete source reverse inverse",d.source.raw.replace(region.after,region.before),d.unbound_source.raw);
 same("Plan inverse old pin",v.plan.before,pin("unbound_plan"));same("Plan inverse current pin",v.plan.after,pin("plan"));
 same("Exact changed plan fields",v.plan.top_level_changes.map(x=>x.field),["status","frozen","original_activation","expected_run","qualification","unbound_fields","root_stage_readback","current_publication_history","complete_validation_preflight","current_original_evidence","current_origin_binding","transport_preflight","native41_zero_entry_history","historical_native42_unbound_preparation"]);
 const forward=JSON.parse(d.unbound_plan.raw),backward=JSON.parse(d.plan.raw);
 for(const x of v.plan.top_level_changes){
   same("Plan region old "+x.field,Object.prototype.hasOwnProperty.call(u,x.field),x.before_exists);
   same("Plan region current "+x.field,Object.prototype.hasOwnProperty.call(p,x.field),x.after_exists);
   if(x.before_exists)same("Plan region whole old value "+x.field,u[x.field],x.before);
   if(x.after_exists)same("Plan region whole current value "+x.field,p[x.field],x.after);
   if(x.after_exists)forward[x.field]=x.after;else delete forward[x.field];
   if(x.before_exists)backward[x.field]=x.before;else delete backward[x.field];
 }
 same("Complete plan forward bytes",enc(forward),d.plan.raw);same("Complete plan reverse bytes",enc(backward),d.unbound_plan.raw);
 for(const k of v.unchanged_plan_top_level_fields)same("Literal unaffected plan field "+k,p[k],u[k]);
 same("Inverse exact input pin",v.input,pin("input"));same("No custody schema adapter",v.no_source_schema_adapter,true);
 same("Retained unbound source",p.historical_native42_unbound_preparation.source,pin("unbound_source"));
 same("Retained unbound plan",p.historical_native42_unbound_preparation.plan,pin("unbound_plan"));
 same("Retained unbound interface",p.historical_native42_unbound_preparation.interface,pin("unbound_interface"));
 same("Genuine unbound fields count",u.unbound_fields.length,12);
 for(const key of u.unbound_fields){let old=u,cur=p;for(const part of key.split(".")){old=old[part];cur=cur[part];}same("Genuine null baseline "+key,old,null);ok("Actual binding assigned "+key,cur!==null&&cur!==undefined);}
 same("Current unbound slots empty",p.unbound_fields,[]);
 same("All frozen manifest rows literal",p.targets,m.build_order);same("All frozen baseline fields literal",p.baseline,m.baseline);
 same("Current frozen counts",p.counts,{copied_providers:211,copied_object_bytes:120604416,new_sources:6,source_bytes:98195,drivers:6,driver_bytes:13666,public_types:19,ordered_audits:19});
 same("Unchanged current exclusions",p.excluded_source_count,1158);
 same("Whole retained proof manifest pin",p.frozen.manifest,pin("manifest"));
 same("Literal prior runtime",p.expected_runtime,u.expected_runtime);same("Literal axiom allowlist",p.allowed_axioms,u.allowed_axioms);
 same("Literal whole input marker",p.expected_inputs_verified,u.expected_inputs_verified);
 same("Literal whole restore marker",p.expected_restore,u.expected_restore);
 same("Exact full211 projected rows",p.expected_restore.providers.length,211);
 for(let i=0;i<211;i++)same("Literal retained provider row "+i,p.expected_restore.providers[i],u.expected_restore.providers[i]);
 for(const t of p.targets){
   same("Whole target "+t.index,t,u.targets[t.index]);ok("Fresh source absent retained211 "+t.index,!p.expected_restore.providers.some(x=>eq(x.source,t.source)));
 }
 same("Frozen manifest execution separation",p.frozen_manifest_identity,u.frozen_manifest_identity);
 same("Proof manifest schema remains41",m.schema,"P196_FINITE196_NATIVE41_MANIFEST_V1");
 same("Actual workflow is42",p.workflow_path,".github/workflows/research-494839-finite196-native42-once.yml");
 same("Actual checkpoint is42",p.checkpoint_root,"research/checkpoints/494839-finite196-native42");
 ok("Numeric native311 runtime literal",d.source.raw.includes('const suffix="/native311-runtime-"+run.id+"/lean-4.19.0-linux/bin/lean";'));
 ok("No blind42 numeric runtime",!d.source.raw.includes("native421-runtime-")&&!d.source.raw.includes("native42-runtime-"));
 same("Root control peer status",peer.status,"CLOSED_COMPACT_FINITE196_NATIVE42_CONTROL");
 same("Root release status",release.status,"ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH");
 for(const k of ["controller","manifest","workflow"]){same("Actual peer "+k,peer.subject[k],p.frozen[k]);same("Actual release "+k,release[k],p.frozen[k]);same("Actual publication entry "+k,pe[k],p.frozen[k]);same("Published activation "+k,a[k],p.frozen[k]);}
 same("Actual peer pin",p.frozen.control_peer,pin("control_peer"));same("Actual release pin",p.frozen.release,pin("release"));
 same("Flat release peer",release.peer,pin("control_peer"));same("Activation peer",a.peer,pin("control_peer"));same("Activation release",a.release,pin("release"));
 same("Whole published activation",p.original_activation,a);same("Full activation identity",p.frozen.activation,pin("activation"));
 same("Saved activation exact logical value",a,sa);ok("Original activation serializations distinct",d.activation.raw!==d.saved_activation.raw);
 same("Saved activation inventory pin",inv.files.find(x=>x.path==="ACTIVATE.json")?.pin,pin("saved_activation"));
 same("Run full identity",r.id,53290980470);same("Job sole count",jobs.jobs.length,1);same("Job identity",jobs.jobs[0].id,165035133372);
 same("Run exact head",r.head_sha,"565d9561bfa842de20c3a27aaa20b37bd3a967cb");same("Run repository",r.repository.full_name,"taco-jpg/p196-algorithm");
 same("Run workflow",r.path,p.workflow_path);same("Run branch",r.head_branch,"main");same("Run event",r.event,"push");same("Run status",r.status,"completed");
 same("Run attempt",r.run_attempt,1);same("Run number",r.run_number,1);same("Job status",jobs.jobs[0].status,"completed");same("Job source step count",jobs.jobs[0].steps.filter(x=>x.name===p.expected_run.source_step).length,1);
 same("Plan exact expected run",p.expected_run,{...u.expected_run,id:r.id,head:r.head_sha,stage:pr.parent,job_id:jobs.jobs[0].id});
 same("Current custody origin",c.origin,{run_id:r.id,job_id:jobs.jobs[0].id,head:r.head_sha,stage:pr.parent,attempt:1,run_number:1});
 same("Publisher exact entry",p.current_publication_history.entry,pin("publisher_entry"));same("Publisher exact result",p.current_publication_history.result,pin("publisher_result"));
 same("No invented publisher receipt",p.current_publication_history.separate_publisher_receipt,null);
 same("Publisher returned head",pr.commit,r.head_sha);same("Publisher returned stage",pr.parent,p.expected_run.stage);same("Publisher actual activation",pr.activation,pin("activation"));same("Publisher actual success",pr.ref.success,true);
 same("Actual stage readback",p.root_stage_readback,pin("stage_readback"));same("Publisher stage readback",pe.stage_readback,pin("stage_readback"));
 same("Stage immutable commit",stage.commit,pr.parent);same("Stage complete mismatches",stage.mismatches,0);
 for(const [path,k] of [["CONTROLLER.py","controller"],["MANIFEST.json","manifest"],["PEER.json","control_peer"],["ROOT_RELEASE.json","release"]]){const row=stage.checks.find(x=>x.path===p.checkpoint_root+"/"+path);ok("Stage exact artifact "+path,row?.matched===true&&row.sha===p.frozen[k].git_blob);}
 same("Current custody schema",c.schema,"P196_ROOT_NATIVE42_ORIGINAL_CUSTODY_V1");
 same("Current custody status",c.status,"COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING");
 same("Whole current custody bound",p.current_original_evidence.custody_record,c);same("Current custody immutable identity",p.current_original_evidence.custody,pin("custody"));
 for(const k of ["run","jobs","result","inventory"])same("Custody authenticated "+k,c[k],pin(k));
 same("Custody published activation",c.activation_published,pin("activation"));same("Custody saved activation",c.activation_saved,pin("saved_activation"));
 same("Custody activation equal flag",c.activation_values_equal,true);same("Custody whole member readback",c.member_readback,pin("member_readback"));
 same("Custody physical path readback",c.physical_readback,pin("path_readback"));same("Custody no findings",c.findings,[]);
 same("Custody source provenance count",c.source_compiler_invocations,5);same("Custody current type count",c.imported_type_compiler_invocations,3);
 same("Custody reported passes pending observation",c.source_and_full_type_passes,3);same("Custody reported full types",c.public_types_passed,9);
 same("Custody reported rejected sources",c.rejected_source_count,2);same("Custody reported explicit uninvoked",c.uninvoked_source_count,1);
 same("Custody no admissions claimed",c.admissions_claimed,0);same("Custody no prior provider compile",c.prior_provider_compiler_invocations,0);
 same("Sole original log request",c.original_log_requests,1);same("Exact original log identity",c.original_log.git_blob,"2e6d91ae9107ea17712406375f2014b2089cdd42");
 same("Exact physical original checkpoint",c.physical_checkpoint.commit,"7b1c72300be61392dda59bf551242be6a3cf3943");
 same("Complete physical checkpoint bound",p.current_original_evidence.physical_checkpoint,c.physical_checkpoint);
 same("Complete physical readback bound",p.current_original_evidence.physical_readback,pin("path_readback"));
 same("Physical path readback commit",pb.commit,c.physical_checkpoint.commit);same("Physical path readback tree",pb.tree,c.physical_checkpoint.tree);same("Physical path readback parent",pb.parent,c.physical_checkpoint.parent);same("Physical path readback mismatches",pb.mismatches,0);
 same("Physical current original prefix",c.physical_checkpoint.prefix,p.checkpoint_root+"/original");
 same("Exact result schema",res.schema,"P196_FINITE196_NATIVE42_RESULT_V1");same("Original result inventory",res.inventory,pin("inventory"));same("Original result run",res.run_id,r.id);same("Original result head",res.head,r.head_sha);
 same("Result/inventory raw tree",res.raw_tree,inv.raw_tree);same("Result/custody raw tree",res.raw_tree,c.raw_tree);same("Measured raw tree",res.raw_tree,"53588401e1cc7f9e05adad17223f9b2afc923592");
 same("Inventory exact count",inv.files.length,65);same("Inventory reported count",inv.file_count,65);same("Inventory exact bytes",inv.total_bytes,3922783);
 same("Inventory byte sum",inv.files.reduce((n,x)=>n+x.pin.bytes,0),inv.total_bytes);same("Inventory unique blobs",new Set(inv.files.map(x=>x.pin.git_blob)).size,inv.unique_blob_count);
 same("Root member readback schema",rb.schema,"P196_NATIVE42_WHOLE_ORIGINAL_MEMBER_READBACK_V1");same("Root member readback status",rb.status,"ALL65_WHOLE_BODIES_MATCH");
 same("Root member readback exact inventory",rb.inventory,pin("inventory"));same("Root member readback exact origin",rb.origin,{run_id:r.id,job_id:jobs.jobs[0].id,head:r.head_sha});
 same("Root member readback physical commit",rb.physical_checkpoint,c.physical_checkpoint.commit);same("Root member readback physical prefix",rb.physical_prefix,c.physical_checkpoint.prefix);
 same("Root member readback total files",rb.files,65);same("Root member readback rows",rb.rows.length,65);same("Root member readback total bytes",rb.total_bytes,3922783);same("Root member readback findings",rb.findings,[]);
 same("Root six binary members",rb.binary_files,6);same("Root59 text members",rb.UTF8_files,59);same("Root52 unique text bodies",rb.UTF8_unique_blobs,52);
 const inventoryByPath=new Map(inv.files.map(x=>[x.path,x])),rbByPath=new Map(rb.rows.map(x=>[x.path,x]));
 same("Root readback unique paths",rbByPath.size,65);same("Root readback complete exact paths",[...rbByPath.keys()].sort(),[...inventoryByPath.keys()].sort());
 for(const path of [...inventoryByPath.keys()].sort()){
   const original=inventoryByPath.get(path),row=rbByPath.get(path);
   same("Root attested exact whole member pin "+path,row?.pin,original.pin);
   same("Root attested whole member read "+path,row?.whole_read,true);
   same("Root attested member physical commit "+path,row?.commit,c.physical_checkpoint.commit);
   same("Root attested member strict encoding "+path,row?.encoding,row?.kind==="binary"?"strict_base64":"UTF8");
 }
 same("Retained full211 authority pin",c.current_authority.providers,p.prior_actual_authority.native40_actual_authority.providers);
 same("Retained current1158 pin",c.current_authority.current,p.prior_actual_authority.native40_actual_authority.current);
 same("Retained actual adoption pin",c.current_authority.adoption,p.prior_actual_authority.adoption);
 same("Retained ratification pin",c.current_authority.ratification,p.prior_actual_authority.ratification);
 same("Root additive history join status",hj.findings,[]);same("Root additive history count",hj.comparisons,100);same("Root additive history source untouched",hj.source_updates_applied,false);
 same("Current retained root-history pin",p.current_origin_binding.root_history_join,pin("root_history_join"));
 same("Native41 exact closed custody join",p.native41_zero_entry_history.root_closure,pin("zero41"));same("Native41 closed status",z.status,"CLOSED_ORIGINAL_NO_SOURCE_OR_TYPE_ENTRY");
 same("Retained actual predicate receipt",p.complete_validation_preflight.receipt,pin("predicate_receipt"));same("Retained actual predicate evaluations",p.complete_validation_preflight.require_evaluations,4381);
 same("No duplicate predicate invocation",p.complete_validation_preflight.duplicate_predicate_evaluation,false);
 same("Current transport receipt",p.transport_preflight.root_receipt,pin("transport_receipt"));same("Actual transport status",tr.status,"ACTUAL_EXACT_TRANSPORT_PASS");
 same("Publisher previous zero-entry custody",pe.original41_noentry,pin("zero41"));same("Publisher actual transport",pe.transport,pin("transport_receipt"));
 same("Actual observer preparation count",p.execution.actual_observer_invocations,0);same("No observer old endpoint requests",p.execution.old_original_endpoint_requests,0);
 same("Unbound interface retained379 result",ui.static.comparisons,379);
 const bd={};for(const k of Object.keys(d).filter(k=>!["builder","source","plan","input","inverse"].includes(k)).sort())bd[k]=d[k];
 const rebuilt=Function(d.builder.raw+";return bindFinite196Native42Observer;")()(bd,H);
 same("Pure builder exact plan bytes",rebuilt.planRaw,d.plan.raw);same("Pure builder exact source bytes",rebuilt.sourceRaw,d.source.raw);same("Pure builder exact six-document input bytes",rebuilt.inputRaw,d.input.raw);same("Pure builder exact complete inverse",rebuilt.inverse,v);
 return{schema:"P196_NATIVE42_BOUND_OBSERVER_STATIC_V1",status:findings.length?"FINDINGS":"CLOSED_PREPARATION_PENDING_ROOT_OBSERVER",subject:{source:pin("source"),plan:pin("plan"),input:pin("input"),inverse:pin("inverse")},comparisons:checks.length,checks,findings,whole_input_count:Object.keys(d).length,whole_input_bytes:Object.values(d).reduce((n,w)=>n+w.pin.bytes,0),ordering:"Input roles and member paths are sorted lexically before emitting checks; wrapper insertion order cannot affect this result.",scope:"Complete source/plan inverse, exact actual document/custody/publication joins and Root whole-member attestations only. Current member bytes are not acquired and the actual observer is not invoked.",actual_calls:{observer:0,adopter:0,native:0,source:0,type:0,original_endpoint:0,refs:0}};
}
