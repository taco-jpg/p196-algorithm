function review244Metadata(c,H){
const rows=[],canon=x=>H.canon(x),same=(a,b)=>canon(a)===canon(b);
const add=(name,pass,detail=null)=>rows.push({name,pass:!!pass,...(detail===null?{}:{detail})});
const eq=(name,a,b)=>add(name,same(a,b),same(a,b)?null:{actual:a,expected:b});
const fp=H.fingerprint,files=c.files,P=p=>JSON.parse(files[p]);
const pinCore=p=>({bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob_sha1,mode:p.mode||"100644"});
const bind=(name,path,pin)=>eq(name,fp(files[path]),pinCore(pin));
const d=c.descriptor,index=c.index,rb=c.readback,bodyNames=Object.keys(files);
eq("complete current61 member count",index.members.length,61);
eq("complete current29 and direct32 roles",[index.members.filter(x=>x.role==="current_preparation").length,index.members.filter(x=>x.role==="direct_immutable_reference").length],[29,32]);
eq("whole body map exactly the complete member paths",bodyNames.sort(),index.members.map(x=>x.path).sort());
eq("index paths unique",new Set(index.members.map(x=>x.path)).size,61);
for(const m of index.members){const observed=fp(files[m.path]);add("whole current origin "+m.path,same(observed,pinCore(m))&&m.origin.kind==="standalone_git_blob"&&m.origin.blob_sha===m.git_blob_sha1&&m.origin.repository==="taco-jpg/p196-algorithm",{git_blob_sha1:observed.git_blob_sha1,bytes:observed.bytes});}
eq("whole retained author readback rows",rb.members.map(x=>({path:x.path,...pinCore(x)})),index.members.map(x=>({path:x.path,...pinCore(x)})));
eq("exact current25 carrier count",Object.keys(c.carrier.files).length,25);
add("all current carrier bodies equal current exact origins",Object.entries(c.carrier.files).every(([p,b])=>files[p]===b));
add("no operative ACTIVATION.json or live workflow in disabled packet",bodyNames.every(p=>p!=="ACTIVATION.json"&&!p.startsWith(".github/")));
const descMap={main:"AUTHOR_CURRENT_PREPARATION.json",runner:"HOSTED_RUNNER.py",workflow:"HOSTED_WORKFLOW.yml.txt",inputs:"INPUT_BINDINGS.json",activation_template:"ACTIVATION.TEMPLATE.json",exact_executable_delta:"EXACT_CONTROLLER_DELTA.json",pending_actual_binding_delta:"PENDING_TO_FINAL_RUNNER_DELTA.json",exact_metadata_delta:"EXACT_METADATA_DELTA.json",source:"source/OneEightLow111FourBaseTwoLowerOne.lean.txt",full_audit:"source/OneEightLow111FourBaseTwoLowerOneAudit.lean.txt",genuine_source_peer:"source_peer/CURRENT_SOURCE_REVIEW.json"};
for(const [k,path]of Object.entries(descMap))bind("descriptor current "+k,path,d[k]);
for(const [k,name]of [["bounded_origin_index","index"],["current25_body_carrier","carrier"],["whole_readback","readback"]])eq("descriptor whole sidecar "+k,pinCore(d[k]),fp(c.sidecarTexts[name]));
const inp=P("INPUT_BINDINGS.json"),t=P("TARGET_SPECIFICATION.json"),a=P("ACTIVATION.TEMPLATE.json"),q=P("QUERY_INVENTORY.json"),req=P("ROOT_ACTIVATION_REQUIREMENTS.json"),sourceAuth=P("CURRENT_SOURCE_AUTHORITY.json"),base=P("BASELINE_ACTUAL_BINDINGS.json"),account=P("CURRENT_PREPARATION_ACCOUNTING.json"),sup=P("ACTUAL242_SUPPLIER_JOIN.json");
for(const [name,pin]of Object.entries(inp.pins))bind("complete current input pin "+name,inp.pin_paths[name],pin);
eq("all input pin paths exactly supplied",Object.keys(inp.pins).sort(),Object.keys(inp.pin_paths).sort());
const runner=files["HOSTED_RUNNER.py"],workflow=files["HOSTED_WORKFLOW.yml.txt"];
const targets=JSON.parse(runner.split("\n").find(s=>s.startsWith("TARGETS = ")).slice(10));
eq("entire ordered target row equals current TARGET_SPECIFICATION",inp.ordered_targets,[t]);
eq("entire runner target equals current TARGET_SPECIFICATION",targets,[t]);
eq("descriptor exact target public and literal arities",[d.current_target_queries.public_arities,d.current_target_queries.full_literal_arities],[[17,17],[17,17]]);
eq("query inventory complete arities",[q.public_arities,q.full_literal_arities],[[17,17],[17,17]]);
for(const k of ["source_commands","source_queries","audit_commands","audit_queries","literal_declarations"])eq("query inventory exact "+k,q[k],t[k]);
eq("query counts full4+4",[q.source_output_count,q.audit_output_count,q.total_ordered_outputs,q.literal_declarations],[4,4,8,2]);
eq("actual LiteralAudit namespace",q.audit_namespace,"P196.Research.OneEightLow111FourBaseTwoLowerOneLiteralAudit");
eq("unchanged physical audit alias",q.physical_native_audit_filename,"OneEightLow111FourBaseTwoLowerOneAudit.lean");
add("current descriptive source and audit sizes",q.compile_gate.includes("18356-byte")&&q.full_literal_audit_gate.includes("35825-byte"));
eq("query allowed axioms exact",q.allowed_axioms,["propext","Classical.choice","Quot.sound"]);eq("sorryAx remains forbidden",q.forbidden_axioms,["sorryAx"]);
eq("source status source-only with admitted supplier",sourceAuth.status,"GENUINE_CAP189_21_TARGET_NATIVE_PENDING_SUPPLIER_ACTUALLY_ADMITTED");
bind("current source authority source","source/OneEightLow111FourBaseTwoLowerOne.lean.txt",sourceAuth.source);
bind("current source authority full audit","source/OneEightLow111FourBaseTwoLowerOneAudit.lean.txt",sourceAuth.full_audit);
bind("current source authority genuine peer","source_peer/CURRENT_SOURCE_REVIEW.json",sourceAuth.genuine_peer);
bind("current supplier preserved source","reference/actual242repair01/OneEightLow111FourLowerFiniteExit.lean",sourceAuth.current_expected_supplier_source);
bind("current supplier preserved audit","reference/actual242repair01/OneEightLow111FourLowerFiniteExitAudit.lean",sourceAuth.current_supplier_full_audit);
bind("current supplier statement-preservation peer","reference/actual242repair01/GENUINE_SOURCE_REVIEW.json",sourceAuth.current_supplier_statement_preservation_peer);
eq("retained189/21 source suite not rerun",[sourceAuth.comparisons,sourceAuth.assessments,sourceAuth.source_review_or_scalar_suite_repeated],[189,21,false]);
eq("original failed-parent note remains historical",sourceAuth.original_peer_parent_ce794_and_pending_note_are_historical,true);
eq("entire current source authority copied into template by exact pin",a.current_source_authority,fp(files["CURRENT_SOURCE_AUTHORITY.json"]));
eq("actual baseline repeated consistently in input",inp.reused_control_baseline,base);
eq("actual baseline repeated consistently in template",a.executed_baseline,base);
eq("actual baseline remains original failed242",base.status,"ACTUALLY_EXECUTED242_ENGINE_ORIGINAL_SOURCE_FAILED");
const consumed=P("reference/baseline242/CONSUMED_ACTIVATION.json");
bind("actual baseline consumed activation","reference/baseline242/CONSUMED_ACTIVATION.json",base.consumed_activation);
eq("actual consumed runner SHA",consumed.approved_runner_sha256,base.runner.sha256);
eq("actual consumed workflow SHA",consumed.approved_workflow_sha256,base.workflow.sha256);
eq("actual consumed previous peer pin",consumed.current_control_review_pin,[base.genuine_control_peer.bytes,base.genuine_control_peer.sha256]);
eq("genuine459/16 reused, no rerun",[base.genuine_control_comparisons,base.genuine_control_assessments,base.old_suites_rerun],[459,16,0]);
eq("actual donor row repeated consistently in template",a.current_accepted_supplier,sup);
eq("actual donor row repeated consistently in graph",P("SOURCE_IMPORT_CLOSURE.json").actual_added_supplier,sup);
eq("live counts exact in inputs",inp.count_joins,{historical:54,selected:38,carriers:38,restored:38,finalized:38,authority:38});
eq("live counts exact in requirements",req.counts,inp.count_joins);
eq("parts and decoded bytes exact in requirements",[req.parts,req.decoded_bytes],[94,90095816]);
eq("source imports equal provider-selection inlet",inp.provider_selection.direct_imports,t.source_imports);
eq("provider work is zero in every declared execution field",Object.values(inp.execution),Array(Object.values(inp.execution).length).fill(0));
eq("fresh current target max1",a.maximum_new_targets,1);eq("fresh target order",[a.target_order,inp.ordered_targets.map(x=>x.module)],[targets.map(x=>x.module),targets.map(x=>x.module)]);
eq("disabled activation explicit",a.enabled,false);add("disabled status explicit",a.status.startsWith("DISABLED_"));
eq("all actual template authority unset",[a.activation_id,a.approved_preparation_commit,a.current_control_review_pin,a.approved_task_id,a.task,a.required_current_control_review],[null,null,null,null,null,null]);
eq("required actual actor unchanged and fresh",{...a.required_actual_actor},{owner:"bowen",agentNumber:797,task:null,fence:null,expiresAt:null});
eq("input actor exact template",inp.required_actual_actor,a.required_actual_actor);
const nullAuth=["current_control_peer","approved_task_id","task","fence","expiresAt","activation_id","reviewed_preparation_commit","operative_ledger"];
eq("all input current authority null",nullAuth.map(k=>inp.authority[k]),nullAuth.map(()=>null));
eq("input authority disabled",inp.authority.enabled,false);
eq("Root requirements actual authority null",[req.current_control_review_pin,req.claim,req.approved_preparation_commit,req.operative_ledger],[null,null,null,null]);
const peerAlias="research/checkpoints/four-base-two-lower-one-core-hosted244/CURRENT_CONTROL_REVIEW.json";
eq("operative peer alias required",req.current_control_review_alias,peerAlias);eq("operative peer alias in input",inp.authority.required_peer_alias,peerAlias);add("template explicitly requires exact peer alias before activation",a.activation_instructions.includes(peerAlias)&&a.activation_instructions.includes("current_control_review_pin"));
eq("activation exact current runner SHA",a.approved_runner_sha256,fp(runner).sha256);
eq("activation exact current workflow SHA",a.approved_workflow_sha256,fp(workflow).sha256);
eq("activation exact current closure bytes and SHA",a.closed_manifest_pin,[fp(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,fp(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]);
eq("activation exact current identity SHA",a.physical_custody_sha256,fp(files["ACCEPTED_OBJECT_IDENTITIES_54.json"]).sha256);
eq("activation exact unchanged Std pins",a.standard_pins_sha256,fp(files["STANDARD_LIBRARY_PINS.json"]).sha256);
eq("complete8GiB/600/600 limits",{...a.limits},{memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1});
eq("input resource limits exact template",inp.resources,a.limits);
eq("original750/30 and14/13 outer timing",[a.runner_budget_seconds,inp.runner_budget_seconds,inp.final_reserve_seconds,inp.job_minutes,inp.step_minutes],[750,750,30,14,13]);
eq("exact38 byte-only restoration and no provider work",a.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:38,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0});
eq("fresh dedup remains unapproved",[a.deduplication.no_other_selected_target_launch_active,a.deduplication.no_observed_selected_target_acceptance,a.deduplication.selected_target_scope_checked],[false,false,false]);
eq("accounting complete metadata equality",inp.accounting,account);eq("template historical observation exact",a.latest_root_accounting_observation,account);
const admission=P("reference/actual242repair01/ROOT_COMPONENT_ADMISSION.json");
eq("actual known lower matches Root closed charge record",account.known_lower_bound_seconds,admission.current_root_unique_cost.new_known_lower_bound_seconds);
eq("actual donor whole charge matches Root record",account.latest_actual_event.whole_wrapper_seconds,admission.cost.actual_whole_wrapper_seconds);
eq("prior known lower matches Root unique charge",account.original242_failure_observation.prior_lower_bound_confirmed_in_actual242repair01_admission,admission.current_root_unique_cost.prior_known_lower_bound_seconds);
eq("no exact total, no new operative ledger",[account.exact_total_seconds,account.prior_consumed_seconds,account.fresh_operative_ledger],[null,null,null]);
eq("permanent70705 unknown retained",[account.old70705_status,account.unknown_historical_remainder],["INTERRUPTED_UNKNOWN","UNQUANTIFIED"]);
eq("operative template accounting unset",[a.prior_accounting.prior_consumed_seconds,a.prior_accounting.all_column50_seconds,a.prior_accounting.all_column50_known_lower_bound_seconds],[null,null,null]);
eq("operative template unknowns retained",[a.prior_accounting.old70705_status,a.prior_accounting.unknown_historical_remainder],["INTERRUPTED_UNKNOWN","UNQUANTIFIED"]);
add("actual donor and original failure counted once; no leaf double charge",account.latest_actual_event.already_counted_once_by_Root===true&&account.latest_actual_event.leaf_seconds_not_added_separately===true&&account.original242_failure_observation.already_counted_once_by_Root===true&&account.original242_failure_observation.not_added_again===true);
bind("whole prior accounting template retained by immutable origin","reference/baseline242/ACTIVATION.TEMPLATE.json",account.historical_accounting.complete_baseline_template);
bind("whole prior accounting observation retained","reference/baseline242/CURRENT_PREPARATION_ACCOUNTING.json",account.historical_accounting.previous_current242_observation);
const md=P("EXACT_METADATA_DELTA.json");eq("12 metadata documents",md.documents.length,12);eq("597 metadata leaf operations",md.documents.reduce((n,x)=>n+x.operations.length,0),597);eq("22 metadata order groups",md.documents.reduce((n,x)=>n+x.object_order_groups.length,0),22);
const clone=x=>JSON.parse(JSON.stringify(x)),get=(o,p)=>p.reduce((v,k)=>v[k],o);
function applyDocument(original,doc,inverse){
let value=clone(original);const failures=[];
const ops=inverse?[...doc.operations].reverse():doc.operations;
for(const [idx,o]of ops.entries()){
  let kind=o.op,expected=o.before,next=o.after;
  if(inverse){if(kind==="add"){kind="remove";expected=o.after;}else if(kind==="remove"){kind="add";next=o.before;}else{expected=o.after;next=o.before;}}
  try{
    if(!o.path.length){if(kind!=="replace"||!same(value,expected))throw new Error("invalid whole-root preimage");value=clone(next);continue;}
    const parent=get(value,o.path.slice(0,-1)),key=o.path.at(-1),present=Object.prototype.hasOwnProperty.call(parent,key);
    if(kind==="add"){
      if(Array.isArray(parent)){if(typeof key!=="number"||key<0||key>parent.length)throw new Error("invalid array insertion");parent.splice(key,0,clone(next));}
      else{if(present)throw new Error("add overwrites existing key");parent[key]=clone(next);}
    }else{
      if(!present||!same(parent[key],expected))throw new Error("exact preimage mismatch");
      if(kind==="replace")parent[key]=clone(next);
      else if(kind==="remove"){if(Array.isArray(parent))parent.splice(key,1);else delete parent[key];}
      else throw new Error("unknown op");
    }
  }catch(e){failures.push({operation:idx,path:o.path,error:String(e)});}
}
for(const g of doc.object_order_groups){
  try{const target=get(value,g.path),order=inverse?g.before:g.after;
    if(!target||Array.isArray(target)||!same(Object.keys(target).sort(),[...order].sort()))throw new Error("exact order key-set mismatch");
    const reordered=Object.fromEntries(order.map(k=>[k,target[k]]));
    if(!g.path.length)value=reordered;else get(value,g.path.slice(0,-1))[g.path.at(-1)]=reordered;
  }catch(e){failures.push({order_path:g.path,error:String(e)});}
}
return{value,failures};
}
for(const doc of md.documents){
  const beforePath="reference/baseline242/"+doc.before_path,before=files[beforePath],after=files[doc.path];
  bind("metadata original pin "+doc.path,beforePath,doc.before);bind("metadata current pin "+doc.path,doc.path,doc.after);
  const forward=applyDocument(JSON.parse(before),doc,false),inverse=applyDocument(JSON.parse(after),doc,true);
  eq("metadata all forward anchors and orders "+doc.path,forward.failures,[]);
  eq("metadata whole forward bytes "+doc.path,JSON.stringify(forward.value,null,2)+"\n",after);
  eq("metadata all inverse anchors and orders "+doc.path,inverse.failures,[]);
  eq("metadata whole inverse bytes "+doc.path,JSON.stringify(inverse.value,null,2)+"\n",before);
}
for(const n of md.new_documents){eq("new metadata has no inherited preimage "+n.path,n.before_absent,true);bind("new metadata complete pin "+n.path,n.path,n.after);}
const pd=P("PENDING_TO_FINAL_RUNNER_DELTA.json"),count=(s,x)=>s.split(x).length-1;
eq("pending-final3/3 groups",[pd.runner_groups.length,pd.workflow_groups.length],[3,3]);
for(const [label,basePath,curPath,groups]of [["runner","reference/pending244/HOSTED_RUNNER.py","HOSTED_RUNNER.py",pd.runner_groups],["workflow","reference/pending244/HOSTED_WORKFLOW.yml.txt","HOSTED_WORKFLOW.yml.txt",pd.workflow_groups]]){
  let forward=files[basePath],inverse=files[curPath];
  for(const [i,g]of groups.entries()){eq("pending "+label+" forward anchor "+i,count(forward,g.before),g.occurrences);forward=forward.split(g.before).join(g.after);}
  for(const [i,g]of [...groups].reverse().entries()){eq("pending "+label+" inverse anchor "+i,count(inverse,g.after),g.occurrences);inverse=inverse.split(g.after).join(g.before);}
  eq("pending "+label+" whole forward",forward,files[curPath]);eq("pending "+label+" whole inverse",inverse,files[basePath]);
}
const obs=P("PREFREEZE_OBSERVATIONS.json");for(const [path,pin]of Object.entries(obs.pending_executable_preimages))bind("historical pending preimage "+path,"reference/pending244/"+path,pin);
eq("unchanged source throughout author prefreeze",obs.candidate_source_changes,0);
add("incomplete author metadata is explicitly qualified",obs.incomplete_metadata_attempt.includes("No completed")&&obs.incomplete_metadata_attempt.includes("No completed checks"));
eq("author current report remains author-only",[d.current_author_observations.comparisons,d.current_author_observations.independent],[348,false]);
eq("no current peer or execution invented",[d.fresh_authority.enabled,d.fresh_authority.current_peer,d.fresh_authority.task,d.fresh_authority.operative_ledger,d.native_provider_source_or_old_suite_execution],[false,null,null,null,0]);
const failed=rows.filter(x=>!x.pass);return{schema:"p196-native244-independent-current-metadata-review-v1",status:failed.length?"CURRENT_FINDINGS":"PASS_CURRENT_METADATA_CUSTODY_AND_DISABLED_AUTHORITY",comparisons:rows.length,passed:rows.length-failed.length,failed:failed.length,rows,metadata_documents:12,metadata_operations_checked:597,metadata_order_groups_checked:22,pending_runner_groups:3,pending_workflow_groups:3,complete_current_member_origins:61,prior172_comparisons_retained_not_reexecuted:true,author348_and_prior459_189_suites_executed:false,raw_public_receipt_parsed_or_reserialized:false,native_provider_ref_probe_execution:0};
}