function checkFoundation222OuterSource(I,U){
 const checks=[];let group="whole-source";
 const req=(v,m)=>{if(!v)throw Error("Foundation222 outer source ["+group+"]: "+m);checks.push({group,check:m,pass:true});};
 const same=(a,b,m)=>req(U.equalLosslessValues(a,b),m);
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const inv=I.inverse,pool={...inv.body_pool,...I.support_pool};
 function get(role){const r=I.roles[role];req(r&&pool[r.computed_git_blob],"complete role "+role);const w=pool[r.computed_git_blob];U.assertIdentity(w.record,r,role);return w;}
 function json(role){return JSON.parse(get(role).body);}
 const pick=(x,keys)=>Object.fromEntries(keys.map(k=>[k,x[k]]));
 const inside=(src,start,end)=>{const p=src.indexOf(start),q=src.indexOf(end,p+start.length);req(p>=0&&q>p,"bounded source segment "+start.slice(0,60));return src.slice(p,q);};
 function has(src,fragment,label){req(src.includes(fragment),label);}
 function constant(src,name){const line=src.split("\n").find(l=>l.startsWith("const "+name+"="));req(typeof line==="string"&&line.endsWith(";"),"literal constant "+name);return JSON.parse(line.slice(("const "+name+"=").length,-1));}
 function markerKeys(src,anchor){
  const at=src.indexOf(anchor);req(at>=0&&src.indexOf(anchor,at+anchor.length)<0,"unique literal producer marker "+anchor);
  const begin=src.indexOf("{",at);let depth=0,quote=null,escape=false,token="",finish=-1;const keys=[];
  for(let i=begin;i<src.length;i++){
   const ch=src[i];
   if(quote){
    if(escape){escape=false;token+=ch;continue;}
    if(ch==="\\"){escape=true;token+=ch;continue;}
    if(ch===quote){quote=null;let j=i+1;while(j<src.length&&/\s/.test(src[j]))j++;if(depth===1&&src[j]===":")keys.push(token);token="";continue;}
    token+=ch;continue;
   }
   if(ch==="'"||ch==='"'){quote=ch;token="";continue;}
   if(ch==="{")depth++;
   if(ch==="}"){depth--;if(depth===0){finish=i;break;}}
  }
  req(finish>begin&&quote===null,"complete literal marker dictionary");
  req(new Set(keys).size===keys.length,"unique literal producer marker keys");
  return keys;
 }
 req(I.schema==="p196-foundation222-outer-controls-source-input-v1","source input schema");
 U.assertIdentity(id(JSON.stringify(inv,null,2)+"\n"),I.inverse_record,"complete inverse");
 req(Object.keys(pool).length===30,"thirty complete distinct source bodies");
 for(const [pin,w]of Object.entries(pool)){U.assertIdentity(id(w.body),w.record,pin);req(w.record.computed_git_blob===pin,"whole identity "+pin);}
 const pinExpected={
 reader:"473bca9672e4a2ac2ff63759eb5e84da799e974d",template:"0d27be42279127c8863f918a09988870b71dcb75",
 native_reader:"26cb58799bab362e83bacca7d63fb1343211141a",native_template:"eaf7e5abb5a018063a776c2e9d406aa15a599b0b",
 binding_decoder:"e2fe2bf72974b8609982ccc8c42d6a023376f515",generic_decoder:"f0b23dd08e96aaad9b3dd705396340ac211bfee1",
 fixed_host_source:"8ee1d5ef6734c2a55361901e23b7341f200e04e4",fixed_host_spec:"2733d40e46ee17dc91978b5387a24b4ba37a463d",
 fixed_host_workflow:"6498958eb88b2d1b1896f75fe943ba27720c7633",fixed_inactive_activation:"316549f2fa71d80416fdc6e184a7824f0b1429f8",
 fixed_native_controller:"50067bd6c35de6beadc3ed04a071ecc75c6b1fe6",fixed_native_scope:"bf0975316d0cfc0959c9e832cc52e64a631d9669",fixed_native_inactive:"c71a4696ffdc502f3244fb5736539d478ae2ab1b",
 fixed_parent_authority:"cce2bdcd217dba5c281d00b2c4fb9a8f91b6ba5f",fixed_parent_original_authority:"d5859cc839e912ab66d96e0088408d56180ffa9d",fixed_parent_peer:"a9c8860a2accb6bf70fc57c98133b8f1268af609",
 donor_reader:"a207a45c18cdd48d6dff4247f0ea988ab1fe5d02",donor_template:"8c22455a5fd6852765d3bff81b7c64a60eeab3b8"};
 for(const [role,pin]of Object.entries(pinExpected))req(get(role).record.computed_git_blob===pin,"selected immutable "+role);
 group="whole-inverse";
 req(inv.pair_count===5&&inv.pairs.length===5&&inv.stage_count===20&&inv.position_count===20,"five complete pairs and twenty positioned stages");
 let count=0;
 for(const pair of inv.pairs){
  let forward=pool[pair.before.computed_git_blob].body;const original=forward;
  U.assertIdentity(id(forward),pair.before,pair.role+" donor");
  for(const s of pair.stages){
   U.assertIdentity(id(forward),s.before,pair.role+" stage before");
   req(Number.isSafeInteger(s.position)&&s.position>=0&&forward.slice(s.position,s.position+s.removed.length)===s.removed,pair.role+" exact removed span "+count);
   forward=forward.slice(0,s.position)+s.inserted+forward.slice(s.position+s.removed.length);
   U.assertIdentity(id(forward),s.after,pair.role+" stage after");
   req(true,pair.role+" complete before/after stage "+count);count++;
  }
  U.assertIdentity(id(forward),pair.after,pair.role+" final");
  req(forward===pool[pair.after.computed_git_blob].body,pair.role+" exact whole selected body");
  let reverse=forward;
  for(const s of pair.stages.slice().reverse()){
   req(reverse.slice(s.position,s.position+s.inserted.length)===s.inserted,pair.role+" inverse inserted span "+s.label);
   reverse=reverse.slice(0,s.position)+s.removed+reverse.slice(s.position+s.inserted.length);
  }
  req(reverse===original,pair.role+" complete donor recovered");
 }
 req(count===20&&inv.builder_invocations===1&&inv.actual_reader_invocations===0,"bounded single construction history without actual invocation");
 const reader=get("reader").body,donor=get("donor_reader").body,host=get("fixed_host_source").body,wf=get("fixed_host_workflow").body;
 const template=json("template"),spec=json("fixed_host_spec"),scope=json("fixed_native_scope"),inactive=json("fixed_inactive_activation"),nativeInactive=json("fixed_native_inactive");
 const contract=json("contract"),recipe=json("recipe"),nativeTemplate=json("native_template"),decoderTemplate=json("decoder_template");
 group="selected-source-and-null-boundary";
 Function(reader+";return verifyFoundation222Reusable177Outer;");
 req(true,"current reader syntax constructed only, never invoked");
 same(Object.keys(template.fixed).sort(),I.fixed_roles.slice().sort(),"complete fixed wrapper role set");
 same(constant(reader,"FIXED"),Object.fromEntries(Object.entries(template.fixed).map(([k,v])=>[k,v.record])),"reader constants equal whole template wrappers");
 same(constant(reader,"PARENT_REPORTED"),spec.parent,"entire genuine parent selected literally");
 for(const [name,w]of Object.entries(template.fixed)){U.assertIdentity(id(w.body),w.record,name);U.assertIdentity(w.record,I.roles["fixed_"+name],name+" role");req(true,"template whole fixed bytes "+name);}
 U.assertIdentity(template.source_verifier,I.roles.reader,"template selected reader");
 same(template.execution,{source_commit:null,base_commit:null,run_id:null,job_id:null,attempt:null,terminal_outcome:null},"all six current execution slots NULL");
 for(const k of ["runner_temp","os_defpath","terminal_jobs","original_log","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original"])req(template[k]===null,"current original slot NULL "+k);
 req(template.original_log_acquisition_requests===0&&template.current_output_archive_body_requests===0&&template.current_output_archive_bodies_held===false,"current counts remain zero and output bodies unheld");
 req(Object.values(nativeTemplate.external_expected).every(x=>x===null)&&nativeTemplate.raw_files===null,"literal native template remains uninvoked and wholly unbound");
 req(Object.keys(nativeTemplate.external_expected).length===22,"exact twenty-two native external fields");
 req(inactive.state==="INACTIVE_SOURCE_ONLY"&&inactive.base_commit===null&&inactive.root_host_review===null&&inactive.fresh_carrier_clearance===null,"current inactive activation remains genuinely inactive");
 same(pick(inactive,["controller_git_blob","spec_git_blob","workflow_git_blob","parent_artifact_id"]),{controller_git_blob:I.roles.fixed_host_source.computed_git_blob,spec_git_blob:I.roles.fixed_host_spec.computed_git_blob,workflow_git_blob:I.roles.fixed_host_workflow.computed_git_blob,parent_artifact_id:spec.parent.artifact.id},"inactive exact parent and source identities");
 req(Object.values(spec.future).every(v=>v===null),"host future outputs and current execution unbound");
 req(spec.schema==="p196-foundation222-reusable177-host-spec-v1"&&spec.state==="ROOT_BOUND_REUSABLE177_FOUNDATION_FOR_222"&&spec.root_authority_source_pending===false&&spec.component_source_files_pending===false,"past parent custody and exact component are bound before current activation");
 for(const s of [spec.state,spec.component.binding_schema,spec.component.active_state,spec.component.supplier_mode])has(host,JSON.stringify(s),"literal host predicate "+s);
 group="runtime-only-parent";
 const a=json("fixed_parent_authority"),o=json("fixed_parent_original_authority"),peer=json("fixed_parent_peer"),p=spec.parent;
 const without=x=>Object.fromEntries(Object.entries(x).filter(([k])=>k!=="qualification"));
 same(without(a),without(o),"every genuine non-qualification original authority field is preserved");
 req(a.schema==="p196-root179-foundation177-reusable-compact-runtime-authority-v1"&&a.status==="ROOT_OBSERVED_USABLE_FOUNDATION177_COMPACT_RUNTIME_ONLY","operative runtime-only authority schema/status");
 same(a.execution,pick(p,["source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion"]),"past six-field failure execution");
 req(a.execution.terminal_conclusion==="failure"&&p.native_acceptance_required===false&&p.parent_native_adoption_record===null,"no parent target acceptance inferred from runtime custody");
 same(a.compact_artifact,{...p.artifact,name:p.artifact_name},"physical uploaded wrapper identity");
 same(a.primary_artifact,p.primary_artifact,"historical primary is a separate identity");
 req(p.artifact.id===18004760272&&p.primary_artifact.id===18004635540&&p.artifact.bytes===634719345&&p.inner_archive_record.bytes===634716605,"exact distinct wrapper and inner ZIP sizes");
 U.assertIdentity(p.runtime_authority_record,I.roles.fixed_parent_authority,"operative authority source pin");
 U.assertIdentity(peer.root_runtime_authority_record,I.roles.fixed_parent_original_authority,"peer joins original d585 rather than pretending to review cce");
 same(peer.execution,a.execution,"peer exact original parent execution");
 for(const k of ["compact_artifact","primary_artifact"])same(peer[k],a[k],"independent artifact "+k);
 for(const k of ["creation_record","inner_archive_record","compact_binding_record","primary_binding_record","runtime_retirement_record","root_custody_review_record"]){U.assertIdentity(a[k],p[k],k);U.assertIdentity(peer[k],a[k],k+" peer");req(true,"three-way exact identity "+k);}
 for(const k of ["original_job_log_record","terminal_jobs_record","artifact_metadata_record"]){U.assertIdentity(peer[k],a[k],k);req(true,"historical original observation identity "+k);}
 same(a.qualification,{only_runtime_and_existing_foundation_authorized:true,parent_native_admission_required:false,compact_completed_prefix_is_new_admission:false,archive_body_held:false,compact_binding_body_held:false,creation_body_held:false,current_intake_requests:0,current_native_calls:0},"exact runtime-only operative qualification");
 for(const k of ["only_runtime_and_existing_foundation_authorized","reported_usable_compact_observation_only","physical_wrapper_and_inner_payloads_require_first_intake_authentication","partial_prefix_admission_pending"])req(o.qualification[k]===true,"original qualification used by reader "+k);
 req(o.qualification.current_whole_output_archive_requests===0&&o.qualification.parent_native_result==="FAILURE_AFTER_THREE_REPORTED_COMPLETE_MODULES","original no-intake and failed native report");
 req(peer.schema==="p196-independent-actual408-runtime-custody-review-v1"&&peer.status==="PASS_INDEPENDENT_REPORTED_USABLE_COMPACT_RUNTIME_AND_EXISTING_FOUNDATION_ONLY","independent runtime-only source authority");
 for(const k of ["archive_body_held","inner_archive_body_held","compact_binding_body_held","primary_binding_body_held","creation_body_held","runtime_retirement_body_held"])req(peer.qualification[k]===false,"peer truthfully unavailable body "+k);
 req(peer.qualification.whole_member_bijection_verified_by_this_review===false&&peer.qualification.proof_credit_from_runtime_custody===0&&peer.qualification.physical_wrapper_inner_archive_binding_runtime_authentication_required_before_first_use===true,"reported-only peer requires genuine first-intake verification");
 const q=a.compact_marker_observation;
 req(q.status==="CREATED_EXACT_REUSABLE_COMPACT_PENDING_ARTIFACT_METADATA"&&q.created===true&&q.usable_compact===true&&q.failure===null,"past marker reported a usable created compact");
 req(q.source_commit===p.source_commit&&q.run_id===String(p.run_id)&&q.attempt==="1","parent marker literal environment-string execution");
 for(const k of ["creation_record","archive_record","compact_binding_record","primary_binding_record","runtime_retirement_record"]){U.assertIdentity(q[k],p[k==="archive_record"?"inner_archive_record":k],k);req(true,"past compact marker exact record "+k);}
 same(q.selected_completed_prefix_modules,peer.observations.compact_selected_completed_prefix_modules,"reported prefix is retained as custody only");
 req(q.selected_files===peer.observations.compact_selected_files&&q.selected_payload_bytes===peer.observations.compact_selected_payload_bytes,"original reported compact totals join peer");
 same(peer.copied_Foundation_records,scope.foundation_context,"independent parent Foundation pair");
 same(peer.exact_runtime_contract,scope.runtime,"independent exact R95 contract");
 req(spec.compact_intake.creation_only_allowed_for_intake===false&&spec.compact_intake.failed_or_omitted_creation_allowed_for_intake===false&&spec.compact_intake.inner_archive_virtual===true&&spec.compact_intake.physical_inner_archive_copies===0&&spec.compact_intake.whole_wrapper_copies===1,"usable parent wrapper policy and no extra inner archive copy");
 group="literal-native-scope-and-bridge";
 for(const [k,role]of [["controller","fixed_native_controller"],["scope","fixed_native_scope"],["inactive_binding","fixed_native_inactive"]]){U.assertIdentity(spec.component[k],I.roles[role],k);req(true,"literal native component "+k);}
 same(spec.component.native_counts,scope.counts,"host/native exact count table");
 same(spec.runtime,scope.runtime,"literal R95 runtime");
 same(spec.native_limits,scope.limits,"unchanged finite native process limits");
 same(spec.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"fixed cumulative1200 group");
 same(spec.native_prior_debits,{attempts:0,wall_seconds:0,cpu_seconds:0},"new222 prior0 excludes failed177 cost");
 same(scope.prior_native_costs,spec.native_prior_debits,"native prior0 literal");
 req(scope.limits.virtual_memory_bytes===8589934592&&scope.limits.one_cpu===true&&scope.limits.threads===1&&scope.limits.per_audit_wall_seconds===60,"8GiB one CPU and audit60 unchanged");
 same(scope.targets.map(t=>t.full_statements.map(x=>x.explicit_arguments)),[[32,15,19,29,30,20,20],[29,28]],"all nine exact full argument counts total222");
 req(scope.targets.length===2&&scope.targets.reduce((s,t)=>s+t.full_statements.length,0)===9&&scope.targets.reduce((s,t)=>s+t.full_statements.reduce((n,x)=>n+x.explicit_arguments,0),0)===222,"exact2 modules9 endpoints222 arguments");
 req(scope.targets.every(t=>t.imports.length===1&&t.imports[0]==="P196.Foundations.LychrelDigitSums"),"only existing Foundation dependency");
 req(Object.keys(scope.foundation_context).length===2&&Object.keys(scope.foundation_context).filter(n=>n.endsWith(".olean")).length===1,"only one existing object and its source");
 same(pick(scope.counts,["initial_context_objects","initial_context_files","final_context_objects","final_context_files"]),{initial_context_objects:1,initial_context_files:6,final_context_objects:3,final_context_files:8},"strict1/2 to1/6 to3/8 context");
 same(scope.output_contract.native_stage_prefixes,["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit"],"six exact native stage names");
 for(const key of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles"])req(scope.counts[key]===0,"zero accepted rerun "+key);
 const members=[...scope.output_contract.extra_native_members];
 for(const phase of ["before-native","after-native"]){const pre="compiler-"+phase;members.push(pre+".json");for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+pre+"/"+tail);}
 for(const pre of scope.output_contract.native_stage_prefixes){for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+pre+"/"+tail);for(const d of ["stage-inputs","stage-results"])members.push(d+"/"+pre+".json");}
 same(members,I.expected_native_members,"whole exact49 native member map");
 req(members.length===49&&new Set(members).size===49,"49 distinct native originals");
 same(contract.native.success_members,members,"contract exact prospective native49");
 same(contract.native.external_fields,Object.keys(nativeTemplate.external_expected),"typed22 native external field contract");
 same(recipe.native_bridge.fields,Object.keys(nativeTemplate.external_expected),"recipe supplies all22 unchanged native fields");
 same(contract.native_bridge.fields,recipe.native_bridge.fields,"contract/recipe bridge bijection");
 const bridge=inside(reader,"const bridge=nativeReady?{","}:null;");
 for(const k of Object.keys(nativeTemplate.external_expected))req(new RegExp("\\b"+k+"\\s*[: ,]").test(bridge),"actual bridge field "+k);
 has(bridge,"host_run_binding_record:norm(I.activation.record)","bridge uses outer activation record");
 has(bridge,"host_actual_output_review:null","bridge leaves own future saved result hash unbound");
 has(bridge,"job_name:spec.workflow.job_key","native job_name is workflow key");
 has(recipe.procedure.join("\n"),"host_actual_output_review to its Git SHA string","recipe supplies saved outer result SHA string after saving");
 U.assertIdentity(contract.native.selected_reader,I.roles.native_reader,"contract literal native reader");
 U.assertIdentity(contract.native.selected_template,I.roles.native_template,"contract literal native template");
 const np=json("native_peer_review");
 U.assertIdentity(np.selected.reader,I.roles.native_reader,"existing peer selects unchanged native reader");
 U.assertIdentity(np.selected.template,I.roles.native_template,"existing peer selects unchanged native template");
 req(np.status==="PASS_INDEPENDENT1701_SOURCE_ONLY_CURRENT_EXECUTION_UNBOUND","closed1701 source review reused without rerun");
 group="workflow-activation-and-output";
 req(spec.source_files.length===30&&spec.source_preflight_count===33&&spec.source_runtime_file_count===34,"exact30 supplied33 preflight34 runtime source closure");
 req(spec.producer.source_snapshot_mode==="FLATTENED_REPOSITORY_PATHS_UNDER_SOURCE"&&Object.keys(spec.producer.source_records).length===47,"parent source snapshot projection remains flattened47");
 req(spec.producer.workflow_record.computed_git_blob==="d26d948daee24c76a4a08a4bddae6e0b7080c257","parent workflow record role is literal");
 for(const title of contract.current_observation_requirements.exact_step_titles){has(wf,"- name: "+title,"literal workflow step "+title);has(reader,JSON.stringify(title),"reader exact workflow step "+title);}
 req(contract.current_observation_requirements.exact_step_titles.length===5,"no optional new compact steps");
 has(wf,"name: foundation222-reusable177-${{ github.run_id }}-${{ github.run_attempt }}","exact current primary artifact name");
 has(reader,'const primaryName="foundation222-reusable177-"+e.run_id+"-"+e.attempt;',"exact current primary selector");
 has(reader,"artifacts.total_count<=1","no second current output admitted");
 req(!reader.includes("compactMarker")&&!reader.includes("compactObservation")&&!reader.includes("steps.compact"),"donor optional current compact branch completely removed");
 has(reader,"a.id!==p.artifact.id&&a.id!==p.primary_artifact.id","current output distinct from both historical artifact roles");
 has(reader,'I.original_log.body.includes("Artifact ID is "+a.id)&&I.original_log.body.includes(a.digest.slice(7))',"original upload receipt joins current artifact metadata");
 has(reader,"a.workflow_run.id===e.run_id&&a.workflow_run.head_sha===e.source_commit&&a.workflow_run.head_branch===spec.branch","artifact exact execution join");
 has(reader,"job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit","terminal job exact execution join");
 has(reader,'same(I.activation_delta.parents,[e.base_commit]',"exact clean-base parent");
 has(reader,"delta.length===2","two-path activation only");
 for(const c of [contract.current_source_approval,contract.first_intake_clearance]){has(reader,JSON.stringify(c.schema),"authenticated current approval schema "+c.schema);has(reader,JSON.stringify(c.status),"authenticated current approval status "+c.status);}
 same(contract.current_source_approval.selected,constant(reader,"FIXED"),"Root source approval selected records are literal");
 has(reader,'authored(I.root_source_review',"complete Root approval byte-authenticated before parse");
 has(reader,'authored(I.fresh_clearance',"complete first-intake clearance byte-authenticated before parse");
 has(reader,"clearance.base_commit===e.base_commit","clearance binds current clean base");
 has(reader,"clearance.original_archive_requests_before_activation===0&&clearance.archive_body_held===false","clearance states genuine first intake");
 group="literal-markers-and-custody";
 const sourceKeys=markerKeys(host,'print("FOUNDATION222_SOURCE "');
 const custodyKeys=markerKeys(host,'print("FOUNDATION222_CUSTODY "');
 same(sourceKeys.slice().sort(),["status","source_commit","selected_files","new_source_compiles","same_object_replays","full_audits","full_endpoints","explicit_arguments","planned_accepted_context_objects","restored_project_objects","other_parent_project_objects_installed","accepted_dependency_native_runs","historical_archive_extractions","provider_requests","observed_free_bytes_before_intake","minimum_free_bytes_before_intake"].sort(),"literal source marker key set");
 same(custodyKeys.slice().sort(),["status","binding_record","files","unverified_files","custody_errors","whole_current_compact_verified","reusable177_parent_authenticated","exact_runtime_archive_verified","request_counts","fallback_upload_paths","observed_runtime_retirement","inner_archive_virtual","physical_inner_archive_copies","parent_target_native_admission","native_acceptance"].sort(),"literal custody marker key set");
 for(const key of custodyKeys.filter(k=>!["status","binding_record","files","unverified_files","custody_errors","fallback_upload_paths","request_counts","native_acceptance"].includes(k)))has(reader,"c."+key,"reader uses real custody field "+key);
 for(const old of ["c.whole_current403_verified","c.parent_context_custody_files","c.accepted399_context_custody_files"])req(!reader.includes(old),"no stale current custody field "+old);
 has(reader,'marker("FOUNDATION222_HOST_FAILURE")',"literal host diagnostic marker");
 has(reader,'marker("FOUNDATION222_ATTEMPT")',"literal native attempt marker");
 has(get("fixed_native_controller").body,'print("FOUNDATION222_ATTEMPT "',"literal native producer attempt marker");
 for(const s of ["p196-foundation222-attempt-v1","p196-foundation222-scoped-acceptance-v1","p196-foundation222-foundation-validation-v1","FOUNDATION222_NINE_ENDPOINTS_ACCEPTED"]){has(reader,JSON.stringify(s),"reader current native schema/status "+s);has(get("fixed_native_controller").body,JSON.stringify(s),"producer native schema/status "+s);}
 req(contract.current_observation_requirements.current_primary_binding_body_held===false&&contract.current_observation_requirements.parent_validation_body_held===false&&contract.current_observation_requirements.artifact_only_receipt_identities_are_not_bodies===true,"metadata observations never synthesize artifact-only bodies");
 has(reader,'"receipts/reusable177-runtime-validation.json"',"new parent-validation original remains qualified artifact-only");
 has(host,'"reusable177_parent_authenticated":parent_authenticated',"custody authentication flag literal writer");
 has(host,'"inner_archive_virtual":True,"physical_inner_archive_copies":0',"literal virtual inner boundary");
 group="decoder-and-original-binding";
 const dd=json("binding_decoder_delta"),oldDecoder=get("old_binding_decoder").body,decoder=get("binding_decoder").body;
 let transformed=oldDecoder;
 for(const [a,b]of dd.literal_substitutions){req(transformed.includes(a),"Root decoder explicit source selector "+a);transformed=transformed.split(a).join(b);}
 req(transformed===decoder,"Root decoder consists only of its four recorded literal substitutions");
 U.assertIdentity(dd.new_source,I.roles.binding_decoder,"Root decoder delta final");
 U.assertIdentity(dd.parent_source,I.roles.old_binding_decoder,"Root decoder delta donor");
 same(dd.host_export_contract,spec.host_binding_export,"Root decoder exact producer export contract");
 same(spec.host_binding_export.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"two separate original roles");
 req(spec.host_binding_export.first_transfer_id===9900000000&&spec.host_binding_export.prefix==="FOUNDATION222_HOST_BINDING","disjoint exact222 namespace and transfer base");
 for(const [k,v]of Object.entries({per_file_bytes:1048576,total_original_bytes:2097152,console_bytes:4194304,chunk_raw_bytes:12288,chunk_base64_bytes:16384,wall_seconds:20,maximum_files:2,native_raw_members_added:0}))req(spec.host_binding_export[k]===v,"unchanged separate original cap "+k);
 has(reader,"/^FOUNDATION222_HOST_BINDING_(BEGIN|CHUNK|COMPLETE|EXPORT) ","reader exact original LOG frame namespace");
 has(reader,'b.run_id===String(e.run_id)&&b.attempt==="1"',"genuine environment-string original headers");
 has(reader,"same(b,z","BEGIN and COMPLETE headers match");
 has(reader,"U.equalBytes(reconstructed,bytes)","original separate chunks reconstruct exact byte bodies");
 has(reader,"r.native_raw_members_added===0","actual export report uses correct zero-added field");
 has(decoder,"report.native_raw_members_added===0","reused decoder correct zero-added field");
 req(!reader.includes("native31_members_added"),"no obsolete native31 report field");
 same(decoderTemplate.expected,{log_record:null,source_commit:null,run_id:null,attempt:null,require_both:null},"separate decoder inactive expected slots");
 req(decoderTemplate.log===null&&decoderTemplate.invocations===0,"separate decoder remains uninvoked");
 U.assertIdentity(decoderTemplate.decoder,I.roles.binding_decoder,"decoder template exact reused Root source");
 same(Object.keys(nativeInactive).sort(),spec.component.binding_keys.slice().sort(),"exact native23 binding key set");
 req(spec.component.binding_keys.length===23&&spec.foundation_copy_contract.required_fields.length===30,"copy30 and binding23 unchanged");
 same(pick(spec.foundation_copy_contract,["schema","status","required_fields","qualification"]),scope.foundation_copy_contract,"scope/host exact copy contract");
 has(reader,"same(b,expected","whole native binding equality");
 has(reader,"...materialization,current_carrier_record:nativePin(currentCarrier)","physical current wrapper bound separately from path projection");
 has(reader,"pin.bytes===p.artifact.bytes&&pin.sha256===p.artifact.sha256","copy authenticates physical uploaded wrapper");
 has(reader,"same(r.copied_files,scope.foundation_context","copy contains only Foundation pair");
 const unchangedSections=[
 ["const same=(a,b,m)=>","req(I&&I.schema==="],
 ["const e=I.execution;","req(e.source_commit!=="],
 ["const actualPathsObserved=","const titles="],
 ["req(Array.isArray(native.errors)","const expectedNative="],
 ["req(new Set(native.files.map","const nativeTransportComplete="],
 ["req(bindings.frame_count===","const currentBinding="],
 ["const materialization=","if(currentBinding){"],
 ["const bridge=nativeReady?{","return {"]
 ];
 for(const [a,b]of unchangedSections){
  let before=inside(donor,a,b),after=inside(reader,a,b);
  if(a==="req(new Set(native.files.map")before=before.replaceAll("native121","native49");
  same(before,after,"closed transport/helper segment retained "+a);
 }
 group="success-failure-and-purity";
 has(reader,'actualPathsObserved||e.terminal_outcome==="FAILURE"',"honest unavailable current paths permitted only for failure");
 has(reader,'req(materialization!==null,"Current binding requires observed original runner paths")',"present binding requires real runner root");
 has(reader,"const nativeReady=haveBoth&&completeBindingExport&&source!==null&&currentCarrier!==null&&actualPathsObserved;","native bridge requires both complete originals and actual paths");
 const success=inside(reader,"if(fullHostCandidate){","const bridge=nativeReady?{");
 for(const s of ["completeCustody","c.whole_current_compact_verified===true","c.reusable177_parent_authenticated===true","c.exact_runtime_archive_verified===true","primary!==null","nativeReady&&completeNative49","parentNative!==null&&acceptance!==null&&attempt!==null","attempt.failure===null","Object.keys(attempt.accepted_fresh_modules).length===2","Object.keys(attempt.completed_stage_records).length===6","empty(attempt.raw_export_errors)"])has(success,s,"success retains required observed evidence "+s);
 has(reader,'fullHostCandidate?"MATCHED_CURRENT_FOUNDATION222_OUTER_ORIGINALS_PENDING_NATIVE_AND_PEER_ADMISSION":"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"',"diagnostic failure never acquires full-success status");
 has(reader,"mathematical_admission:false","outer cannot grant native mathematical admission");
 has(reader,"current_project_object_admission:false","outer cannot grant binary-object admission");
 has(reader,"check_count:checks.length\n};","check_count evaluated after all normalization checks");
 req(!/\b(?:fetch|XMLHttpRequest|eval)\s*\(/.test(reader)&&!/\btools\s*\./.test(reader),"new reader has no external I/O or dynamic execution");
 for(const entry of ["verifyFoundation222Actual(","decodeFoundation222BindingCopyOriginals(","decodeOriginal18NativeRaw("])req(!reader.includes(entry),"outer consumes saved packets without calling "+entry);
 same(I.operations,{builder_invocations:1,actual_reader_invocations:0,decoder_invocations:0,native_invocations:0,fixture_invocations:0,provider_original_requests:0,archive_requests:0,old_gate_invocations:0,ref_mutations:0},"explicit source-only operation record");
 req(I.current_execution===null&&I.current_originals===null&&I.current_result===null,"source input carries no actual current fixture");
 for(const [k,v]of Object.entries(contract.operations))req(v===0,"contract zero operation "+k);
 for(const [k,v]of Object.entries(recipe.invocations))req(v===0,"recipe zero invocation "+k);
 const groups=[...new Set(checks.map(x=>x.group))];
 return {schema:"p196-foundation222-outer-source-checks-v1",status:"PASS_SOURCE_ONLY_FOUNDATION222_OUTER_ADAPTER",passed:true,checks,check_count:checks.length,groups,group_count:groups.length,selected:{reader:I.roles.reader,template:I.roles.template,binding_decoder:I.roles.binding_decoder,native_reader:I.roles.native_reader,native_template:I.roles.native_template,contract:I.roles.contract,recipe:I.roles.recipe},inverse:{pairs:5,stages:20,record:I.inverse_record},current_execution:null,current_originals:null,current_result:null,operations:{source_checker_invocations:1,actual_reader_invocations:0,decoder_invocations:0,native_invocations:0,fixture_invocations:0,provider_original_requests:0,archive_requests:0,old_gate_invocations:0}};
}
