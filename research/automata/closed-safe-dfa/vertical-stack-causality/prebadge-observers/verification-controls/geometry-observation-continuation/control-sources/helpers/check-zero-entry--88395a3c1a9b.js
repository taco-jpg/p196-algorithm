function checkObservationContinuation(B,providerDoc,helper,H,maskSource){
 const checks=[],negatives=[],groups=new Set();
 const eq=(a,b)=>{if(a===b)return true;if(a===null||b===null||typeof a!==typeof b)return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>eq(v,b[i]));if(typeof a==="object"){const x=Object.keys(a).sort(),y=Object.keys(b).sort();return eq(x,y)&&x.every(k=>eq(a[k],b[k]));}return false;};
 const check=(p,name,group)=>{if(!p)throw Error(name);checks.push({group,name,passed:true});if(group)groups.add(group);};
 const bmap=Object.fromEntries(B.whole_texts.map(r=>[r.role,r]));
 const j=role=>JSON.parse(bmap[role].text);
 for(const r of B.whole_texts)check(eq(H.ident(r.text),r.identity),"full input "+r.role,"input identities");
 check(eq(H.ident(providerDoc.text),providerDoc.identity),"complete current8 provider catalogue","input identities");
 const policy=j("current_policy"),pins=policy.pins,inter=j("helper_interface"),cat=j("current_catalog"),providers=JSON.parse(providerDoc.text);
 const original=j("original_manifest"),oldcat=j("original_source_catalog"),oldp=j("original_provider_catalog"),summary=j("terminal_summary"),adoption=j("adoption"),actual=j("original_actual_authority"),admitted=j("original_admission_parsed"),pr=j("original_parent_receipt");
 const oldRun="53246815478",oldJob=164894691723,oldHead="3fa127e42fb29965f5264de7ce8846713d6770dc";
 const ids=["4cb534806f1a87b85b8fdaadb65d73cf547875f7","e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71"],oldIds=["fd1088211e103ef6515b33f4a6dbf776a8517bca","b1541ba84c30f9b2231fa7801b059e185fb31495",ids[1]];
 const ext=policy.current_accepted_extension,targets=cat.sources.map(x=>({...x,source:x.source_identity,source_utf8:x.full_source_utf8,audits:x.exact_ordered_audit_names,imported_audits:x.exact_ordered_imported_audit_names,max_original_compiler_entries:1}));
 const value=r=>{check(r&&r.isError===false&&r.structuredContent&&typeof r.structuredContent==="object","successful exact connector wrapper","original connector wrapper changed");const s=r.structuredContent;return typeof s.content==="string"?JSON.parse(s.content):s;};
 check(eq(inter.policy,bmap.current_policy.identity)&&eq(inter.catalog,bmap.current_catalog.identity),"policy/interface/catalogue fixed identities","complete reviewed policy changed");
 const names=["original_controller","original_manifest","original_source_catalog","original_provider_catalog","terminal_summary","terminal_metadata","adoption","original_creation_custody_3","original_binding_3","original_actual_authority","original_raw_admission","original_admission_parsed","original_endpoint","original_parent_receipt"];
 check(eq(Object.keys(pins).sort(),[...names].sort()),"exact14 original inputs","original evidence input set changed");
 for(const name of names)check(eq(pins[name],bmap[name].identity),"policy original input "+name,"input identities");
 check(typeof policy.original_run_id==="string"&&policy.original_run_id===oldRun&&Number.isInteger(policy.original_job_id)&&policy.original_job_id===oldJob&&policy.original_head===oldHead&&targets.length===2&&policy.source_contracts.length===1&&eq(targets.map(t=>t.source.git_blob),ids)&&eq(inter.continuation_sources,[ids[1]]),"exact old/current source and target order","exact original and current cohort changed");
 check(policy.maximum_continuation_claims_per_source===1&&policy.maximum_total_compiler_entries_per_source===1&&policy.recursive_continuation===false&&policy.old_run_retry===false&&policy.old_global_file_overwrites===0&&eq(policy.original_terminal_statuses,["UNENTERED_BLOCKED"])&&policy.original_admission_accepted===true&&policy.original_admission_failure===null&&eq(policy.fresh_target_indices,[1])&&eq(policy.continued_target_indices,[2]),"original accepted admission and sole held continuation","zero-entry status, source count, or no-replay policy changed");
 check(original.status==="ROOT_FROZEN_FOR_ONE_EXECUTION"&&eq(original.controller_identity,pins.original_controller)&&eq(original.source_catalog,pins.original_source_catalog)&&eq(original.provider_catalog,pins.original_provider_catalog)&&original.workflow_path===policy.original_workflow_path&&original.workflow_job_name===policy.original_job_name&&Number.isInteger(original.owner_anchor)&&original.owner_anchor===policy.original_owner_anchor&&original.claim_marker===policy.original_claim_marker&&oldcat.sources.length===3&&oldcat.source_count===3&&eq(oldcat.sources.map(x=>x.source_identity.git_blob),oldIds),"complete original frozen boundary","original frozen source and runtime boundary changed");
 check(eq(original.limits,{address_space_bytes:8589934592,per_process_seconds:1200,threads:1})&&original.runtime.version==="4.19.0","original exact process/runtime limits","original frozen source and runtime boundary changed");
 check(eq(policy.current_copy_base,pins.original_provider_catalog)&&oldp.count===7&&oldp.accepted_pairs.length===6&&oldp.compiled_proof_providers.length===1&&providers.count===8&&eq(providers.accepted_pairs,oldp.accepted_pairs)&&providers.compiled_proof_providers.length===2&&eq(providers.compiled_proof_providers[0],oldp.compiled_proof_providers[0])&&eq(providers.native_inline_providers,[])&&eq(oldp.native_inline_providers,[])&&eq(providers.donors,[])&&eq(oldp.donors,[]),"complete literal original seven-provider rows","literal original seven-provider prefix changed");
 const support=providers.compiled_proof_providers[1];
 check(["module","source","object","imports"].every(k=>eq(support[k],ext[k]))&&eq(support.qualification.original_receipt,ext.original_receipt)&&eq(support.qualification.Root_adoption,ext.Root_adoption)&&eq(ext.Root_adoption,pins.adoption)&&ext.source.git_blob===oldIds[0]&&cat.source_count===2&&cat.copied_context_count===8&&policy.current_context_count===8&&cat.actual_selected_required_union===8&&policy.current_required_count===8&&cat.retained_unused_providers===0&&policy.current_unused_count===0&&policy.current_donor_count===0&&eq(cat.audit_vector,[11,9])&&eq(cat.selected_target_dependencies,policy.current_same_run_edges)&&policy.current_same_run_edges.length===1&&policy.current_same_run_edges[0].consumer_index===2&&policy.current_same_run_edges[0].provider_index===1&&policy.current_same_run_edges[0].source.git_blob===ids[0]&&policy.current_same_run_edges[0].required_status==="REQUIRE_FULL_PASS","exact appended accepted support and current selected edge","current accepted extension or selected dependency scope changed");
 const text=bmap.original_controller.text,utf8=s=>unescape(encodeURIComponent(s));
 const oldBytes=utf8(text);
 check(eq(Object.keys(policy.original_entry_invariant_functions).sort(),["main","run_cohort","check_target","reserve_original","record_unentered","finish_unentered","await_root_bindings"].sort()),"complete seven original entry-control functions","original control-flow witness set changed");
 for(const [name,span]of Object.entries(policy.original_entry_invariant_functions)){
  const a=span.start_utf8,z=span.end_utf8;
  check(Number.isInteger(a)&&Number.isInteger(z)&&0<=a&&a<z&&z<=oldBytes.length,"bounded original byte span "+name,"original function span changed");
  const fragment=decodeURIComponent(escape(oldBytes.slice(a,z)));
  check(eq(H.ident(fragment),span.identity)&&fragment.startsWith("def "+name+"("),"exact original function "+name,"original function name changed");
 }
 const count=(s,t)=>s.split(t).length-1;
 check(count(text,"        check_target(index, target, lean, checker, env)\n")===1&&count(text,"        run_cohort(lean, checker, env)\n")===1&&count(text,"        await_root_bindings()\n")===1&&text.indexOf("        await_root_bindings()\n")<text.indexOf("        run_cohort(lean, checker, env)\n")&&text.includes('            record_unentered(index, target, "UNENTERED_BLOCKED", blockers)\n            continue\n'),"original sequential admission/parent/blocked-child flow","original synchronous entry and blocked-child order changed");
 const terminal=j("terminal_metadata"),run=value(terminal.run),jobs=value(terminal.jobs),artifacts=value(terminal.artifacts),job=jobs.jobs[0];
 check(Number.isInteger(run.id)&&run.id===Number(oldRun)&&run.run_attempt===1&&run.head_sha===oldHead&&run.head_branch==="main"&&run.event==="push"&&run.status==="completed"&&run.conclusion==="failure"&&run.workflow_id===policy.original_workflow_id&&run.path===policy.original_workflow_path&&jobs.total_count===1&&jobs.jobs.length===1,"complete original run metadata","completed original run metadata changed");
 check(Number.isInteger(job.id)&&job.id===oldJob&&job.run_id===Number(oldRun)&&job.head_sha===oldHead&&job.name===policy.original_job_name&&job.status==="completed"&&job.conclusion==="failure"&&artifacts.total_count===8&&artifacts.artifacts.length===8&&policy.original_artifact_count===8&&artifacts.artifacts.every(a=>a.workflow_run.id===Number(oldRun)&&a.workflow_run.head_sha===oldHead&&!a.name.includes("-target003-")),"eight actual artifacts with no held-target artifact","completed original job or held-target artifact boundary changed");
 const capture=j("original_endpoint");
 check(capture.isError===false&&capture.structuredContent&&typeof capture.structuredContent.content==="string","saved UTF8 endpoint capture only","original collected log capture changed");
 const log=capture.structuredContent.content,open={},complete={},outcomes=[],bindings=[];
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 function decode64(s){
  if(!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("invalid base64");
  let out="";for(let i=0;i<s.length;i+=4){const n=(alphabet.indexOf(s[i])<<18)|(alphabet.indexOf(s[i+1])<<12)|((s[i+2]==="="?0:alphabet.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:alphabet.indexOf(s[i+3]));out+=String.fromCharCode(n>>>16&255);if(s[i+2]!=="=")out+=String.fromCharCode(n>>>8&255);if(s[i+3]!=="=")out+=String.fromCharCode(n&255);}return out;
 }
 for(const line of log.split("\n")){
  let m=line.match(/FFBA_ORIGINAL_TARGET_OUTCOME (\{.*\})\s*$/);if(m)outcomes.push(JSON.parse(m[1]));
  m=line.match(/FFBA_ROOT_BINDINGS_VALIDATED (\{.*\})\s*$/);if(m)bindings.push(JSON.parse(m[1]));
  m=line.match(/FFBA_EVIDENCE_(FRAME|CHUNK|END) (\{.*\})\s*$/);if(!m)continue;
  const kind=m[1],r=JSON.parse(m[2]),label=r.label;
  if(kind==="FRAME"){check(!(label in open)&&!(label in complete)&&r.status==="BEGIN"&&r.exact===true&&r.redactions===0&&r.encoding==="base64"&&eq(r.original,r.published),"exact frame "+label,"nonexact original evidence frame");open[label]={descriptor:r,bytes:""};}
  else{
   check(label in open,"known frame "+label,"unknown original evidence frame");
   const o=open[label];
   if(kind==="CHUNK"){check(Number.isInteger(r.offset)&&r.offset===o.bytes.length,"exact chunk offset "+label+"/"+r.offset,"original evidence chunk offset changed");o.bytes+=decode64(r.base64);}
   else {const s=decodeURIComponent(escape(o.bytes));check(eq(H.ident(s),o.descriptor.published)&&eq(H.ident(s),r.published),"complete full frame identity "+label,"frame identities");complete[label]=s;delete open[label];}
  }
 }
 check(Object.keys(open).length===0&&Object.keys(complete).length===45&&complete["cohort/final-summary.json"]===bmap.terminal_summary.text&&complete["target002-complete/receipt.json"]===bmap.original_parent_receipt.text&&Object.keys(complete).every(x=>!x.startsWith("target003"))&&eq(Object.keys(complete).filter(x=>x.startsWith("source-entry/")).sort(),oldIds.slice(0,2).map(x=>"source-entry/"+x+".json").sort()),"all45 complete frames and exactly two original entries","original complete transport or exact entered-source boundary changed");
 check(eq(H.ident(complete["target001-complete/receipt.json"]),ext.original_receipt),"original support full receipt frame","frame identities");
 const accepted=JSON.parse(complete["target001-complete/receipt.json"]);
 check(bindings.length===1&&eq(bindings[0],{run_id:oldRun,attempt:1,head:oldHead,source_commits:summary.root_bindings})&&outcomes.length===2&&eq(outcomes.map(r=>r.source.git_blob),oldIds.slice(0,2))&&outcomes.every(r=>r.run_id===oldRun&&Number.isInteger(r.invocations)&&r.invocations===1)&&outcomes[0].verification_status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&outcomes[1].verification_status==="COMPILE_OR_INLINE_AUDIT_REJECTED","actual accepted binding frame and two ordered outcomes","original accepted admission or entered outcomes changed");
 check(summary.run_id===oldRun&&summary.head===oldHead&&summary.status==="COMPLETE_WITH_REJECTIONS_OR_UNENTERED"&&summary.accepted_provider_compiles===0&&summary.accepted_provider_replays===0&&summary.verified_public_theorem_audits===17&&summary.targets.length===3&&summary.source_entry_claims_for_blocked_targets===0&&summary.repository_api_mutations===0&&summary.repository_checkpoint_operations===0&&summary.artifact_count===7&&eq(Object.keys(summary.root_bindings).sort(),[...oldIds].sort()),"original completed partial result and allthree root bindings","original terminal result changed");
 check(policy.original_original_source_outcomes.length===3,"exact three outcome contracts","one original source outcome changed");
 summary.targets.forEach((r,i)=>{const e=policy.original_original_source_outcomes[i];check(r.module===e.module&&eq(r.source,e.source)&&r.status===e.status&&r.verification_status===e.verification_status&&Number.isInteger(r.invocations)&&r.invocations===e.invocations&&(r.original_entry!==null)===e.original_entry_present,"original outcome "+(i+1),"one original source outcome changed");});
 check(Number.isInteger(adoption.run)&&adoption.run===Number(oldRun)&&Number.isInteger(adoption.job)&&adoption.job===oldJob&&adoption.head===oldHead&&adoption.status==="ONE_FULL_PASS_GEOMETRY_REJECTED_OBSERVATION_UNENTERED"&&eq(adoption.frozen_manifest,pins.original_manifest)&&eq(adoption.controller,pins.original_controller)&&eq(adoption.original_endpoint,pins.original_endpoint)&&eq(adoption.final_summary,pins.terminal_summary)&&eq(adoption.actual_metadata,pins.terminal_metadata)&&eq(adoption.accepted.source,ext.source)&&eq(adoption.accepted.object,ext.object)&&eq(adoption.accepted.receipt,ext.original_receipt)&&eq(adoption.rejected.receipt,pins.original_parent_receipt)&&adoption.rejected.invocations===1,"full exact partial-adoption joins","Root original partial adoption changed");
 check(accepted.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&accepted.invocations===1&&eq(accepted.source,ext.source)&&eq(accepted.object,ext.object)&&eq(accepted.original_entry,summary.targets[0].original_entry)&&pr.status==="COMPILE_OR_INLINE_AUDIT_REJECTED"&&pr.invocations===1&&pr.source.git_blob===oldIds[1]&&eq(pr.original_entry,summary.targets[1].original_entry)&&eq(Object.keys(pr.stages),["compile"])&&pr.stages.compile.exit_code!==0,"exact actual PASS and rejected parent receipts","the actual entered parent receipts changed");
 const raw=bmap.original_raw_admission.text,begin="<!-- FFBA_ROOT_PREBADGE_FIXED_CORRELATION_THREE_CURRENT7_ADMISSIONS_V1 -->",end="<!-- /FFBA_ROOT_PREBADGE_FIXED_CORRELATION_THREE_CURRENT7_ADMISSIONS_V1 -->";
 check(count(raw,begin)===1&&count(raw,end)===1&&raw.indexOf(begin)<raw.indexOf(end),"single original marker pair","original admission delimiters changed");
 const inside=raw.slice(raw.indexOf(begin)+begin.length,raw.indexOf(end)).trim();
 check(eq(JSON.parse(inside),admitted)&&eq(Object.keys(admitted).sort(),["schema","repository","run_id","run_attempt","head","manifest","entries"].sort())&&admitted.schema==="FFBA_ROOT_PREBADGE_FIXED_CORRELATION_THREE_CURRENT7_ADMISSIONS_V1"&&admitted.repository==="taco-jpg/p196-algorithm"&&typeof admitted.run_id==="string"&&admitted.run_id===oldRun&&Number.isInteger(admitted.run_attempt)&&admitted.run_attempt===1&&admitted.head===oldHead&&eq(admitted.manifest,pins.original_manifest)&&eq(admitted.entries.map(x=>x.source_git_blob),oldIds),"exact seven-field three-entry admission","complete accepted historical three-success admission changed");
 const updated=value(actual.owner_original_update),owner=value(actual.owner_full_readback);
 check(actual.schema==="ROOT361_PREBADGE_CURRENT7_ACTUAL_ORIGINAL_AUTHORITY_V1"&&eq(actual.frozen_manifest,pins.original_manifest)&&actual.activation===oldHead&&eq(actual.admission,admitted)&&actual.raw_admission===raw&&updated.id===owner.id&&owner.id===original.owner_anchor&&count(owner.body,begin)===1&&count(owner.body,end)===1&&owner.body.slice(owner.body.indexOf(begin),owner.body.indexOf(end)+end.length)===raw.trim()&&actual.bindings.length===3&&actual.original_creation_custodies.length===3,"complete successful owner readback and allthree binding records","complete original owner and binding authority changed");
 const liveRun=value(actual.run_metadata),liveJobs=value(actual.jobs_metadata);
 check(liveRun.id===Number(oldRun)&&liveRun.run_attempt===1&&liveRun.head_sha===oldHead&&liveJobs.jobs[0].id===oldJob,"original binding-time metadata","original live binding metadata changed");
 actual.bindings.forEach((a,i)=>{const e=admitted.entries[i],t=oldcat.sources[i],b=a.binding,id=oldIds[i];check(eq(H.ident(a.content_utf8),a.content_identity),"full binding UTF8 "+i,"input identities");check(a.target_index===i+1&&eq(JSON.parse(a.content_utf8),b)&&Object.keys(b).length===31&&b.source.git_blob===id&&eq(b.source,t.source_identity)&&b.module===t.module&&b.run_id===oldRun&&b.head===oldHead&&b.owner_anchor===original.owner_anchor&&b.global_entry_path===a.path&&eq(b.manifest,pins.original_manifest)&&eq(e.request,{repository_full_name:"taco-jpg/p196-algorithm",branch:"main",path:a.path,content_identity:a.content_identity,sha_argument_supplied:false})&&eq(Object.keys(e).sort(),["source_git_blob","tool","request","response_disposition","response"].sort())&&e.source_git_blob===id&&e.tool==="mcp__codex_apps__github_create_file"&&e.response_disposition==="ORIGINAL_SUCCESS_RESULT_COLLECTED"&&eq(Object.keys(e.response),["commit_sha"])&&e.response.commit_sha===summary.root_bindings[id],"original complete admitted binding "+(i+1),"an original admitted source binding or success changed");if(i<2){const entry=summary.targets[i].original_entry;check(eq(entry.binding,b)&&eq(entry.binding_identity,a.content_identity)&&eq(entry.creation_authority.original_connector_record,e),"actual earlier entry authority "+(i+1),"an earlier actual source lost its original authority");}});

 const c=policy.source_contracts[0],t=targets[1],ot=oldcat.sources[2],binding=j("original_binding_3"),custody=j("original_creation_custody_3"),row=summary.targets[2],adopted=adoption.unentered;
 check(c.original_binding_pin==="original_binding_3"&&c.original_creation_custody_pin==="original_creation_custody_3"&&c.original_target_index===3&&c.current_target_index===2,"exact old3 to current2 mapping","original-to-current held index changed");
 check(c.source.git_blob===ids[1]&&eq(c.source,t.source)&&eq(t.source,ot.source_identity)&&t.module===ot.module&&t.module===c.module&&t.source_utf8===ot.full_source_utf8&&eq(t.imports,ot.imports)&&eq(t.audits,ot.exact_ordered_audit_names)&&eq(t.audits,c.ordered_audits)&&eq(t.imported_audits,ot.exact_ordered_imported_audit_names)&&t.verification_scope===ot.verification_scope&&t.proof_claim===ot.proof_claim&&eq(t.predecessor.historical_source_basis,ot.predecessor)&&t.predecessor.disposition==="EXACT_ORIGINAL_UNCHANGED_SOURCE_ZERO_ENTRY_CONTINUATION"&&t.predecessor.original_run_id===oldRun&&t.predecessor.original_target_index===3&&t.predecessor.original_source_native_entries===0&&t.predecessor.original_entry===null&&t.predecessor.source_bytes_unchanged===true&&t.predecessor.original_global_file_must_remain_held===true&&t.predecessor.recursive_continuation===false&&eq(t.source_review,ot.source_review)&&t.entry_kind==="ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"&&t.native_entries_at_preparation===0,"literal held source, scope, audits and nested historical predecessor","unchanged Observation source, public scope, or proof review changed");
 check(eq(H.ident(t.source_utf8),c.source),"full unchanged Observation bytes","input identities");
 check(row.module===t.module&&eq(row.source,t.source)&&row.status===c.original_status&&row.status==="UNENTERED_BLOCKED"&&row.verification_status===null&&Number.isInteger(row.invocations)&&row.invocations===0&&row.original_entry===null&&eq(row.blocked_by,c.original_blocked_by)&&eq(row,c.original_summary_row)&&eq(adopted,c.original_adoption_record)&&adopted.status===row.status&&Number.isInteger(adopted.invocations)&&adopted.invocations===0&&eq(adopted.source,row.source)&&adopted.module===row.module&&adopted.binding_remains_held===true&&eq(adopted.original_binding_custody,pins.original_creation_custody_3),"distinct complete summary and adoption schemas","exact held summary and distinct adoption record changed");
 const args=custody.arguments,response=custody.original_response,commit=custody.full_creation_commit,readback=custody.full_file_readback;
 check(custody.tool==="mcp__codex_apps__github_create_file"&&custody.source_git_blob===ids[1]&&eq(Object.keys(args).sort(),["repository_full_name","branch","path","message","content"].sort())&&args.repository_full_name==="taco-jpg/p196-algorithm"&&args.branch==="main"&&args.path===c.original_global_path&&args.content===c.original_binding_full_utf8&&args.content===bmap.original_binding_3.text&&eq(custody.binding,binding)&&eq(custody.binding_identity,pins.original_binding_3)&&eq(c.original_binding_identity,pins.original_binding_3)&&eq(actual.bindings[2].content_identity,pins.original_binding_3)&&eq(actual.bindings[2].binding,binding)&&eq(actual.original_creation_custodies[2],pins.original_creation_custody_3),"original create-only arguments and full held binding bytes","supported original create-only arguments or complete binding bytes changed");
 const responseValue=value(response);
 check(eq(Object.keys(responseValue),["commit_sha"])&&responseValue.commit_sha===c.original_binding_commit&&responseValue.commit_sha===commit.sha&&commit.parents.length===1&&commit.parents[0].sha===c.original_binding_parent&&custody.absence_head===c.original_binding_parent&&commit.files.length===1&&commit.files[0].filename===c.original_global_path&&commit.files[0].status==="added"&&commit.files[0].sha===pins.original_binding_3.git_blob&&eq(value(readback),binding)&&readback.structuredContent.content===args.content&&readback.structuredContent.sha===pins.original_binding_3.git_blob&&eq(value(custody.full_commit_response),commit),"successful original sole-added commit and exact readback wrappers","original success, single-added commit, or complete readback changed");
 const expectedBinding={
  schema:policy.original_binding_schema,status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:"taco-jpg/p196-algorithm",branch:"main",run_id:oldRun,run_attempt:1,head:oldHead,
  workflow_id:policy.original_workflow_id,workflow_path:policy.original_workflow_path,job_id:oldJob,job_name:policy.original_job_name,owner_anchor:original.owner_anchor,
  claim_marker:original.claim_marker,manifest:pins.original_manifest,controller:pins.original_controller,source_catalog:pins.original_source_catalog,provider_catalog:pins.original_provider_catalog,
  module:t.module,source:t.source,ordered_audits:t.audits,verification_scope:ot.verification_scope,proof_claim:ot.proof_claim,max_original_compiler_entries:1,
  probe_artifact:policy.original_probe_artifact,initial_context_artifact:policy.original_context_artifact,direct_project_dependency_plan:c.original_dependency_plan,
  fresh_dependency_policy:original.fresh_dependency_policy,excluded_prior_sources:original.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:c.original_global_path};
 check(Object.keys(binding).length===31&&Object.keys(expectedBinding).length===31&&eq(binding,expectedBinding)&&typeof binding.run_id==="string"&&Number.isInteger(binding.run_attempt)&&binding.probe_artifact===summary.audit_probe.carrier.artifact_id&&binding.initial_context_artifact===summary.initial_context_carrier.artifact_id&&summary.audit_probe.status==="PROBE_PASS_NO_P196_CREDIT","complete31-field held original binding","whole original31-field run/source/probe binding changed");
 for(const [k,v]of Object.entries(expectedBinding))check(eq(binding[k],v),"binding field "+k,"31 complete binding fields");
 check(eq(admitted.entries[2].response,responseValue)&&admitted.entries[2].response.commit_sha===c.original_binding_commit,"same successful original create record in admission","matching original successful create record changed");
 const parentTarget=targets[0];
 const currentPlan=[{kind:"PLANNED_EARLIER_FRESH_TARGET",module:parentTarget.module,source:parentTarget.source,target_index:1,ordered_audits:parentTarget.audits,verification_scope:parentTarget.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}];
 check(t.imports.filter(x=>x.startsWith("P196.")).length===1&&t.imports[0]===parentTarget.module&&eq(currentPlan,c.current_dependency_plan)&&eq(binding.direct_project_dependency_plan,c.original_dependency_plan)&&currentPlan.length===1&&c.original_dependency_plan.length===1&&!eq(currentPlan,c.original_dependency_plan),"computed exact current project dependency and distinct original plan","distinct old and current parent plans changed");
 const parent=currentPlan[0],oldParent=c.original_dependency_plan[0];
 check(parent.kind===oldParent.kind&&parent.kind==="PLANNED_EARLIER_FRESH_TARGET"&&parent.module===oldParent.module&&parent.module===parentTarget.module&&eq(parent.source,parentTarget.source)&&parent.source.git_blob===ids[0]&&parent.target_index===1&&oldParent.target_index===2&&oldParent.source.git_blob===oldIds[1]&&eq(parent.ordered_audits,parentTarget.audits)&&eq(parent.ordered_audits,oldParent.ordered_audits)&&parent.required_status==="REQUIRE_FULL_PASS"&&parent.object_resolution==="CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"&&eq(c.parent_repair.source,parent.source)&&eq(c.parent_repair.old_rejected_source,oldParent.source)&&eq(c.parent_repair.original_failed_receipt,pins.original_parent_receipt)&&c.parent_repair.same_public_headers_imports_audits===true,"repaired same-run parent FULL PASS dependency only","same-run repaired Geometry must pass before Observation local entry");
 const authority={
  schema:"FFBA_PRESERVED_INFRASTRUCTURE_ZERO_ENTRY_AUTHORITY_V1",source:t.source,module:t.module,ordered_audits:t.audits,
  original_run_id:oldRun,original_job_id:oldJob,original_head:oldHead,original_binding_path:c.original_global_path,original_binding_identity:pins.original_binding_3,original_binding_commit:c.original_binding_commit,
  original_binding:binding,original_create_file_arguments:args,original_create_file_response:response,
  original_single_added_file_commit:{sha:commit.sha,parents:commit.parents.map(p=>p.sha),file:Object.fromEntries(["filename","status","sha"].map(k=>[k,commit.files[0][k]]))},
  original_commit_verification_provenance:{kind:"ORIGINAL_COMPLETE_CREATE_FILE_COMMIT_CAPTURE",container:pins.original_creation_custody_3,original_create_file_success_container:pins.original_creation_custody_3},
  original_owner_admission:{status:"ACCEPTED_BY_ORIGINAL_RUN",complete_original_admission:admitted,original_authority_container:pins.original_actual_authority,original_raw_admission:pins.original_raw_admission,original_owner_anchor:original.owner_anchor,accepted_root_bindings:summary.root_bindings},
  original_summary_record:c.original_summary_record,original_summary_row:row,original_native_entries:0,zero_entry_evidence:pins,
  zero_entry_control_flow:"EXACT_ORIGINAL_SEQUENTIAL_RUN_COHORT_BLOCKED_TARGET3_AFTER_TARGET2_REJECTION",
  original_binding_run_id_preserved_as_string:true,original_failure_status_preserved:true,current_dependency_plan:currentPlan,recursive_continuation:false};
 const authorityKeys=["schema","source","module","ordered_audits","original_run_id","original_job_id","original_head","original_binding_path","original_binding_identity","original_binding_commit","original_binding","original_create_file_arguments","original_create_file_response","original_single_added_file_commit","original_commit_verification_provenance","original_owner_admission","original_summary_record","original_summary_row","original_native_entries","zero_entry_evidence","zero_entry_control_flow","original_binding_run_id_preserved_as_string","original_failure_status_preserved","current_dependency_plan","recursive_continuation"];
 check(Object.keys(authority).length===25&&eq(Object.keys(authority),authorityKeys),"literal25-key authority shape","continuation authority shape changed");
 check(eq(Object.keys({[ids[1]]:authority}),inter.continuation_sources),"sole exact held-source map","sole held-source authority map changed");

 const processNames=["current_entry_path","read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process"];
 check(eq(Object.keys(inter.four_unchanged_process_helpers),processNames),"four exact unchanged runtime process helpers","literal process helper contract");
 for(const [name,r]of Object.entries(inter.four_unchanged_process_helpers)){
  check(eq(H.ident(r.text),r.identity)&&r.text.startsWith("def "+name+"(")&&!helper.includes("def "+name+"("),"unchanged process helper "+name,"literal process helper contract");
 }
 const guard=inter.four_unchanged_process_helpers.revalidate_continuation_before_process.text;
 check(guard.includes('resolved = resolve_direct_dependencies(target)')&&guard.includes('or direct != original["current_dependency_plan"]')&&guard.includes('or resolved != entry["resolved_project_providers_before_entry"]')&&guard.includes('record["invocations"] != 0 or record["stages"]')&&guard.includes('("replaying " + target["module"])'),'same-run parent/object and ordered process gates retained',"literal process helper contract");
 const masked=maskSource(helper);
 const globals=[...new Set(masked.match(/\b[A-Z][A-Z0-9_]+\b/g)||[])].sort();
 check(globals.every(x=>inter.required_globals.includes(x)),"all introduced external constants declared in exact interface","helper lexical globals");
 check(!globals.includes("OWNER_ANCHOR")&&globals.includes("RECEIPT_CACHE")&&globals.includes("ZERO_ENTRY_CONTROLLER_BYTES"),"historical owner explicit and both immutable raw caches bounded","helper lexical globals");
 check(helper.startsWith("def validate_zero_entry_evidence():\n")&&helper.endsWith("\n\n\n")&&(helper.match(/^def /gm)||[]).length===1&&(helper.match(/^    def /gm)||[]).length===3,"one replacement function and exactly three local helpers","helper lexical globals");
 const stack=[],opens={"(":")","[":"]","{":"}"};
 for(const x of masked){if(x in opens)stack.push(opens[x]);else if(")]}".includes(x)&&stack.pop()!==x)throw Error("mismatched Python delimiter");}
 check(stack.length===0&&!helper.includes("\t"),"balanced delimiters and space indentation","helper lexical syntax");
 const liveSources=cat.sources;
 for(let i=0;i<liveSources.length;i++){
  const x=liveSources[i],directives=[...x.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(m=>m[1]);
  check(eq(directives,x.literal_audit_directives)&&eq(directives,x.audit_bindings.map(a=>a.source_directive))&&directives.every(s=>!s.endsWith("\n")),"grouped audit directives and bindings target "+(i+1),"actual source audit metadata");
 }
 check(helper.includes('same(policy, EXPECTED_ZERO_ENTRY_POLICY) and same(policy, M["zero_entry_continuation_policy"])')&&helper.includes('same(M["source_catalog"], policy["current_source_catalog"])'),"assembled policy/manifest exactness gates retained","runtime-dependent gates retained");
 check(helper.includes('RUN != old_run and HEAD != old_head')&&helper.includes('tuple(TARGET_SOURCES) == source_ids')&&helper.includes('tuple(CONTINUED_SOURCES) == (source_ids[1],)'),"distinct current run and exact selected sources required","runtime-dependent gates retained");
 check(helper.includes('same(original["runtime"], PINNED_RUNTIME) and same(original["checker"], PINNED_CHECKER)')&&helper.includes('same(original["limits"], PINNED_LIMITS)')&&helper.includes('same(original["standard_object_catalog"], M["standard_object_catalog"])'),"runtime/checker/Std immutable identity gates retained","runtime-dependent gates retained");
 check(helper.includes('current_plan = direct_dependency_plan(target)')&&helper.includes('same(current_plan, contract["current_dependency_plan"])'),"assembled actual resolver plan must equal checked policy plan","runtime-dependent gates retained");
 const authorityStart=helper.indexOf("    authority = {"),authorityEnd=helper.indexOf('\n    require(len(authority)',authorityStart),authorityText=helper.slice(authorityStart,authorityEnd);
 const pythonKeys=[...authorityText.matchAll(/"([^"]+)":/g)].map(m=>m[1]);
 check(eq(pythonKeys.filter(k=>authorityKeys.includes(k)),authorityKeys),"all25 literal returned Python keys in exact order","returned authority shape");

 const clone=x=>JSON.parse(JSON.stringify(x));
 const negative=(name,test,originalValue,mutate)=>{
  check(test(originalValue),"positive semantic control "+name,"concrete negative-test controls");
  const bad=clone(originalValue);mutate(bad);
  let rejected=false;try{rejected=!test(bad);}catch{rejected=true;}
  if(!rejected)throw Error("accepted semantic mutant: "+name);
  negatives.push({name,rejected:true});
 };
 const bindingGate=x=>Object.keys(x).length===31&&eq(x,expectedBinding)&&typeof x.run_id==="string"&&Number.isInteger(x.run_attempt);
 for(const k of Object.keys(expectedBinding))negative("original binding field "+k,bindingGate,binding,x=>{x[k]=x[k]===null?{}:typeof x[k]==="string"?x[k]+" ":typeof x[k]==="number"?x[k]+1:typeof x[k]==="boolean"?!x[k]:null;});
 const heldGate=x=>x.row.module===t.module&&eq(x.row.source,t.source)&&x.row.status==="UNENTERED_BLOCKED"&&x.row.verification_status===null&&Number.isInteger(x.row.invocations)&&x.row.invocations===0&&x.row.original_entry===null&&eq(x.row.blocked_by,c.original_blocked_by)&&eq(x.row,c.original_summary_row)&&eq(x.adopted,c.original_adoption_record)&&x.adopted.status===x.row.status&&Number.isInteger(x.adopted.invocations)&&x.adopted.invocations===0&&eq(x.adopted.source,x.row.source)&&x.adopted.module===x.row.module&&x.adopted.binding_remains_held===true&&eq(x.adopted.original_binding_custody,pins.original_creation_custody_3);
 const held={row,adopted};
 negative("held row gained entry",heldGate,held,x=>{x.row.original_entry={};});
 negative("held invocation integer1",heldGate,held,x=>{x.row.invocations=1;});
 negative("held invocation boolean false",heldGate,held,x=>{x.row.invocations=false;});
 negative("adoption replaced by differently shaped terminal row",heldGate,held,x=>{x.adopted=clone(x.row);});
 negative("terminal row replaced by differently shaped adoption",heldGate,held,x=>{x.row=clone(x.adopted);});
 negative("binding no longer held",heldGate,held,x=>{x.adopted.binding_remains_held=false;});
 negative("wrong original blocker",heldGate,held,x=>{x.row.blocked_by=[];});
 const admissionGate=x=>eq(Object.keys(x).sort(),["schema","repository","run_id","run_attempt","head","manifest","entries"].sort())&&x.schema===admitted.schema&&x.repository==="taco-jpg/p196-algorithm"&&typeof x.run_id==="string"&&x.run_id===oldRun&&Number.isInteger(x.run_attempt)&&x.run_attempt===1&&x.head===oldHead&&eq(x.manifest,pins.original_manifest)&&eq(x.entries.map(e=>e.source_git_blob),oldIds)&&x.entries.every((e,i)=>eq(e,admitted.entries[i]));
 negative("original three successes truncated to current two",admissionGate,admitted,x=>{x.entries=x.entries.slice(0,2);});
 negative("original three success order changed",admissionGate,admitted,x=>{[x.entries[0],x.entries[1]]=[x.entries[1],x.entries[0]];});
 negative("original admission numeric run",admissionGate,admitted,x=>{x.run_id=Number(x.run_id);});
 negative("original admission boolean attempt",admissionGate,admitted,x=>{x.run_attempt=true;});
 negative("original admission gained field",admissionGate,admitted,x=>{x.extra=true;});
 negative("original admission response substituted",admissionGate,admitted,x=>{x.entries[2].response=clone(x.entries[1].response);});
 const planGate=x=>eq(x,c.current_dependency_plan)&&x.length===1&&x[0].source.git_blob===ids[0]&&x[0].target_index===1&&x[0].required_status==="REQUIRE_FULL_PASS"&&x[0].object_resolution==="CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"&&!eq(x,c.original_dependency_plan);
 negative("current plan replaced by literal old rejected plan",planGate,currentPlan,x=>{x[0]=clone(oldParent);});
 negative("current plan kept rejected source",planGate,currentPlan,x=>{x[0].source=clone(oldParent.source);});
 negative("current parent index remained old2",planGate,currentPlan,x=>{x[0].target_index=2;});
 negative("current parent lacked all three PASS gates",planGate,currentPlan,x=>{x[0].required_status="COMPILE_ONLY";});
 negative("current object not revalidated before entry",planGate,currentPlan,x=>{x[0].object_resolution="TRUST_PLAN";});
 const copyGate=x=>["module","source","object","imports"].every(k=>eq(x[k],ext[k]))&&eq(x.qualification.original_receipt,ext.original_receipt)&&eq(x.qualification.Root_adoption,ext.Root_adoption);
 negative("accepted copied support wrong receipt",copyGate,support,x=>{x.qualification.original_receipt=clone(pins.original_parent_receipt);});
 negative("accepted copied support wrong source",copyGate,support,x=>{x.source=clone(oldParent.source);});
 negative("accepted copied support wrong object",copyGate,support,x=>{x.object=clone(parent.source);});
 negative("accepted copied support lost original adoption",copyGate,support,x=>{x.qualification.Root_adoption=null;});
 const successGate=x=>x.isError===false&&x.structuredContent&&eq(Object.keys(typeof x.structuredContent.content==="string"?JSON.parse(x.structuredContent.content):x.structuredContent),["commit_sha"])&&(typeof x.structuredContent.content==="string"?JSON.parse(x.structuredContent.content):x.structuredContent).commit_sha===c.original_binding_commit;
 negative("original connector success marked error",successGate,response,x=>{x.isError=true;});
 negative("original connector wrapper lost structure",successGate,response,x=>{x.structuredContent=null;});
 const commitGate=x=>x.sha===c.original_binding_commit&&x.parents.length===1&&x.parents[0].sha===c.original_binding_parent&&x.files.length===1&&x.files[0].filename===c.original_global_path&&x.files[0].status==="added"&&x.files[0].sha===pins.original_binding_3.git_blob;
 negative("create commit became two-parent merge",commitGate,commit,x=>{x.parents.push(clone(x.parents[0]));});
 negative("create commit added second file",commitGate,commit,x=>{x.files.push(clone(x.files[0]));});
 negative("held binding original file modified",commitGate,commit,x=>{x.files[0].status="modified";});
 negative("held binding bytes replaced",commitGate,commit,x=>{x.files[0].sha=oldIds[1];});
 const predGate=x=>eq(x.historical_source_basis,ot.predecessor)&&x.original_run_id===oldRun&&x.original_target_index===3&&x.original_source_native_entries===0&&x.original_entry===null&&x.source_bytes_unchanged===true&&x.original_global_file_must_remain_held===true&&x.recursive_continuation===false;
 negative("current predecessor flattened to old source basis",predGate,t.predecessor,x=>{delete x.historical_source_basis;});
 negative("current predecessor recursively continued",predGate,t.predecessor,x=>{x.recursive_continuation=true;});
 negative("current predecessor lost immutable original file",predGate,t.predecessor,x=>{x.original_global_file_must_remain_held=false;});
 const processChecks={};
 for(const [name,r]of Object.entries(inter.four_unchanged_process_helpers))processChecks[name]=r.identity;
 return {
  schema:"B537_PREBADGE_CURRENT8_OBSERVATION_HELPER_ACTUAL_RECORD_CHECKS_V1",
  status:"ALL_STATIC_ORIGINAL_VALUE_CHECKS_PASS_PYTHON_UNEXECUTED",
  helper:H.ident(helper),input_bank:H.ident(JSON.stringify(B,null,2)+"\n"),current_provider_catalog:providerDoc.identity,
  counts:{comparisons:checks.length,groups:groups.size,semantic_negative_cases:negatives.length,original_inputs:names.length,original_frames:Object.keys(complete).length,original_binding_fields:Object.keys(binding).length,returned_authority_fields:Object.keys(authority).length},
  groups:[...groups],checks,negatives,external_names:globals,unchanged_process_helpers:processChecks,
  checked_authority:{source:t.source,module:t.module,old_index:3,current_index:2,old_run_id:oldRun,old_head:oldHead,original_status:row.status,original_invocations:row.invocations,original_entry:row.original_entry,original_parent:oldParent,current_parent:parent,authority_identity:H.ident(JSON.stringify(authority,null,2)+"\n")},
  exact_input_roles:B.whole_texts.map(r=>({role:r.role,identity:r.identity})),
  runtime_not_executed:["Python parsing/execution","assembled controller current manifest/global wiring","live RUN/HEAD distinctness","live current claim absence/readback","native parent FULL PASS/object resolution","physical support carrier validation","pre-Popen continuation revalidation"],
  scope:"Direct pure-JS translation of the new helper's immutable original-value predicates, complete saved-frame decoding and focused coherent mutants. This is not a Python interpreter or a native/preflight PASS.",
  no_new_execution:{native:false,workflow:false,claims:false,refs:false,original_endpoint:false,binary_payload:false}
 };
}

