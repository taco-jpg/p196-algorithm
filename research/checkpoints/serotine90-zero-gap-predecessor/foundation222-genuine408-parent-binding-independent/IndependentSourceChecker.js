function verifyFoundation222Genuine408ParentBindingSource(input,U) {
  "use strict";
  const checks=[];
  const C=(condition,label,evidence)=>{if(!condition){const e=new Error(label);e.completed_checks=checks;throw e;}checks.push({id:checks.length+1,pass:true,label,...(evidence===undefined?{}:{evidence})});};
  const keys=x=>Object.keys(x).sort();
  const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x!==null&&typeof x==="object"?"{"+keys(x).map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x);
  const eq=(a,b)=>canon(a)===canon(b);
  const rid=body=>U.rawIdentity(U.utf8Encode(body,33554432));
  const rec=(r,label)=>{C(r&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{40}$/.test(r.computed_git_blob)&&/^[0-9a-f]{64}$/.test(r.sha256),label+" complete identity");return {bytes:r.bytes,computed_git_blob:r.computed_git_blob,sha256:r.sha256};};
  const auth=(w,label,pin)=>{C(w&&typeof w.body==="string",label+" complete body");const r=rec(w.record,label);C(eq(rid(w.body),r),label+" whole byte/Git/SHA join");if(pin)C(r.computed_git_blob===pin,label+" exact selected Git");return w.body;};
  const norm=(r,label)=>{C(r&&Number.isSafeInteger(r.bytes)&&r.bytes>=0,label+" byte count");const git=r.computed_git_blob??r.git_blob;C(/^[0-9a-f]{40}$/.test(git)&&/^[0-9a-f]{64}$/.test(r.sha256),label+" full Git and SHA");C(r.git_blob===undefined||r.computed_git_blob===undefined||r.git_blob===r.computed_git_blob,label+" no conflicting Git aliases");return {bytes:r.bytes,computed_git_blob:git,sha256:r.sha256};};
  const parse=w=>JSON.parse(w.body);
  C(input.schema==="p196-independent-foundation222-genuine408-parent-binding-source-input-v1","exact bounded source input schema");
  auth(input.utility,"reused byte utility","1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const I=JSON.parse(auth(input.author_input,"Root complete binding input","17917335df1f4685918d36881245a9c06dd01e7b"));
  C(I.schema==="p196-root179-foundation222-genuine408-parent-binding-input-v1","Root input schema");
  const PINS={
    Foundation222HostFunctionalSource:"4829e3de9e233abc58fea54e15ffe42285feb25d",
    Foundation222HostFunctionalSpec:"5cf27dd712a732e370df10ca323753267cc5960f",
    Foundation222HostFunctionalWorkflow:"f433216cdbeece9feb0e3c6b0f5df81e21327b34",
    Foundation222HostFunctionalInactive:"827b1c905283368ca843f5352a06547e51ed4aee",
    Foundation222ParentAuthorityTemplate:"294e21369add866e2a378951fca08d171a7463d0",
    Foundation222BoundHost:"8ee1d5ef6734c2a55361901e23b7341f200e04e4",
    Foundation222BoundSpec:"2733d40e46ee17dc91978b5387a24b4ba37a463d",
    Foundation222BoundWorkflow:"6498958eb88b2d1b1896f75fe943ba27720c7633",
    Foundation222BoundInactive:"316549f2fa71d80416fdc6e184a7824f0b1429f8",
    Foundation222BoundAuthority:"cce2bdcd217dba5c281d00b2c4fb9a8f91b6ba5f",
    Actual408RuntimeOnlyAuthority:"d5859cc839e912ab66d96e0088408d56180ffa9d",
    Actual408OuterResult:"94e7343af9ac7b869c0a0d4998d61a0752f1e42c",
    Foundation222HostAuthorReview:"fe2d6effdad468321b3b6109158789a428ac18d2",
    Foundation222HostPeerReview:"44bfb0dde4e0ee24591ffa59203c909ddc875dfa"
  };
  C(eq(keys(I.selected),keys(PINS)),"exact fourteen complete selected/history bodies");
  for(const [k,pin] of Object.entries(PINS))auth(I.selected[k],k,pin);
  const old=parse(I.selected.Foundation222HostFunctionalSpec),s=parse(I.selected.Foundation222BoundSpec),p=s.parent,c=s.component;
  const h=I.selected.Foundation222BoundHost.body,oldh=I.selected.Foundation222HostFunctionalSource.body;
  const w=I.selected.Foundation222BoundWorkflow.body,oldw=I.selected.Foundation222HostFunctionalWorkflow.body;
  const a=parse(I.selected.Foundation222BoundInactive),olda=parse(I.selected.Foundation222HostFunctionalInactive);
  const authority=parse(I.selected.Foundation222BoundAuthority),observation=parse(I.selected.Actual408RuntimeOnlyAuthority),template=parse(I.selected.Foundation222ParentAuthorityTemplate),outer=parse(I.selected.Actual408OuterResult);
  const root=JSON.parse(auth(input.root_delta_review,"Root nineteen-check review","bce6ed15868ece7e1e5e4bba98f9ccd3e6540d6c"));
  const peer=JSON.parse(auth(input.independent_actual408_runtime_review,"closed independent actual408 runtime review","a9c8860a2accb6bf70fc57c98133b8f1268af609"));
  C(eq(root.input,input.author_input.record),"Root review binds the same complete source input");
  C(root.check_count===19&&root.status==="BOUNDED_GENUINE_PARENT_DELTA_CHECKED_PENDING_INDEPENDENT","Root bounded review read without replay");
  C(parse(I.selected.Foundation222HostPeerReview).status==="PASS1061_SOURCE_ONLY_COMPLETE_HOST_FUNCTIONAL_REVIEW_PARENT_AND_CURRENT_UNBOUND","closed functional peer qualification retained");
  C(parse(I.selected.Foundation222HostAuthorReview).status==="AUTHOR573_SOURCE_ONLY_PASS_PARENT_COMPACT_AND_CURRENT_EXECUTION_UNBOUND","closed functional author qualification retained");
  C(peer.status==="PASS_INDEPENDENT_REPORTED_USABLE_COMPACT_RUNTIME_AND_EXISTING_FOUNDATION_ONLY","actual408 custody verdict reused with explicit boundary");
  C(eq(peer.root_runtime_authority_record,I.selected.Actual408RuntimeOnlyAuthority.record),"runtime peer binds original d585 authority");
  C(eq(peer.root_custody_review_record,I.selected.Actual408OuterResult.record),"runtime peer binds original outer result");

  const inverse=JSON.parse(auth(input.full_inverse,"complete new source inverse","24de0ab36b29ae8afcd6c3928b0a47d438b4fbcb"));
  C(inverse.schema==="p196-independent-foundation222-genuine408-binding-full-inverse-v1"&&inverse.pair_count===5&&inverse.stage_count===9&&inverse.position_count===9,"complete five-pair nine-position inverse");
  C(inverse.pairs.length===5&&keys(inverse.pool).length===10,"all ten whole inverse bodies supplied");
  let positions=0;
  for(const [git,x] of Object.entries(inverse.pool)){auth(x,"inverse pool "+git,git);}
  const expectedRolePairs=[
    ["spec","Foundation222HostFunctionalSpec","Foundation222BoundSpec"],
    ["host","Foundation222HostFunctionalSource","Foundation222BoundHost"],
    ["workflow","Foundation222HostFunctionalWorkflow","Foundation222BoundWorkflow"],
    ["inactive","Foundation222HostFunctionalInactive","Foundation222BoundInactive"],
    ["authority","Foundation222ParentAuthorityTemplate","Foundation222BoundAuthority"]
  ];
  C(I.physical_delta.length===5&&new Set(I.physical_delta.map(x=>x.path)).size===5,"exact five unique replacement paths");
  for(let n=0;n<expectedRolePairs.length;n++){
    const [role,beforeRole,afterRole]=expectedRolePairs[n],pair=inverse.pairs[n];
    C(pair.role===role&&pair.before_role===beforeRole&&pair.after_role===afterRole,"inverse roles "+role);
    C(eq(pair.before,I.selected[beforeRole].record)&&eq(pair.after,I.selected[afterRole].record),"inverse endpoint identities "+role);
    const row=I.physical_delta.find(x=>x.path===pair.path);
    C(row&&eq(row.before,pair.before)&&eq(row.record,pair.after),"physical replacement joins "+role);
    let body=inverse.pool[pair.before.computed_git_blob].body;
    for(const span of pair.spans){
      C(eq(rid(body),span.input_record),"positioned input identity "+role+"/"+positions);
      C(Number.isSafeInteger(span.char_offset)&&span.char_offset>=0&&body.slice(span.char_offset,span.char_offset+span.before.length)===span.before,"exact replaced text "+role+"/"+positions);
      C(U.utf8Encode(body.slice(0,span.char_offset),33554432).length===span.byte_offset,"UTF8 offset "+role+"/"+positions);
      body=body.slice(0,span.char_offset)+span.after+body.slice(span.char_offset+span.before.length);
      C(eq(rid(body),span.output_record),"positioned output identity "+role+"/"+positions);positions++;
    }
    C(body===I.selected[afterRole].body,"whole forward reconstruction "+role);
    for(const span of pair.spans.slice().reverse()){
      C(body.slice(span.char_offset,span.char_offset+span.after.length)===span.after,"exact reverse selected text "+role);
      body=body.slice(0,span.char_offset)+span.before+body.slice(span.char_offset+span.after.length);
    }
    C(body===I.selected[beforeRole].body,"whole reverse reconstruction "+role);
  }
  C(positions===9,"nine exact positions independently reconstructed");
  const replaceOnce=(body,before,after,label)=>{const at=body.indexOf(before);C(at>=0&&body.indexOf(before,at+before.length)<0,label+" unique literal");return body.slice(0,at)+after+body.slice(at+before.length);};
  C(h===replaceOnce(oldh,PINS.Foundation222HostFunctionalSpec,PINS.Foundation222BoundSpec,"host SPEC pin"),"host changed only SPEC_GIT; all executable predicates literal");
  let expectedWorkflow=replaceOnce(oldw,PINS.Foundation222HostFunctionalSource,PINS.Foundation222BoundHost,"workflow host pin");
  expectedWorkflow=replaceOnce(expectedWorkflow,PINS.Foundation222HostFunctionalSpec,PINS.Foundation222BoundSpec,"workflow spec pin");
  C(w===expectedWorkflow,"workflow exact two-pin replacement");
  const expectedActivation={...olda,workflow_git_blob:PINS.Foundation222BoundWorkflow,spec_git_blob:PINS.Foundation222BoundSpec,controller_git_blob:PINS.Foundation222BoundHost,parent_artifact_id:18004760272};
  C(eq(a,expectedActivation),"inactive activation changes only three pins and observed parent ID");
  C(a.state==="INACTIVE_SOURCE_ONLY"&&["base_commit","root_host_review","fresh_carrier_clearance"].every(k=>a[k]===null),"current activation remains inactive with three null authorities");
  C(a.workflow_path===s.workflow.active_path&&a.workflow_name===s.workflow.name&&a.job_key===s.workflow.job_key&&a.job_name===s.workflow.job_name,"unchanged workflow and activation role map");

  const diff=(x,y,path="")=>{
    if(eq(x,y))return[];
    if(x!==null&&y!==null&&typeof x==="object"&&typeof y==="object"&&Array.isArray(x)===Array.isArray(y)){
      C(eq(keys(x),keys(y)),"no added/deleted JSON keys at "+(path||"/"));
      return Object.keys(x).flatMap(k=>diff(x[k],y[k],path+"/"+k.replace(/~/g,"~0").replace(/\//g,"~1")));
    }
    return[{path,before:x,after:y}];
  };
  const actualDiff=diff(old,s).sort((x,y)=>x.path.localeCompare(y.path));
  const expectedPaths=["/state","/parent/source_commit","/parent/base_commit","/parent/run_id","/parent/job_id","/parent/attempt","/parent/terminal_conclusion","/parent/artifact","/parent/artifact_name","/parent/primary_artifact","/parent/creation_record","/parent/inner_archive_record","/parent/compact_binding_record","/parent/primary_binding_record","/parent/runtime_retirement_record","/parent/runtime_authority_record","/parent/root_custody_review_record","/root_authority_source_pending","/source_files/29/bytes","/source_files/29/computed_git_blob","/source_files/29/sha256"].sort();
  C(actualDiff.length===21&&eq(actualDiff.map(x=>x.path).sort(),expectedPaths),"independently derived exact twenty-one spec JSON paths");
  C(eq(actualDiff,I.spec_delta.slice().sort((x,y)=>x.path.localeCompare(y.path))),"complete before/after values match declared spec delta");
  C(eq(inverse.spec_json_changes,I.spec_delta)&&eq(root.spec_changed_paths,I.spec_delta),"inverse and Root review preserve all twenty-one changes");
  for(const key of Object.keys(old).filter(k=>!["state","parent","root_authority_source_pending","source_files"].includes(k)))C(eq(old[key],s[key]),"unchanged spec block "+key);
  for(let n=0;n<29;n++)C(eq(old.source_files[n],s.source_files[n]),"unchanged selected source row "+n);
  C(eq(s.source_files[29],{...old.source_files[29],...I.selected.Foundation222BoundAuthority.record}),"sole authority source-row identity replacement");
  C(s.source_files[29].path===p.runtime_authority_file,"bound authority path closes against selected source map");
  C(s.source_file_count===30&&s.source_preflight_count===33&&s.source_runtime_file_count===34,"source30/preflight33/runtime34 unchanged");
  C(new Set(s.source_files.map(x=>x.path)).size===30,"no source-map alias duplication");
  C(s.component_source_files_pending===false&&s.root_authority_source_pending===false&&s.state==="ROOT_BOUND_REUSABLE177_FOUNDATION_FOR_222","all concrete require_parent state predicates satisfied");
  C(old.state==="INACTIVE_SOURCE_ONLY_REUSABLE177_AUTHORITY_UNBOUND"&&old.root_authority_source_pending===true,"old unbound state retained honestly");
  const futureKeys=["source_commit","base_commit","run_id","job_id","attempt","output_artifact","output_binding","root_host_review","fresh_carrier_clearance"].sort();
  C(eq(keys(s.future),futureKeys)&&Object.values(s.future).every(x=>x===null),"all nine current/future observations remain null");

  const execution={source_commit:"5c08bf8f919dd12bba65891002bbec311220dff7",base_commit:"73f785b116691bb17902476c4450cae83824829c",run_id:52176035254,job_id:161342168130,attempt:1,terminal_conclusion:"failure"};
  C(eq(Object.fromEntries(Object.keys(execution).map(k=>[k,p[k]])),execution),"parent execution is the genuine failed408 execution");
  C(eq(authority.execution,execution)&&eq(peer.execution,execution),"bound authority and independent runtime review agree on failed parent");
  C(authority.schema==="p196-root179-foundation177-reusable-compact-runtime-authority-v1"&&authority.status==="ROOT_OBSERVED_USABLE_FOUNDATION177_COMPACT_RUNTIME_ONLY","exact unchanged authority schema and runtime-only status");
  const qual={only_runtime_and_existing_foundation_authorized:true,parent_native_admission_required:false,compact_completed_prefix_is_new_admission:false,archive_body_held:false,compact_binding_body_held:false,creation_body_held:false,current_intake_requests:0,current_native_calls:0};
  C(eq(template.qualification,qual)&&eq(authority.qualification,qual),"exact eight-key qualification required by literal validator");
  C(eq(authority,{...observation,qualification:qual}),"all observed d585 fields retained; only qualification projected");
  const removed=keys(observation.qualification).filter(k=>!(k in qual));
  C(eq(removed,["current_whole_output_archive_requests","parent_native_result","partial_prefix_admission_pending","physical_wrapper_and_inner_payloads_require_first_intake_authentication","reported_usable_compact_observation_only"].sort()),"five extra historical descriptive qualifiers retained in whole original d585");
  C(observation.qualification.parent_native_result==="FAILURE_AFTER_THREE_REPORTED_COMPLETE_MODULES"&&observation.qualification.physical_wrapper_and_inner_payloads_require_first_intake_authentication===true,"original failure and first-intake qualification preserved");
  C(authority.parent_native_adoption_record===null&&p.parent_native_adoption_record===null&&p.native_acceptance_required===false,"no parent theorem-admission prerequisite or invented adoption");
  C(["archive_body_held","compact_binding_body_held","creation_body_held"].every(k=>p[k]===false),"all unheld physical-payload flags remain false");
  C(eq(authority.compact_artifact,{...p.artifact,name:p.artifact_name})&&eq(authority.primary_artifact,p.primary_artifact),"primary and compact have distinct exact identities");
  C(eq(authority.compact_artifact,peer.compact_artifact)&&eq(authority.primary_artifact,peer.primary_artifact),"both artifact tuples match the closed independent observation");
  C(p.artifact.id===18004760272&&p.primary_artifact.id===18004635540&&p.artifact.id!==p.primary_artifact.id,"sole next intake selects compact, not primary");
  C(p.artifact.bytes===634719345&&p.artifact.bytes<=s.limits.parent_max_archive_bytes,"observed wrapper fits exact reviewed intake cap");
  C(p.inner_archive_record.bytes===634716605&&p.inner_archive_record.bytes<=s.compact_intake.inner_archive_cap,"observed virtual inner archive fits exact cap");
  C(p.creation_record.bytes===2440&&p.creation_record.bytes<=s.compact_intake.creation_cap,"complete creation identity fits cap");
  C(p.compact_binding_record.bytes<=s.compact_intake.inner_binding_cap&&p.primary_binding_record.bytes<=s.limits.primary_binding_bytes,"both observed binding byte sizes fit exact caps");
  for(const key of ["creation_record","inner_archive_record","compact_binding_record","primary_binding_record","runtime_retirement_record","root_custody_review_record"]){
    rec(p[key],"parent "+key);C(eq(p[key],authority[key])&&eq(p[key],peer[key]),"genuine parent/authority/independent identity "+key);
  }
  C(eq(p.runtime_authority_record,I.selected.Foundation222BoundAuthority.record),"runtime authority bytes pin the derived exact body");
  C(eq(p.root_custody_review_record,I.selected.Actual408OuterResult.record),"Root custody result fully supplied and pinned");
  for(const key of ["original_job_log_record","terminal_jobs_record","artifact_metadata_record"])C(eq(authority[key],peer[key])&&eq(authority[key],outer[key]),"original observation identity "+key);
  C(outer.complete_custody===true&&outer.whole_current403_verified===true&&outer.exact_runtime_archive_verified===true,"observed producer closure reused without payload-read claim");
  C(outer.current_output_archive_bodies_held===false&&outer.current_output_archive_body_requests===0,"outer review held no whole output archive");
  C(eq(authority.compact_marker_observation,outer.optional_compact_marker.value),"entire original compact marker value unchanged");
  C(eq(rid(outer.optional_compact_marker.raw),outer.optional_compact_marker.record),"saved original compact marker exact bytes authenticated");
  C(eq(U.parseLosslessJSON(outer.optional_compact_marker.raw).value,authority.compact_marker_observation),"lossless original compact JSON joins projected authority");
  C(eq(outer.optional_compact_marker.record,peer.reusable_compact_marker_record),"original compact marker tied to independent review");
  const m=authority.compact_marker_observation;
  const markerKeys=["schema","status","source_commit","run_id","attempt","creation_record","archive_record","compact_binding_record","primary_binding_record","created","usable_compact","selected_files","selected_payload_bytes","selected_completed_prefix_modules","runtime_retirement_record","creation_only_upload_allowed","current_artifact_metadata_binding_pending","whole_parent_members_selected","native_verdict_changed","new_mathematical_credit","failure"];
  C(eq(keys(m),markerKeys.sort()),"complete twenty-one-field original compact observation");
  C(m.schema===s.producer.compact.creation_schema&&m.status==="CREATED_EXACT_REUSABLE_COMPACT_PENDING_ARTIFACT_METADATA","literal producer compact schema/status");
  C(m.source_commit===p.source_commit&&m.run_id===String(p.run_id)&&m.attempt===String(p.attempt),"original string-valued compact execution headers retained");
  C(m.created===true&&m.usable_compact===true&&m.failure===null,"usable compact observation, not creation-only");
  C(m.selected_files===692&&m.selected_files<=2048&&m.selected_payload_bytes===634283643&&m.selected_payload_bytes<=2113929216,"original selection count and payload bound");
  C(eq(m.selected_completed_prefix_modules,peer.observations.compact_selected_completed_prefix_modules),"complete selected-prefix names retained solely as custody");
  C(m.creation_only_upload_allowed===true&&m.current_artifact_metadata_binding_pending===true,"original pending marker is not silently rewritten after metadata join");
  C(m.whole_parent_members_selected===0&&m.new_mathematical_credit===0&&m.native_verdict_changed===false,"compact marker grants no extra theorem credit");
  for(const [mk,pk] of [["creation_record","creation_record"],["archive_record","inner_archive_record"],["compact_binding_record","compact_binding_record"],["primary_binding_record","primary_binding_record"],["runtime_retirement_record","runtime_retirement_record"]])C(eq(m[mk],p[pk]),"original marker to bound-parent join "+mk);
  C(eq(outer.optional_compact_observation.uploaded_artifact,authority.compact_artifact)&&eq(outer.current_primary_artifact,authority.primary_artifact),"terminal uploaded-artifact observations agree");
  C(outer.optional_compact_observation.artifact_exists_implies_usable_zip===false&&outer.optional_compact_observation.member_bijection_checked_by_this_reader===false,"metadata observation does not claim physical member authentication");

  const run=JSON.parse(auth(input.observed_metadata.run,"saved terminal run","63e13fb67e94b289d3d469c6b066310433927ad0"));
  const jobs=JSON.parse(auth(input.observed_metadata.jobs,"saved terminal jobs","530135eb7ca1148f37276149280968f12cdda07c"));
  const arts=JSON.parse(auth(input.observed_metadata.artifacts,"saved terminal artifacts","ae5a52ff37cc1497c675ebc5ea5444a89ac3bb8d"));
  C(run.id===p.run_id&&run.run_attempt===p.attempt&&run.head_sha===p.source_commit&&run.status==="completed"&&run.conclusion==="failure","saved terminal run joins exact failed parent");
  const job=jobs.jobs.filter(x=>x.id===p.job_id);
  C(job.length===1&&job[0].run_id===p.run_id&&job[0].run_attempt===p.attempt&&job[0].head_sha===p.source_commit&&job[0].status==="completed"&&job[0].conclusion==="failure","saved terminal job joins exact failed parent");
  C(eq(input.observed_metadata.jobs.record,authority.terminal_jobs_record)&&eq(input.observed_metadata.artifacts.record,authority.artifact_metadata_record),"metadata wrappers match authority originals");
  for(const [role,expected] of [["compact",authority.compact_artifact],["primary",authority.primary_artifact]]){
    const found=arts.artifacts.filter(x=>x.id===expected.id);C(found.length===1,"one observed "+role+" artifact");
    const x=found[0];C(x.name===expected.name&&x.size_in_bytes===expected.bytes&&x.digest==="sha256:"+expected.sha256,"observed exact "+role+" bytes/name/digest");
    C(x.workflow_run.id===p.run_id&&x.workflow_run.head_sha===p.source_commit&&x.expired===false,"observed "+role+" parent and expiry qualification");
  }
  C(eq(s.foundation.context,peer.copied_Foundation_records),"only the existing exact Foundation pair is the restored project context");
  C(eq(norm(s.foundation.source_record,"Foundation source"),norm(peer.copied_Foundation_records["P196/Foundations/LychrelDigitSums.lean"],"observed Foundation source")),"Foundation source full identity");
  C(eq(norm(s.foundation.object_record,"Foundation object"),norm(peer.copied_Foundation_records["P196/Foundations/LychrelDigitSums.olean"],"observed Foundation object")),"Foundation object full identity");
  C(s.runtime.manifest_sha256===peer.exact_runtime_contract.manifest_sha256&&s.runtime.regular_file_count===4672&&s.runtime.checker_commit===peer.exact_runtime_contract.checker_commit,"exact R95 manifest and checker authority remain literal");
  C(eq(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(s.native_prior_debits,{attempts:0,wall_seconds:0,cpu_seconds:0}),"distinct new222 scope keeps original zero-prior1200 group");
  C(eq(c.controller,old.component.controller)&&c.controller.computed_git_blob==="50067bd6c35de6beadc3ed04a071ecc75c6b1fe6"&&c.scope.computed_git_blob==="bf0975316d0cfc0959c9e832cc52e64a631d9669"&&c.inactive_binding.computed_git_blob==="c71a4696ffdc502f3244fb5736539d478ae2ab1b","native controller/scope/inactive unchanged");
  C(s.counts.new_modules===2&&s.counts.full_endpoints===9&&s.counts.explicit_arguments===222&&s.counts.native_stages===6&&s.counts.success_native_originals===49,"exact two/nine/222/six/49 native scope retained");
  C(s.counts.retained_parent_objects===1&&s.counts.retained_parent_context_files===2&&s.counts.initial_objects===1&&s.counts.initial_context_files===6&&s.counts.final_objects===3&&s.counts.final_context_files===8,"strict1/2 to1/6 to3/8 unchanged");
  C(s.counts.accepted_dependency_native_runs===0&&s.counts.other_parent_project_objects===0&&s.counts.historical_endpoint_requests===0&&s.counts.current_carrier_requests===1,"no accepted reruns, extra project objects or historical endpoint use");
  C(s.compact_intake.full_inner_inventory_required===true&&s.compact_intake.unlisted_member_allowed===false&&s.compact_intake.creation_only_allowed_for_intake===false&&s.compact_intake.failed_or_omitted_creation_allowed_for_intake===false,"future host must authenticate complete usable wrapper and inner inventory");
  C(s.compact_intake.inner_archive_virtual===true&&s.compact_intake.whole_wrapper_copies===1&&s.compact_intake.physical_inner_archive_copies===0,"one whole wrapper and virtual inner custody preserved");

  const sliceFunction=name=>{const start=h.indexOf("def "+name+"(");C(start>=0,"literal function exists "+name);let end=h.indexOf("\ndef ",start+1);const cl=h.indexOf("\nclass ",start+1);if(cl>=0&&(end<0||cl<end))end=cl;return h.slice(start,end<0?h.length:end);};
  const loadSpec=sliceFunction("load_spec"),requireParent=sliceFunction("require_parent"),validate=sliceFunction("validate_runtime_authority"),preflight=sliceFunction("source_preflight");
  for(const [label,body,tokens] of [
    ["load_spec",loadSpec,['record["computed_git_blob"] == SPEC_GIT','"ROOT_BOUND_REUSABLE177_FOUNDATION_FOR_222"','all(value is None for value in spec["future"].values())']],
    ["require_parent",requireParent,['spec["state"] == "ROOT_BOUND_REUSABLE177_FOUNDATION_FOR_222"','spec["root_authority_source_pending"] is False','spec["component_source_files_pending"] is False','p["terminal_conclusion"] in ("success","failure")','p["native_acceptance_required"] is False']],
    ["runtime authority",validate,['value["execution"] == {k:p[k]','value["compact_artifact"] == {**p["artifact"],"name":p["artifact_name"]}','value["parent_native_adoption_record"] == p["parent_native_adoption_record"]','"current_intake_requests":0,"current_native_calls":0','marker["created"] is True and marker["usable_compact"] is True','marker["failure"] is None']],
    ["preflight",preflight,['require_parent(spec)','activation["state"] == "ROOT_BOUND_REUSABLE177_FOUNDATION_FOR_222"','for key in ("base_commit","root_host_review","fresh_carrier_clearance")','p["runtime_authority_file"] in records','expected_record(authority_record,p["runtime_authority_record"]','authority = validate_runtime_authority(spec,authority_raw,workspace)']]
  ])for(const token of tokens)C(body.includes(token),label+" retains concrete entry predicate "+token);
  C(preflight.trimStart().startsWith("def source_preflight(spec, raw):\n    require_parent(spec)"),"bound-parent gate precedes all current preflight actions");
  C(s.qualification.current_parent_observations_bound===false&&!h.includes("current_parent_observations_bound"),"inherited descriptive false flag is not an executable authority predicate");
  C(eq(I.invocations,{provider:0,native:0,old_source_gate:0,actual_reader:0,fixture:0}),"Root delta's source-only operation declaration retained");
  C(input.review_scope.old_source_gates_reexecuted===0&&input.review_scope.actual_readers_invoked===0&&input.review_scope.framed_decoders_invoked===0&&input.review_scope.native_invocations===0&&input.review_scope.fixtures===0&&input.review_scope.original_LOG_requests===0&&input.review_scope.archive_requests===0&&input.review_scope.ref_mutations===0,"independent review declares only the new source checker");
  return {
    schema:"p196-independent-foundation222-genuine408-parent-binding-checks-v1",
    status:"PASS_SOURCE_ONLY_EXACT_GENUINE408_PARENT_BINDING_CURRENT_EXECUTION_INACTIVE",
    selected:Object.fromEntries(["Foundation222BoundHost","Foundation222BoundSpec","Foundation222BoundWorkflow","Foundation222BoundInactive","Foundation222BoundAuthority"].map(k=>[k,I.selected[k].record])),
    original_runtime_observation_record:I.selected.Actual408RuntimeOnlyAuthority.record,
    independent_runtime_custody_review_record:input.independent_actual408_runtime_review.record,
    exact_physical_paths:I.physical_delta.map(x=>x.path),spec_changed_paths:actualDiff.map(x=>x.path),
    inverse:{pairs:5,stages:9,positions:9,complete_bodies:10},
    qualified_observations:{parent_execution:execution,compact_artifact:authority.compact_artifact,primary_artifact:authority.primary_artifact,physical_payloads_held:false,new_parent_theorem_credit:0,source_only:true,current_execution:null,qualification_projection_removed_keys:removed,inherited_descriptive_parent_observation_flag:false},
    reused_reviews:{functional_author:I.selected.Foundation222HostAuthorReview.record,functional_peer:I.selected.Foundation222HostPeerReview.record,Root_delta:input.root_delta_review.record,actual408_runtime_peer:input.independent_actual408_runtime_review.record},
    future_requirements:["Fresh exact clean-base approval and first-intake clearance","Separate current activation with genuine source/base/run/job/attempt","Whole wrapper, creation, virtual inner archive and full binding inventory authentication before runtime or Foundation use"],
    operations:{old_source_gate_reexecutions:0,actual_reader_invocations:0,framed_decoder_invocations:0,native_invocations:0,fixtures:0,original_LOG_requests:0,archive_requests:0,ref_mutations:0},
    checks,check_count:checks.length
  };
}
