function reviewMainRoutes(ctx) {
  const {files, H, descriptor, index, originalIndex, carrier, readback} = ctx;
  const rows=[];
  const ok=(scope,name,value)=>rows.push({scope,name,pass:Boolean(value)});
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const clone=x=>JSON.parse(JSON.stringify(x));
  const fp=raw=>H.fingerprint(raw);
  const pin=(raw,p)=>typeof raw==="string"&&fp(raw).git_blob_sha1===p.git_blob_sha1&&fp(raw).sha256===p.sha256&&fp(raw).bytes===p.bytes&&(!p.mode||p.mode==="100644");
  const doc=path=>JSON.parse(files[path]);
  const count=(raw,s)=>raw.split(s).length-1;
  function replaceExact(raw,from,to,n) { if(count(raw,from)!==n)throw Error("Unexpected span multiplicity");return raw.split(from).join(to); }
  function applySpans(raw,spans,inverse=false) {
    const seq=inverse?[...spans].reverse():spans;
    for(const op of seq)raw=replaceExact(raw,inverse?op.after:op.before,inverse?op.before:op.after,op.occurrences);
    return raw;
  }
  function applyPointers(raw,ops,inverse=false) {
    const x=JSON.parse(raw),seq=inverse?[...ops].reverse():ops;
    for(const op of seq) {
      const p=op.pointer.slice(1).split("/").map(s=>s.replace(/~1/g,"/").replace(/~0/g,"~"));
      let o=x;for(const k of p.slice(0,-1)){if(!Object.hasOwn(o,k))throw Error("Missing pointer parent");o=o[k];}
      const k=p[p.length-1],before=inverse?op.after:op.before,after=inverse?op.before:op.after;
      if(!Object.hasOwn(o,k)||!equal(o[k],before))throw Error("Pointer preimage mismatch");
      o[k]=clone(after);
    }
    return JSON.stringify(x,null,2)+"\n";
  }
  const scopes=["243r1","246","247"], names=["HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt","ACTIVATION.TEMPLATE.json","INPUT_BINDINGS.json"];
  ok("shared","exact three independent scopes",equal(descriptor.scopes.map(s=>s.scope),scopes));
  ok("shared","candidate author and current reviewer are distinct",descriptor.author==="/root/audit_existing"&&descriptor.genuine_reviewer==="/root/cap_continuation");
  ok("shared","complete46 origin count",index.members.length===46&&Object.keys(files).length===46&&readback.members.length===46);
  ok("shared","complete21 current carrier count",carrier.files.length===21&&carrier.member_count===21);
  ok("shared","exact45 original origin rows preserved",equal(index.members.slice(0,45),originalIndex.members));
  ok("shared","sole extra index member is author reset record",index.members[45].path==="AUTHOR_STATE_RECOVERY.json");
  for(const m of index.members) {
    ok("shared","whole origin "+m.path,pin(files[m.path],m));
    ok("shared","direct actual origin "+m.path,m.origin.kind==="standalone_blob"&&m.origin.blob_sha===m.git_blob_sha1&&m.origin.repository==="taco-jpg/p196-algorithm");
  }
  for(const m of carrier.files)ok("shared","carrier whole member "+m.path,m.text===files[m.path]&&pin(m.text,m));
  const pattern=doc("pattern245/CURRENT_CONTROL_REVIEW.json"),patternDelta=doc("pattern245/EXACT_ROUTE_DELTA.json");
  ok("shared","245 genuine70/12 retained as pattern",pattern.current_comparisons.total===70&&pattern.current_comparisons.failed===0&&String(pattern.status).startsWith("PASS_DISABLED_MAIN_ONLY_ROUTE"));
  ok("shared","245 pattern selected main",pattern.current_branch==="main"&&pattern.old_branch==="p196-custody/f86-v163-recovery");
  ok("shared","pattern never grants current scope approval",descriptor.route_pattern_authority.current_scope_approval_inherited===false);
  ok("shared","all fresh shared authority disabled",descriptor.fresh_authority.enabled===false&&Object.entries(descriptor.fresh_authority).filter(([k])=>k!=="enabled").every(([,v])=>v===null));
  ok("shared","no source/provider/native/install/ref action in candidate",descriptor.source_edits===0&&descriptor.provider_changes===0&&descriptor.native_execution===0&&descriptor.helper_installation_or_invocation===0&&descriptor.branch_or_tag_or_ref_actions===0);
  ok("shared","no actual activation operation",Array.isArray(descriptor.activation_file_operations)&&descriptor.activation_file_operations.length===0);
  ok("shared","243 complete failure Root closure retained separately",descriptor.original243_closed_failure.Root_publication==="c84c3a947cc8276ceac46a1f90fee697ad09d68c"&&descriptor.original243_closed_failure.whole_seconds==="57.837202669"&&descriptor.original243_closed_failure.already_counted_once_by_Root===true&&descriptor.original243_closed_failure.new_charge_here===false);
  const outcomes=[];
  for(const scope of scopes) {
    const current=n=>files["candidate/"+scope+"/"+n],old=n=>files["history/"+scope+"/"+n];
    const delta=doc("evidence/"+scope+"/EXACT_ROUTE_DELTA.json"),meta=doc("evidence/"+scope+"/MAIN_ROUTE_METADATA.json");
    const declared=descriptor.scopes.find(s=>s.scope===scope);
    const review=doc("history/"+scope+"/PRIOR_CURRENT_CONTROL_REVIEW.json");
    const priorDescriptor=doc("history/"+scope+"/PRIOR_DESCRIPTOR.json");
    const runner=current(names[0]),workflow=current(names[1]),template=doc("candidate/"+scope+"/"+names[2]),input=doc("candidate/"+scope+"/"+names[3]);
    const oldTemplate=doc("history/"+scope+"/"+names[2]),oldInput=doc("history/"+scope+"/"+names[3]);
    const currentPins=Object.fromEntries(names.map(n=>[n,fp(current(n))]));
    ok(scope,"four-file names and order exact",equal(delta.files.map(x=>x.path),names));
    ok(scope,"exact old and candidate branch",delta.old_branch==="p196-custody/f86-v163-recovery"&&delta.candidate_branch==="main");
    ok(scope,"retained genuine control authority exact",pin(files["history/"+scope+"/PRIOR_CURRENT_CONTROL_REVIEW.json"],delta.prior_control_peer)&&pin(files["history/"+scope+"/PRIOR_DESCRIPTOR.json"],delta.prior_descriptor));
    ok(scope,"prior genuine counts retained without rerun",review.current_comparisons.total===(scope==="243r1"?241:487)&&review.current_comparisons.failed===0);
    for(const d of delta.files) {
      ok(scope,d.path+" exact preimage",pin(old(d.path),d.before));
      ok(scope,d.path+" exact current body",pin(current(d.path),d.after));
      const forward=d.literal_spans?applySpans(old(d.path),d.literal_spans):applyPointers(old(d.path),d.json_pointer_operations);
      const inverse=d.literal_spans?applySpans(current(d.path),d.literal_spans,true):applyPointers(current(d.path),d.json_pointer_operations,true);
      ok(scope,d.path+" whole forward equals candidate",forward===current(d.path));
      ok(scope,d.path+" whole inverse equals reviewed predecessor",inverse===old(d.path));
    }
    const expectedRunner=replaceExact(old(names[0]),'BRANCH = "p196-custody/f86-v163-recovery"','BRANCH = "main"',1);
    ok(scope,"independent runner transformation has exactly one BRANCH span",expectedRunner===runner&&delta.files[0].literal_spans.length===1);
    let expectedWorkflow=replaceExact(old(names[1]),"      - p196-custody/f86-v163-recovery\n","      - main\n",1);
    expectedWorkflow=replaceExact(expectedWorkflow,'assert os.environ["GITHUB_REF_NAME"]=="p196-custody/f86-v163-recovery"','assert os.environ["GITHUB_REF_NAME"]=="main"',1);
    expectedWorkflow=replaceExact(expectedWorkflow,fp(old(names[0])).sha256,currentPins[names[0]].sha256,2);
    ok(scope,"independent workflow transformation is two branch spans and two runner hashes",expectedWorkflow===workflow&&delta.files[1].literal_spans.length===3);
    ok(scope,"single strict branch expectation in runner",count(runner,'BRANCH = "main"')===1&&runner.includes('os.environ.get("GITHUB_REF_NAME") == BRANCH == activation["expected_branch"]'));
    ok(scope,"workflow push and bootstrap select main",count(workflow,"      - main\n")===1&&count(workflow,'assert os.environ["GITHUB_REF_NAME"]=="main"')===1);
    ok(scope,"bootstrap remains exact actual SHA not moving branch URL",workflow.includes('sha=os.environ["GITHUB_SHA"]')&&workflow.includes('"+sha+"/"+path'));
    ok(scope,"bootstrap keeps the two exact current runner hashes",count(workflow,currentPins[names[0]].sha256)===2);
    const templatePointers=delta.files[2].json_pointer_operations.map(o=>o.pointer);
    const inputPointers=delta.files[3].json_pointer_operations.map(o=>o.pointer);
    ok(scope,"template delta allowlist exact",equal(templatePointers,scope==="243r1"?["/expected_branch","/approved_runner_sha256","/approved_workflow_sha256"]:["/expected_branch","/approved_runner_sha256","/approved_workflow_sha256","/required_route"]));
    ok(scope,"input delta allowlist exact",equal(inputPointers,scope==="243r1"?["/pins/runner","/pins/workflow","/pins/activation_template"]:["/pins/runner","/pins/workflow","/pins/activation_template","/route","/qualification"]));
    const expectedTemplate=clone(oldTemplate);
    expectedTemplate.expected_branch="main";expectedTemplate.approved_runner_sha256=currentPins[names[0]].sha256;expectedTemplate.approved_workflow_sha256=currentPins[names[1]].sha256;
    if(scope!=="243r1")expectedTemplate.required_route=clone(template.required_route);
    ok(scope,"template has no unlisted value or key-order change",JSON.stringify(expectedTemplate,null,2)+"\n"===current(names[2]));
    const expectedInput=clone(oldInput);
    expectedInput.pins.runner=currentPins[names[0]];expectedInput.pins.workflow=currentPins[names[1]];expectedInput.pins.activation_template=currentPins[names[2]];
    if(scope!=="243r1"){expectedInput.route=clone(input.route);expectedInput.qualification=input.qualification;}
    ok(scope,"input has no unlisted value or key-order change",JSON.stringify(expectedInput,null,2)+"\n"===current(names[3]));
    ok(scope,"three dependent input pins bind current whole bodies",equal(input.pins.runner,currentPins[names[0]])&&equal(input.pins.workflow,currentPins[names[1]])&&equal(input.pins.activation_template,currentPins[names[2]]));
    for(const k of Object.keys(oldInput.pins).filter(k=>!["runner","workflow","activation_template"].includes(k)))ok(scope,"unchanged retained input pin "+k,equal(input.pins[k],oldInput.pins[k]));
    ok(scope,"current full target/query rows unchanged",equal(input.ordered_targets,oldInput.ordered_targets)&&equal(template.target_order,oldTemplate.target_order)&&template.maximum_new_targets===1);
    ok(scope,"provider selection and all six count joins unchanged",equal(input.provider_selection,oldInput.provider_selection)&&equal(input.count_joins,oldInput.count_joins)&&equal(input.count_joins,declared.count_joins_unchanged));
    ok(scope,"full source and audit pins match declared current authority",equal(input.pins.source,declared.source_full_audit_unchanged.source)&&equal(input.pins.full_literal_audit,declared.source_full_audit_unchanged.full_audit)&&equal(input.pins.source_peer,declared.source_full_audit_unchanged.source_peer));
    ok(scope,"resources/runtime/wrapper/reserve metadata unchanged",["resources","runner_budget_seconds","final_reserve_seconds","job_minutes","step_minutes","runtime","runner_http429_transport","shared_failure_hook","approved_public_evidence_helper"].every(k=>equal(input[k],oldInput[k])));
    ok(scope,"600s stage 750s wrapper and14/13-minute limits remain",input.resources.cpu_seconds===600&&input.resources.wall_seconds===600&&input.runner_budget_seconds===750&&input.job_minutes===14&&input.step_minutes===13);
    ok(scope,"template resource/provider/restoration controls unchanged",["limits","runner_budget_seconds","provider_restoration","deduplication"].every(k=>equal(template[k],oldTemplate[k])));
    ok(scope,"frozen accounting and all historical unknowns unchanged",equal(input.accounting,oldInput.accounting)&&equal(template.prior_accounting,oldTemplate.prior_accounting)&&equal(template.latest_root_accounting_observation,oldTemplate.latest_root_accounting_observation));
    ok(scope,"template disabled and fresh task/peer/preparation null",template.enabled===false&&["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task","required_current_control_review"].every(k=>Object.hasOwn(template,k)&&template[k]===null));
    ok(scope,"input fresh authority unchanged and disabled",equal(input.authority,oldInput.authority)&&input.authority.enabled===false&&["current_control_peer","approved_task_id","task","fence","expiresAt","activation_id","reviewed_preparation_commit","operative_ledger"].every(k=>input.authority[k]===null));
    ok(scope,"expected Root797 actor unchanged",equal(template.required_actual_actor,oldTemplate.required_actual_actor)&&equal(input.required_actual_actor,oldInput.required_actual_actor)&&runner.includes('task["agentNumber"] == 797'));
    if(scope!=="243r1"){
      const r=template.required_route;
      ok(scope,"route object keys retained and shared with input",equal(Object.keys(r),Object.keys(oldTemplate.required_route))&&equal(r,input.route));
      ok(scope,"current route accurately names changed main guards",r.existing_runner_and_workflow_branch_guards==="main"&&r.existing_tested_guards_unchanged===false&&r.status==="DISABLED_MAIN_ONLY_ROUTE_CANDIDATE_GENUINE_REVIEW_AND_FRESH_ROOT_REQUIRED");
      ok(scope,"route object grants no current approval or ref authority",r.approved_route===null&&r.route_approval===null&&r.branch_ref_write_authority===false&&r.no_custody_branch_creation===true&&r.Root_only_integration_and_activation===true);
      ok(scope,"route narrative preserves fresh main qualification",r.qualification.includes("fresh actual main preparation/task/ledger")&&r.qualification.includes("not a fresh-main catalog approval"));
      ok(scope,"input qualification no longer describes old branch guard as unchanged",input.qualification.includes("Only the branch/main-bootstrap expectations")&&!input.qualification.includes("engine, branch guards"));
    } else {
      ok(scope,"243 original failure requirement unchanged",equal(template.original243_failure_requirement,oldTemplate.original243_failure_requirement)&&equal(input.original243_failure_requirement,oldInput.original243_failure_requirement));
      ok(scope,"243 full closure is separated from frozen pending history",meta.original243_failure.Root_closed_publication==="c84c3a947cc8276ceac46a1f90fee697ad09d68c"&&meta.original243_failure.frozen_original243_failure_requirement_unchanged===true&&meta.original243_failure.charge_not_added_here===true);
    }
    ok(scope,"current peer aliases preserved and explicitly require new review",meta.required_current_peer_alias===delta.operative_root+"/CURRENT_CONTROL_REVIEW.json"&&input.authority.required_peer_alias===meta.required_current_peer_alias&&meta.current_main_route_peer===null&&meta.prior_review_preserved_under_history===true);
    ok(scope,"workflow fetches current peer by fresh activation hash",workflow.includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")')&&runner.includes('bind_raw(review_raw, tuple(activation["current_control_review_pin"])'));
    ok(scope,"current metadata main/catalog authorities remain unset",meta.fresh_authority.enabled===false&&Object.entries(meta.fresh_authority).filter(([k])=>k!=="enabled").every(([,v])=>v===null)&&meta.catalog_qualification.current_main_catalog_maintenance_result===null&&meta.catalog_qualification.frozen_result_is_not_fresh_main_approval===true);
    ok(scope,"no ACT body or overwrite supplied",meta.actual_activation_body_in_payload===false&&meta.no_change_to_existing_activation_file===true);
    for(const d of declared.current_four)ok(scope,"descriptor pin "+d.name,pin(current(d.name),d));
    ok(scope,"scope metadata current delta pin exact",pin(files["evidence/"+scope+"/EXACT_ROUTE_DELTA.json"],meta.current_four_file_delta)&&pin(files["evidence/"+scope+"/EXACT_ROUTE_DELTA.json"],declared.exact_delta));
    ok(scope,"scope metadata actual operative paths agree",meta.operative_root===delta.operative_root&&meta.operative_workflow===delta.operative_workflow&&input.proposed_root===delta.operative_root&&input.proposed_workflow===delta.operative_workflow);
    outcomes.push({scope,runner:currentPins[names[0]],workflow:currentPins[names[1]],template:currentPins[names[2]],inputs:currentPins[names[3]],prior_current_comparisons:review.current_comparisons.total,prior_current_assessments:review.independent_assessments.length||review.independent_assessments,source_and_audit:declared.source_full_audit_unchanged,counts:input.count_joins});
  }
  const payload=doc("MAIN_READY_PAYLOAD.json");
  ok("shared","main payload exact15 paths/12 bodies",payload.files.length===15&&payload.operative_unique_bodies===12&&new Set(payload.files.map(x=>x.repository_path)).size===15);
  ok("shared","payload has no ACT operations and preserves prior ACT",payload.activation_file_operations.length===0&&payload.preserve_existing_ACT_byte_for_byte===true&&payload.no_branch_or_tag_creation===true&&payload.no_retired_branch_publication===true);
  for(const scope of scopes){
    const d=descriptor.scopes.find(x=>x.scope===scope),p=payload.files.filter(x=>x.scope===scope);
    const expected=[d.operative_root+"/HOSTED_RUNNER.py",d.operative_root+"/HOSTED_WORKFLOW.yml.txt",d.operative_workflow,d.operative_root+"/ACTIVATION.TEMPLATE.json",d.operative_root+"/INPUT_BINDINGS.json"];
    ok(scope,"publication path mapping exact",equal(p.map(x=>x.repository_path),expected));
    ok(scope,"all publication payload pins current",p.every(x=>pin(files[x.packet_path],x)));
    ok(scope,"workflow mirror exact same body",p[1].git_blob_sha1===p[2].git_blob_sha1&&p[2].mirror_of_packet_workflow===true);
    ok(scope,"ACT/current peer placeholders excluded",p.every(x=>!x.repository_path.endsWith("/ACTIVATION.json")&&!x.repository_path.endsWith("/CURRENT_CONTROL_REVIEW.json")));
  }
  ok("shared","payload current main and live ledger unset",["actual_main_head","actual_main_tree","preparation_commit","current_genuine_route_peer","operative_ledger"].every(k=>payload[k]===null));
  const byScope=Object.fromEntries(["shared",...scopes].map(s=>{const x=rows.filter(r=>r.scope===s);return[s,{total:x.length,passed:x.filter(r=>r.pass).length,failed:x.filter(r=>!r.pass).length}];}));
  return {schema:"p196-three-scope-main-route-independent-focused-comparisons-v1",reviewer:"/root/cap_continuation",author:"/root/audit_existing",total:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,by_scope:byScope,rows,outcomes,old_author156_or_source_or_control_suites_run:0,native:0,provider:0,ref:0,installation:0};
}
return reviewMainRoutes;