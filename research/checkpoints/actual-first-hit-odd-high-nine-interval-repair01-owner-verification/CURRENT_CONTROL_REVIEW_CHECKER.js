function reviewCurrentControl(D,H) {
  const checks=[];
  function ck(name,pass,detail){checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});}
  const raw=n=>D[n].raw, obj=n=>D[n].obj??JSON.parse(raw(n));
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const count=(s,x)=>s.split(x).length-1;
  const d=obj("delta"), i=obj("installation"), t=obj("template"), ot=obj("old_template");
  const m=obj("manifest"),om=obj("old_manifest"),c=obj("closure"),oc=obj("old_closure");
  const peer=obj("source_peer"), failure=obj("failure");
  const splitPointer=p=>p===""?[]:p.slice(1).split("/").map(x=>x.replace(/~1/g,"/").replace(/~0/g,"~"));
  function at(o,p){return splitPointer(p).reduce((a,k)=>a[k],o);}
  function patch(base,ops,orders) {
    let o=JSON.parse(JSON.stringify(base));
    for(const e of ops) {
      if(!["add","replace","remove"].includes(e.op))throw Error("Unexpected operation");
      const ks=splitPointer(e.path);if(!ks.length)throw Error("Unexpected root operation");
      const k=ks.pop(),p=ks.reduce((a,z)=>a[z],o);
      if(e.op!=="add"&&!Object.prototype.hasOwnProperty.call(p,k))throw Error("Missing path "+e.path);
      if(Array.isArray(p)){
        const n=k==="-"?p.length:Number(k);
        if(e.op==="remove")p.splice(n,1);
        else if(e.op==="add")p.splice(n,0,e.value);
        else p[n]=e.value;
      }else if(e.op==="remove")delete p[k];else p[k]=e.value;
    }
    for(const e of orders) {
      const old=at(o,e.path);
      if(!same([...Object.keys(old)].sort(),[...e.keys].sort()))throw Error("Order-key mismatch");
      const replacement=Object.fromEntries(e.keys.map(k=>[k,old[k]]));
      const ks=splitPointer(e.path);
      if(!ks.length)o=replacement;
      else{const k=ks.pop();ks.reduce((a,z)=>a[z],o)[k]=replacement;}
    }
    return JSON.stringify(o,null,2)+"\n";
  }
  function textGroupPair(label,oldName,newName,groups){
    let current=raw(oldName);
    for(const g of groups){
      ck(label+": unique bounded preimage for "+g.label,count(current,g.old_text)===g.occurrences);
      current=current.split(g.old_text).join(g.new_text);
    }
    ck(label+": complete forward bytes",current===raw(newName));
    let original=raw(newName);
    for(const g of [...groups].reverse()){
      ck(label+": unique bounded inverse for "+g.label,count(original,g.new_text)===g.occurrences);
      original=original.split(g.new_text).join(g.old_text);
    }
    ck(label+": complete inverse bytes",original===raw(oldName));
  }
  ck("Exactly four runner and six workflow groups",d.runner_groups.length===4&&d.workflow_groups.length===6);
  textGroupPair("Runner","old_runner","runner",d.runner_groups);
  textGroupPair("Workflow","old_workflow","workflow",d.workflow_groups);
  ck("Exactly three non-root metadata deltas",same(d.metadata.map(x=>x.name),["template","manifest","closure"]));
  for(const e of d.metadata){
    ck(e.name+": exact old pin",same(H.fingerprint(raw("old_"+e.name)),e.baseline));
    ck(e.name+": exact current pin",same(H.fingerprint(raw(e.name)),e.current));
    ck(e.name+": complete metadata forward",patch(obj("old_"+e.name),e.forward,e.forward_orders)===raw(e.name));
    ck(e.name+": complete metadata inverse",patch(obj(e.name),e.inverse,e.inverse_orders)===raw("old_"+e.name));
    ck(e.name+": non-root operation scope",e.forward.every(x=>x.path!=="")&&e.inverse.every(x=>x.path!==""));
  }
  const oldWF=d.workflow_groups.find(g=>g.label==="Separate operative workflow path").old_text;
  const newWF=i.workflow_path;
  function functionTail(s){const k=s.search(/^def /m);if(k<0)throw Error("No functions");return s.slice(k);}
  ck("Every runner function unchanged modulo exact workflow identity",functionTail(raw("runner")).split(newWF).join(oldWF)===functionTail(raw("old_runner")));
  ck("Workflow permissions, global concurrency and attempt guards retained",raw("workflow").includes("permissions:\n  actions: read\n  contents: read\n")&&raw("workflow").includes("group: p196-owner-native-verification-v1\n  cancel-in-progress: false")&&raw("workflow").includes('assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"'));
  const parseTargets=s=>JSON.parse(JSON.parse(s.match(/^TARGETS = json\.loads\((.*)\)$/m)[1]));
  const ts=parseTargets(raw("runner")),ots=parseTargets(raw("old_runner"));
  ck("One fixed target only",ts.length===1&&ots.length===1);
  const target=ts[0],oldTarget=ots[0];
  const allowed=["source_pin","source_git_sha1","source_review_blob","source_review_scope","source_status","source_publication","source_review_publication","source_review_path","source_origin_publication","source_origin_root","source_origin","audit_origin","source_review_origin","canonical_literal_audit_filename","physical_audit_alias_qualification"];
  ck("Only repair source/peer and exact origin fields change in TARGETS",same(Object.fromEntries(Object.entries(target).filter(([k])=>!allowed.includes(k))),Object.fromEntries(Object.entries(oldTarget).filter(([k])=>!allowed.includes(k)))));
  ck("Current source exact published bytes",target.source_git_sha1===D.published_source.pin.git_blob_sha1&&same(target.source_pin,[D.published_source.pin.bytes,D.published_source.pin.sha256]));
  ck("Full audit exact published bytes",target.audit_git_sha1===D.published_audit.pin.git_blob_sha1&&same(target.audit_pin,[D.published_audit.pin.bytes,D.published_audit.pin.sha256]));
  ck("Current source peer exact published bytes",target.source_review_blob===D.published_source_peer.pin.git_blob_sha1&&raw("source_peer")===raw("published_source_peer"));
  ck("Published source origin exact",same(target.source_origin,D.published_source.origin));
  ck("Published audit origin exact",same(target.audit_origin,D.published_audit.origin));
  ck("Published genuine source review origin exact",same(target.source_review_origin,D.published_source_peer.origin));
  ck("Source and peer publication matches actual fetched commit",target.source_publication===D.published_source.origin.commit&&target.source_review_publication===D.published_source_peer.origin.commit&&target.source_origin_publication===D.published_source.origin.commit);
  ck("Source-review header binds current source and unchanged full audit",same(peer.source,D.published_source.pin)&&same(peer.full_literal_audit,D.published_audit.pin));
  ck("Source reviewer is Root and source author remains Cap",peer.reviewer.logical_agent==="/root"&&peer.reviewer.candidate_authorship===false&&t.current_source_authority.source_author==="/root/cap_continuation"&&t.current_source_authority.source_reviewer==="/root");
  ck("Current control authorship is Root",t.current_source_authority.current_control_author==="/root");
  ck("New genuine source scope20/8 separately retained from old129/18",peer.current_comparisons===20&&peer.mathematical_assessments.length===8&&t.current_source_authority.genuine_comparisons===20&&t.current_source_authority.genuine_assessments===8&&t.current_source_authority.retained_original_genuine_peer.git_blob_sha1==="39234456efd2839a2da12ecf7aa91621674e000c");
  ck("Original source4/audit4 ordered query names unchanged",same(target.source_commands,oldTarget.source_commands)&&same(target.source_queries,oldTarget.source_queries)&&target.source_queries.length===4&&same(target.audit_commands,oldTarget.audit_commands)&&same(target.audit_queries,oldTarget.audit_queries)&&target.audit_queries.length===4);
  ck("Two complete10/1 literals and both public endpoints unchanged",target.literal_declarations===2&&target.public_theorem_declarations===2&&same(t.current_source_authority.public_arities,[10,1])&&same(t.current_source_authority.full_literal_arities,[10,1]));
  ck("Sole direct accepted295 import unchanged",same(target.source_imports,["OneEightLow111Complete31FirstHitJoinCore"])&&same(target.source_imports,oldTarget.source_imports));
  ck("Strict compile/default same-object replay/full literal gates unchanged",same(target.required_leaf_stage_order,["compile","default_replay","full_literal_audit"])&&target.required_leaf_stage_count===3&&same(t.required_leaf_actions,ot.required_leaf_actions));
  ck("All resource limits and runner budget unchanged",same(t.limits,ot.limits)&&t.runner_budget_seconds===ot.runner_budget_seconds&&t.limits.memory_bytes===8589934592&&t.limits.cpu_seconds===600&&t.limits.cpu_count===1);
  ck("Every accepted provider record byte-equivalent",same(m.objects,om.objects)&&m.objects.length===184);
  ck("Every original archive record byte-equivalent",same(m.archives,om.archives)&&Object.keys(m.archives).length===3);
  ck("Accepted provider import graph unchanged",same(m.accepted_imports,om.accepted_imports)&&Object.keys(m.accepted_imports).length===184);
  ck("Selected topological order and complete graph unchanged",same(c.topological_order,oc.topological_order)&&same(c.graph,oc.graph)&&same(c.direct_imports,oc.direct_imports));
  ck("Selected physical counts unchanged",same(m.selected_provider_counts,om.selected_provider_counts)&&same(c.counts,oc.counts)&&same(t.expected_provider_counts,c.counts)&&c.counts.providers===184&&c.counts.historical_identities===200&&c.counts.git_carrier_parts===84&&c.counts.archive_object_members===138&&c.counts.archives===3);
  ck("All200 historical identities bind one unchanged body",same(c.identities,oc.identities)&&same(c.identities,d.identities_byte_identical)&&c.identities.git_blob_sha1==="31c727f807e6ede37dd19bbe5f4e6729723b86c7");
  ck("Existing protected runtime and standard-library pins unchanged",t.physical_custody_sha256===ot.physical_custody_sha256&&t.standard_pins_sha256===ot.standard_pins_sha256&&m.physical_custody_sha256===om.physical_custody_sha256);
  ck("Original ShortBoundary and shared Foundation routes unchanged",same(m.original_short_boundary_preserved,om.original_short_boundary_preserved)&&same(m.shared_foundation,om.shared_foundation));
  ck("Original admitted295 donor remains exact",same(m.current_added_admitted295,om.current_added_admitted295)&&same(c.actual295_admission,oc.actual295_admission)&&same(c.actual295_addon,oc.actual295_addon));
  ck("Transport/authentication/failure exporter unchanged",same(t.provider_transport,ot.provider_transport)&&same(t.current_authority_transport,ot.current_authority_transport)&&same(t.failed_receipt_export,ot.failed_receipt_export));
  ck("Disabled candidate has no provider/new native permission",target.enabled===false&&target.activation_authority==="NONE_DISABLED_DESCRIPTOR_ONLY"&&target.provider_scope.provider_execution_permitted===false&&t.enabled===false&&m.activation_enabled===false&&i.provider_execution===0&&i.native_execution===0);
  const nullFields=["activation_id","approved_preparation_commit","current_control_review_pin","owner_authorization","legacy_preflight","authority_delta_review","operative_ledger","source_consumption_record","current_root_ledger","current_genuine_control_review","physical_installation"];
  ck("Every current executable authority field remains null",nullFields.every(k=>t[k]===null)&&i.fresh_control_peer===null&&i.fresh_authority===null&&i.ACT===null);
  ck("Fresh ledger and unknown history are not promoted to authority",t.accounting_prerequisites.fresh_Root_ledger===null&&t.accounting_prerequisites.prior_accounting===null&&t.accounting_prerequisites.historical_all_time_totals===null&&t.accounting_prerequisites.observation_is_not_operating_authority===true);
  ck("New source hash gives distinct permanent claim",t.claim_path.endsWith("/"+D.published_source.pin.sha256+".json")&&t.claim_path!==ot.claim_path&&t.activation_path.endsWith("/"+D.published_source.pin.sha256+".json"));
  ck("Activation/workflow paths agree across template, installation and trigger",t.activation_path===i.activation_path&&t.claim_path===i.claim_path&&t.workflow_path===i.workflow_path&&raw("workflow").includes("      - "+t.activation_path+"\n")&&raw("runner").includes('PACKET = "'+i.root+'"'));
  ck("Old failed source claim remains permanently consumed",d.baseline_actual_failure.source_claim_permanently_consumed===true&&t.actual_failed_source_baseline.source_claim_permanently_consumed===true&&failure.source_claim_permanently_consumed===true&&d.baseline_actual_failure.source.git_blob_sha1===peer.baseline_source.git_blob_sha1);
  ck("Exact original run/job/head and source failure preserved",failure.run===d.baseline_actual_failure.run_id&&failure.job===d.baseline_actual_failure.job_id&&failure.head===d.baseline_actual_failure.activation&&same(failure.source,d.baseline_actual_failure.source));
  ck("Full original compile-log identity retained",same(failure.compile_log,peer.failed_attempt.full_log)&&failure.compile_log.git_blob_sha1==="724952265a4d5062a89216ed078f3e651dc960af");
  ck("Original36.485418422 charge remains counted once",failure.whole_charge==="36.485418422"&&d.baseline_actual_failure.whole_seconds===failure.whole_charge&&d.baseline_actual_failure.already_charged_once===true&&t.accounting_prerequisites.failed297_charge_already_counted_once===true);
  ck("No failed provider or target object is admitted",d.baseline_actual_failure.object_admitted===false&&peer.native_admission===false&&failure.status==="PASS_ORIGINAL_FAILURE_PRESERVED_ZERO_ADMISSION");
  ck("Whole metadata repeats exact current source authority",same(i.source_authority,t.current_source_authority)&&same(m.source_authority.source,D.published_source.pin)&&same(m.source_authority.audit,D.published_audit.pin)&&same(m.source_authority.source_peer,D.published_source_peer.pin)&&same(m.source_authority.source_origin,target.source_origin)&&same(m.source_authority.audit_origin,target.audit_origin)&&same(m.source_authority.source_review_origin,target.source_review_origin));
  ck("Current closure and manifest pins consistently bind exact bodies",same(t.exact_selected_closure,D.closure.pin)&&same(t.closed_manifest,D.manifest.pin)&&same(i.closure,D.closure.pin)&&same(c.manifest,D.manifest.pin)&&same(t.closed_manifest_pin,[D.manifest.pin.bytes,D.manifest.pin.sha256]));
  ck("Exact delta and source repair identities bound",same(i.exact_delta,D.delta.pin)&&same(d.source_review,D.source_peer.pin)&&same(d.source_repair_delta,peer.exact_delta));
  const files=i.operative_files,byPath=Object.fromEntries(files.map(f=>[f.path,f]));
  ck("Ten unique physical installation rows",files.length===10&&Object.keys(byPath).length===10);
  function fileIs(path,pin){const f=byPath[path];return f&&["bytes","sha256","git_blob_sha1","mode"].every(k=>f[k]===pin[k]);}
  for(const [name,leaf] of [["runner","HOSTED_RUNNER.py"],["workflow","WORKFLOW.yml"],["template","ACTIVATION.template.json"],["manifest","CLOSED_ACCEPTED_OBJECT_MANIFEST.json"],["source_peer","CURRENT_SOURCE_REVIEW.json"]])ck("Physical installation exact "+leaf,fileIs(i.root+"/"+leaf,D[name].pin));
  ck("Physical operative workflow alias exact",fileIs(i.workflow_path,D.workflow.pin));
  ck("Physical source alias exact",fileIs(i.root+"/"+target.source_archive_path,D.published_source.pin));
  ck("Physical full-audit alias exact",fileIs(i.root+"/"+target.audit_archive_path,D.published_audit.pin)&&target.audit_relative_path==="OneEightLow111FirstHitOddHighNineCorridorCoreAudit.lean"&&target.audit_origin.path.endsWith("/"+target.canonical_literal_audit_filename));
  ck("Physical identities alias exact",fileIs(i.root+"/ACCEPTED_OBJECT_IDENTITIES_200.json",d.identities_byte_identical));
  const sp=byPath[i.root+"/STANDARD_LIBRARY_PINS.json"];
  ck("Previously missing standard-pins physical alias explicitly supplied",sp&&sp.git_blob_sha1==="126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6"&&sp.bytes===298950&&sp.sha256===t.standard_pins_sha256&&raw("runner").includes('STANDARD_PINS = (298950, "'+sp.sha256+'")'));
  ck("No operative ACT or permanent claim included in disabled installation",!files.some(f=>f.path===t.activation_path||f.path===t.claim_path||/\/ACTIVATION\.json$/.test(f.path)));
  ck("Workflow runner digests match current exact bytes",count(raw("workflow"),D.runner.pin.sha256)===2&&!raw("workflow").includes(D.old_runner.pin.sha256));
  ck("Template runner/workflow digests exact",t.approved_runner_sha256===D.runner.pin.sha256&&t.approved_workflow_sha256===D.workflow.pin.sha256);
  return {schema:"P196_CAP950_CURRENT297REPAIR01_CONTROL_COMPARISONS_V1",checks,count:checks.length,failed:checks.filter(x=>!x.pass),candidate_changes:0,old_suites_run:0,native:0,provider_execution:0};
}
