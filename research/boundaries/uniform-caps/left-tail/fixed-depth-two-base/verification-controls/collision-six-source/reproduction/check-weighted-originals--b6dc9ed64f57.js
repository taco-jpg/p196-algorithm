function auditWeightedOriginalJoin(input,H) {
  const checks=[];
  const stable=x=>JSON.stringify(x,(_k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.entries(v).sort(([a],[b])=>a.localeCompare(b))):v);
  const eq=(a,b)=>stable(a)===stable(b);
  const add=(topic,name,ok)=>checks.push({topic,name,passed:ok===true});
  const same=(topic,name,a,b)=>add(topic,name,eq(a,b));
  const integer=(x,n)=>Number.isInteger(x)&&x===n;
  const {specifications:specs,evidence,canonical_rows:rows,runtime,allowed_axioms:allowed}=input;
  const decode={};
  same("contract","two exact specifications",specs,input.contract.specifications);
  same("contract","three exact evidence pins",input.evidence_pins,input.contract.evidence_pins);
  same("contract","exact evidence key set",Object.keys(evidence).sort(),["parent_receipt","child_receipt","root_adoption"].sort());
  for(const [name,pin] of Object.entries(input.evidence_pins)) {
    const e=evidence[name];
    same("identity",name+" entry fields",Object.keys(e).sort(),["identity","full_text"].sort());
    same("identity",name+" supplied pin",e.identity,pin);
    same("identity",name+" complete text",H.id(e.full_text),pin);
    decode[name]=JSON.parse(e.full_text);
  }
  function inspect(d,emit) {
    const test=(topic,name,ok)=>emit(topic,name,ok===true);
    const equal=(topic,name,a,b)=>test(topic,name,eq(a,b));
    const [parent,child]=specs;
    const a=d.root_adoption;
    equal("adoption","schema",a.schema,"ROOT361_WEIGHTED3_ORIGINAL_FULL_PASS_ADOPTION_V1");
    equal("adoption","status",a.status,"TWO_ORIGINAL_FULL_PASS");
    equal("adoption","repository",a.repository,"taco-jpg/p196-algorithm");
    for(const [k,v] of [["run_id",parent.original_run],["job_id",parent.original_job],["attempt",1]])
      test("adoption","typed "+k,integer(a[k],v));
    equal("adoption","head",a.head,parent.original_head);
    test("adoption","one original log read",integer(a.original_log_reads,1));
    equal("adoption","ordered result modules",a.results.map(r=>r.module),specs.map(p=>p.module));
    test("adoption","all original Root checks",a.checks.length>0&&a.checks.every(c=>c.passed===true));
    for(let i=0;i<2;i++) {
      const p=specs[i],r=d[i===0?"parent_receipt":"child_receipt"],ar=a.results[i],prefix=i===0?"parent ":"child ";
      const topic="original "+prefix.trim();
      equal(topic,"schema",r.schema,i===0?"FFBA_ROOT361_ORIGINAL_TARGET_V1":"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1");
      for(const k of ["module","source","object","imports"]) equal(topic,k,r[k],p[k]);
      equal(topic,"source after",r.source_after,p.source);
      equal(topic,"full source hash",H.id(r.exact_source_utf8),p.source);
      for(const k of ["status","verification_status"])equal(topic,k,r[k],"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS");
      equal(topic,"artifact qualification",r.transport_status,"ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED");
      test(topic,"one native entry",integer(r.invocations,1));
      for(const k of ["accepted_provider_compiles","accepted_provider_replays"])test(topic,k,integer(r[k],0));
      for(const k of ["source_entry_claim_created","root_original_binding_exists","root_current_binding_exists",
                     "root_original_binding_validated","local_exclusive_intent_created","compile_preserved_before_checker",
                     "provider_source_objects_unchanged"])test(topic,k,r[k]===true);
      test(topic,"no runner-created binding",r.source_entry_claim_created_by_runner===false);
      equal(topic,"entry kind",r.entry_kind,p.original_entry_kind);
      equal(topic,"source catalog index",r.source_catalog_index,i);
      equal(topic,"source commit",r.source_commit,p.original_head);
      equal(topic,"same emitted objects",r.object_versions.map(v=>v.identity),r.object_versions.map(()=>p.object));
      test(topic,"emitted object exists",r.object_versions.length>0);
      for(const k of ["original_run","original_job","original_head"])equal(topic,k,p[k],parent[k]);
      test(topic,"no compile/replay instructions",p.no_compile===true&&p.no_replay===true);
      equal(topic,"RAW_GIT declaration only",p.transport,{kind:"RAW_GIT",payload:p.object});
      const audit="import "+p.module+"\n\n"+p.ordered_audits.map(n=>"#print axioms "+n).join("\n\n")+"\n";
      equal(topic,"literal imported audit",r.imported_audit_source_utf8,audit);
      equal(topic,"spec imported audit",p.imported_audit_source_utf8,audit);
      equal(topic,"audit identity",H.id(audit),r.imported_api_type_checks.source);
      equal(topic,"empty imported type names",r.imported_api_type_checks.names,[]);
      equal(topic,"type command",r.imported_api_type_checks.command_template,"LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS");
      test(topic,"imported types passed",r.imported_api_type_checks.passed===true);
      equal(topic,"expected public audit count",r.expected_public_theorem_audits,p.ordered_audits.length);
      equal(topic,"expected imported audit count",r.expected_imported_axiom_reports,p.ordered_audits.length);
      equal(topic,"expected no type extras",r.expected_existing_api_type_checks,[]);
      equal(topic,"exact stage names",Object.keys(r.stages).sort(),["compile","official_checker","imported_axiom_audit"].sort());
      for(const [name,s] of Object.entries(r.stages)) {
        equal(topic,name+" status",s.status,"COLLECTED");
        test(topic,name+" process",s.process_created===true);
        test(topic,name+" typed exit",integer(s.exit_code,0));
        test(topic,name+" timeout false",s.wall_timeout===false);
        for(const stream of ["stdout","stderr"])equal(topic,name+" "+stream+" identity",H.id(s[stream]),s[stream+"_identity"]);
      }
      test(topic,"checker module",r.stages.official_checker.stdout.includes("replaying "+p.module));
      for(const [key,stage] of [["inline_axiom_audit","compile"],["imported_axiom_audit","imported_axiom_audit"]]) {
        const s=r.stages[stage],reports=[];
        const re=/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs;
        for(const m of (s.stdout+"\n"+s.stderr).matchAll(re))
          reports.push({name:m[1],axioms:m[2]===undefined?[]:m[2].split(",").map(x=>x.trim()).filter(Boolean)});
        const passed=s.exit_code===0&&s.wall_timeout===false&&eq(reports.map(x=>x.name),p.ordered_audits)&&reports.every(x=>x.axioms.every(y=>allowed.includes(y)));
        test(topic,key+" recomputed pass",passed);
        equal(topic,key+" exact report",r[key],{passed,reports,expected:p.ordered_audits});
      }
      equal(topic,"runtime before/after",r.runtime_integrity_before,r.runtime_integrity_after);
      const rt=r.runtime_integrity_before;
      equal(topic,"runtime exact",rt.status,"EXACT");
      equal(topic,"standard catalog",rt.standard_catalog,runtime.standard_object_catalog);
      test(topic,"standard count",integer(rt.standard_object_count,1471));
      equal(topic,"compiler SHA",rt.lean_sha256,runtime.compiler_sha256);
      equal(topic,"checker SHA",rt.checker_identity.sha256,runtime.checker_sha256);
      const e=r.original_entry,b=e.binding;
      for(const [field,want] of [["commit",p.original_binding_commit],["binding_path",p.original_binding_path],["binding_identity",p.original_binding_identity]])
        equal(topic,"entry "+field,e[field],want);
      for(const [field,want] of [["created_by_this_controller",false],["readback_complete",true],["repository_write_by_runner",false]])
        test(topic,"entry "+field,e[field]===want);
      test(topic,"entry pre-Popen counter",integer(e.source_invocations,0));
      equal(topic,"binding schema",b.schema,i===0?"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2":"FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1");
      equal(topic,"binding status",b.status,i===0?"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT":"ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT");
      test(topic,"original run string",typeof b.run_id==="string"&&b.run_id===String(p.original_run));
      for(const [field,want] of [["run_attempt",p.original_attempt],["job_id",p.original_job],["head",p.original_head],["module",p.module],["source",p.source],["ordered_audits",p.ordered_audits],["max_original_compiler_entries",1],["manifest",a.manifest],["fresh_dependency_policy","REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"]])
        equal(topic,"binding "+field,b[field],want);
      for(const [field,want] of [["source",p.source],["object",p.object],["receipt",p.qualified_receipt],["status","PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"],["ordered_audits",p.ordered_audits],["compile_carrier",r.compile_carrier],["final_carrier",r.final_carrier]])
        equal(topic,"adopted "+field,ar[field],want);
      test(topic,"adopted one entry",integer(ar.invocations,1));
    }
    const pr=d.parent_receipt,cr=d.child_receipt,pe=pr.original_entry,ce=cr.original_entry;
    const pplan=pe.binding.direct_project_dependency_plan,presolved=pe.resolved_project_providers_before_entry;
    equal("same-run joins","parent direct module list",pplan.map(e=>e.module),parent.imports);
    equal("same-run joins","parent resolved count",presolved.length,pplan.length);
    for(let i=0;i<pplan.length;i++) {
      const plan=pplan[i],p=rows.find(p=>p.module===plan.module);
      equal("same-run joins","parent copied tuple "+i,plan,{kind:"COPIED_EXACT_PROVIDER",module:p.module,source:p.source,object:p.object});
      equal("same-run joins","parent resolved tuple "+i,presolved[i],{...plan,resolution:"EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"});
    }
    const plans=ce.binding.direct_project_dependency_plan,edges=ce.resolved_project_providers_before_entry;
    equal("same-run joins","one child plan",plans.length,1);equal("same-run joins","one child resolved edge",edges.length,1);
    const plan=plans[0],edge=edges[0];
    for(const [field,want] of [["kind","PLANNED_EARLIER_FRESH_TARGET"],["module",parent.module],["source",parent.source],["target_index",1],["ordered_audits",parent.ordered_audits],["required_status","REQUIRE_FULL_PASS"],["object_resolution","CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"]])
      equal("same-run joins","child plan "+field,plan[field],want);
    for(const [field,want] of Object.entries(plan))equal("same-run joins","resolved retained "+field,edge[field],want);
    for(const [field,want] of [["object",parent.object],["resolution","SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED"],["original_binding_commit",parent.original_binding_commit],["final_local_receipt",parent.qualified_receipt],["compile_carrier",pr.compile_carrier],["final_carrier",pr.final_carrier]])
      equal("same-run joins","resolved "+field,edge[field],want);
    const old=ce.original_run_authority,row=old.original_summary_row;
    equal("zero-entry","exact typed original authority projection",ce.binding.original_run_authority,{
      run_id:old.original_run_id,run_attempt:old.original_binding.run_attempt,
      head:old.original_head,job_id:old.original_job_id,binding_path:old.original_binding_path,
      binding_identity:old.original_binding_identity,binding_commit:old.original_binding_commit,
      binding_schema:old.original_binding.schema,summary_record:old.original_summary_record,
      evidence:old.zero_entry_evidence,original_native_entries:old.original_native_entries,status:"UNENTERED_BLOCKED"
    });
    equal("zero-entry","schema",old.schema,"FFBA_PRESERVED_ACTUAL17_BLOCKED_ZERO_ENTRY_AUTHORITY_V1");
    for(const [field,want] of [["source",child.source],["module",child.module],["ordered_audits",child.ordered_audits],["original_run_id","53160735309"],["current_dependency_plan",plans]])
      equal("zero-entry","original "+field,old[field],want);
    equal("zero-entry","receipt original run",cr.original_run_id,old.original_run_id);
    test("zero-entry","old invocation integer zero",integer(old.original_native_entries,0));
    test("zero-entry","receipt old entries integer zero",integer(cr.original_run_source_native_entries,0));
    test("zero-entry","entry old invocations integer zero",integer(ce.original_run_source_invocations,0));
    for(const [name,v] of [["authority",old],["binding",ce.binding],["entry",ce],["receipt",cr]])
      test("zero-entry",name+" no recursion",v.recursive_continuation===false);
    for(const [name,v] of [["binding",ce.binding],["entry",ce],["receipt",cr]])
      test("zero-entry",name+" total entry limit",integer(v.maximum_total_selected_source_native_entries,1));
    for(const [field,want] of [["module",child.module],["source",child.source],["status","UNENTERED_BLOCKED"],["verification_status",null],["original_entry",null],["blocked_by",[parent.module]]])
      equal("zero-entry","old summary "+field,row[field],want);
    test("zero-entry","old summary invocation integer zero",integer(row.invocations,0));
    test("zero-entry","preserved string run",old.original_binding_run_id_preserved_as_string===true);
    test("zero-entry","preserved failure",old.original_failure_status_preserved===true);
    equal("zero-entry","zero adoption",old.zero_entry_evidence.adoption,cr.original_zero_entry_adoption);
    const consumed=a.continuation_consumed;
    for(const [field,want] of [["source",child.source],["original_run_id",old.original_run_id],["original_binding",old.original_binding_identity.git_blob],["continuation_binding",child.original_binding_identity.git_blob],["recursive_continuation",false]])
      equal("zero-entry","consumed "+field,consumed[field],want);
    test("zero-entry","adopted original zero",integer(consumed.original_entries,0));
    test("zero-entry","adopted current one",integer(consumed.current_entries,1));
    const labels={compile:"target002-compile",official_checker:"target002-official-checker",imported_audit:"target002-imported-audit"},guards=cr.continuation_authority_revalidations;
    equal("continuation gates","exact key set",Object.keys(guards).sort(),Object.keys(labels).sort());
    for(const [name,label] of Object.entries(labels)) {
      const g=guards[name];
      for(const [field,want] of [["source",child.source],["original_binding",old.original_binding_identity],["original_binding_commit",old.original_binding_commit],["zero_entry_adoption",cr.original_zero_entry_adoption],["continuation_binding",child.original_binding_identity],["continuation_commit",child.original_binding_commit],["runtime",cr.runtime_integrity_before],["providers_unchanged",true],["local_exclusive_intent_unchanged",true],["current_run_id",String(child.original_run)],["current_head",child.original_head],["native_stage_label",label],["process_not_created_before_this_guard",true]])
        equal("continuation gates",name+" "+field,g[field],want);
    }
  }
  inspect(decode,add);
  const mutations=[
    ["parent run string type","parent_receipt.original_entry.binding.run_id",53166572244],
    ["child run string type","child_receipt.original_entry.binding.run_id",53166572244],
    ["old run string type","child_receipt.original_entry.original_run_authority.original_run_id",53160735309],
    ["parent invocation Boolean","parent_receipt.invocations",true],
    ["child invocation Boolean","child_receipt.invocations",true],
    ["parent invocation two","parent_receipt.invocations",2],
    ["child compile exit","child_receipt.stages.compile.exit_code",1],
    ["parent checker exit","parent_receipt.stages.official_checker.exit_code",1],
    ["child audit timeout","child_receipt.stages.imported_axiom_audit.wall_timeout",true],
    ["parent provider rebuild","parent_receipt.accepted_provider_compiles",1],
    ["child provider replay","child_receipt.accepted_provider_replays",1],
    ["parent checker retention","parent_receipt.compile_preserved_before_checker",false],
    ["child object","child_receipt.object.git_blob","0000000000000000000000000000000000000000"],
    ["parent source after","parent_receipt.source_after.bytes",1],
    ["wrong adopted object","root_adoption.results.1.object.bytes",1],
    ["missing parent edge","child_receipt.original_entry.resolved_project_providers_before_entry",[]],
    ["wrong edge object","child_receipt.original_entry.resolved_project_providers_before_entry.0.object.bytes",1],
    ["wrong edge receipt","child_receipt.original_entry.resolved_project_providers_before_entry.0.final_local_receipt.bytes",1],
    ["wrong edge module","child_receipt.original_entry.resolved_project_providers_before_entry.0.module","Wrong"],
    ["not same-run resolution","child_receipt.original_entry.resolved_project_providers_before_entry.0.resolution","OTHER"],
    ["child old entries one","child_receipt.original_run_source_native_entries",1],
    ["child old entries Boolean","child_receipt.original_run_source_native_entries",false],
    ["child recursive","child_receipt.recursive_continuation",true],
    ["child total entries two","child_receipt.maximum_total_selected_source_native_entries",2],
    ["old summary entered","child_receipt.original_entry.original_run_authority.original_summary_row.invocations",1],
    ["old summary authority present","child_receipt.original_entry.original_run_authority.original_summary_row.original_entry",{}],
    ["continuation adoption zero","root_adoption.continuation_consumed.current_entries",0],
    ["continuation original one","root_adoption.continuation_consumed.original_entries",1],
    ["wrong continuation binding","root_adoption.continuation_consumed.continuation_binding","wrong"],
    ["guard source changed","child_receipt.continuation_authority_revalidations.compile.source.bytes",1],
    ["guard provider changed","child_receipt.continuation_authority_revalidations.official_checker.providers_unchanged",false],
    ["guard Popen premature","child_receipt.continuation_authority_revalidations.imported_audit.process_not_created_before_this_guard",false],
    ["guard original binding changed","child_receipt.continuation_authority_revalidations.compile.original_binding.bytes",1],
    ["runtime checker changed","parent_receipt.runtime_integrity_before.checker_identity.sha256","wrong"],
    ["runtime source changed","child_receipt.runtime_integrity_after.lean_sha256","wrong"],
    ["audit source changed","child_receipt.imported_audit_source_utf8",""],
    ["Root status changed","root_adoption.status","PENDING"],
    ["Root check failed","root_adoption.checks.0.passed",false]
  ];
  for(const [name,path,value] of mutations) {
    const d=JSON.parse(JSON.stringify(decode)),parts=path.split(".");let at=d;
    for(let i=0;i<parts.length-1;i++)at=at[parts[i]];
    at[parts.at(-1)]=value;
    const failures=[];
    try{inspect(d,(topic,name,ok)=>{if(!ok)failures.push(topic+": "+name);});}catch(e){failures.push("structural rejection: "+String(e));}
    add("semantic rejection probes",name,failures.length>0);
  }
  const source=input.helper;
  add("helper structure","exact function",source.startsWith("def validate_accepted_weighted_originals(available):\n"));
  add("helper structure","single function",(source.match(/^def /gm)||[]).length===1);
  add("helper structure","returns evidence",source.trimEnd().endsWith("return decoded"));
  add("helper structure","no availability mutation",!/\bavailable\.(?:add|update|remove|discard|clear)\s*\(/.test(source));
  add("helper structure","no endpoint/process/binary calls",!/\b(?:urlopen|urlretrieve|subprocess|Popen|exec|eval|open|pinned_json|install_provider)\s*\(/.test(source));
  add("helper structure","no global flags",!/^ +global\b/m.test(source));
  for(const token of ["WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER]","accepted_weighted_original_evidence","set(entry) != {\"identity\", \"full_text\"}","type(r[\"invocations\"]) is not int","r[\"compile_preserved_before_checker\"] is not True","type(b[\"run_id\"]) is not str","edge[\"object\"] != parent[\"object\"]","old[\"original_run_id\"] != \"53160735309\"","row[\"original_entry\"] is not None","process_not_created_before_this_guard","SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED"])
    add("helper structure","retained predicate "+token,source.includes(token));
  return {schema:"WEIGHTED_ORIGINAL_PAIR_HELPER_JS_AUDIT_V1",checks,count:checks.length,topics:[...new Set(checks.map(c=>c.topic))],failures:checks.filter(c=>!c.passed),semantic_negative_cases:mutations.length,qualification:"Pure JavaScript held-data and semantic mutation audit; Python helper not executed. No native, endpoint, binary, transport, provider installation or repository ref action."};
}
