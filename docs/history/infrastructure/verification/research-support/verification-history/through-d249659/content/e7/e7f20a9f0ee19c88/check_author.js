"use strict";
return function checkPublicExportExtension(I, H) {
  const checks = [], cases = [];
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const sorted = x => Array.isArray(x) ? x.map(sorted) : x && typeof x === "object" ?
    Object.fromEntries(Object.keys(x).sort().map(k => [k, sorted(x[k])])) : x;
  const equal = (a,b) => same(sorted(a), sorted(b));
  const need = (id, ok, detail) => { checks.push({id, pass:!!ok, ...(ok ? {} : {detail})}); };
  const keys = ["bytes","sha256","git_blob_sha1"];
  const rawPin = p => ({bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob});
  const pin = p => Object.fromEntries(keys.map(k=>[k,p[k]]));
  const pinOK = p => p && Number.isSafeInteger(p.bytes) && p.bytes>=0 &&
    /^[0-9a-f]{64}$/.test(p.sha256) && /^[0-9a-f]{40}$/.test(p.git_blob_sha1);
  const pinEqual = (a,b) => equal(pin(a),pin(b));
  const safe = p => typeof p==="string" && p.length>0 && !p.startsWith("/") &&
    !/[\\\0]/.test(p) && p.split("/").every(q=>q!==""&&q!=="."&&q!=="..");
  const replaceOne = (s,a,b) => {
    if(s.split(a).length!==2) throw Error("Nonunique exact source delta");
    return s.replace(a,b);
  };
  const files = Object.fromEntries(I.files.map(x=>[x.path,x]));
  const observed = "65521c1032c7b0bd1d9aafb038c76923264d5cab";
  need("input.exact_observed_commit",I.observed_commit===observed);
  need("input.unique_86_text_paths",I.files.length===86&&Object.keys(files).length===86);
  need("input.no_python_or_native_execution",I.python_execution==="NOT_RUN"&&I.native_execution==="NOT_RUN");
  need("input.no_object_part_acquisition",I.object_part_bodies_acquired===0&&I.object_bytes_decoded===0&&
    I.files.every(x=>!x.path.endsWith(".b64.txt")&&!x.path.endsWith(".olean")));
  for(const x of I.files){
    need("file.raw_identity:"+x.path,equal(H.pin(x.content),x.pin));
    need("file.frozen_path:"+x.path,safe(x.path)&&x.ref===observed);
  }
  for(const k of ["original_module","original_tests","original_bindings","selected_module","selected_tests",
                  "classification","original_root_review","hash_helper"]){
    need("input.pin:"+k,equal(H.pin(I[k].content),I[k].pin));
  }
  need("input.original_source",I.original_module.pin.git_blob==="a8bb4bfdb4afa51d3d9cbbf29c01c703a8874499");
  need("input.original_tests",I.original_tests.pin.git_blob==="87bb3d94ec4ec1c4ab39421e766c09fbc7e0ded3");
  need("input.selected_source",I.selected_module.pin.git_blob==="5e27ae7047f87e591d3bc79ccd253eb6f1b8355c");
  need("input.selected_tests",I.selected_tests.pin.git_blob==="5a2b9167068990b252597d87e6a21cca260606cc");
  const old=JSON.parse(I.original_bindings.content), added=I.added_bindings, all=I.bindings;
  need("bindings.exact_9_plus_14",Object.keys(old).length===9&&Object.keys(added).length===14&&Object.keys(all).length===23);
  need("bindings.disjoint_extension",Object.keys(added).every(k=>!(k in old))&&equal(all,{...old,...added}));
  for(const [name,b] of Object.entries(old))need("bindings.retained_literal:"+name,equal(all[name],b));
  const dispositions=Object.values(all).reduce((a,b)=>(a[b.kind]=(a[b.kind]||0)+1,a),{});
  need("bindings.complete_17_5_1",equal(dispositions,{admitted:17,failed:5,diagnostic:1}));
  const newDispositions=Object.values(added).reduce((a,b)=>(a[b.kind]=(a[b.kind]||0)+1,a),{});
  need("bindings.additional_10_4",equal(newDispositions,{admitted:10,failed:4}));
  const classification=JSON.parse(I.classification.content);
  const affected=Object.entries(classification.missing_by_manifest).filter(([p])=>p.includes("/base-one-"));
  need("classification.exact_14_paths",equal(affected.map(x=>x[0]).sort(),Object.keys(added).sort()));
  need("classification.exact_24_virtual_missing",affected.reduce((n,x)=>n+x[1],0)===24);
  const oldTable="BINDINGS = "+JSON.stringify(old,null,2);
  const newTable="BINDINGS = "+JSON.stringify(all,null,2);
  let forward=replaceOne(I.original_module.content,oldTable,newTable);
  for(const [before,after] of I.module_delta.literal_replacements)forward=replaceOne(forward,before,after);
  need("source.exact_forward_delta",forward===I.selected_module.content);
  let inverse=I.selected_module.content;
  for(const [before,after] of [...I.module_delta.literal_replacements].reverse())inverse=replaceOne(inverse,after,before);
  inverse=replaceOne(inverse,newTable,oldTable);
  need("source.exact_inverse_delta",inverse===I.original_module.content);
  need("source.only_four_literal_edits",I.module_delta.literal_replacements.length===4);
  need("source.binding_table_original_literal",equal(I.module_delta.table_original,old));
  need("source.binding_table_added_literal",equal(I.module_delta.table_added,added));
  let testForward=I.original_tests.content;
  for(const [before,after] of I.tests_delta)testForward=replaceOne(testForward,before,after);
  need("tests.exact_forward_delta",testForward===I.selected_tests.content);
  let testInverse=I.selected_tests.content;
  for(const [before,after] of [...I.tests_delta].reverse())testInverse=replaceOne(testInverse,after,before);
  need("tests.exact_inverse_delta",testInverse===I.original_tests.content);
  const names=s=>[...s.matchAll(/^    def (test_[A-Za-z0-9_]+)\(/gm)].map(x=>x[1]);
  const oldNames=names(I.original_tests.content),newNames=names(I.selected_tests.content);
  need("tests.original_33_retained",oldNames.length===33&&equal(newNames.slice(0,33),oldNames));
  need("tests.selected_41_unique",newNames.length===41&&new Set(newNames).size===41);
  need("tests.actual_custody_loop_still_required",I.selected_tests.content.includes('for name, binding in inspector.BINDINGS.items():')&&
    I.selected_tests.content.includes('return 0 if result.wasSuccessful() and not failed_actual else 1'));
  need("source.original_dispatch_unknown_fails",I.selected_module.content.includes('require(name in BINDINGS, "Unreviewed PUBLIC_EXPORT manifest path")')&&
    I.selected_module.content.includes('if not recognized and not unknown_same_family:\n        return None'));
  need("source.fixed_aliases_no_fallback",I.selected_module.content.includes('record = custody[record_name]')&&
    I.selected_module.content.includes('read(prefix + log_name, pin)')&&
    I.selected_module.content.includes('set(custody) == {record_name}')&&
    I.selected_module.content.includes('set(binding["auxiliary"]) == {log_name}'));
  const inventoryRead = (path,p,id) => {
    const f=files[path];
    need(id+".text_present",!!f,path);
    if(f)need(id+".whole_original_pin",pinEqual(rawPin(f.pin),p),{path,expected:pin(p),observed:rawPin(f.pin)});
    return f ? f.content : undefined;
  };
  const receiptKeys=["accepted_source_recompilations_started","accepted_provider_replays_started",
    "accepted_provider_stage_reruns_started","provider_reconstruction_attempts"];
  let totalParts=0, originalObjectBytes=0, textLogCount=0;
  for(const [name,b] of Object.entries(added)){
    const prefix=name.slice(0,name.lastIndexOf("/")+1), id=prefix.split("/").slice(-2,-1)[0];
    const m=JSON.parse(inventoryRead(name,b.manifest,id+".manifest"));
    const r=JSON.parse(inventoryRead(prefix+"LEAN_VERIFICATION.redacted.json",b.receipt,id+".receipt"));
    const wire=H.sha256(H.utf8(JSON.stringify(sorted(m))));
    const admitted=b.kind==="admitted", module=b.module, expected=admitted?[module]:[];
    need(id+".schema",m.schema==="p196-public-admitted-evidence-v1");
    need(id+".canonical_wire",wire===b.canonical_wire_sha256);
    need(id+".raw_wire_separate",b.manifest.sha256!==wire);
    need(id+".scope",equal(m.target_order,[module])&&equal(m.admitted_modules,expected)&&m.provider_file_exports===0);
    need(id+".transport_bounds",m.raw_chunk_bytes===32768&&m.maximum_record_bytes===600000&&m.maximum_wire_bundle_bytes===(16<<20));
    const roles=admitted?["complete_public_receipt","compile_log","default_replay_log","full_literal_audit_log","admitted_leaf_object"]:["complete_public_receipt"];
    need(id+".ordered_roles",equal(m.files.map(x=>x.role),roles)&&m.file_count===roles.length);
    need(id+".unique_paths",new Set(m.files.map(x=>x.path)).size===m.files.length);
    for(const [j,f] of m.files.entries()){
      need(id+".member."+j+".descriptor",safe(f.path)&&pinOK(f)&&f.permissions===420&&f.module===(j===0?null:module)&&f.file_index===j);
      need(id+".member."+j+".chunks",Number.isSafeInteger(f.chunk_count)&&f.chunk_count===Math.max(1,Math.ceil(f.bytes/32768)));
    }
    need(id+".flat_receipt_alias",m.files[0].path==="public/LEAN_VERIFICATION.redacted.json"&&pinEqual(m.files[0],m.public_receipt)&&pinEqual(m.public_receipt,b.receipt));
    need(id+".receipt_original_pin",pinOK(m.original_receipt)&&m.public_receipt.permissions===420&&m.original_receipt.permissions===420);
    need(id+".member_totals",m.files.reduce((n,x)=>n+x.bytes,0)===m.total_raw_bytes&&m.total_raw_bytes<=16*1024*1024&&
      m.files.reduce((n,x)=>n+x.chunk_count,0)===m.total_chunks);
    need(id+".receipt_status",r.schema===b.receipt_schema&&r.status===b.receipt_status);
    need(id+".receipt_scope",equal(r.target_order,[module])&&equal(r.accepted_modules,expected)&&r.modules.length===1);
    const item=r.modules[0], st=r.stages.slice(2), g=r.github;
    need(id+".item_status",item.module===module&&item.accepted===admitted&&item.status===b.item_status&&item.stage_offset===2);
    need(id+".query_counts",item.source_query_count===b.source_queries&&item.full_audit_query_count===b.audit_queries&&item.full_literal_declarations===b.literal_declarations);
    need(id+".original_run",g.GITHUB_REPOSITORY==="taco-jpg/p196-algorithm"&&g.GITHUB_REF_NAME==="main"&&
      g.GITHUB_RUN_ID===String(b.original_run_id)&&g.GITHUB_RUN_ATTEMPT==="1"&&g.GITHUB_SHA===b.original_head);
    need(id+".provider_nonexecution",receiptKeys.every(k=>Number.isSafeInteger(r[k])&&r[k]===0));
    need(id+".original_input_integrity",r.provider_verification_is_repeated===false&&r.runtime_inputs_unchanged===true&&equal(r.final_input_integrity_errors,[]));
    need(id+".setup_separate",equal(r.stages.slice(0,2).map(x=>x.kind),["unpack","build_checker"]));
    const custody={};
    for(const [base,p] of Object.entries(b.custody)){
      need(id+".custody_flat:"+base,safe(base)&&!base.includes("/"));
      custody[base]=JSON.parse(inventoryRead(prefix+base,p,id+".custody."+base));
    }
    if(admitted){
      const a=custody["ROOT_COMPONENT_ADMISSION.json"], t=custody["ROOT_INTAKE_CHECKS.json"];
      need(id+".admission_status",a.schema==="p196-root797-actual-native-component-admission-v1"&&
        a.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&a.module===module);
      need(id+".intake_status",t.schema==="p196-root797-current-native-intake-v1"&&t.status==="PASS_ROOT_INDEPENDENT_ACTUAL_RECEIPT_AND_OUTPUT_BINDINGS");
      need(id+".raw_wire_receipt_join",pinEqual(a.public_receipt,m.public_receipt)&&pinEqual(a.original_receipt,m.original_receipt)&&a.public_export_manifest_sha256===wire);
      need(id+".admission_run",a.native.run_id===b.original_run_id&&a.native.head===b.original_head&&a.native.run_attempt===1);
      need(id+".exact_three_stages",equal(st.map(x=>x.kind),["compile","default_replay","full_literal_audit"]));
      const durations=st.map(x=>({kind:x.kind,seconds:x.stage_elapsed_seconds}));
      need(id+".duration_joins",equal(a.native.three_stages,durations)&&equal(t.stage_seconds,durations));
      const wanted=["public/LEAN_VERIFICATION.redacted.json","logs/01_"+module+"_compile.log",
        "logs/01_"+module+"_default_same_object_replay.log","logs/01_"+module+"_full_literal_audit.log","objects/"+module+".olean"];
      need(id+".exact_logical_paths",equal(m.files.map(x=>x.path),wanted));
      for(let j=0;j<3;j++){
        const s=st[j],f=m.files[j+1], l=s.log;
        need(id+".stage."+j+".result",s.returncode===0&&s.protected_unchanged===true);
        need(id+".stage."+j+".log_join",l.path===f.path&&l.bytes===f.bytes&&l.sha256===f.sha256&&l.permissions===420&&f.permissions===420);
        inventoryRead(prefix+f.path,f,id+".stage."+j+".original_log");
        textLogCount++;
      }
      const o=a.object, parts=o.parts;
      need(id+".object_metadata",pinOK(o)&&o.bytes<=8*1024*1024&&o.encoding==="base64"&&o.permissions===420&&pinEqual(o,m.files[4]));
      need(id+".intake_object_literal",equal(t.object,m.files[4]));
      need(id+".receipt_object_join",item.compiled_object.bytes===o.bytes&&item.compiled_object.sha256===o.sha256&&item.compiled_object.permissions===420);
      need(id+".part_count",Array.isArray(parts)&&parts.length>=1&&parts.length<=64);
      need(id+".encoded_length",parts.reduce((n,p)=>n+p.bytes,0)===4*Math.ceil(o.bytes/3));
      for(const [j,p] of parts.entries()){
        need(id+".part."+j+".ordered_path",p.order===j+1&&p.path===prefix+"objects/"+module+"/part-"+String(j+1).padStart(4,"0")+".b64.txt"&&p.mode==="100644");
        need(id+".part."+j+".bounded_pin",pinOK(p)&&p.bytes>0&&p.bytes<=262144&&p.bytes%4===0&&(j===parts.length-1||p.bytes===262144));
        need(id+".part."+j+".not_acquired",!(p.path in files));
      }
      totalParts+=parts.length;originalObjectBytes+=o.bytes;
      need(id+".completed_queries",item.source_query_outputs===b.source_queries&&item.audit_query_outputs===b.audit_queries);
      const c=t.counts, cur=a.current_root_intake;
      need(id+".intake_checks",c.failed===0&&c.checks===t.checks.length&&t.checks.every(x=>x.pass===true));
      need(id+".intake_counts",c.source_queries===b.source_queries&&c.audit_queries===b.audit_queries&&c.leaf_stages===3&&c.accepted_providers===b.accepted_provider_count);
      need(id+".intake_current_join",cur.checks===c.checks&&cur.failed===0&&cur.source_queries===c.source_queries&&cur.audit_queries===c.audit_queries&&cur.literals===b.literal_declarations);
      need(id+".query_kind_order",equal(t.queries.map(x=>x.kind),["source","audit"]));
      for(const [j,q] of t.queries.entries()){
        need(id+".query."+j+".complete_log",q.events.length===(j===0?b.source_queries:b.audit_queries)&&pinEqual(q.whole_log,m.files[j===0?1:3]));
        need(id+".query."+j+".allowed_original_axioms",q.events.every(e=>e.kind!=="axioms"||e.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
      }
      need(id+".provider_count_zero_execution",equal(a.accepted_providers,{count:b.accepted_provider_count,compile:0,replay:0})&&r.restored_accepted_objects.length===b.accepted_provider_count);
      need(id+".qualified_historical_scope",equal(a.allowed_axioms,["propext","Classical.choice","Quot.sound"])&&
        a.runtime_integrity==="1476_INPUTS_UNCHANGED"&&a.conjecture_status==="UNRESOLVED"&&t.full_conjecture==="UNRESOLVED");
      cases.push({path:name,module,kind:b.kind,original_run_id:b.original_run_id,original_head:b.original_head,
        original_disposition:a.status,original_leaf_stages:3,part_descriptors:parts.length,original_raw_object_pin:pin(o),
        object_parts_acquired:false,object_decoding:"NOT_RUN",actual_log_files:3,metadata_source_commit:observed});
    }else{
      const recordName=b.failure_record_name||"ROOT_ACTUAL_FAILURE.json", logName=b.failure_log_name||"SOURCE_FAILURE.log";
      const allowed=[["ROOT_ACTUAL_FAILURE.json","SOURCE_FAILURE.log"],["FAILURE.json","SOURCE_COMPILE.log"],["ROOT_FAILURE.json","FAILED_SOURCE.log"]];
      need(id+".fixed_failed_layout",allowed.some(x=>equal(x,[recordName,logName]))&&equal(Object.keys(custody),[recordName])&&equal(Object.keys(b.auxiliary),[logName]));
      const a=custody[recordName], l=st[0].log;
      need(id+".failed_zero_admission",equal(m.admitted_modules,[])&&m.files.length===1&&item.accepted===false&&!("compiled_object"in item)&&st.length===1);
      need(id+".failed_original_stage",st[0].kind==="compile"&&st[0].returncode!==0&&st[0].protected_unchanged===true);
      need(id+".failed_custody_status",a.schema==="p196-root797-actual-native-failure-v1"&&a.status==="REJECTED_NO_ADMISSION"&&
        a.run===b.original_run_id&&a.head===b.original_head&&a.conjecture_status==="UNRESOLVED"&&a.checks.every(x=>x.pass===true));
      need(id+".failed_receipt_join",pinEqual(a.receipt,m.public_receipt));
      need(id+".failed_log_join",pinEqual(a.failed_source_log,b.auxiliary[logName])&&a.failed_source_log.bytes===l.bytes&&a.failed_source_log.sha256===l.sha256);
      inventoryRead(prefix+logName,a.failed_source_log,id+".failed_original_log");
      textLogCount++;
      cases.push({path:name,module,kind:b.kind,original_run_id:b.original_run_id,original_head:b.original_head,
        original_disposition:a.status,original_leaf_stages:1,failed_record:recordName,failed_log:logName,
        decoded_objects:0,admitted_modules:[],actual_log_files:1,metadata_source_commit:observed});
    }
  }
  need("coverage.exact_34_original_text_logs",textLogCount===34);
  need("coverage.no_unbound_text_files",I.files.every(x=>Object.keys(added).some(n=>x.path.startsWith(n.slice(0,n.lastIndexOf("/")+1)))));
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-public-export-extension-v8-author-checks-v1",
    checker_kind:"Executed pure-JavaScript metadata/source checks; not Python execution",
    passed:checks.length-failed.length,failed:failed.length,checks,cases,
    summary:{original_bindings:9,added_bindings:14,total_bindings:23,
      additional_original_admissions:10,additional_original_failures:4,
      raw_text_files:I.files.length,raw_text_bytes:I.files.reduce((n,x)=>n+x.pin.bytes,0),
      original_log_files:textLogCount,original_object_part_descriptors:totalParts,
      original_object_bytes_metadata_only:originalObjectBytes,object_parts_acquired:0,object_bytes_decoded:0,
      python_tests_defined:41,python_tests_executed:0,python_status:"NOT_RUN",native_status:"NOT_RUN"}};
};
