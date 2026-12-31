function wholeBlock(raw,kind,name,indent=""){const p=new RegExp("^"+indent+kind+" "+name.replace(/[$]/g,"\\$")+"[(:].*$","m"),m=p.exec(raw);if(!m)throw Error("block "+name);const tail=raw.slice(m.index).split("\n");let end=tail.length;for(let i=1;i<tail.length;i++){if(tail[i].trim()&&!tail[i].trimStart().startsWith("#")&&tail[i].match(/^ */)[0].length<=indent.length){end=i;break;}}return tail.slice(0,end).join("\n").trimEnd()+"\n";}

function checkCopy125(C,H){
  const rows=[];function check(label,ok,detail){rows.push({label,pass:!!ok,...(detail===undefined?{}:{detail})});}
  function canon(v){if(Array.isArray(v))return v.map(canon);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]));return v;}
  function eq(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}
  function core(p){return p&&Object.fromEntries(["git_blob","bytes","sha256"].map(k=>[k,p[k]]));}
  const source=C.sources,doc=C.documents;for(const [k,r] of Object.entries(source))check("source_bytes:"+k,eq(H.textPin(r.raw),r.pin));
  for(const [k,r] of Object.entries(doc))check("document_bytes:"+k,eq(H.textPin(r.raw),r.pin));
  const D=Object.fromEntries(Object.entries(doc).map(([k,r])=>[k,JSON.parse(r.raw)]));
  const p=D.plan,a=D.authority,f=D.fixture_plan,t=D.transport,r=D.runtime,c=D.config,template=D.template;
  const inv=D.controller_inverse,winv=D.workflow_inverse;
  function inverse(label,original,current,operations){let s=original;for(let i=0;i<operations.length;i++){const op=operations[i];check(label+":forward:"+i,s.slice(op.offset,op.offset+op.before.length)===op.before);s=s.slice(0,op.offset)+op.after+s.slice(op.offset+op.before.length);}check(label+":whole_forward",s===current);for(let i=operations.length-1;i>=0;i--){const op=operations[i];check(label+":reverse:"+i,s.slice(op.offset,op.offset+op.after.length)===op.after);s=s.slice(0,op.offset)+op.before+s.slice(op.offset+op.after.length);}check(label+":whole_reverse",s===original);}
  check("controller_inverse:whole_original",inv.full_before===source.parent.raw);
  check("controller_inverse:whole_current",inv.full_after===source.controller.raw);
  inverse("controller",inv.full_before,inv.full_after,inv.operations);
  inverse("workflow",winv.original_source,winv.current_source,winv.operations);
  check("workflow:whole_parent",winv.original_source===source.workflow_parent.raw);
  check("workflow:whole_current",winv.current_source===source.workflow.raw);
  for(const name of ["need","identity","checked","saved","api","blob","content","safe","hydrate","child_limits","run_suite","emit"])
    check("inherited_function:"+name,wholeBlock(source.parent.raw,"def",name)===wholeBlock(source.controller.raw,"def",name));
  check("inherited_redirect_class",wholeBlock(source.parent.raw,"class","SafeRedirect")===wholeBlock(source.controller.raw,"class","SafeRedirect"));
  check("whole_restoration_insertion",source.controller.raw.includes(source.restorer.raw));
  const assignments={PLAN_PIN:doc.fixture_plan.pin,WORKER_PIN:source.fixture_worker.pin,AUTHORITY_PIN:doc.authority.pin,
    COPY_PLAN_PIN:doc.plan.pin,PREPARE_WORKER_PIN:source.prepare_worker.pin,RESTORATION_HELPER_PIN:source.restorer.pin};
  for(const [key,value] of Object.entries(assignments))check("literal_controller_pin:"+key,source.controller.raw.includes(key+"="+JSON.stringify(value)));
  for(const [key,value] of Object.entries({fixture_plan:doc.fixture_plan.pin,fixture_worker:source.fixture_worker.pin,copy_plan:doc.plan.pin,prepare_worker:source.prepare_worker.pin,restoration_helper:source.restorer.pin}))
    check("authority_input:"+key,eq(a[key],value));
  for(const [key,value] of Object.entries({controller:source.controller.pin,workflow:source.workflow.pin,authority:doc.authority.pin,fixture_plan:doc.fixture_plan.pin,fixture_worker:source.fixture_worker.pin,copy_plan:doc.plan.pin,prepare_worker:source.prepare_worker.pin}))
    check("template_input:"+key,eq(template[key],value));
  check("all_disabled",a.status==="DISABLED_PENDING_ROOT_FREEZE"&&a.execution_authorized===false&&template.status==="DISABLED_PENDING_ROOT_FREEZE"&&template.stage_commit===null&&source.controller.raw.includes('PLAN_STATUS="DISABLED_PENDING_ROOT_FREEZE"'));
  check("separate_first_run",source.workflow.raw.includes('assert os.environ["GITHUB_RUN_NUMBER"]=="1"')&&source.controller.raw.includes('os.environ["GITHUB_RUN_NUMBER"]=="1"'));
  check("sole_activation_guard",source.controller.raw.includes('len(commit["files"])==1')&&source.controller.raw.includes('commit["files"][0]["status"]=="added"')&&source.controller.raw.includes('[p["sha"] for p in commit["parents"]]==[stage]'));
  check("workflow:no_checkout",!source.workflow.raw.includes("actions/checkout"));
  check("workflow:complete_hidden_cache_upload",source.workflow.raw.includes("include-hidden-files: true")&&source.workflow.raw.includes("/workspace/scratch/5c8c105226cc/"));
  check("workflow:60_minute_bound",source.workflow.raw.includes("timeout-minutes: 60")&&source.workflow.raw.includes("cancel-in-progress: false"));
  check("workflow:controller_pin",source.workflow.raw.includes("CONTROLLER_PIN="+JSON.stringify(source.controller.pin)));
  check("input_plan:counts",eq(f.counts,{files:114,unique_blobs:100,bytes:14395615,tests:33}));
  const paths=new Map(),pins=new Map();let byteCount=0;
  for(const [i,x] of f.files.entries()){
    const full=f.roots[x.root]+"/"+x.path;
    check("metadata_file:"+i,!!f.roots[x.root]&&!x.path.startsWith("/")&&!x.path.split("/").some(y=>!y||y==="."||y==="..")&&!paths.has(full)&&x.permissions===420&&/^[0-9a-f]{40}$/.test(x.pin.git_blob)&&/^[0-9a-f]{64}$/.test(x.pin.sha256));
    if(pins.has(x.pin.git_blob))check("duplicate_blob_identity:"+i,eq(pins.get(x.pin.git_blob),x.pin));
    paths.set(full,x.pin);pins.set(x.pin.git_blob,x.pin);byteCount+=x.pin.bytes;
  }
  check("metadata_file_totals",paths.size===114&&pins.size===100&&byteCount===14395615);
  for(const [k,suite] of f.tests.entries()){
    const src=source[k===0?"fixtures16":"regressions17"];const names=[...src.raw.matchAll(/^\s*def (test_\w+)\(/gm)].map(m=>m[1]);
    check("original_suite:"+suite.id,eq(suite.pin,src.pin)&&names.length===suite.expected_tests&&eq(paths.get(f.roots[suite.root]+"/"+suite.path),src.pin));
  }
  for(const k of ["source_compiler_calls","provider_compiler_calls","checker_calls"])check("zero_native_policy:"+k,p.execution_policy[k]===0&&a.policy[k]===0&&a[k]===0);
  check("prepare_boundary_source",source.prepare_worker.raw.includes('result=A.prepare(C,CP,"646137")')&&!source.prepare_worker.raw.includes("A.run(")&&!source.prepare_worker.raw.includes("A.main(")&&!source.prepare_worker.raw.includes("LocalRun("));
  check("prepare_boundary_subprocess",source.prepare_worker.raw.includes('event=="subprocess.Popen"')&&source.prepare_worker.raw.includes('sys.addaudithook(audit)'));
  check("prepare_boundary_network",source.prepare_worker.raw.includes('event.startswith("socket.")'));
  check("prepare_boundary_consumption",source.prepare_worker.raw.includes('inside(p,CONSUMPTION)')&&source.prepare_worker.raw.includes('not CONSUMPTION.exists()'));
  check("prepare_actual_ready",source.prepare_worker.raw.includes('ready["status"]=="PASS_PURE_PREPARATION_UNENTERED"')&&source.prepare_worker.raw.includes('len(ready["context_files"])==253')&&source.prepare_worker.raw.includes('len(ready["source_paths"])==3'));
  check("fixture_before_real_cache",source.fixture_worker.raw.includes("not CONSUMPTION.exists() and not FRESH_RESTORE.exists()")&&source.controller.raw.indexOf("results=[run_suite(")>=0&&source.controller.raw.indexOf("restoration=restore_copy125(")>source.controller.raw.indexOf("results=[run_suite("));
  const configTarget=c.targets["646137"];
  check("original_adapter_pin",eq(c.adapter_pin,source.adapter.pin)&&eq(p.adapter,source.adapter.pin));
  check("historical_config_pin",eq(p.historical_config,doc.config.pin));
  for(const [k,x] of Object.entries(configTarget.original_pure_evidence))check("prior_nine_test_evidence:"+k,eq(paths.get(x.path),x.pin));
  check("prepare_original_nine_tests_reused",source.adapter.raw.includes('reuse=D.get("original_pure_evidence")')&&Object.keys(configTarget.original_pure_evidence).length===2);
  check("exact_original_donor",eq(p.donor_restorer,source.donor.pin)&&source.restorer.raw.includes('checked(donor.read_bytes(),plan["donor_restorer"])'));
  for(const name of ["decode_historical","zip_member","accepted_zip","restore_one"])
    check("donor_method_bound:"+name,source.restorer.raw.includes(name+"=types.MethodType(O.Run."+name+",self)")&&source.donor.raw.includes("    def "+name+"("));
  check("transport_size_roles",t.provider_count===124&&t.rows.length===124&&eq(t.categories,{original334_actions:84,historical_physical_carriers:38,individual_accepted_archives:2,m203_ordinary_git_files:0}));
  const providers=new Map(t.rows.map(x=>[x.module,x])),order=new Map(t.topological_order.map((m,i)=>[m,i]));
  const physical=new Map(t.physical_git_inputs.map(x=>[x.pin.git_blob,x.pin]));let sbytes=0,obytes=0;const counts={};
  for(const [i,x] of t.rows.entries()){
    check("provider_identity:"+i,eq(core(x.raw_source),core(x.selected_record.source))&&eq(core(x.raw_object),core(x.selected_record.object))&&eq(x.imports,x.selected_record.imports));
    check("provider_module:"+i,order.has(x.module)&&x.destination.source.endsWith(x.module.replace(/\./g,"/")+".lean")&&x.destination.object.endsWith(x.module.replace(/\./g,"/")+".olean"));
    for(const m of x.imports.filter(m=>m.startsWith("P196.")))check("provider_import:"+i+":"+m,providers.has(m)&&order.get(m)<order.get(x.module));
    sbytes+=x.raw_source.bytes;obytes+=x.raw_object.bytes;counts[x.object_transport.kind]=(counts[x.object_transport.kind]||0)+1;
    const st=x.source_transport,ot=x.object_transport;
    if(st.kind==="git_utf8_blob")check("provider_source_carrier:"+i,eq(core(st.physical),core(x.raw_source))&&eq(core(physical.get(st.physical.git_blob)),core(st.physical)));
    if(ot.kind==="historical_encoded_object")for(const q of ot.physical)check("provider_encoded_carrier:"+i+":"+q.git_blob,eq(core(physical.get(q.git_blob)),core(q)));
    check("original_provider_authority:"+i,!!x.original_authority&&x.current_receiver_bytes_verified===false);
  }
  check("provider_exact_totals",sbytes===1481532&&obytes===97609120&&order.size===124&&physical.size===90);
  check("provider_routes_no_fallback",!counts.ordinary_git_file&&source.restorer.raw.includes('raise RuntimeError("No ordinary-file route is selected'));
  for(const [k,archive] of Object.entries(t.archives))if(archive.parts)for(const q of archive.parts)check("accepted_archive_part:"+k+":"+q.path,eq(core(physical.get(q.pin.git_blob)),core(q.pin)));
  check("original334_binding",p.original334_archive.artifact_id===t.archives.original334_actions.artifact_id&&p.original334_archive.bytes===t.archives.original334_actions.bytes&&p.original334_archive.sha256===t.archives.original334_actions.sha256&&p.original334_archive.head===t.archives.original334_actions.source_commit);
  check("f894_unchanged_identity",p.local_f894_object.git_blob==="f2b7f7046273ba9d13e539e6263788466b4739bd"&&p.local_f894_object.bytes===2484528&&source.restorer.raw.includes('carrier["source"]=="f894740007f227d4f45507d8b9ca9620a8dc8d90"'));
  check("f894_source_materialized",f.files.some(x=>x.pin.git_blob==="f894740007f227d4f45507d8b9ca9620a8dc8d90"));
  check("runtime_identity_manifest",r.status==="PASS_EXACT_RUNTIME_CUSTODY_NO_NATIVE"&&r.failures.length===0&&r.records.length===1476&&r.official_checker_source_records.length===21&&r.expected_standard_inputs===1471&&r.runtime_identity_inputs===5&&r.official_checker_revision==="e11f65c651edd58d68ba260015d2bfde5102cd7f");
  let sdk=0,checker=0;const destinations=new Set();
  for(const [i,x] of r.records.entries()){const q=x.actual;const isSDK=q.path.startsWith(p.roots.toolchain+"/"),isChecker=q.path===p.roots.checker+"/.lake/build/bin/lean4checker";
    check("runtime_record:"+i,x.pass===true&&(isSDK||isChecker)&&q.bytes===x.expected.bytes&&q.sha256===x.expected.sha256&&!destinations.has(q.path)&&[420,493].includes(q.permissions));
    destinations.add(q.path);if(isSDK)sdk++;if(isChecker){checker++;check("original_checker_exact_object",eq(core(q),p.checker_archive.object));}
  }
  for(const [i,x] of r.official_checker_source_records.entries())check("checker_source:"+i,x.pass===true&&x.actual.path===p.roots.checker+"/"+x.path&&x.actual.git_blob===x.expected_git_blob&&x.actual.permissions===(x.expected_mode==="100755"?493:420));
  check("runtime_exact_partition",sdk===1475&&checker===1&&250+r.records.length+r.official_checker_source_records.length===1747);
  const m=D.checker_source_index.members.find(x=>x.path===p.checker_archive.member);
  check("checker_original_artifact",eq(m.identity,p.checker_archive.object)&&m.archive_locator.artifact_id===p.checker_archive.id&&eq(D.checker_runtime.checker_output.identity,p.checker_archive.object));
  const sm=D.checker_source_index.members.find(x=>x.path==="official-checker.tar.gz");
  check("checker_source_archive",eq(sm.identity,D.checker_runtime.checker_source_archive.identity));
  check("SDK_exact_identity",p.official_sdk.bytes===343842845&&p.official_sdk.sha256==="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe");
  check("readonly_provider_modes",source.restorer.raw.includes("row[\"raw_\"+kind],0o444")&&source.adapter.raw.includes("new(dest,raw,0o444)"));
  check("one_zstd_only",source.restorer.raw.includes('subprocess.Popen(["zstd","-d","-q","-c",str(sdk_path)]')&&[...source.restorer.raw.matchAll(/subprocess\.(?:Popen|run|call|check_call|check_output)\(/g)].length===1);
  check("no_compiler_entry_in_restorer",!/\b(?:O|adapter)\.(?:execute|main|run)\(/.test(source.restorer.raw));
  check("credential_redirect_boundary",source.controller.raw.includes('nxt.remove_header("Authorization")')&&source.restorer.raw.includes('raise RuntimeError("Exact copy-only archive transport failed") from None'));
  check("actual_receipt_counts",source.restorer.raw.includes("len(files)==250+1476+21")&&source.prepare_worker.raw.includes('"verified_immutable_inputs":len(unchanged)'));
  check("no_native_authority",a.target_execution_authorized===false&&a.checker_execution_authorized===false&&a.canonical_pool_admission===false&&template.target_execution_authorized===false&&p.native_entry_authorized===false);
  const failed=rows.filter(x=>!x.pass);
  return{schema:"P196_ROOT972_COPY125_AUTHOR_STATIC_CHECKS_V1",status:failed.length?"FINDINGS":"PASS_STATIC_ONLY",checks:rows.length,findings:failed.length,rows,qualified_scope:"Exact text/data/source review only. No Python fixture, restoration, compiler, checker, archive endpoint, or workflow execution."};
}
