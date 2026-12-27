function reviewGuard4Templates(x,H) {
 const checks=[],add=(id,pass)=>checks.push({id,pass:!!pass});
 const canon=v=>JSON.stringify(v,(_k,w)=>w&&typeof w==="object"&&!Array.isArray(w)?Object.fromEntries(Object.keys(w).sort().map(k=>[k,w[k]])):w),eq=(a,b)=>canon(a)===canon(b);
 const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),occ=(s,t)=>s.split(t).length-1;
 for(const [n,f] of Object.entries(x))add("pin:"+n,eq(H.pin(f.text),pin(f.pin)));
 const inv=x.inputs_inverse.value,wi=x.workflow_inverse.value,old=x.base_inputs.value,cur=x.inputs.value,r=x.restoration.value,c=x.contract.value;
 add("input-inverse-before",eq(inv.baseline,x.base_inputs.pin));add("input-inverse-after",eq(inv.current,x.inputs.pin));
 add("exact27-input-operations",inv.operations.length===27&&new Set(inv.operations.map(o=>o.key)).size===27);
 let forward=JSON.parse(x.base_inputs.text);
 for(const o of inv.operations){
  add("input-before:"+o.key,Object.hasOwn(forward,o.key)===o.before_present&&(!o.before_present||eq(forward[o.key],o.before)));
  if(o.after_present)forward[o.key]=o.after;else delete forward[o.key];
 }
 add("input-whole-forward-value",eq(forward,cur));add("input-whole-forward-raw",JSON.stringify(forward,null,2)+"\n"===x.inputs.text);
 let reverse=JSON.parse(x.inputs.text);
 for(const o of [...inv.operations].reverse()){
  add("input-after:"+o.key,Object.hasOwn(reverse,o.key)===o.after_present&&(!o.after_present||eq(reverse[o.key],o.after)));
  if(o.before_present)reverse[o.key]=o.before;else delete reverse[o.key];
 }
 add("input-whole-reverse-value",eq(reverse,old));add("input-whole-reverse-raw",JSON.stringify(reverse,null,2)+"\n"===x.base_inputs.text);
 add("input-only27-changed-keys",eq([...new Set([...Object.keys(old),...Object.keys(cur)])].filter(k=>!eq(old[k],cur[k])).sort(),inv.operations.map(o=>o.key).sort()));
 add("workflow-inverse-before",eq(wi.baseline,x.base_workflow.pin));add("workflow-inverse-after",eq(wi.current,x.workflow.pin));
 add("exact6-workflow-operations",wi.operations.length===6);
 let wf=x.base_workflow.text;
 for(const [i,o] of wi.operations.entries()){add("workflow-before:"+i,occ(wf,o.before)===o.occurrences);wf=wf.split(o.before).join(o.after);}
 add("workflow-whole-forward",wf===x.workflow.text);
 let wr=x.workflow.text;
 for(const [i,o] of [...wi.operations].reverse().entries()){add("workflow-after:"+i,occ(wr,o.after)===o.occurrences);wr=wr.split(o.after).join(o.before);}
 add("workflow-whole-reverse",wr===x.base_workflow.text);
 add("one-ready-false",cur.ready===false&&occ(x.inputs.text,'"ready": false')===1&&occ(x.inputs.text,'"ready": true')===0);
 for(const k of x.handoff.value.missing_current_bindings)add("pending-null:"+k,cur[k]===null);
 add("nested-pending-peers",cur.source_packet.independent_core_peer===null&&cur.source_packet.fixture_independent_peer===null);
 add("no-stage-or-activation",x.handoff.value.stage_created===false&&x.handoff.value.activation===false);
 add("current-controller",eq(cur.controller,x.controller.pin));
 add("current-restoration",eq(cur.restoration,x.restoration.pin));
 add("current-contract",eq(cur.source_packet.runtime_contract,x.contract.pin));
 add("source-packet-exact",eq(cur.source_packet.current_sources,r.subjects));
 add("source-peer-pins-exact",eq(cur.source_packet.source_peers,r.source_reviews));
 add("scope-exact",eq(cur.scope,c.scope)&&eq(cur.scope,r.scope));
 add("35-fixtures-exact",cur.required_synthetic_tests===35&&r.required_synthetic_cases===35&&x.handoff.value.required_cases===35);
 for(const k of ["repository","official_success_authentication_basis","toolchain","limits","actions","selected_official_modules","historical_authentication_basis"])add("whole-invariant:"+k,eq(cur[k],old[k]));
 add("prior-validation-history-retained",eq(cur.baseline_provenance.previous_author_validation,old.author_validation));
 add("prior-provenance-whole",eq(cur.baseline_provenance.complete_previous_provenance,old.baseline_provenance));
 add("prior-controller-inverses-whole",eq(cur.source_controller_inverses.previous_complete_history,old.source_controller_inverses));
 add("old-fixture-correction-preserved",eq(cur.baseline_provenance.previous_fixture_correction_inverse,old.fixture_correction_inverse));
 add("current-fixture-not-claimed",cur.author_validation.fixture_invocations===0&&cur.author_validation.current_fixture_invocations===0&&cur.author_validation.Lean_invocations===0);
 add("empty-current-official-selection",eq(cur.selected_official_modules,[])&&cur.historical_authentication_basis.selected_original_count===0&&cur.historical_authentication_basis.unselected_historical_objects_not_installed===true);
 add("read-only25-and-new4-layout",cur.import_layout_verification.retained_read_only_original_links===25&&cur.import_layout_verification.new_output_links===4&&cur.import_layout_verification.old_objects_in_new_output_library===0);
 const workflow=x.workflow.text;
 add("workflow-input-digest-once",occ(workflow,x.inputs.pin.sha256)===1);
 add("routes-exact",cur.branch===c.runtime_routes.branch&&cur.workflow===c.runtime_routes.workflow&&workflow.includes("      - "+cur.branch)&&workflow.includes("/"+c.runtime_routes.owned_prefix+"/")&&workflow.includes("/"+cur.workflow));
 add("source-base-exact",cur.source_checkpoint===r.source_checkpoint);
 add("fixture-before-controller",workflow.indexOf('timeout --signal=TERM --kill-after=5s 120s python3')<workflow.indexOf('timeout --signal=TERM --kill-after=15s 185m python3'));
 add("inert-and-attempt1-refusal",workflow.includes('if cfg["ready"] is not True or os.environ["GITHUB_RUN_ATTEMPT"] != "1":')&&workflow.includes('raise RuntimeError("inert or repeated invocation refused")'));
 add("all-frozen-file-pins-before-fixture",workflow.includes('("controller.py", "controller"), ("tests.py", "tests"), ("RESTORATION.json", "restoration"), ("OFFICIAL_AUTHENTICATION_BASIS.json", "official_success_authentication_basis")')&&workflow.indexOf('for subject in manifest["subjects"]:')<workflow.indexOf('timeout --signal=TERM --kill-after=5s 120s python3'));
 add("35-enforced-before-fixture",workflow.includes('if cfg["required_synthetic_tests"] != 35:'));
 add("fixture-limit-pins",workflow.includes('resource.setrlimit(resource.RLIMIT_AS, (2147483648, 2147483648))')&&workflow.includes('timeout --signal=TERM --kill-after=5s 120s'));
 add("controller-job-limits-preserved",workflow.includes('timeout-minutes: 200')&&workflow.includes('timeout --signal=TERM --kill-after=15s 185m')&&workflow.includes('"wall_limit_minutes": 185, "kill_grace_seconds": 15'));
 add("receipt-controller-and-tee-returncodes",workflow.includes('"returncode": int(sys.argv[1])')&&workflow.includes('"stdout_tee_returncode": int(sys.argv[3])')&&workflow.includes('if [ "$controller_rc" -ne 0 ]; then exit "$controller_rc"; fi')&&workflow.includes('exit "$stdout_tee_rc"'));
 add("always-full-evidence-and-new-library",workflow.includes('if: always()')&&workflow.includes('-source-fixtures/')&&workflow.includes('-source-control/')&&workflow.includes('-source-evidence/')&&workflow.includes('-source-work/new-lib/'));
 add("pinned-actions-and-read-only-permissions",workflow.includes(cur.actions.checkout)&&workflow.includes(cur.actions.upload_artifact)&&workflow.includes('permissions:\n  contents: read')&&workflow.includes('persist-credentials: false'));
 add("three-ancestor-checkout",workflow.includes('fetch-depth: 3'));
 add("no-cancel-overwrite",workflow.includes('cancel-in-progress: false')&&workflow.includes('overwrite: false'));
 add("retention90-and-uncompressed",workflow.includes('retention-days: 90')&&workflow.includes('compression-level: 0')&&workflow.includes('if-no-files-found: error'));
 return {schema:"p196-phase53-guard4-independent-inert-template-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",counts:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,inputs_fields:27,workflow_regions:6},failed:checks.filter(c=>!c.pass),checks,execution:{workflow:0,fixture:0,controller:0,python_ast:0,native:0,original_endpoint:0,activation:0},remaining:["exact fixed35 fixture and source review","final core/fixture pins and stage bindings","immutable final candidate and Root release"]};
}