function review(I,H) {
  const checks=[];
  const check=(name,ok,detail=null)=>{checks.push({name,passed:!!ok,...(detail===null?{}:{detail})});};
  const stable=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]))):x;
  const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  const D=I.delta, O=D.original, N=D.selected;
  const p=JSON.parse(N.plan.body),op=JSON.parse(O.plan.body),a=JSON.parse(I.activation.body),s=JSON.parse(I.stage.body),peer=JSON.parse(I.peer.body);
  const all=[...Object.entries(O).map(([k,v])=>["old."+k,v]),...Object.entries(N).map(([k,v])=>["new."+k,v]),...["stage","activation","peer","failure","outcome","config","guard"].map(k=>[k,I[k]])];
  for(const [key,v] of all)check("whole-body pin "+key,eq(H.pin(v.body),v.pin));
  function apply(body,edits) {let out=body;for(const e of [...edits].sort((a,b)=>b.offset-a.offset)){if(out.slice(e.offset,e.offset+e.before.length)!==e.before)throw Error("Patch input mismatch");out=out.slice(0,e.offset)+e.after+out.slice(e.offset+e.before.length);}return out;}
  function inverse(body,edits) {let shift=0;const inv=[...edits].sort((a,b)=>a.offset-b.offset).map(e=>{const r={offset:e.offset+shift,before:e.after,after:e.before};shift+=e.after.length-e.before.length;return r;});return apply(body,inv);}
  for(const key of ["controller","workflow"]){const edits=D[key+"_indexed_edits"];check(key+" whole forward",apply(O[key].body,edits)===N[key].body);check(key+" whole inverse",inverse(N[key].body,edits)===O[key].body);}
  check("only five controller literal edits",D.controller_indexed_edits.length===5);
  check("only thirteen workflow literal edits",D.workflow_indexed_edits.length===13);
  const back=JSON.parse(N.plan.body);
  for(const edit of D.plan_field_edits){let at=back;for(const k of edit.path.slice(0,-1))at=at[k];const last=edit.path.at(-1);if(!Object.hasOwn(edit,"before"))delete at[last];else at[last]=edit.before;}
  check("plan whole inverse",JSON.stringify(back,null,2)+"\n"===O.plan.body);
  const changed=D.plan_field_edits.map(e=>e.path.join(".")).sort();
  check("plan exact field scope",eq(changed,["status","preflight.pin.bytes","preflight.pin.sha256","preflight.pin.git_blob","preflight.python_status","preflight.qualification","fresh.independent_adapter_peer","execution.authorized","unresolved","final_control_freeze_allowed_delta","repair1"].sort()));
  for(const k of ["adapter","config","guard","input_map","finalizer","source_peer","effective_provider_count","fresh_context_files","files","source_target","actual_ready","existing646_files_modified","adapter_peer_scope","pending_files"])
    check("frozen fresh field literal "+k,JSON.stringify(p.fresh[k])===JSON.stringify(op.fresh[k]));
  for(const k of ["original_artifact","original","original_scope","original_envelope","roots","hydration_limits","original_transport_exports","original_envelope_exports","preceding646","independent_control_review","cleanup_qualification","terminal_diagnostics","failed_predecessor6e41","preceding6f47","public_interface","additional_actual_entries","local_verified_providers","trace_receipt_successor"])
    check("frozen plan field literal "+k,JSON.stringify(p[k])===JSON.stringify(op[k]));
  for(const [i,row] of p.fresh.files.entries())check("original input row "+i,JSON.stringify(row)===JSON.stringify(op.fresh.files[i]));
  check("131 inputs literal",p.fresh.files.length===131&&op.fresh.files.length===131);
  check("exact acyclic adapter peer",eq(p.fresh.independent_adapter_peer,I.peer.pin)&&peer.status==="PASS_ACTUAL1902_ADAPTER_SELECTION_REVIEW"&&peer.failed===0);
  for(const k of ["adapter","config","guard","input_map","finalizer","source_peer"])check("peer exact frozen "+k,eq(peer[k],p.fresh[k]));
  check("peer has no binding cycle",!Object.hasOwn(peer,"controller")&&!Object.hasOwn(peer,"plan")&&!Object.hasOwn(peer,"workflow"));
  check("peer exact source",peer.source===p.source_git_blob&&peer.module===p.module);
  check("peer exact counts",peer.provider_count===85&&peer.context_files===173&&peer.input_files===131&&eq(peer.query_events,[2,0,4,2]));
  check("disabled plan",p.status==="UNSELECTED_HOSTED1902D4_REPAIR1_REVIEW_PENDING"&&p.execution.authorized===false);
  check("disabled activation",a.status==="DISABLED_NOT_ACTIVATED"&&a.stage_commit===null&&a.independent_control_review===null);
  for(const k of ["controller","plan","workflow"])check("activation exact "+k,eq(a[k],N[k].pin));
  const pinNames=["adapter","config","guard","input_map","finalizer","independent_adapter_peer","source_peer"];
  for(const k of pinNames){const q=p.fresh[k];check("required actual pin "+k,q&&Number.isInteger(q.bytes)&&/^[0-9a-f]{40}$/.test(q.git_blob)&&/^[0-9a-f]{64}$/.test(q.sha256));}
  function defBlock(text,name){const m=text.match(new RegExp("^def "+name+"\\b[\\s\\S]*?(?=^(?:def |if __name__)|$(?![\\s\\S]))","m"));return m&&m[0];}
  const funcs=[...O.controller.body.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(m=>m[1]);
  for(const name of funcs)check("controller function literal "+name,defBlock(O.controller.body,name)===defBlock(N.controller.body,name));
  check("ten original controller functions",funcs.length===10);
  const oldHelper=defBlock(O.preflight.body,"selected_plan"),newHelper=defBlock(N.preflight.body,"selected_plan");
  const removed='    if p["fresh"]["independent_adapter_peer"] is None:\n        p["fresh"]["independent_adapter_peer"]={"bytes":1,"sha256":"0"*64,"git_blob":"0"*40}\n';
  check("synthetic pin removed exactly",oldHelper.replace(removed,"")===newHelper&&!newHelper.includes('"0"*64'));
  function testBlocks(text){return Object.fromEntries([...text.matchAll(/^    def (test_\w+)\(self\):\n[\s\S]*?(?=^    def test_|^if __name__|$(?![\s\S]))/gm)].map(m=>[m[1],m[0]]));}
  const tb=testBlocks(O.preflight.body),nt=testBlocks(N.preflight.body);
  check("eight tests retained",Object.keys(tb).length===8&&Object.keys(nt).length===8&&eq(Object.keys(tb),Object.keys(nt)));
  for(const k of Object.keys(tb).filter(k=>!k.startsWith("test_04_")))check("other test literal "+k,tb[k]===nt[k]);
  const t4=Object.keys(nt).find(k=>k.startsWith("test_04_"));
  check("test04 requires actual selected pin",nt[t4].includes('self.assertIsNotNone(P["fresh"]["independent_adapter_peer"])')&&nt[t4].includes('G["pin3"](P["fresh"]["independent_adapter_peer"])'));
  check("test04 rejects null and non-pins",nt[t4].includes('for malformed in (None, {}, "not-a-pin"):')&&nt[t4].includes('with self.assertRaises(RuntimeError):\n                M.validate_plan(missing,G)'));
  check("original fourteen tests literal",eq(p.preflight.original_pin,I.original_tests_pin)&&p.preflight.original_test_count===14&&p.preflight.test_count===8);
  check("new preflight pin selected",eq(p.preflight.pin,N.preflight.pin));
  check("controller plan pin",eq(JSON.parse(N.controller.body.match(/^PLAN_PIN=(.+)$/m)[1]),N.plan.pin));
  check("workflow controller pin",eq(JSON.parse(N.workflow.body.match(/          CONTROLLER_PIN=(.+)/)[1]),N.controller.pin));
  const packet="research/checkpoints/root972-hosted1902d4-repair1",workflow=".github/workflows/research-root972-hosted1902d4-repair1.yml";
  check("new packet and workflow constants",N.controller.body.includes('PACKET="'+packet+'"')&&N.controller.body.includes('WORKFLOW="'+workflow+'"'));
  check("new temporary/output namespace",N.controller.body.includes('TEMP_PREFIX="root972-hosted1902d4-repair1"')&&N.controller.body.includes('"p196-root972-hosted1902d4-repair1-"'));
  check("unique workflow trigger",N.workflow.body.includes(packet+"/ACTIVATE.json")&&!N.workflow.body.includes("root972-hosted1902d4-once"));
  check("first attempt and first workflow run retained",N.workflow.body.includes('GITHUB_RUN_ATTEMPT"]=="1"')&&N.workflow.body.includes('GITHUB_RUN_NUMBER"]=="1"')&&N.workflow.body.includes("if: github.run_attempt == 1"));
  check("read-only permissions retained",N.workflow.body.includes("permissions:\n  contents: read\n  actions: read")&&!N.workflow.body.includes("contents: write"));
  check("original helper pins retained",N.workflow.body.includes("c5f8dbace0ea9260184d7eb86d6690241c3a98d7")&&N.workflow.body.includes("05ee6d1231171132d042c7c80af0aafbec7e3cdb"));
  check("same native context and target",N.controller.body.includes('CONTEXT=BASIS_ROOT/"contexts/1902d4"')&&N.controller.body.includes('SOURCE="1902d4f0bf4a1e76369bb1eb001fddd6351ae3bb"')&&p.source_git_blob==="1902d4f0bf4a1e76369bb1eb001fddd6351ae3bb");
  check("four gates and original limits literal",eq(p.execution.stages,op.execution.stages)&&eq(p.execution.limits,op.execution.limits)&&p.execution.runner_budget_seconds===750&&p.execution.finalization_reserve_seconds===30);
  check("one source and no retry",eq(p.execution.targets,["1902d4"])&&p.execution.automatic_retry===false&&p.execution.automatic_target_iteration===false);
  check("stage path count and uniqueness",s.stage_files.length===138&&new Set(s.stage_files.map(r=>r.path)).size===138);
  check("stage contains no activation",s.stage_files.every(r=>!r.path.endsWith("/ACTIVATE.json")));
  check("stage exact workflow",s.stage_files.some(r=>r.path===workflow&&eq(r.pin,N.workflow.pin)));
  for(const row of p.fresh.files)check("stage input exact "+row.path,s.stage_files.some(r=>r.path===packet+"/files/"+row.path&&eq(r.pin,row.pin)&&r.mode==="100644"));
  check("failure receipt exact missing pin",JSON.parse(I.failure.body).owned_validation_message==="Missing exact pin"&&JSON.parse(I.failure.body).source_consumption_exists===false&&JSON.parse(I.failure.body).native_report_exists===false);
  check("prior null retained",op.fresh.independent_adapter_peer===null);
  check("measured original bindings retained",eq(p.repair1.original_attempt.failure,I.failure.pin)&&eq(p.repair1.original_attempt.outcome,I.outcome.pin)&&eq(p.repair1.original_controller,O.controller.pin)&&eq(p.repair1.original_plan,O.plan.pin));
  return {schema:"p196.actual1902-repair1-author-checks.v1",status:checks.every(x=>x.passed)?"PASS_STATIC_CHECKS":"FAIL_STATIC_CHECKS",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,python_tests:"NOT_RUN",native_source_entries:0,provider_executions:0,ref_actions:0};
}
