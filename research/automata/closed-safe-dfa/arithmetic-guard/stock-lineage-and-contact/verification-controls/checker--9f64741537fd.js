function reviewGuard30Bootstrap(I,H){
const checks=[];const add=(name,pass)=>checks.push({name,pass:!!pass});const eq=H.equal;
const F=I.interface,W=I.workflow,V=I.inverse,C=I.controller,A=I.authority,T=I.template,PW=I.parentWorkflow,PC=I.parentController;
for(const [n,r] of Object.entries(I))if(r&&typeof r.raw==="string"&&r.pin)add(n+" whole text identity",eq(H.textPin(r.raw),r.pin));
add("exact executed parent workflow",eq(V.data.before,PW.pin)&&V.data.complete_before_utf8===PW.raw);
add("exact current workflow",eq(V.data.after,W.pin)&&V.data.complete_after_utf8===W.raw);
let f=PW.raw;
for(const [i,s] of V.data.substitutions.entries()){add("forward occurrence count "+i,f.split(s.before).length-1===s.count);f=f.split(s.before).join(s.after);}
add("whole forward reconstruction",f===W.raw);let b=W.raw;
for(const [i,s] of [...V.data.substitutions].reverse().entries()){add("reverse occurrence count "+i,b.split(s.after).length-1===s.count);b=b.split(s.after).join(s.before);}
add("whole reverse reconstruction",b===PW.raw);
add("only current guard tag and controller pin",V.data.substitutions.length===2&&V.data.substitutions[0].before==="guard29"&&V.data.substitutions[0].after==="guard30");
const lines=W.raw.split("\n");f.split("\n").forEach((line,i)=>add("reconstructed workflow line "+(i+1),line===lines[i]));
const fun=(s,n)=>{const k=s.indexOf("def "+n+"(");if(k<0)throw Error(n);const t=s.slice(k),m=/\n(?:def |class |if __name__)/.exec(t);return m?t.slice(0,m.index):t;};
const guard=fun(C.raw,"activation_guard"),main=fun(C.raw,"main");
add("whole inherited activation guard",guard===fun(PC.raw,"activation_guard").replaceAll("guard29","guard30"));
add("exact workflow controller pin",eq(JSON.parse(W.raw.match(/^\s*CONTROLLER_PIN=(.*)$/m)[1]),C.pin));
for(const [k,r] of [["controller",C],["authority",A],["workflow",W],["template",T]])add("interface "+k+" binding",eq(F.data.artifacts[k],r.pin));
for(const k of ["controller","authority","manifest","selection","workflow"])add("inert template "+k+" binding",eq(T.data[k],F.data.artifacts[k]));
add("authority exact required schema",A.data.schema==="P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1");
add("disabled authority",A.data.status==="DISABLED_REVIEW_REQUIRED"&&A.data.execution_authorized===false);
add("disabled controller",C.raw.includes('PLAN_STATUS="DISABLED_REVIEW_REQUIRED"'));
add("inert template",T.data.status==="DISABLED_TEMPLATE_NOT_ACTIVATION"&&T.data.stage_commit===null&&T.data.automatic_retry_allowed===false);
add("Root-only activation",F.data.activation_owner==="Root only");
for(const [n,t] of [
["main push","branches: [main]"],["activation-only trigger","- research/checkpoints/494839-original-guard30/ACTIVATE.json"],
["contents read","contents: read"],["actions read","actions: read"],["one attempt","if: github.run_attempt == 1"],
["no cancellation","cancel-in-progress: false"],["runner","runs-on: ubuntu-24.04"],["bounded job","timeout-minutes: 360"],
["redirect HTTPS",'if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")'],
["redirect authorization stripped",'nxt.remove_header("Authorization")'],["bounded response",'raw=response.read(maximum+1)'],
["activation Git identity",'assert identity(activation_raw)["git_blob"]==act["sha"]'],["complete controller identity",'assert identity(raw)==CONTROLLER_PIN'],
["activation writer",'(root/"original-guard30-ACTIVATE.json").write_bytes(activation_raw)'],
["controller writer",'(root/"original-guard30-controller.py").write_bytes(raw)'],
["same controller executor",'run: python3 "$RUNNER_TEMP/original-guard30-controller.py"'],
["always retain","if: always()"],["current artifact directory","path: $"+"{{ runner.temp }}/p196-original-guard30-$"+"{{ github.run_id }}/"],
["no missing evidence","if-no-files-found: error"],["scope label","Copy47 saved qualified providers, compile fourteen sources and audit82 types"]
])add(n,W.raw.includes(t));
add("no stale workflow path",!W.raw.includes("guard29"));
add("push-only workflow",!/\bworkflow_dispatch\b|\bschedule:/.test(W.raw));
for(const [n,t] of [
["frozen authority required",'require(PLAN_STATUS=="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'],
["activation reader",'/"original-guard30-ACTIVATE.json").read_bytes()'],
["one added activation",'len(files)==1 and files[0]["filename"]==ACTIVATION_PATH'],
["sole stage parent",'[p["sha"] for p in commit["parents"]]==[stage]'],
["uppercase stage controller",'CHECKPOINT_ROOT+"/CONTROLLER.py"'],
["all staged bytes checked",'for path,pin in stage_files: check(content_at(path,stage),pin,"Prepared stage "+path)']
])add(n,guard.includes(t));
for(const n of ["restore_saved38(","install_runtime(","invoke_original_guard("])add("gate before "+n,main.indexOf("a=activation_guard();m=validate_inputs(a)")<main.indexOf(n));
add("current output retention path",C.raw.includes('OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard30-"+os.environ["GITHUB_RUN_ID"])'));
add("exact uppercase primary path",F.data.primary_paths.controller==="research/checkpoints/494839-original-guard30/CONTROLLER.py");
add("exact authority workflow path",A.data.workflow_path===F.data.primary_paths.workflow&&C.raw.includes('WORKFLOW_PATH="'+A.data.workflow_path+'"'));
add("47 providers14 sources82 types65 audits",A.data.counts.restored_qualified_objects===47&&A.data.counts.new_guard_sources===14&&A.data.counts.new_public_types===82&&A.data.counts.total_source_ordered_axioms===65);
add("literal interface counts",eq(A.data.counts,F.data.counts));
add("no prior replay or new acquisition",A.data.restored_provider_compiler_invocations===0&&A.data.prior_imported_type_audit_reexecutions===0&&A.data.new_external_archive_acquisitions===0);
add("five permitted freeze fields",eq(F.data.root_freeze.permitted_fields.map(x=>x.file),["authority","authority","controller","controller","workflow"]));
return {schema:"P196_GUARD30_BOUNDED_BOOTSTRAP_PEER_CHECKS_V1",status:checks.every(c=>c.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,execution:{static_text_only:true,workflow:0,source:0,provider:0,type:0,archive:0,original_endpoints:0,refs:0}};
}
