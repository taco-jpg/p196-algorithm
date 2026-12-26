
function verifyPreparation(cfg,base,built,records,H){
  const checks=[];
  const assert=(id,ok,detail)=>{checks.push({id,status:ok?"PASS":"FAIL",detail});if(!ok)throw new Error(id+": "+detail);};
  const controller=built.files[cfg.controller],workflow=built.files[cfg.workflow],scope=JSON.parse(built.files["scope.json"]),project=JSON.parse(built.files["PROJECT_CLOSURE.json"]),inventory=JSON.parse(built.files["FULL_TYPE_INVENTORY.json"]);
  assert("scope.inactive",scope.status==="UNFROZEN","Preparation cannot execute while unfrozen.");
  for(const k of ["source_commit","activation_base","root_control_review","independent_control_review"])assert("scope.null."+k,scope[k]===null,"Approval and activation bindings are initially unset.");
  assert("counts.modules",scope.new_module_count===3&&scope.targets.length===3,"Short then Nine then Ten, three actual sources.");
  assert("counts.endpoints",scope.new_endpoint_count===10&&scope.targets.map(t=>t.endpoints.length).join(",")==="2,4,4","Ten exact full APIs.");
  assert("counts.stages",scope.new_native_stages===9,"Three official stages per new module.");
  assert("counts.old",scope.old_module_count===1&&project.old_modules.length===1,"Foundation alone is restored.");
  assert("descriptor.canonical",H.sha256(canonical(scope.targets))===built.descriptor,"Python-compatible sorted ASCII JSON.");
  assert("descriptor.controller",controller.includes('TARGET_DESCRIPTOR_SHA="'+built.descriptor+'"'),"Current exact targets are executable-bound.");
  assert("branch.activation",scope.activation_branch===cfg.activation_branch&&controller.includes('BRANCH="'+cfg.activation_branch+'"'),"Only the declared future branch can execute.");
  assert("workflow.template",workflow.includes("branches: ["+cfg.activation_branch+"]"),"Template uses the exact future branch.");
  assert("old.project.exact",canonical(project.old_modules)===canonical(base.project.old_modules),"Accepted Foundation source/object/trace/key metadata is unchanged.");
  assert("project.order",canonical(project.project_order)===canonical(["P196.Foundations.LychrelDigitSums",...scope.targets.map(t=>t.module)]),"Three new modules follow the sole accepted original.");
  assert("project.edges",scope.targets.every((t,i)=>canonical(project.project_edges[t.module])===canonical(i<2?["P196.Foundations.LychrelDigitSums"]:[scope.targets[1].module])),"Short and Nine import Foundation; Ten imports the fully accepted-in-sequence Nine object.");
  for(const k of ["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"])assert("zero."+k,scope[k]===0,"No old proof repetition or new canonical ledger.");
  assert("canonical.verifier",scope.canonical_verifier_invoked===false,"Official standalone checker is reused.");
  for(const n of ["ORIGINAL_GIT_BINDINGS.json","INTAKE.json","minimal-dependency-closure.json"])assert("original.metadata."+n,built.files[n]===base.texts[n],"Complete original metadata bytes preserved.");
  assert("original.grafts.count",built.grafts.length===4,"Four existing original Git objects; none acquired anew.");
  for(const g of built.grafts){const b=base.directory.find(x=>x.name===g.path);assert("original.graft."+g.path,b&&b.sha===g.git_blob&&b.size===g.bytes,"Existing Git object identity preserved.");}
  assert("controller.forward",replayPatches(base.controller,built.controllerPatches)===controller,"Every explicit substitution reconstructs the complete current controller.");
  assert("controller.inverse",replayPatches(controller,built.controllerPatches,true)===base.controller,"Complete original controller recovered.");
  assert("workflow.forward",replayPatches(base.workflow,built.workflowPatches)===workflow,"Every explicit substitution reconstructs the current template.");
  assert("workflow.inverse",replayPatches(workflow,built.workflowPatches,true)===base.workflow,"Complete original template recovered.");
  const br=pythonRegions(base.controller),nr=pythonRegions(controller);
  assert("callables.inventory",canonical(Object.keys(br))===canonical(Object.keys(nr)),"No callable introduced or removed.");
  const allowedChanges=["load_scope","bind_control_review","preflight","NativeGate.execute","collect"];
  for(const n of Object.keys(br))assert("callable."+n,(br[n]===nr[n])===!allowedChanges.includes(n),allowedChanges.includes(n)?"Only the recorded fixed selection/cardinality/path delta changes this callable.":"The whole callable is byte-identical.");
  assert("callables.changed",built.bindings.filter(x=>!x.unchanged).map(x=>x.name).join(",")===allowedChanges.join(","),"Five explicitly controlled callable changes.");
  for(const key of ['CAP=8*1024**3','BUDGET=1200','FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'])assert("limit."+key,controller.includes(key)&&base.controller.includes(key),"Exact accepted engine resource setting.");
  for(const text of ["ulimit -v 8388608","ulimit -s 65536","ulimit -t 1200","timeout --signal=TERM --kill-after=10s 1200","timeout-minutes: 40",'LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"'])assert("workflow.limit."+text,workflow.includes(text)&&base.workflow.includes(text),"Resource policy unchanged.");
  assert("review.indices",controller.includes("assert index in (0,1,2)")&&!controller.includes("assert index==0"),"All three actual source reviews pass the same strict generic parser.");
  assert("receipts.cardinality",controller.includes("assert len(self.receipts)==9 and len(self.accepted)==3"),"Partial cohorts cannot satisfy all-target acceptance.");
  assert("receipts.types",controller.includes('"endpoint_count":10,"explicit_imported_types":10'),"No endpoint/type count is inherited from the one-module baseline.");
  assert("receipts.processes",controller.includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9'),"Exact nine-process acceptance accounting.");
  assert("receipts.old",controller.includes('"old_source_object_files_unchanged":2'),"Only Foundation source and object are in old proof context.");
  assert("collect.both",controller.includes("for index in range(1,4):"),"All three complete imported audits are preserved.");
  assert("stage.failstop",nr["NativeGate.stage"].includes('assert passed, name+" failed; actual evidence retained"'),"Any failed original stage stops the cohort.");
  assert("partial.accepted",nr["NativeGate.execute"].includes('record("accepted-modules/"+module+".json",accepted)'),"Each fully accepted module gets its own receipt before the next module.");
  assert("partial.result",nr.execute.includes('"completed_modules":list(gate.accepted),"produced_objects":gate.produced'),"Accepted versus failed/unattempted modules remain distinguishable.");
  assert("compile.replay.audit.order",nr["NativeGate.execute"].indexOf('self.stage(index,"compile",target)')<nr["NativeGate.execute"].indexOf('self.stage(index,"replay",target)')&&nr["NativeGate.execute"].indexOf('self.stage(index,"replay",target)')<nr["NativeGate.execute"].indexOf('self.stage(index,"audit",target)'),"Unchanged strict three-stage ordering.");
  const imports=new Set();
  for(let i=0;i<3;i++){
    const r=records[i],t=scope.targets[i],s=built.files[t.source_path.slice(cfg.prefix.length+1)],a=built.files[t.audit_path.slice(cfg.prefix.length+1)],parsed=typesOf(s,a,t.module),review=r.reviewJson;
    const sp=H.pin(s),ap=H.pin(a),rp=H.pin(r.review.content);
    for(const [role,actual,pin] of [["source",s,sp],["audit",a,ap]]){
      assert("target"+i+"."+role+".whole",actual===r[role].content,"Complete paired bytes copied unchanged.");
      assert("target"+i+"."+role+".hash",pin.bytes===t[role+"_bytes"]&&pin.sha256===t[role+"_sha256"]&&pin.git_blob_sha1===t[role+"_git_blob"],"Three exact byte identities.");
      assert("target"+i+"."+role+".origin",t[role+"_origin_commit"]===r.pair,"Both role origins bind the actual paired snapshot.");
      const rr=review[role];assert("target"+i+"."+role+".peer",rr.commit===r.pair&&rr.path===t[role+"_origin_path"]&&rr.bytes===pin.bytes&&rr.sha256===pin.sha256&&rr.git_blob_sha1===pin.git_blob_sha1,"Genuine reviewer role exactly matches selected paired source.");
    }
    assert("target"+i+".review.bytes",built.files[t.original_source_review.local_file]===r.review.content,"Genuine report copied verbatim, no adapter.");
    assert("target"+i+".review.pin",t.original_source_review.bytes===rp.bytes&&t.original_source_review.sha256===rp.sha256&&t.original_source_review.git_blob===rp.git_blob_sha1,"Complete genuine report pin.");
    assert("target"+i+".review.standard",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.reviewed_commit===r.pair,"Unchanged standard parser contract.");
    assert("target"+i+".review.outcome",review.checks_failed===0&&review.blockers.length===0&&review.native_acceptance===false,"Source/API acceptance is distinct from future Lean acceptance.");
    assert("target"+i+".review.auditflag",review.full_expanded_audit_matches_public_type_byte_for_byte===true,"Reviewer checked the complete expanded examples.");
    assert("target"+i+".imports",canonical(t.imports)===canonical(i<2?["P196.Foundations.LychrelDigitSums"]:[scope.targets[1].module]),"Exact existing Foundation or earlier new Nine import.");
    t.imports.forEach(x=>imports.add(x));
    assert("target"+i+".source.axioms",canonical(t.source_axiom_resolved_endpoints)===canonical(t.endpoints),"Exact source axiom output set.");
    assert("target"+i+".audit.axioms",canonical(t.audit_axiom_commands)===canonical(t.endpoints),"Exact imported axiom output set.");
    assert("target"+i+".inventory",canonical(inventory.modules[i].full_public_types)===canonical(parsed.publicTypes),"Full public type inventory is current.");
    for(const e of t.endpoints){
      assert("fulltype."+e,parsed.publicTypes[e]===parsed.expanded[e]&&parsed.publicTypes[e]===review.full_public_types[e]&&parsed.expanded[e]===review.full_expanded_types[e],"Entire type matches source, full imported example, and genuine peer.");
      assert("fulltype.nonempty."+e,parsed.publicTypes[e].length>0,"No omitted or summarized type.");
    }
  }
  assert("imports.Foundation.and.Nine",canonical([...imports])===canonical(["P196.Foundations.LychrelDigitSums",scope.targets[1].module]),"Only original Foundation plus current-cohort Nine are imported.");
  assert("new.Nine.must.be.accepted",nr["NativeGate.direct_dependencies"].includes('assert module in self.accepted, "new import has not completed its own expanded audit"'),"Ten cannot consume Nine before its full compile/replay/audit acceptance.");
  assert("template.only",Object.keys(built.files).every(p=>!p.startsWith(".github/")),"Preparation saves a template only.");
  return {schema:"p196-r126-one-ten-three-nine-author-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,native_commands:0,original_artifact_calls:0,original_log_calls:0,original_validator_calls:0,python_controller_executed:false,scope:"Static source/control/inverse checks. No mathematical source review or native proof is repeated."};
}
