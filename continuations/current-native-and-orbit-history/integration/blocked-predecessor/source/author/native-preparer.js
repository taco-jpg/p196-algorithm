"use strict";
/*
Pure author-side binder for the fixed next progress donor.
No I/O, tools, network, native process, grant, controller or reference operation.
Exports inspect() and bind(); bind() cannot emit afterimages without the exact
741f whole binding, complete selected donor originals and pinned DATA reviews.
Generated output remains SOURCE-only pending independent and Root review.
*/
return function nextProgressPreparation(H) {
  const SOURCE = {bytes:1829678,sha256:"4a1da58cd58d9d5d7fd0ca653ed6807f412b3d77baf04556bec822897c3c1405",git_blob:"937856e7a0c7e9d18cf0d76bd3d5bdf5d844900d"};
  const BINDING = {bytes:13501130,sha256:"5fb7b206a2033d6fc0c65d3278c8d94cb9bb55129435682dd02811dc13424fdb",git_blob:"741fefc214d940e85ecf3bd9eea53390009b47c9"};
  const TARGET = {
    candidate:{commit:"00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1",tree:"cf93856c95ce7cdbc468fee77003b0610adbdadd"},
    controller_commit:"bae9e5842ea58076f1ebaaca102e8846daa67429",
    run_id:"52441574576",attempt:1,job_id:"162225651832",
    ref:"refs/heads/maintenance/subject-migration-final-full301-f23-f25-r1",
    cache_key:"p196-final-j1-progress-5fb7b206a2033d6fc0c65d3278c8d94cb9bb55129435682dd02811dc13424fdb-52441574576-1",
    artifact:{id:"18129955145",bytes:3418570,sha256:"2ad0069c131996429921e65e7a2debab706d1c6c1ab7647f2e095ac084d963bf"}
  };
  const COUNTS = {active_modules:7492,mathematical_inputs:8181,native_inputs:8185,registered_endpoints:13362,registered_projects:685,registry_fragments:685,tracked_files:36503};
  const FILES = {
    "member-inventory.json":null,
    "cache-save-guard.json":"cache-save-guard.json",
    "cache-source-check.json":"cache-source-check.json",
    "source-before.json":"source-before.json",
    "runtime-preparation.json":"runtime/runtime-preparation.json",
    "final-verification.json":"final-verification.json",
    "canonical-verification.json":"canonical-verification.json",
    "cache-save-phase.json":"cache-save-phase.json",
    "job-outcomes.json":"job-outcomes.json",
    "final-binding.json":null
  };
  function need(ok,message) { if (!ok) throw Error(message); }
  function scalarCompare(a,b) { const x=Array.from(a,c=>c.codePointAt(0)), y=Array.from(b,c=>c.codePointAt(0));for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];return x.length-y.length; }
  function canonical(v) {
    if (v === null || typeof v !== "object") return JSON.stringify(v).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
    if (Array.isArray(v)) return "["+v.map(canonical).join(",")+"]";
    return "{"+Object.keys(v).sort(scalarCompare).map(k=>canonical(k)+":"+canonical(v[k])).join(",")+"}";
  }
  function clone(v) { return JSON.parse(JSON.stringify(v)); }
  function eq(a,b) { return canonical(a) === canonical(b); }
  function parse(raw) {
    need(typeof raw === "string","Complete UTF8 text required");
    const result=JSON.parse(raw); let at=0;
    function ws(){while(/\s/.test(raw[at]||"") && at<raw.length)at++;}
    function str(){const start=at++;while(at<raw.length){const c=raw[at++];if(c==="\\"){at++;continue;}if(c==='"')return JSON.parse(raw.slice(start,at));}throw Error("Unterminated JSON");}
    function val(){
      ws(); const c=raw[at];
      if(c==="{"){at++;ws();const seen=new Set();if(raw[at]==="}"){at++;return;}
        while(true){ws();const key=str();need(!seen.has(key),"Duplicate JSON key: "+key);seen.add(key);ws();need(raw[at++]===":","JSON colon");val();ws();if(raw[at]==="}"){at++;return;}need(raw[at++]===",","JSON comma");}}
      if(c==="["){at++;ws();if(raw[at]==="]"){at++;return;}while(true){val();ws();if(raw[at]==="]"){at++;return;}need(raw[at++]===",","JSON comma");}}
      if(c==='"'){str();return;}
      while(at<raw.length && !/[\s,\]}]/.test(raw[at]))at++;
    }
    val();ws();need(at===raw.length,"Trailing JSON");
    function finite(x){if(typeof x==="number")need(Number.isFinite(x),"Nonfinite JSON number");else if(x && typeof x==="object")for(const v of Object.values(x))finite(v);}finite(result);
    return result;
  }
  function pinOnly(p){return {bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob};}
  function validPin(p,max=16*1024*1024) {
    need(p && Number.isSafeInteger(p.bytes) && p.bytes>=0 && p.bytes<=max &&
      /^[a-f0-9]{64}$/.test(p.sha256) && /^[a-f0-9]{40}$/.test(p.git_blob),"Complete bounded identity required");
  }
  function authenticate(raw,p,max) {
    need(typeof raw==="string","Complete UTF8 body required before identity validation");validPin(p,max);need(eq(H.pin(raw),pinOnly(p)),"Whole body identity differs: "+p.git_blob);
    return parse(raw);
  }
  function record(role,body){return {role,identity:H.pin(body),complete_utf8:body};}
  function source(raw){
    const doc=authenticate(raw,SOURCE), rows=Object.create(null);
    for(const r of doc.records){
      need(!rows[r.role],"Duplicate SOURCE role");
      need(typeof r.body==="string","Complete SOURCE body");
      need(eq(H.pin(r.body),pinOnly(r.identity)),"SOURCE record identity");
      rows[r.role]={...r,complete_utf8:r.body};
    }
    const names=doc.selection.controls.map(x=>x.path);
    need(names.length===12 && new Set(names).size===12,"Exact twelve controls");
    const before={};
    for(const n of names){const r=rows["controls/"+n];need(r,"Missing control "+n);before[n]=r.complete_utf8;}
    return {doc,rows,names,before};
  }
  function methods(text){
    const out={};const r=/^    def (test_[A-Za-z0-9_]+)\(self\):/gm; const hits=[...text.matchAll(r)];
    for(let i=0;i<hits.length;i++)out[hits[i][1]]=text.slice(hits[i].index,i+1<hits.length?hits[i+1].index:text.indexOf("\nif __name__",hits[i].index)>=0?text.indexOf("\nif __name__",hits[i].index):text.length);
    return out;
  }
  function py(v) {
    if(v===null)return "None";if(v===true)return "True";if(v===false)return "False";
    if(typeof v==="string" || typeof v==="number")return JSON.stringify(v);
    if(Array.isArray(v))return "["+v.map(py).join(", ")+"]";
    return "{"+Object.entries(v).map(([k,x])=>JSON.stringify(k)+": "+py(x)).join(", ")+"}";
  }
  function makeEdits(before){
    const current=clone(before), spans={};
    function edit(name,old,next,label){
      need(old!==next,"No-op edit "+label);
      const n=current[name].split(old).length-1;need(n===1,"Exact unique edit "+label+" observed "+n);
      const offset=current[name].indexOf(old);
      need(H.utf8(current[name].slice(0,offset)).length===offset,"ASCII edit coordinate");
      (spans[name]??=[]).push({label,offset,remove:old,insert:next});
      current[name]=current[name].slice(0,offset)+next+current[name].slice(offset+old.length);
    }
    function done(){
      const pairs=[];
      for(const n of Object.keys(spans)){
        let f=before[n];for(const s of spans[n]){need(f.slice(s.offset,s.offset+s.remove.length)===s.remove,"Forward preimage");f=f.slice(0,s.offset)+s.insert+f.slice(s.offset+s.remove.length);}
        need(f===current[n],"Forward exact");
        let b=current[n];for(const s of [...spans[n]].reverse()){need(b.slice(s.offset,s.offset+s.insert.length)===s.insert,"Inverse preimage");b=b.slice(0,s.offset)+s.remove+b.slice(s.offset+s.insert.length);}
        need(b===before[n],"Whole inverse exact");
        pairs.push({path:n,before:record("before/"+n,before[n]),after:record("after/"+n,current[n]),sequential_forward:spans[n],sequential_inverse:[...spans[n]].reverse().map(s=>({label:s.label,offset:s.offset,remove:s.insert,insert:s.remove}))});
      }
      return {current,pairs};
    }
    return {edit,done,current};
  }
  function inspect(priorRaw){
    const s=source(priorRaw), old=JSON.parse(s.rows["donor.json"].complete_utf8);
    const fixed=[
      ["compiler_policy_transition.py",'auth.get("assembly_fence") == 26','auth.get("assembly_fence") == 29'],
      ["compiler_policy_transition.py",'auth.get("transport_fence") == 28','auth.get("transport_fence") == 31'],
      ["cache_metadata_preflight.py",old.cache_key,TARGET.cache_key],
      ["workflow.yml.in",old.cache_key,TARGET.cache_key]
    ];
    for(const [n,a,b]of fixed)need(s.before[n].split(a).length-1===1 && a!==b,"Known fixed edit preimage");
    need(Object.keys(methods(s.before["test_compiler_policy_transition.py"])).length===40,"Forty predecessor names");
    return {
      status:"INERT_PREPARATION_ONLY",predecessor:SOURCE,binding:BINDING,target:TARGET,expected_source_counts:COUNTS,
      required_fences:{assembly:29,transport:31},fixed_edit_preimages:fixed.map(([path,remove,insert])=>({path,remove,insert})),
      changed_controls:["compiler_policy_transition.py","compilation_progress.py","cache_metadata_preflight.py","workflow.yml.in","test_compiler_policy_transition.py"],
      unchanged_controls:s.names.filter(n=>!["compiler_policy_transition.py","compilation_progress.py","cache_metadata_preflight.py","workflow.yml.in","test_compiler_policy_transition.py"].includes(n)),
      changed_fixture_methods:["test_missing_root_authorization_stops_before_native_or_file_read","test_progress_contract_preserves_complete_fresh_replay_and_exact_donor","test_progress_relation_rejects_changed_source_runtime_or_unchanged_control"],
      missing_input_roles:Object.keys(FILES),required_original_member_paths:Object.values(FILES).filter(x=>x!==null),
      additional_required_evidence:["Whole actual DATA ancestry/ref/custody decision","Genuine Root DATA adoption and independent DATA review","Exact current failed donor marker bytes/SHA from its original cache-save-guard","Exact inventory count from complete observed archive; reported58 is not selected"],
      later_runtime_requirements:["Fresh exact-key/ref cache metadata (one bounded GET)","Exact restored marker and full regular cache census","Retire only authenticated marker/runtime binding/optional replay ledger","All current40 Python fixtures","All7492 fresh official replays; accepted_unchanged0; five fresh audits"],
      donor_eligibility:null,actual_cache_availability:null,actual_member_count:null,actual_marker:null,generated_controls:null,actual_binding:null,actual_source_review:null,actual_authority:null,actual_controller:null,actual_native:null
    };
  }
  function bind(input){
    need(input && typeof input==="object","Binding inputs missing");
    const s=source(input.predecessor_source_utf8);
    const old=authenticate(input.current_binding_utf8,BINDING);
    const oldDonor=parse(s.rows["donor.json"].complete_utf8);
    const template=parse(s.rows["binding-template.json"].complete_utf8);
    need(eq({commit:old.candidate_commit,tree:old.candidate_tree},TARGET.candidate),"Frozen candidate changed");
    need(eq(old.source.counts,COUNTS),"Complete fixed source counts changed");
    const fingerprint=H.pin(canonical(old.source)).sha256;
    const expectedPrior=clone(template.compiler_policy_execution);
    expectedPrior.source_state_sha256=fingerprint;
    need(eq(old.compiler_policy_execution,expectedPrior),"Exact accepted prior progress execution differs");
    const oldControls=Object.fromEntries(s.doc.selection.controls.map(x=>[x.path,{bytes:x.bytes,sha256:x.sha256}]));
    need(eq(old.control_files,oldControls),"741f control files differ from accepted SOURCE");
    need(eq(old.runtime_contract,template.runtime_contract) && old.cache_epoch===template.cache_epoch,"Fixed runtime/cache policy differs");

    const selection=authenticate(input.selection.complete_utf8,input.selection.identity);
    need(selection.schema==="p196.next-progress-donor-data-selection.v1" && selection.status==="EXACT_DATA_SELECTION_ONLY","Explicit DATA-only selector required");
    need(eq(selection.target,TARGET) && /^[a-f0-9]{40}$/.test(selection.original_data_commit),"Exact fixed donor/DATA selection");
    for(const key of ["root_data_adoption","independent_data_review"]){
      need(input[key] && eq(input[key].identity,selection[key]),"Selected genuine DATA evidence missing: "+key);
      authenticate(input[key].complete_utf8,input[key].identity);
    }
    need(eq(Object.keys(input.donor_records).sort(),Object.keys(FILES).filter(n=>n!=="final-binding.json").sort()),"Exact nine selected donor records");
    need(eq(Object.keys(selection.files).sort(),Object.keys(FILES).sort()),"Exact ten donor file pins");
    need(eq(selection.files["final-binding.json"],BINDING),"Whole741f donor binding pin");
    const values={"final-binding.json":old}, pins={"final-binding.json":BINDING};
    for(const [name,r]of Object.entries(input.donor_records)){
      need(eq(r.identity,selection.files[name]),"Selected original identity "+name);
      values[name]=authenticate(r.complete_utf8,r.identity);pins[name]=pinOnly(r.identity);
    }
    const inventory=values["member-inventory.json"], members=inventory.members;
    need(inventory.status==="COMPLETE_ORIGINAL_ZIP_AND_ALL_OBSERVED_MEMBERS_DATA_ONLY" &&
      Array.isArray(members) && Number.isSafeInteger(inventory.regular_members) &&
      members.length===inventory.regular_members && members.length>=8 && members.length<=128,"Complete bounded observed member domain");
    const byPath=Object.create(null);
    for(const m of members){
      need(m && typeof m.path==="string" && !m.path.startsWith("/") && !m.path.split("/").some(x=>x===".."||x===""||x===".") && !Object.hasOwn(byPath,m.path),"Unique safe archive member");
      need(m.member_read_status==="COMPLETE_SIZE_CRC_HASH_READBACK","Every member complete custody");
      validPin(m.complete_body);byPath[m.path]=m;
    }
    for(const [name,path]of Object.entries(FILES))if(path!==null)need(byPath[path] && eq(pinOnly(byPath[path].complete_body),pins[name]),"Complete original member join "+name);
    const before=values["source-before.json"], runtime=values["runtime-preparation.json"];
    const sourceSummary=Object.fromEntries(Object.entries(old.source).filter(([k])=>!["tracked_inventory","native_inputs","mathematical_inputs","source_modules_sha256"].includes(k)));
    need(before.status==="ready-for-full-verification" && eq(before.source,sourceSummary) && eq(before.runtime,oldDonor.runtime_key),"Exact source/runtime key");
    need(eq(before.runtime_receipt,{bytes:pins["runtime-preparation.json"].bytes,sha256:pins["runtime-preparation.json"].sha256}),"Runtime receipt identity");
    const provider=before.provider_context;
    need(provider && provider.GITHUB_SHA===TARGET.controller_commit && provider.GITHUB_RUN_ID===TARGET.run_id &&
      provider.GITHUB_RUN_ATTEMPT==="1" && provider.GITHUB_REPOSITORY==="taco-jpg/p196-algorithm" &&
      provider.GITHUB_JOB==="native" && provider.P196_CANDIDATE_COMMIT===TARGET.candidate.commit &&
      provider.P196_CANDIDATE_TREE===TARGET.candidate.tree,"Exact failed provider");
    const phase=values["canonical-verification.json"], saved=values["cache-save-phase.json"];
    need(eq(phase.run,provider) && eq(saved.run,provider) && phase.status==="timed-out" &&
      phase.returncode===-9 && phase.runner_exit_code===124 && phase.timeout_seconds===18480 &&
      phase.interruption_signal===null && saved.status==="passed" && saved.returncode===0 &&
      saved.runner_exit_code===0 && saved.interruption_signal===null,"Preserved exact timeout and save boundary");
    const report=values["final-verification.json"];
    need(report.status==="incomplete" && report.mode==="full" && report.source_commit===TARGET.candidate.commit &&
      eq(report.source_modules_sha256,old.source.source_modules_sha256) && eq(Object.keys(report.phases||{}),["rules"]) &&
      report.phases.rules.status==="passed","Original report must remain incomplete/rules-only");
    const guard=values["cache-save-guard.json"], marker=guard.marker;
    need(marker && Number.isSafeInteger(marker.bytes) && marker.bytes>0 && marker.bytes<=16*1024*1024 &&
      /^[a-f0-9]{64}$/.test(marker.sha256) && eq(Object.keys(marker).sort(),["bytes","sha256"]),"Original full marker identity");
    need(guard.status==="source-bound-progress-preserved" && guard.native_acceptance==="not-asserted" &&
      values["job-outcomes.json"].steps.cache_save.outcome==="success" &&
      values["job-outcomes.json"].steps.canonical_gate.outcome==="failure","Original failure/save outcomes");
    need(runtime.status==="tools-prepared" && eq(runtime.compiler_policy,old.runtime_contract.compiler_policy) &&
      runtime.replay_cache.action==="fresh-ledger-required" && runtime.replay_cache.previous_binding_matches===false &&
      runtime.compiler_policy_transition.inherited_replay_acceptance===false,"Original fresh replay boundary");
    const donor=clone(oldDonor);
    for(const k of ["candidate","controller_commit","run_id","attempt","job_id","ref","cache_key"])donor[k]=clone(TARGET[k]);
    donor.marker=clone(marker);donor.original_data_commit=selection.original_data_commit;
    donor.files=Object.fromEntries(Object.entries(FILES).map(([n,p])=>[n,{identity:pins[n],original_member:p}]));
    donor.source_counts=clone(COUNTS);
    need(donor.native_acceptance===false && donor.completed_build_count===null && donor.cache_availability===null,"No inferred native/cache success");

    const e=makeEdits(s.before);
    for(const q of inspect(input.predecessor_source_utf8).fixed_edit_preimages)e.edit(q.path,q.remove,q.insert,"fixed-current-"+q.path+"-"+q.remove.slice(-2));
    const policyPin=H.pin(e.current["compiler_policy_transition.py"]), gatePin=H.pin(s.before["final_full_gate.py"]);
    const progressName="compilation_progress.py";
    function lineReplace(prefix,newLine,label){const lines=e.current[progressName].split("\n").filter(x=>x.startsWith(prefix));need(lines.length===1,"Constant "+prefix);e.edit(progressName,lines[0],newLine,label);}
    lineReplace("DONOR = ","DONOR = "+py(donor)+"\nDONOR_BOUND_EXECUTION = "+py(old.compiler_policy_execution),"exact-observed-donor-and-prior-execution");
    lineReplace("POLICY_FENCE_TRANSITION = ","POLICY_FENCE_TRANSITION = "+py({before:oldControls["compiler_policy_transition.py"],after:{bytes:policyPin.bytes,sha256:policyPin.sha256}}),"current-policy-pair");
    lineReplace("GATE_MODE_TRANSITION = ","GATE_MODE_TRANSITION = "+py({before:{bytes:gatePin.bytes,sha256:gatePin.sha256},after:{bytes:gatePin.bytes,sha256:gatePin.sha256}}),"literal-current-gate-both-sides");
    e.edit(progressName,"assembly26/transport28","assembly29/transport31","current-policy-label");
    e.edit(progressName,'require(execution == policy_execution_contract(old_source, FRESH_MODE),\n            "Donor was not the exact separately bound fresh-project-cache attempt")','require(execution == DONOR_BOUND_EXECUTION,\n            "Donor was not the exact separately bound same-policy progress attempt")',"strict-complete-prior-progress-execution");
    if (members.length !== 50) e.edit(progressName,'len(members) == inventory.get("regular_members") == 50','len(members) == inventory.get("regular_members") == '+members.length,"actual-member-count");

    const test="test_compiler_policy_transition.py";
    e.edit(test,'(27, 28), (27, 29)):', '(27, 28), (27, 29), (28, 30), (29, 30), (29, 31), (29, 32), (30, 31)):',"current-fence-boundaries");
    e.edit(test,"if fence == 26 and transport_fence == 28:","if fence == 29 and transport_fence == 31:","current-positive-fences");
    const oldExecution='compiler_policy_execution=guard.execution_contract(original["source"], guard.MODE),';
    const newExecutionLine='compiler_policy_execution=copy.deepcopy(progress.DONOR_BOUND_EXECUTION),';
    let occurrences=e.current[test].split(oldExecution).length-1;need(occurrences===2,"Two exact synthetic donor sites");
    for(const context of ['native_command=["synthetic full verifier; never executed"],','native_command=["synthetic unchanged full command"],']){
      const oldBlock=context+'\n            cache_epoch=guard.CACHE_EPOCH,\n            '+oldExecution;
      const newBlock=context+'\n            cache_epoch=guard.CACHE_EPOCH,\n            '+newExecutionLine;
      e.edit(test,oldBlock,newBlock,"synthetic-exact-prior-progress-"+context.slice(17,23));
    }
    const expectedLines='        expected_donor_execution = copy.deepcopy(original["compiler_policy_execution"])\n        expected_donor_execution["source_state_sha256"] = guard.fingerprint(original["source"])\n        expected_donor_execution["fresh_official_replays_required"] = original["source"]["counts"]["active_modules"]\n        original["compiler_policy_execution"] = copy.deepcopy(expected_donor_execution)\n';
    e.edit(test,'        for name, transition in (("compiler_policy_transition.py", progress.POLICY_FENCE_TRANSITION),\n                                 ("final_full_gate.py", progress.GATE_MODE_TRANSITION)):\n            original["control_files"][name] = copy.deepcopy(transition["before"])',
      expectedLines+'        for name, transition in (("compiler_policy_transition.py", progress.POLICY_FENCE_TRANSITION),\n                                 ("final_full_gate.py", progress.GATE_MODE_TRANSITION)):\n            original["control_files"][name] = copy.deepcopy(transition["before"])',"owned-reader-execution-context");
    e.edit(test,'        policy_name = "compiler_policy_transition.py"\n        original["control_files"]',expectedLines+'        policy_name = "compiler_policy_transition.py"\n        original["control_files"]',"owned-relation-execution-context");
    e.edit(test,'                 mock.patch.object(progress, "DONOR", expected), \\\n                 mock.patch.object(progress, "read_file", side_effect=read_owned), \\','                 mock.patch.object(progress, "DONOR", expected), \\\n                 mock.patch.object(progress, "DONOR_BOUND_EXECUTION", expected_donor_execution), \\\n                 mock.patch.object(progress, "read_file", side_effect=read_owned), \\',"owned-reader-expected-execution");
    if (members.length !== 50) e.edit(test,'for i in range(50 - len(members)))','for i in range('+members.length+' - len(members)))',"owned-observed-member-domain");
    if (members.length !== 50) e.edit(test,'"regular_members": 49 if mutation == "member-count" else 50','"regular_members": '+(members.length-1)+' if mutation == "member-count" else '+members.length,"owned-member-count-negative");
    e.edit(test,'}, allowed | {policy_name, gate_name})','}, allowed | {policy_name})',"gate-now-literal-not-changed");
    e.edit(test,'        with mock.patch.object(progress, "DONOR", config), mock.patch.object(guard, "VERIFIER_SHA256", verifier):\n            progress.require_donor_relation',
      '        with mock.patch.object(progress, "DONOR", config), \\\n             mock.patch.object(progress, "DONOR_BOUND_EXECUTION", expected_donor_execution), \\\n             mock.patch.object(guard, "VERIFIER_SHA256", verifier):\n            progress.require_donor_relation',"owned-relation-expected-execution");
    e.edit(test,'changed_donor["compiler_policy_execution"]["mode"] = guard.PROGRESS_MODE','changed_donor["compiler_policy_execution"]["mode"] = guard.MODE',"fresh-donor-now-rejected");
    e.edit(test,'changed_donor["compiler_policy_execution"]["cache_restore_allowed"] = True','changed_donor["compiler_policy_execution"]["cache_restore_allowed"] = False',"restore-field-negative-now-false");
    const historicGate={bytes:31662,sha256:"52aafc34880c7de13328ab7652e4d4cf00819df13aebba36a8da9ed63945cc17"};
    e.edit(test,'                        changed["control_files"][gate_name], changed_donor["control_files"][gate_name] = (\n                            copy.deepcopy(original["control_files"][gate_name]),\n                            copy.deepcopy(current["control_files"][gate_name]))',
      '                        changed["control_files"][gate_name], changed_donor["control_files"][gate_name] = (\n                            '+py(historicGate)+',\n                            copy.deepcopy(current["control_files"][gate_name]))',"historical-gate-reversal-stays-invalid");
    e.edit(test,'changed["control_files"][gate_name] = copy.deepcopy(original["control_files"][gate_name])','changed["control_files"][gate_name] = '+py(historicGate),"historical-gate-current-stays-invalid");
    e.edit(test,'changed_donor["control_files"][gate_name] = copy.deepcopy(current["control_files"][gate_name])','changed_donor["control_files"][gate_name] = '+py(historicGate),"historical-gate-donor-stays-invalid");
    e.edit(test,'"donor-progress", "donor-replay", "donor-count", "donor-accepted",','"donor-progress", "donor-replay", "donor-count", "donor-accepted",\n                          "donor-source-fingerprint", "donor-ancestor", "donor-extra-field",',"complete-prior-execution-negatives");
    e.edit(test,'                    elif kind == "gate-current-bytes":',
      '                    elif kind == "donor-source-fingerprint":\n                        changed_donor["compiler_policy_execution"]["source_state_sha256"] = "0" * 64\n                    elif kind == "donor-ancestor":\n                        changed_donor["compiler_policy_execution"]["donor"]["controller_commit"] = "0" * 40\n                    elif kind == "donor-extra-field":\n                        changed_donor["compiler_policy_execution"]["unbound"] = True\n                    elif kind == "gate-current-bytes":',"complete-execution-rejection-cases");

    const built=e.done(), a=methods(s.before[test]),b=methods(built.current[test]);
    need(eq(Object.keys(a),Object.keys(b)) && Object.keys(b).length===40,"Forty method names unchanged");
    const changedMethods=Object.keys(a).filter(n=>a[n]!==b[n]);
    need(eq(changedMethods.sort(),inspect(input.predecessor_source_utf8).changed_fixture_methods.sort()),"Only three fixture methods changed");
    const changedControls=s.names.filter(n=>built.current[n]!==s.before[n]);
    need(eq(changedControls.sort(),inspect(input.predecessor_source_utf8).changed_controls.sort()),"Only five executable controls changed");
    const controls=s.names.map(n=>record("controls/"+n,built.current[n]));
    const manifest=clone(parse(s.rows["source-manifest.json"].complete_utf8));
    manifest.files=s.doc.selection.controls.map(x=>({...x,...H.pin(built.current[x.path])}));
    manifest.input_data_files=manifest.input_data_files.map(x=>x.path.startsWith("inputs/compilation-progress/")?
      {...x,...pins[x.path.slice("inputs/compilation-progress/".length)]}:x);
    manifest.progress_donor=clone(donor);manifest.required_assembly_fence=29;manifest.required_transport_fence=31;
    manifest.donor_DATA_review={root:selection.root_data_adoption,independent:selection.independent_data_review};
    manifest.predecessor=SOURCE;
    manifest.historical_authoring_execution=clone(manifest.authoring_execution);
    manifest.authoring_execution={AST:null,syntax:null,python:null,tests:null,receipt:null,cache:false,native:false,originals:false,ref_mutation:false,scope:"Current changed source is unexecuted; historical author results remain separately retained."};
    manifest.scope="Fixed second failed progress donor; complete same source/runtime; five bounded executable changes; forty actual tests pending";
    manifest.source_review=null;manifest.actual_tests=null;manifest.actual_syntax=null;manifest.actual_synthetic_test_count=null;
    manifest.actual_authority=null;manifest.activation=null;manifest.actual_native=null;manifest.reference_mutation=false;
    const correspondence={schema:"p196.next-progress-producer.whole-correspondence.v1",predecessor:SOURCE,pairs:built.pairs};
    const newExecution=clone(old.compiler_policy_execution);newExecution.donor=donor;
    const newBinding={...old,control_files:Object.fromEntries(manifest.files.map(x=>[x.path,{bytes:x.bytes,sha256:x.sha256}])),compiler_policy_execution:newExecution};
    need(eq(Object.keys(old).filter(k=>!eq(old[k],newBinding[k])).sort(),["compiler_policy_execution","control_files"]),"Only two binding fields change");
    need(eq(old.source,newBinding.source)&&eq(old.runtime_contract,newBinding.runtime_contract)&&eq(old.native_command,newBinding.native_command)&&old.cache_epoch===newBinding.cache_epoch,"Full source/runtime/command/epoch literal");
    return {
      status:"GENERATED_SOURCE_COMPONENT_REQUIRES_COMPLETE_METADATA_PROPAGATION_AND_INDEPENDENT_ROOT_REVIEW",
      predecessor:SOURCE,donor_binding:BINDING,input_selection:input.selection.identity,
      data_evidence:{root:selection.root_data_adoption,independent:selection.independent_data_review},
      controls,donor:record("donor.json",canonical(donor)+"\n"),
      manifest:record("source-manifest.json",canonical(manifest)+"\n"),
      correspondence:record("correspondence.json",canonical(correspondence)+"\n"),
      exact_binding_derivation:{helper:s.rows["author/derive_binding.py"].identity,changed_fields:["control_files","compiler_policy_execution"],new_binding_identity:H.pin(canonical(newBinding)+"\n"),source_equal:true,runtime_equal:true,native_command_equal:true,cache_epoch_equal:true,whole_output_not_duplicated_here:true},
      changed_controls:changedControls,unchanged_controls:s.names.filter(n=>!changedControls.includes(n)),
      fixture_methods:40,changed_fixture_methods:changedMethods,unchanged_fixture_methods:37,
      required_transitive_propagation:["contract.json","role-interface.json","binding-template.json","authority-template.json","recipe.json","packet/index","consumer/exporter and Final11 exact donor bindings as separate reviewed scopes"],
      actual_source_review:null,actual_Python:null,actual_cache_availability:null,actual_restored_marker:null,actual_restored_census:null,actual_authority:null,actual_controller:null,actual_run:null,actual_native:null
    };
  }
  return {inspect,bind};
};
