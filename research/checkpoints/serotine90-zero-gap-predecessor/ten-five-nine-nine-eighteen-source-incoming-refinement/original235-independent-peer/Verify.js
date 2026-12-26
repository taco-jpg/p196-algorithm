"use strict";

function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}



function peerAudit(input) {
  const data=input.author_input, files=data.inverse.files, pins=data.selected_pins;
  const contract=input.contract, index=input.author_index;
  const checks=[];
  const check=(name,ok,detail=null)=>{if(!ok)throw new Error("FAIL: "+name);checks.push({name,status:"PASS",detail});};
  const sorted=o=>Array.isArray(o)?o.map(sorted):o&&typeof o==="object"?Object.fromEntries(Object.keys(o).sort().map(k=>[k,sorted(o[k])])):o;
  const eq=(a,b)=>JSON.stringify(sorted(a))===JSON.stringify(sorted(b));
  const count=(s,x)=>s.split(x).length-1;
  const body=n=>files[n].after, previous=n=>files[n].before;
  const functions=s=>{const marks=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out={};for(let i=0;i<marks.length;i++){let end=marks[i+1]?.index??s.length;const guard=s.indexOf("\nif __name__ ==",marks[i].index);if(guard>=0&&guard<end)end=guard+1;out[marks[i][1]]=s.slice(marks[i].index,end);}return out;};
  const constants=s=>{const marks=[...s.matchAll(/^([A-Z][A-Z_0-9]*)\s*=\s*/gm)],out={};for(let i=0;i<marks.length;i++)out[marks[i][1]]=JSON.parse(s.slice(marks[i].index+marks[i][0].length,marks[i+1]?.index??s.length));return out;};
  const journal=(before,after,stages)=>{let s=before;for(const stage of stages){if(gitBlob(s)!==stage.before_git_blob)throw Error("forward before "+stage.label);if(stage.positions.length!==stage.occurrences)throw Error("occurrences");for(const p of [...stage.positions].reverse()){if(s.slice(p,p+stage.old_text.length)!==stage.old_text)throw Error("old slice");s=s.slice(0,p)+stage.new_text+s.slice(p+stage.old_text.length);}if(gitBlob(s)!==stage.after_git_blob)throw Error("forward after");}if(s!==after)throw Error("forward result");for(const stage of [...stages].reverse()){if(gitBlob(s)!==stage.after_git_blob)throw Error("inverse before");const delta=stage.new_text.length-stage.old_text.length;for(const p of stage.positions.map((p,i)=>p+i*delta).reverse()){if(s.slice(p,p+stage.new_text.length)!==stage.new_text)throw Error("new slice");s=s.slice(0,p)+stage.old_text+s.slice(p+stage.new_text.length);}if(gitBlob(s)!==stage.before_git_blob)throw Error("inverse after");}if(s!==before)throw Error("inverse result");return true;};
  const spec=JSON.parse(body("compiled223-admission-spec.json")), priorSpec=JSON.parse(previous("compiled223-admission-spec.json"));
  const manifest=JSON.parse(body("candidate-inputs.json")), priorManifest=JSON.parse(previous("candidate-inputs.json"));
  const current=constants(body("target_constants.py")), prior=constants(previous("target_constants.py"));
  const admission=functions(body("admit_compiled223.py")), oldAdmission=functions(previous("admit_compiled223.py"));
  const core=functions(body("restore_inputs.py")), oldCore=functions(previous("restore_inputs.py"));
  const runner=functions(body("resume_compiled223.py")), workflow=body("workflow.yml");
  const report=JSON.parse(data.original235_report_raw), collection=JSON.parse(data.original235_collector_raw);
  check("exact selected twelve files",Object.keys(files).length===12&&eq(Object.keys(files).sort(),Object.keys(pins).sort()));
  let stageCount=0,positionCount=0;
  for(const [name,file] of Object.entries(files)){
    check("complete independent inverse "+name,gitBlob(file.before)===data.baseline_index.runtime_files[name].git_blob&&gitBlob(file.after)===pins[name]&&journal(file.before,file.after,file.stages));
    stageCount+=file.stages.length;positionCount+=file.stages.reduce((n,s)=>n+s.positions.length,0);
  }
  check("independent journal totals",stageCount===110&&positionCount===165,{files:12,stages:stageCount,positions:positionCount});


  const originalFields=["original231","original223","original218","original215","original211","original208","reader_authority"];
  check("seven historical authority descriptors unchanged",originalFields.every(k=>eq(spec[k],priorSpec[k])));
  check("exact archived235 authority",spec.historical223_admission.git_blob===files["admit_compiled223.py"].before_git_blob&&spec.historical223_admission.spec_git_blob===files["compiled223-admission-spec.json"].before_git_blob&&eq(spec.historical235_carrier,priorSpec.future_carrier));
  const changedCore=Object.keys(oldCore).filter(k=>core[k]!==oldCore[k]);
  check("only three CORE function bodies changed",eq(changedCore.sort(),["expected_manifest","main","require_application_target_pins"]),{total:Object.keys(oldCore).length,unchanged:Object.keys(oldCore).length-changedCore.length});
  check("eight inherited admission bodies unchanged",["require","git_blob","_valid_pin","_load_exact","load_reader_authority","_read_bound_directory","report_projection","check_current_restore"].every(k=>admission[k]===oldAdmission[k]));
  const expectedConstants=JSON.parse(JSON.stringify(prior));for(const repair of spec.source_repairs)expectedConstants.APPLICATION_BLOBS[repair.module]=repair.current_source;
  check("only two current Lean identities changed",spec.source_repairs.length===2&&eq(current,expectedConstants));
  check("selected repairs are the independently reviewed bodies",eq(spec.source_repairs.map(x=>x.current_source).sort(),["b5d408f8a0363e0c9214bf73bd27c507666208b2","d9d1b930c997cff1b16d0fdfd2bed1e2713266f6"].sort()));
  const exactHeaders=current.APPLICATION_PUBLIC_TYPES;
  const arities=[13,10,10,12,9,9,23,10,10,6,11,23,10,10,8,23,10,10,5,5,8,23,10,10,23,0,0,10,10];
  check("full18 target and29 endpoint contract",current.APPLICATION_MODULES.length===18&&current.APPLICATION_AUDITS.length===29&&eq(current.APPLICATION_AUDITS.map(x=>current.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[x]),arities)&&arities.reduce((n,x)=>n+x,0)===321);
  let fullExamples=0;
  for(const module of current.APPLICATION_MODULES){
    const raw=data.source_bodies[module],audit=data.audit_bodies[module],row=current.APPLICATION_IMPORTED_AUDIT_INPUTS.find(x=>x.module===module);
    if(gitBlob(raw.body)!==current.APPLICATION_BLOBS[module]||gitBlob(audit.body)!==row.git_blob)throw Error("source/audit identity "+module);
    if(!eq(raw.body.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim()),current.APPLICATION_IMPORTS[module]))throw Error("imports "+module);
    for(const endpoint of row.endpoints){
      const header=exactHeaders[endpoint],example=header.replace(/^theorem\s+\S+/,"example");
      if(!header||count(raw.body,header+" := by")!==1||count(audit.body,example+" := by")!==1)throw Error("complete header boundary "+endpoint);
      fullExamples++;
    }
  }
  check("all full source and imported headers are exact once",fullExamples===29,{source_files:18,audit_files:18,examples:fullExamples,args:321});
  check("reuse closure never imports a repaired or incomplete fresh module",spec.selected_modules.length===11&&spec.selected_modules.every(m=>current.APPLICATION_IMPORTS[m].every(dep=>!current.APPLICATION_MODULES.includes(dep)||spec.selected_modules.includes(dep)))&&spec.source_repairs.every(r=>!spec.selected_modules.includes(r.module)));
  const allProducts=data.inventory.target_rows.flatMap(x=>x.products),complete=data.inventory.target_rows.filter(x=>x.complete).flatMap(x=>x.products);
  check("complete original product partition",allProducts.length===126&&new Set(allProducts).size===126&&eq(allProducts.slice().sort(),[...complete,...spec.rejected_partial_product_paths,...spec.missing_original_products].sort()));
  check("77 exact products selected and two partial outputs excluded",complete.length===77&&eq(complete,spec.selected_product_paths)&&spec.rejected_partial_product_paths.length===2&&spec.rejected_partial_product_paths.every(p=>p.endsWith(".ilean")&&!complete.includes(p)));
  check("whole saved collector missing set",collection.copied_files===21867&&collection.missing.length===50&&collection.missing.filter(p=>p.startsWith("lean/")).length===47&&eq(collection.custody_errors,[])&&eq(spec.original235.expected_missing,collection.missing));
  check("raw report preserved as failed pre-replay evidence",gitBlob(data.original235_report_raw)==="841c923d338c3d4d2ec32c1e566534baf0928a3c"&&utf8(data.original235_report_raw).length===833875&&report.status==="failed"&&report.phases.rules.status==="passed"&&report.phases.build.status==="failed"&&report.phases.build.returncode===1&&eq(Object.keys(report.phases).sort(),["build","rules"]));
  check("all six raw original receipt identities are literal",eq(spec.original235.raw_receipt_pins,JSON.parse(data.original235_receipt_pins_raw).pins)&&Object.keys(spec.original235.raw_receipt_pins).length===6);
  check("all fourteen original current source bindings are independently present",data.actual235_runtime_bindings.length===14&&data.actual235_runtime_bindings.every(r=>gitBlob(data.actual235_runtime_bodies[r.name])===r.pin&&spec.original235_fixed_files[r.path]===r.pin));
  check("unknown product records and keys remain null",Object.values(spec.report_review.selected_product_records).every(x=>x===null)&&Object.values(spec.report_review.original_pending_module_keys).every(x=>x===null));


  check("one live authorization context for prepare restore admit",count(runner.main,"load_context(")===1&&runner.main.includes("verified_context=context")&&core.main.includes('verified_context["current"].main is main')&&core.main.includes('compiled235-carrier-donor'));
  check("fresh context in every after/checker validation",runner.validate_resume.includes("context = load_context(")&&runner.validate_resume.includes("after_native=after")&&runner.main.includes('after_native=mode == "after"')&&body("check.py").includes("after=True"));
  check("historical336 receipt cannot establish current392 preservation",admission.validate_original235_prefix.includes('"status": "EXACT336_FINGERPRINTS_BEFORE_NATIVE"')&&admission.validate_original235_prefix.includes('"historical_after336_stats_claimed": False')&&admission.snapshot_preservation.includes('"status": "EXACT392_FINGERPRINTS_BEFORE_NATIVE"')&&admission.snapshot_preservation.includes('"historical_original235_after336_claimed": False'));
  check("before phase demands exact original ledger bytes",admission.check_current_restore.includes("if not after_native:")&&admission.check_current_restore.includes('ledger_raw == validated["ledger_raw"]'));
  check("after phase derives eighteen current object and trace keys",admission.check_current_restore.includes("len(new_keys) == 18")&&admission.check_current_restore.includes('current_ledger == {**validated["ledger"], **new_keys}')&&admission.check_current_restore.includes('for module in SPEC["modules"]')&&admission.check_current_restore.includes('validated["receipt"]["original_pending_module_keys"].items()'));
  check("remaining49 products absent before any build",admission.snapshot_preservation.includes("len(remaining) == 49")&&admission.snapshot_preservation.includes('not old.safe_path(root, name).exists()')&&admission.snapshot_preservation.includes('not old.safe_path(root, name).is_symlink()'));
  check("current392 exact product bytes and full stats protected",admission.snapshot_preservation.includes('len(pending) == 77')&&admission.validate_preservation.includes("len(accepted) == 315 and len(pending) == 77")&&admission.validate_preservation.includes('old.installed_file_fingerprint(root, name) == fingerprint'));
  check("all18 FIRST and29 source audits required",admission.validate_canonical_completion.includes('replay["module_count"] == replay["requested_replay_count"] == 18')&&admission.validate_canonical_completion.includes('report["phases"]["axioms"]["endpoint_entries_checked"] == 29'));
  check("reused products never gain acceptance from compile evidence alone",admission.validate_original235.includes('all(module not in parent["ledger"] for module in SPEC["modules"])')&&admission.validate_canonical_completion.includes('ALL49_ABSENT_BEFORE_SUCCESSFUL_CANONICAL_BUILD_AND_PRESENT_AFTER'));
  check("full public source and imported source coupling retained",admission.check_current_restore.includes('raw == current.regular_bytes(root, row["source_checkpoint_path"])')&&admission.check_current_restore.includes('current.require_application_audit_contract(current_manifest, module, raw)')&&admission.check_current_restore.includes('current_manifest["imported_audit_inputs"]'));
  check("selected runner three authority pins exact",Object.entries({"restore_inputs.py":pins["restore_inputs.py"],"admit_compiled223.py":pins["admit_compiled223.py"],"target_constants.py":pins["target_constants.py"]}).every(([name,pin])=>body("resume_compiled223.py").includes(JSON.stringify(name)+": "+JSON.stringify(pin))));
  check("initial peer defects are absent from all selected files",Object.values(files).every(f=>!/3fb33afcb1284ce86392a11|original778|original775|original771/.test(f.after)));
  check("bounded correction is fully reversible",journal(data.runner_correction.before,data.runner_correction.after,data.runner_correction.stages)&&data.runner_correction.after===body("resume_compiled223.py")&&data.runner_correction.stages.length===4&&data.runner_correction.stages.reduce((n,s)=>n+s.positions.length,0)===10);
  const expectedManifest=JSON.parse(JSON.stringify(priorManifest));for(const row of expectedManifest.targets)row.source_git_blob=current.APPLICATION_BLOBS[row.module];expectedManifest.authority_helper_blobs[spec.packet+"/target_constants.py"]=pins["target_constants.py"];expectedManifest.restorer_source_git_blob=pins["restore_inputs.py"];expectedManifest.source_peer_indexes.push(data.original_source_peers.full_return,data.original_source_peers.raw_return);
  check("all39 complete manifest fields and ordered lists exact",Object.keys(manifest).length===39&&eq(manifest,expectedManifest)&&manifest.base_commit===null);
  check("resource and historical authority order preserved",eq(manifest.resource_limits,priorManifest.resource_limits)&&eq(manifest.ownership_files,priorManifest.ownership_files)&&eq(manifest.provenance_only_modules,priorManifest.provenance_only_modules)&&eq(manifest.retained_not_imported_modules,priorManifest.retained_not_imported_modules));
  check("unchanged registry and imported runner bytes",body("registry.json")===previous("registry.json")&&body("run_imported_audits.py")===previous("run_imported_audits.py"));


  const sparse=s=>s.split("          sparse-checkout: |\n")[1].split("      - name:")[0];
  check("all23 sparse patterns remain byte-exact",sparse(workflow)===sparse(previous("workflow.yml"))&&sparse(workflow).trim().split("\n").length===23);
  check("one original235 acquisition only",count(workflow,"uses: actions/download-artifact@v4")===1&&workflow.includes("(17906271179,51931218188,160560451804,1)"));
  check("same canonical command and serial resource limits",count(workflow,"tools/verify.py --changed")===1&&workflow.includes("timeout 1800 python3 -B tools/verify.py")&&workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes('KERNEL_REPLAY_JOBS: "1"')&&workflow.includes("timeout-minutes: 60")&&count(workflow,"ulimit -v 8388608")===count(previous("workflow.yml"),"ulimit -v 8388608")&&workflow.includes("cancel-in-progress: false"));
  check("same one live restore and imported audit invocation",count(workflow,"prepare_restore_admit")===1&&count(workflow,"run_imported_audits.py\n")===1&&workflow.includes("timeout 300 python3 -B")&&workflow.includes("timeout 900 python3 -B"));
  check("entire original235 retained once with nested histories",body("collect_evidence.py").includes('carrier_prefix = "original/compiled235-carrier/"')&&body("collect_evidence.py").includes('copy(t.safe_path(carrier_directory, name), carrier_prefix + name, link_original=True)')&&body("collect_evidence.py").includes('"original231": carrier_prefix + carrier_spec["original231_view"]'));
  const rawMark="# Export current native authority";
  check("full raw current receipt transport unchanged",body("collect_evidence.py").slice(body("collect_evidence.py").indexOf(rawMark))===previous("collect_evidence.py").slice(previous("collect_evidence.py").indexOf(rawMark)));
  check("failure receipt retained without accepted-result promotion",body("collect_evidence.py").includes('failure_name = t.APPLICATION_RUNTIME + "-compiled-prefix-failure.json"')&&body("check.py").includes('resumed["preserved_before_native_products"] == 392')&&body("check.py").includes('resumed["current_final_products"] == 441'));
  check("contract/index bind all twelve selected files",Object.entries(pins).every(([name,pin])=>contract.selected_runtime_files[name].git_blob===pin&&index.runtime_files[name].git_blob===pin&&contract.selected_runtime_files[name].bytes===utf8(body(name)).length));
  check("contract exact current and historical scopes",eq(contract.admission.current_scope,spec.continuation_scope)&&eq(contract.admission.historical235_scope,spec.historical235_scope)&&contract.admission.accepted_scope.products===315&&contract.admission.accepted_scope.genuine_ledger_bytes===7514);
  check("contract 21-path activation explicit",contract.activation.canonical_additions.length===18&&contract.activation.registry_destination.git_blob===pins["registry.json"]&&contract.activation.workflow_destination.git_blob===pins["workflow.yml"]&&contract.activation.base_commit===null);
  check("contract all source additions bind selected map",contract.activation.canonical_additions.every(x=>current.APPLICATION_BLOBS[x.module]===x.git_blob&&x.path==="lean/"+x.module.replace(/\./g,"/")+".lean"));
  check("contract source checks and current archive boundary honest",contract.current_worktree.patterns===23&&contract.current_worktree.explicit_reviewed_paths===163&&contract.current_worktree.new_current_file_dependencies.length===0&&contract.custody.historical_after336_stats_claimed===false&&contract.custody.whole_original_copies===1);
  check("335 author check reproduction is exact",input.author_reproduction.byte_exact===true&&input.author_reproduction.git_blob==="e6e4221f140f4b76521809ac2a23cde65e820923"&&input.author_reproduction.check_count===335);
  check("no prohibited actions or current runtime success claimed",Object.values(contract.actions).every(x=>x===false)&&Object.values(index.actions).every(x=>x===false)&&manifest.base_commit===null&&index.base_commit===null&&contract.admission.raw_product_pins_before_required_intake===null);
  return {schema:"p196-original235-successor18-independent-cg-result-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,independent_inverse:{files:12,stages:stageCount,positions:positionCount},reviewed_scope:{modules:18,reused:11,pending_products:77,builds:7,first_replays:18,full_endpoints:29,args:321,accepted_products:315,before:392,final:441,historical_before:336},corrected_initial_defects:["Draft runner constants hash corrupted by broad 336-to-392 replacement.","Draft runner original218/215/211 receipt labels corrupted by broad original21-to-original77 replacement."],selected_runner:pins["resume_compiled223.py"],limitations:["Pure JavaScript source, metadata and exact inverse checks only.","No Python, Lean, controller, provider, archive, ref or native execution.","All77 raw pending product identities and replay keys remain required runtime inputs.","No original235 acceptance or historical after336 snapshot is claimed."]};
}
return peerAudit(input);
