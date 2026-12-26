function verifyCombined10599(input) {
"use strict";
const H=new Function(input.hash_source+"return {git,bytes};")();
const sha=new Function(input.sha256_source+"return sha256Text;")();
const ex=new Function("return ("+input.extract_function_source+")")();
const header=new Function("return ("+input.header_extractor_source+")")();
const args=new Function("return ("+input.argument_parser_source+")")();
const checks=[];
const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(name,ok,details){if(!ok)throw Error(name);checks.push({name,pass:true,...(details===undefined?{}:{details})});}
const f=input.files,c=input.constants,m=input.manifest,s=input.spec,p=input.carrier218;
const core=f["restore_inputs.py"].text,admission=f["admit_compiled215.py"].text,resume=f["resume_compiled215.py"].text;
const checker=f["check.py"].text,preflight=f["preflight.py"].text,collector=f["collect_evidence.py"].text,imported=f["run_imported_audits.py"].text,workflow=f["workflow.yml"].text;
check("standard SHA256 abc integrity vector",sha("abc")==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
check("standard empty Git blob vector",H.git("")==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
for(const [name,row]of Object.entries(f))check("selected file "+name,H.git(row.text)===row.pin);
for(const [name,row]of Object.entries(input.authority))check("immutable authority "+name,H.git(row.text)===row.pin);
let stages=0,occurrences=0;
for(const file of input.inverse.files){
 let body=file.baseline;
 check("full baseline "+file.name,H.git(body)===file.before_git_blob&&H.bytes(body).length===file.before_utf8_bytes);
 for(const st of file.stages){
  if(H.git(body)!==st.before_git_blob||st.positions.length!==st.occurrences)throw Error("entry "+st.label);
  for(const pos of [...st.positions].reverse()){if(body.slice(pos,pos+st.old.length)!==st.old)throw Error("position "+st.label);body=body.slice(0,pos)+st.new+body.slice(pos+st.old.length);}
  check("forward "+file.name+" / "+st.label,H.git(body)===st.after_git_blob);stages++;occurrences+=st.occurrences;
 }
 check("full selected "+file.name,body===file.selected&&body===f[file.name].text&&H.git(body)===file.after_git_blob);
 for(const st of [...file.stages].reverse()){
  const positions=st.positions.map((pos,i)=>pos+i*(st.new.length-st.old.length));
  for(const pos of positions.reverse()){if(body.slice(pos,pos+st.new.length)!==st.new)throw Error("inverse position "+file.name);body=body.slice(0,pos)+st.old+body.slice(pos+st.new.length);}
  check("inverse "+file.name+" / "+st.label,H.git(body)===st.before_git_blob);
 }
 check("complete inverse "+file.name,body===file.baseline);
}

check("twelve complete selected files",input.inverse.files.length===12&&Object.keys(f).length===12);
check("full inverse summary",stages===input.inverse.total_stages&&occurrences===input.inverse.total_positions);
const oldCore=input.inverse.files.find(x=>x.name==="restore_inputs.py").baseline;
const names=[...oldCore.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(x=>x[1]);
const unchanged=names.filter(n=>ex(core,n)===ex(oldCore,n));
check("twenty core functions with seventeen inherited bodies exact",names.length===20&&unchanged.length===17&&
 ["main","require_application_target_pins","expected_manifest"].every(n=>!unchanged.includes(n)));
check("nineteen admission functions", [...admission.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].length===19);
check("eight resume functions", [...resume.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].length===8);
const parsed={};
for(const block of f["target_constants.py"].text.split(/\n\n(?=APPLICATION_)/)){
 const z=block.match(/(?:^|\n)(APPLICATION_[A-Z_]+) = ([\s\S]*)$/);if(z)parsed[z[1]]=JSON.parse(z[2].trim());
}
check("literal constants independently parsed",eq(parsed,c));
const e=JSON.parse(JSON.stringify(input.baseline_manifest));
const map={
 targets:c.APPLICATION_MODULES.map(module=>({module,source_path:"lean/"+module.replace(/\./g,"/")+".lean",
 source_git_blob:c.APPLICATION_BLOBS[module],source_checkpoint_path:c.APPLICATION_PACKET+"/"+module.split(".").pop()+".lean.txt",
 imports:c.APPLICATION_IMPORTS[module],endpoints:c.APPLICATION_ENDPOINTS[module]})),
 registry_path:"lean/registry.d/"+c.APPLICATION_PROJECT+".json",registry_key:c.APPLICATION_PROJECT,
 workflow_path:c.APPLICATION_WORKFLOW,endpoints:c.APPLICATION_AUDITS,imported_audit_inputs:c.APPLICATION_IMPORTED_AUDIT_INPUTS,
 audit_explicit_argument_counts:c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,audit_public_types:c.APPLICATION_PUBLIC_TYPES,
 audit_result_types:c.APPLICATION_RESULT_TYPES,source_audit_declarations:c.APPLICATION_SOURCE_AUDITS,
 allowed_standard_imports:c.APPLICATION_STANDARD_IMPORTS,fresh_module_dependencies:c.APPLICATION_FRESH_DEPENDENCIES,
 expected_fresh_modules:10,expected_fresh_replays:10,expected_audited_endpoints:15,
 source_peer_indexes:input.source_peer_indexes,restorer_source_git_blob:f["restore_inputs.py"].pin
};
Object.assign(e,map);
const oldCurrentConstants=input.original215_packet+"/target_constants.py";
check("actual original six manifest helper exists",e.authority_helper_blobs[oldCurrentConstants]==="87005d099b76527cd6761045a9ef3cfc1ed6790e");
delete e.authority_helper_blobs[oldCurrentConstants];
e.authority_helper_blobs[c.APPLICATION_PACKET+"/target_constants.py"]=f["target_constants.py"].pin;
check("complete39-field NULL manifest independently reconstructed",Object.keys(m).length===39&&eq(m,e)&&m.base_commit===null);
check("stale nine-scope constants helper rejected",!eq(input.stale_manifest,e)&&
 input.stale_manifest.authority_helper_blobs[c.APPLICATION_PACKET+"/target_constants.py"]==="850ed20d4601b5cdd17fa02051000ce479196c1b");
check("old45/315/316/24 exact and actual imports3",m.expected_restored_project_modules===45&&m.expected_original_product_count===315&&
 m.expected_installed_file_count===316&&m.ownership_files.length===24&&m.expected_imported_project_modules===3);
check("literal inherited module and owner order",same(m.retained_not_imported_modules,input.baseline_manifest.retained_not_imported_modules)&&
 same(m.ownership_files,input.baseline_manifest.ownership_files));
check("eleven immutable historical helper pins unchanged",Object.entries(input.baseline_manifest.authority_helper_blobs).filter(([n])=>n!==oldCurrentConstants)
 .every(([n,pin])=>m.authority_helper_blobs[n]===pin)&&Object.keys(m.authority_helper_blobs).length===12);
check("logical208 ledger separate from actual218 transport",m.live_ledger_donor==="continuation202"&&m.donors.length===1&&
 m.donors[0].run_id===51898600920&&s.future_carrier.run_id===51910873293&&m.acquisition_carrier.run_id===51901881711);
const reg=JSON.parse(f["registry.json"].text),entry=reg[c.APPLICATION_PROJECT];
check("complete registry ownership and order",same(Object.keys(reg),[c.APPLICATION_PROJECT])&&same(entry.modules,c.APPLICATION_MODULES)&&
 same(entry.roots,c.APPLICATION_MODULES)&&same(entry.endpoints,c.APPLICATION_AUDITS)&&
 eq(entry.endpoint_modules,Object.fromEntries(c.APPLICATION_MODULES.flatMap(m=>c.APPLICATION_ENDPOINTS[m].map(e=>[e,m])))));
check("six original historical roots remain exact",s.original_modules.length===6&&
 eq(s.original_source_blobs,input.original215_source_blobs)&&s.historical_core.bound_manifest_git_blob==="e70fe07d2d4add67c7f3ac305f4b56f36de9ccea");
check("no current9 acceptance or source dependency",s.future_carrier.native_outcomes_required===false&&
 c.APPLICATION_IMPORTED_MODULES.length===3&&s.accepted_scope.modules===45);


const sourceChecks=[];
for(const module of c.APPLICATION_MODULES){
 const pin=c.APPLICATION_BLOBS[module],source=input.math[pin],row=c.APPLICATION_IMPORTED_AUDIT_INPUTS.find(x=>x.module===module);
 check("source "+module,typeof source==="string"&&H.git(source)===pin);
 check("imports "+module,same([...source.matchAll(/^import (\S+)\s*$/gm)].map(x=>x[1]),c.APPLICATION_IMPORTS[module]));
 check("source axiom declarations "+module,same([...source.matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$/gm)]
 .map(x=>x[1].startsWith(module+".")?x[1]:module+"."+x[1]),c.APPLICATION_SOURCE_AUDITS[module]));
 const audit=input.math[row.git_blob];
 check("full imported source "+module,H.git(audit)===row.git_blob&&[...audit.matchAll(/^example\b/gm)].length===row.endpoints.length);
 for(const endpoint of row.endpoints){
  const full=header(source,endpoint.slice(module.length+1)),arity=args(full).length;
  check("complete source header "+endpoint,full===c.APPLICATION_PUBLIC_TYPES[endpoint]&&source.split(full+" := by").length-1===1&&arity===c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[endpoint]);
  const example=full.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
  check("complete imported header "+endpoint,audit.split(example+" := by").length-1===1);
  sourceChecks.push({module,endpoint,arguments:arity});
 }
}
check("ten roots15 full174 ordered arguments",c.APPLICATION_MODULES.length===10&&sourceChecks.length===15&&sourceChecks.reduce((a,x)=>a+x.arguments,0)===174&&
 same(sourceChecks.map(x=>x.arguments),[13,10,10,12,9,9,23,10,10,6,11,23,10,10,8]));
check("topological source order",c.APPLICATION_MODULES.every((module,i)=>c.APPLICATION_IMPORTS[module].every(dep=>
 !c.APPLICATION_MODULES.includes(dep)||c.APPLICATION_MODULES.indexOf(dep)<i)));
const edges=c.APPLICATION_MODULES.flatMap(module=>c.APPLICATION_IMPORTS[module].filter(dep=>c.APPLICATION_MODULES.includes(dep)).map(dep=>[module,dep]));
check("nine internal source edges and independent inlet",edges.length===9&&
 same(c.APPLICATION_IMPORTS[c.APPLICATION_MODULES[9]],["P196.Foundations.LychrelDigitSums"]));
check("exact old import closure",same(c.APPLICATION_IMPORTED_MODULES,[
 "P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes",
 "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"]));
const products=module=>{const stem=module.replace(/\./g,"/");return [".olean",".olean.hash",".ilean",".ilean.hash",".trace"].map(ext=>"lean/.lake/build/lib/lean/"+stem+ext).concat([".c",".c.hash"].map(ext=>"lean/.lake/build/ir/"+stem+ext));};
const all70=s.modules.flatMap(products),original42=s.original_modules.flatMap(products),selected14=s.selected_modules.flatMap(products);
check("exact selected14 original215 product paths",same(selected14,s.selected_product_paths)&&new Set(selected14).size===14);
check("exact original42 complete14 partial1 missing27 partition",original42.length===42&&s.rejected_partial_product_paths.length===1&&
 same(original42.filter(x=>!selected14.includes(x)&&!s.rejected_partial_product_paths.includes(x)).sort(),[...s.missing_original_products].sort())&&s.missing_original_products.length===27);
check("original29 missing products and receipts",same([...s.missing_original_products,...s.missing_original_receipts].sort(),s.original215.expected_missing)&&s.missing_original_receipts.length===2);
check("partial ilean excluded",s.rejected_partial_product_paths[0]==="lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.ilean"&&!selected14.includes(s.rejected_partial_product_paths[0]));
check("selected2 sources immutable and no failed dependency",s.selected_modules.length===2&&s.selected_modules.every(module=>
 s.original_source_blobs[module]===s.current_source_blobs[module]&&c.APPLICATION_IMPORTS[module].every(dep=>
 s.selected_modules.includes(dep)||dep==="P196.Foundations.LychrelDigitSums")));
check("ten target70 products and eight absent source sets56",all70.length===70&&all70.filter(x=>!selected14.includes(x)).length===56&&315+14===329&&315+70===385);
check("current exact source map",eq(s.current_source_blobs,c.APPLICATION_BLOBS)&&same(s.modules,c.APPLICATION_MODULES));
const carrier=s.future_carrier;
check("actual218 source base run job attempt",["source_commit","base_commit","run_id","job_id","run_attempt"].every(k=>carrier[k]===p[k]));
check("actual218 artifact",eq(carrier.artifact,{id:p.artifact.id,name:p.artifact.name,bytes:p.artifact.size_in_bytes,sha256:p.artifact.digest.slice(7)}));
check("actual218 complete20482 inventory69 missing",carrier.expected_bound_payloads===20482&&carrier.expected_bound_payloads===p.collector.copied_files&&
 same(carrier.expected_missing,p.collector.missing)&&carrier.expected_missing.length===69&&same(carrier.expected_custody_errors,[]));
check("exact actual218 raw receipt identities",eq(carrier.binding_pin,p.binding)&&eq(carrier.raw_receipt_pins,p.raw_receipt_pins));
check("complete nested original views",carrier.original215_view==="original/compiled211-carrier/"&&
 carrier.original211_view==="original/compiled211-carrier/original/carrier211/"&&
 carrier.original208_view==="original/compiled211-carrier/original/carrier211/original/continuation202/"&&carrier.native_outcomes_required===false);
const report=JSON.parse(input.raw215);
check("raw215 exact832939 Git SHA",H.bytes(input.raw215).length===832939&&H.git(input.raw215)===s.report_review.raw_report_pin.computed_git_blob&&sha(input.raw215)===s.report_review.raw_report_pin.sha256);
const projection={};for(const key of ["schema","status","source_commit","mode","base","toolchain","verification_script_sha256","verification_support_sha256","allowed_axioms","requested_build_modules","requested_audit_projects","phases","errors"])projection[key]=report[key];projection.endpoint_audits=report.endpoint_audits||{};
check("reviewed raw215 projection",eq(projection,s.report_review.observed_projection)&&eq(projection,input.raw215_review.projection)&&
 H.git(JSON.stringify(input.raw215_review,null,2)+"\n")===s.report_review.review_git_blob);
check("original215 compiled-only no FIRST or audit",report.status==="failed"&&same(Object.keys(report.phases).sort(),["build","rules"])&&
 report.phases.build.returncode===1&&s.report_review.original_first_replays===0&&s.report_review.original_full_source_audits===0);
check("genuine7514 unchanged old authority",s.original208.ledger_pin.bytes===7514&&eq(s.original208.ledger_pin,p.raw_receipt_pins["lean/.lake/kernel-replay-ok.json"]));
check("pending product bytes and keys derived only at real intake",Object.values(s.report_review.selected_product_records).every(x=>x===null)&&
 Object.values(s.report_review.original_pending_module_keys).every(x=>x===null)&&s.report_review.product_bytes_and_pending_keys==="UNOBSERVED_UNTIL_AUTHENTICATED_CARRIER_MEMBER_READ");


const cm=ex(core,"main"),lc=ex(resume,"load_context"),rm=ex(resume,"main");
check("same-process context is explicit optional main parameter",cm.startsWith("\ndef main(input_arguments=None, verified_context=None):"));
check("same-process source module and manifest identity required",cm.includes('verified_context["current"].main is main')&&
 cm.includes('verified_context["root"] == root and verified_context["tmp"] == tmp')&&
 cm.includes('verified_context["manifest"] == manifest')&&cm.includes('verified_context["manifest_raw"] == manifest_raw'));
check("same-process admission source and current CORE pins required",cm.includes('verified_context["pinned_admission_git_blob"]')&&
 cm.includes('admission.SPEC["current_core"]["git_blob"] == git_blob(runner_raw)'));
check("same authenticated nested directories and selected45 reused",cm.includes('bundle["checkout"] == root and bundle["inner211"] == carrier')&&
 cm.includes('parent, selected = validated["parent"], validated["selected_old"]')&&cm.includes('len(selected) == 45'));
check("no serialized cached validation bypass",!cm.includes('json.loads(verified_context')&&!rm.includes('pickle')&&
 rm.includes('verified_context=context')&&lc.includes('"pinned_admission_git_blob": PINS["admit_compiled215.py"]'));
check("one context acquisition in pipeline main",(rm.match(/load_context\(/g)||[]).length===1&&
 rm.includes('require_intake=mode not in ("prepare", "prepare_restore_admit")')&&
 (lc.match(/admission\.read_future_carrier\(/g)||[]).length===1);
check("preparation then315 restore then14 admission in one invocation",
 rm.indexOf("c.write_receipt(prepare_path, prepared)")<rm.indexOf("c.main(")&&
 rm.indexOf("c.main(")<rm.indexOf("a.validate_copy_plan(")&&
 rm.includes('if mode in ("admit", "prepare_restore_admit"):'));
check("written315 intake checked before pending14 copy",rm.includes('a.check_current_restore(root, v, accepted_intake, context["manifest"], old, c,')&&
 rm.indexOf("a.check_current_restore(")<rm.indexOf("old.install_exact(root, name, raw)"));
check("fresh after validation retained",rm.includes('after_native=mode == "after"')&&
 ex(resume,"validate_resume").includes('context = load_context(root, tmp, current_core=current_core, after_native=after)'));
check("exact70 absence before restore",cm.includes('len(target_products) == 70')&&
 cm.includes('not safe_path(root, name).exists(), "Fresh target product already exists'));
check("exact315 bytes316 installed and315 current fingerprints",cm.includes('len(install) == 315')&&cm.includes('len(install) == 316')&&
 cm.includes('len(state["installed_dependency_fingerprints"]) == 315'));
check("complete outer and215 binding reader rejects extra or missing members",ex(admission,"_read_bound_directory").includes('disk == set(files) | {"artifact-bindings.json"}')&&
 ex(admission,"_read_bound_directory").includes('t._c.stream_record(t.safe_path(directory, name)) == pin'));
check("complete215 and211 subtree identities preserved",ex(admission,"read_future_carrier").includes('original_binding["files"][prefix211 + name] == pin')&&
 ex(admission,"read_future_carrier").includes('binding["files"][prefix + name] == pin'));
check("historical2156/9/106 remains explicit",admission.includes('len(old.APPLICATION_AUDITS) == 9')&&
 admission.includes('len(SPEC["original_modules"]) == 6')&&admission.includes('== 106'));
check("only14 copies no source or ledger writes",ex(admission,"validate_copy_plan").includes('"ledger_write_permitted": False')&&
 ex(admission,"validate_copy_plan").includes('"source_write_permitted": False')&&rm.includes('len(plan["files"]) == 14'));
const cr=ex(admission,"check_current_restore");
check("before exact7514 and after baseline plus10 keys",cr.includes('if not after_native:')&&cr.includes('ledger_raw == validated["ledger_raw"]')&&
 cr.includes('len(new_keys) == 10')&&cr.includes('current_ledger == {**validated["ledger"], **new_keys}')&&
 cr.includes('validated["receipt"]["original_pending_module_keys"].items()'));
check("current315 stat epoch unchanged",cr.includes('old.installed_file_fingerprint(root, name) == fingerprint')&&
 cr.includes('old.check_record(old.regular_bytes(root, name), validated["original_install_records"][name], name)'));
check("historical stat claim stays false",admission.includes('"historical_after315_stat_claimed": False')&&
 admission.includes('"historical_original215_after329_claimed": False'));
const snap=ex(admission,"snapshot_preservation"),pres=ex(admission,"validate_preservation"),done=ex(admission,"validate_canonical_completion");
check("remaining8 complete56 absent before native",snap.includes('len(remaining) == 56')&&snap.includes('not old.safe_path(root, name).exists()'));
check("all329 preserved bytes and full current stats",pres.includes('len(accepted) == 315 and len(pending) == 14')&&
 pres.includes('old.installed_file_fingerprint(root, name) == fingerprint')&&pres.includes('old.check_record(old.regular_bytes(root, name), identity'));
check("all385 final products and original2 keys exact",pres.includes('len(final_products) == 385')&&
 pres.includes('new_keys[module] == key, "A reused original pending same-object key changed"'));
check("ten FIRST zero accepted-unchanged and15 source audits",done.includes('replay["requested_replay_count"] == 10')&&
 done.includes('replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0')&&
 done.includes('["endpoint_entries_checked"] == 15'));
check("eight-build evidence uses full absent-to-present scope",done.includes('len(remaining) == 8')&&
 done.includes("ALL56_ABSENT_BEFORE_SUCCESSFUL_CANONICAL_BUILD_AND_PRESENT_AFTER")&&done.includes('"displayed_build_log_may_be_truncated": True'));
check("old and pending exact-token rebuild guard",done.includes('current.APPLICATION_ACCEPTED_MODULES + SPEC["selected_modules"]')&&
 done.includes('(?<![A-Za-z0-9_.])')&&done.includes('(?![A-Za-z0-9_.])'));
check("same15 imported full types independently required",done.includes("TEN_FILES_FIFTEEN_FULL_EXAMPLES_STILL_REQUIRED")&&
 checker.includes('resume.validate_resume(root, tmp, after=True, current_core=t)'));


const exported=new Set(["__file__","__name__"]);
for(const body of [core,f["target_constants.py"].text,...Object.values(input.authority).map(x=>x.text)]){
 for(const x of body.matchAll(/^(?:def|class)\s+([A-Za-z_]\w*)/gm))exported.add(x[1]);
 for(const x of body.matchAll(/^([A-Za-z_]\w*)\s*=/gm))exported.add(x[1]);
}
const callers=[preflight,checker,collector,imported,resume,admission].join("\n");
const apiNames=[...new Set([...callers.matchAll(/(?<![A-Za-z0-9_.])(?:t|current|old|c)\.([A-Za-z_]\w*)/g)].map(x=>x[1]))].sort();
check("all concrete inherited and current APIs resolve",apiNames.every(n=>exported.has(n)),{count:apiNames.length,unresolved:apiNames.filter(n=>!exported.has(n))});
const init=cm.slice(cm.indexOf("state = {"),cm.indexOf("    write_receipt(receipt, state)"));
const assigned=new Set([...cm.matchAll(/\bstate\["([^"]+)"\]\s*=/g)].map(x=>x[1]));
for(const x of init.matchAll(/"([^"]+)":/g))assigned.add(x[1]);
const intakeFields=[...new Set([...checker.matchAll(/\bintake\["([^"]+)"\]/g)].map(x=>x[1]))].sort();
check("all final-checker intake fields assigned",intakeFields.every(k=>assigned.has(k)),{count:intakeFields.length,unresolved:intakeFields.filter(k=>!assigned.has(k))});
const resumeFields=[...new Set([...checker.matchAll(/\bresumed\["([^"]+)"\]/g)].map(x=>x[1]))];
const finalKeys=new Set([...ex(resume,"completion_result").matchAll(/"([^"]+)":/g)].map(x=>x[1]));
check("all final continuation fields assigned",resumeFields.every(k=>finalKeys.has(k)),{count:resumeFields.length});
check("final checker selected2 original14 and329",checker.includes('"original_compiled_product_count": 14')&&
 checker.includes('"preserved_before_native_product_count": 329')&&checker.includes('"original_failed215_admission": continuation["original215"]'));
check("all385 full fingerprint and ledger equality",checker.includes('fingerprints == full_audits["all385_product_fingerprints_before"] == full_audits["all385_product_fingerprints_after"]')&&
 imported.includes("assert after == before")&&checker.includes('full_audits["ledger_before"] == full_audits["ledger_after"]'));
check("all three full-statement proof boundaries",preflight.includes('text.count(header + " := by") == 1')&&
 checker.includes('text.count(header + " := by") == 1')&&imported.includes('source.count(header + " := by") == 1'));
check("imported examples have no object-output flags",imported.includes('command = ["lake", "env", "lean", str(local)]')&&
 !imported.includes('"-o"')&&!imported.includes('"-i"')&&!imported.includes('"-c"'));
check("imported ten files15 full174",imported.includes("ALL_FIFTEEN_FULL_IMPORTED_EXAMPLES_PASSED")&&
 imported.includes('receipt["full_example_count"] = sum(len(row["endpoints"]) for row in inputs)')&&checker.includes('["full_example_count"] == 15 and len(full_audits["results"]) == 10'));
check("unchanged total900 and each60 imported limits",imported.includes('timeout=min(limits["audit_file_wall_seconds"], remaining)')&&
 imported.includes('assert limits["imported_audit_wall_seconds"] == 900 and limits["audit_file_wall_seconds"] == 60')&&m.resource_limits.imported_audit_wall_seconds===900&&m.resource_limits.audit_file_wall_seconds===60);
check("compact final stdout retains full acceptance authority",checker.includes('json.dumps(result, indent=2)')&&
 checker.includes('len(compact_stdout.encode("utf-8")) < 200000')&&checker.includes('"explicit_argument_total": 174'));


const pythonPins=JSON.parse(workflow.match(/pins=(\{[^\n]+\})/)[1]);
for(const [name,pin]of Object.entries(pythonPins))check("workflow exact companion "+name,f[name].pin===pin);
check("six exact companion pins",Object.keys(pythonPins).length===6);
check("workflow one original218 acquisition",(workflow.match(/uses: actions\/download-artifact@v4/g)||[]).length===1&&
 workflow.includes("17898011368,51910873293,160495629929,1"));
check("pipeline only one300 invocation",workflow.includes("timeout 300 python3 -B "+c.APPLICATION_PACKET+"/resume_compiled215.py prepare_restore_admit")&&
 !workflow.includes("timeout 300 bash")&&!workflow.includes('restore_inputs.py "$RUNNER_TEMP'));
check("restoration before unchanged canonical verifier",workflow.indexOf("resume_compiled215.py prepare_restore_admit")<
 workflow.indexOf("python3 -B tools/verify.py"));
check("fresh after validation before imported audits",workflow.indexOf("resume_compiled215.py after")<workflow.indexOf("run_imported_audits.py\n"));
check("source resources remain1800/300/900/8GiB/serial/job60",workflow.includes("timeout 1800 python3 -B tools/verify.py")&&
 workflow.includes("timeout 900 python3 -B")&&workflow.includes("ulimit -v 8388608")&&workflow.includes('LEAN_NUM_THREADS: "1"')&&
 workflow.includes('KERNEL_REPLAY_JOBS: "1"')&&workflow.includes("timeout-minutes: 60")&&same(m.resource_limits,input.baseline_manifest.resource_limits));
check("no stack or resource increase",!workflow.includes("ulimit -s")&&!workflow.includes("timeout 301")&&!workflow.includes("8388609"));
check("exact host boundary retained",workflow.includes("RUNNER_ENVIRONMENT')=='github-hosted'")&&workflow.includes("usage.free>=8*1024**3"));
check("one owned original218 retention",collector.includes('carrier_prefix = "original/compiled215-carrier/"')&&
 collector.includes('for name in sorted(set(original_files) | {"artifact-bindings.json"}):')&&
 collector.includes('copy(t.safe_path(carrier_directory, name), carrier_prefix + name, link_original=True)'));
check("complete215211208 view maps",collector.includes('"original215": carrier_prefix + carrier_spec["original215_view"]')&&
 collector.includes('"original211": carrier_prefix + carrier_spec["original211_view"]')&&collector.includes('"continuation202": prefix'));
check("immutable donor links and live-product copies exact",ex(collector,"copy").split("\npaths =")[0]===
 ex(input.inverse.files.find(x=>x.name==="collect_evidence.py").baseline,"copy").split("\npaths =")[0]);
check("structured failure receipt retained",collector.includes('failure_name = t.APPLICATION_RUNTIME + "-compiled-prefix-failure.json"')&&
 collector.includes('if failure_path.exists() or failure_path.is_symlink():')&&collector.includes('copy(failure_path, failure_name)'));
check("three exact pipeline receipts retained",["compiled-prefix-preparation.json","compiled-prefix-intake.json","compiled-prefix-after.json"].every(x=>collector.includes(x)&&checker.includes(x)));
check("raw215 export takes nested original215 only",collector.includes('future_original = admission.SPEC["original215"]')&&
 collector.includes('future_report_directory = carrier_directory / carrier_spec["original215_view"]')&&
 collector.includes('future_pin = future_original["raw_receipt_pins"][future_report_name]'));
check("bounded17 raw215 and23 raw208 chunks",collector.includes("len(future_raw) == 832939")&&collector.includes("len(future_chunks) == 17")&&
 collector.includes("range(0, len(future_raw), 49152)")&&998559+832939===1831498);
check("raw DATA no JSON reconstruction or acceptance claim",collector.includes('"json_reserialization": False')&&
 collector.includes('"mathematical_acceptance_claim": False')&&collector.includes('"new_original_acquisitions": 0'));


const baseLedger={priorA:"a",priorB:"b"},keys=Object.fromEntries(s.modules.map((n,i)=>[n,"key"+i]));
const pending=Object.fromEntries(s.selected_modules.map(n=>[n,keys[n]]));
function afterLedger(ledger,currentKeys,reused){return Object.keys(currentKeys).length===10&&!Object.keys(baseLedger).some(k=>k in currentKeys)&&eq(ledger,{...baseLedger,...currentKeys})&&Object.entries(reused).every(([n,k])=>currentKeys[n]===k);}
check("synthetic after phase rejects bare original ledger",!afterLedger(baseLedger,keys,pending));
check("synthetic after phase accepts exact10-key extension",afterLedger({...baseLedger,...keys},keys,pending));
check("synthetic after phase rejects unrelated current9 key",!afterLedger({...baseLedger,...keys,unrelatedCurrent9:"x"},keys,pending));
check("synthetic after phase rejects missing old key",!afterLedger({priorA:"a",...keys},keys,pending));
check("synthetic after phase rejects changed reused same-object key",!afterLedger({...baseLedger,...keys},keys,{...pending,[s.selected_modules[0]]:"changed"}));
check("raw before epoch remains formatting-sensitive",JSON.stringify(baseLedger)!==JSON.stringify(baseLedger,null,2));
check("no original helper main execution",!admission.includes("old.main(")&&!resume.includes("old.main(")&&!core.includes("_c.main("));
check("pending replay keys not inserted by admission",!/\b(?:ledger|baseline)\[[^\]]+\]\s*=(?!=)/.test(admission)&&
 s.report_review.pending_key_authority==="DERIVE_ONLY_FROM_THE_SAME_ORIGINAL_OLEAN_AND_TRACE_WITHOUT_LEDGER_INSERTION");
check("all full source peer selections",m.source_peer_indexes.length===7&&m.source_peer_indexes.includes("c9e3aef6b85a5043658adc2c45d87745c1c35493")&&
 m.source_peer_indexes.includes("df0d41e9d99d7b081aa222ed7f66043764f03dfb"));
check("actual218 timeout cause retained without native result",input.diagnostic218.exit_code===124&&input.diagnostic218.wall_limit_seconds===300&&
 input.diagnostic218.source_builds===0&&input.diagnostic218.first_replays===0);
check("author activity is source-only",Object.values(input.execution).every(x=>x===0));
return {schema:"p196-combined10599-ten-target-author-result-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",
 checks,check_count:checks.length,files:Object.fromEntries(Object.entries(f).map(([n,r])=>[n,{git_blob:r.pin,bytes:H.bytes(r.text).length}])),
 inverse:{files:input.inverse.files.length,stages,positions:occurrences},
 interfaces:{core_apis:apiNames.length,intake_fields:intakeFields.length,continuation_fields:resumeFields.length,full_endpoints:15,explicit_arguments:174},
 scope:{targets:10,prior_compiled:2,new_builds:8,first_replays:10,full_endpoints:15,explicit_arguments:174,actual_imports:3,old_modules:45,old_products:315,owners:24,reused_products:14,before_products:329,final_products:385},
 transport:{source:p.source_commit,run:p.run_id,job:p.job_id,artifact:p.artifact.id,payloads:20482,missing:69,
 preserved_view:"original/compiled215-carrier/",original215_view:"original/compiled215-carrier/original/compiled211-carrier/",raw215_bytes:832939,raw215_chunks:17},
 single_process_restore:true,restore_budget_seconds:300,runtime_fit_claimed:false,
 base_null:m.base_commit===null,source_statements:sourceChecks,execution:input.execution};
}
