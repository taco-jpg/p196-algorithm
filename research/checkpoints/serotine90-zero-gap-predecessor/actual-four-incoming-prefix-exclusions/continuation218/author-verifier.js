function verifyOriginal211Continuation(input) {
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
const f=input.files,c=input.constants,m=input.manifest,s=input.spec,p=input.provider215;
const core=f["restore_inputs.py"].text,admission=f["admit_compiled211.py"].text,resume=f["resume_compiled211.py"].text;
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
check("twelve files74 stages75 positions",input.inverse.files.length===12&&stages===74&&occurrences===75);
const oldCore=input.inverse.files.find(x=>x.name==="restore_inputs.py").baseline;
const names=[...oldCore.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(x=>x[1]);
const unchanged=names.filter(n=>ex(core,n)===ex(oldCore,n));
check("sixteen inherited core functions byte-exact",names.length===17&&unchanged.length===16&&!unchanged.includes("main"));
check("only current main deep208 input path changes",core.includes('"-compiled211-carrier-donor"')&&core.includes('"original" / "carrier211" / "original" / "continuation202"'));
const aNames=[...admission.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(x=>x[1]);
check("eighteen admission bodies exact after literal binding",aNames.length===18&&aNames.every(n=>ex(admission,n)===ex(input.guarded_files.admission.text,n)));
check("eight complete resume functions",[...resume.matchAll(/^def (\w+)\(/gm)].length===8);
const parsedConstants={};
for(const block of f["target_constants.py"].text.split(/\n\n(?=APPLICATION_)/)){const z=block.match(/(?:^|\n)(APPLICATION_[A-Z_]+) = ([\s\S]*)$/);if(z)parsedConstants[z[1]]=JSON.parse(z[2].trim());}
check("literal constants independently parsed",eq(parsedConstants,c));
const expectedConstants=JSON.parse(JSON.stringify(input.baseline_constants));
for(const r of s.source_repairs)expectedConstants.APPLICATION_BLOBS[r.module]=r.after;
check("constants change only three source pins",eq(c,expectedConstants));
const expectedManifest=JSON.parse(JSON.stringify(input.baseline_manifest));
for(const target of expectedManifest.targets)target.source_git_blob=c.APPLICATION_BLOBS[target.module];
expectedManifest.authority_helper_blobs[c.APPLICATION_PACKET+"/target_constants.py"]=f["target_constants.py"].pin;
expectedManifest.restorer_source_git_blob=f["restore_inputs.py"].pin;
check("complete37-field manifest projection and NULLbase",Object.keys(m).length===37&&eq(m,expectedManifest)&&m.base_commit===null);
check("old45/315/316/24 actual8 exact",m.expected_restored_project_modules===45&&m.expected_original_product_count===315&&m.expected_installed_file_count===316&&m.ownership_files.length===24&&m.expected_imported_project_modules===8);
check("nine FIRST and13 full audits",m.expected_fresh_modules===9&&m.expected_fresh_replays===9&&m.expected_audited_endpoints===13);
check("logical208 separate from physical215",m.live_ledger_donor==="continuation202"&&m.donors.length===1&&m.donors[0].run_id===51898600920&&s.future_carrier.run_id===51906645026);
const reg=JSON.parse(f["registry.json"].text);
check("registry unchanged",f["registry.json"].pin==="c1dd271131cd78048846d9050d013e141209d6d1"&&same(reg[c.APPLICATION_PROJECT].modules,c.APPLICATION_MODULES)&&same(reg[c.APPLICATION_PROJECT].endpoints,c.APPLICATION_AUDITS));
check("imported runner unchanged",f["run_imported_audits.py"].pin==="5b59ead48cddd445bb50a5d5c42e869a287dc7a4");

const sourceChecks=[];
for(const module of c.APPLICATION_MODULES){
 const pin=c.APPLICATION_BLOBS[module],source=input.math[pin],row=c.APPLICATION_IMPORTED_AUDIT_INPUTS.find(x=>x.module===module);
 check("source "+module,typeof source==="string"&&H.git(source)===pin);
 check("imports "+module,same([...source.matchAll(/^import (\S+)\s*$/gm)].map(x=>x[1]),c.APPLICATION_IMPORTS[module]));
 check("source axiom declarations "+module,same([...source.matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1].startsWith(module+".")?x[1]:module+"."+x[1]),c.APPLICATION_SOURCE_AUDITS[module]));
 const audit=input.math[row.git_blob];
 check("imported audit "+module,H.git(audit)===row.git_blob&&[...audit.matchAll(/^example\b/gm)].length===row.endpoints.length);
 for(const endpoint of row.endpoints){
  const full=header(source,endpoint.slice(module.length+1)),arity=args(full).length;
  check("complete source header "+endpoint,full===c.APPLICATION_PUBLIC_TYPES[endpoint]&&source.split(full+" := by").length-1===1&&arity===c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[endpoint]);
  const example=full.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
  check("complete imported header "+endpoint,audit.split(example+" := by").length-1===1);
  sourceChecks.push({module,endpoint,arguments:arity});
 }
}
check("full13/182 ordered interfaces",sourceChecks.length===13&&sourceChecks.reduce((n,x)=>n+x.arguments,0)===182&&same(sourceChecks.map(x=>x.arguments),[23,10,10,23,10,10,10,23,10,10,23,10,10]));
check("source topology unchanged",c.APPLICATION_MODULES.every((module,i)=>c.APPLICATION_IMPORTS[module].every(x=>!c.APPLICATION_MODULES.includes(x)||c.APPLICATION_MODULES.indexOf(x)<i)));
check("three reused modules depend only on unchanged inputs",s.selected_modules.length===3&&s.selected_modules.every(module=>c.APPLICATION_IMPORTS[module].every(x=>s.selected_modules.includes(x)||c.APPLICATION_IMPORTED_MODULES.includes(x))));
const products=module=>{const stem="P196/"+module.slice(5).replace(/\./g,"/");return [".olean",".olean.hash",".ilean",".ilean.hash",".trace"].map(ext=>"lean/.lake/build/lib/lean/"+stem+ext).concat([".c",".c.hash"].map(ext=>"lean/.lake/build/ir/"+stem+ext));};
const all63=s.modules.flatMap(products),selected21=s.selected_modules.flatMap(products);
check("exact selected21 product paths",same(selected21,s.selected_product_paths)&&new Set(selected21).size===21);
check("exact original42-missing partition",s.missing_original_products.length===40&&s.missing_original_receipts.length===2&&eq([...s.missing_original_products,...s.missing_original_receipts].sort(),s.original211.expected_missing));
check("all63 partition into21 complete2 partial40 missing",all63.length===63&&eq(all63.filter(x=>!selected21.includes(x)&&!s.rejected_partial_product_paths.includes(x)).sort(),[...s.missing_original_products].sort())&&s.rejected_partial_product_paths.length===2);
check("rejected partials are only failed ilean files",s.rejected_partial_product_paths.every(x=>x.endsWith(".ilean")&&!selected21.includes(x)));
check("same3 compiled sources remain exact original source",s.selected_modules.every(module=>s.original_source_blobs[module]===s.current_source_blobs[module]));
check("exact current nine-source map",eq(s.current_source_blobs,c.APPLICATION_BLOBS)&&same(s.modules,c.APPLICATION_MODULES));
check("actual original211 descriptor remains exact frozen reader carrier",eq(s.original211,input.original211_metadata));
const carrier=s.future_carrier,pins=p.raw_receipt_identities.pins;
check("exact215 source/base/run/job/attempt",["source_commit","base_commit","run_id","job_id","run_attempt"].every(k=>carrier[k]===p[k]));
check("exact215 artifact metadata",eq(carrier.artifact,{id:p.artifact.id,name:p.artifact.name,bytes:p.artifact.size_in_bytes,sha256:p.artifact.digest.slice(7)}));
check("exact19954 payloads29 missing zero errors",carrier.expected_bound_payloads===19954&&carrier.expected_bound_payloads===p.collector.copied_files&&same(carrier.expected_missing,p.collector.missing)&&carrier.expected_missing.length===29&&same(carrier.expected_custody_errors,[]));
check("all four215 raw pins remain literal original metadata",eq(carrier.raw_receipt_pins,pins)&&eq(carrier.binding_pin,pins["artifact-bindings.json"]));
check("outer215 results not admitted",carrier.native_outcomes_required===false&&carrier.original211_view==="original/carrier211/"&&carrier.original208_view==="original/carrier211/original/continuation202/");
check("genuine7514 logical ledger authority unchanged",s.original208.ledger_pin.bytes===7514&&eq(s.original208.ledger_pin,pins["lean/.lake/kernel-replay-ok.json"]));
const raw=input.raw211,report=JSON.parse(raw);
check("raw211 exact834998/Git/SHA",H.bytes(raw).length===834998&&H.git(raw)===s.report_review.raw_report_pin.computed_git_blob&&sha(raw)===s.report_review.raw_report_pin.sha256);
check("original211 failed source/base/mode",report.schema===1&&report.status==="failed"&&report.source_commit===s.original211.source_commit&&report.base===s.original211.base_commit&&report.mode==="changed");
check("only rules-pass/build-fail phases",eq(Object.keys(report.phases),["build","rules"])&&report.phases.rules.status==="passed"&&report.phases.build.status==="failed"&&report.phases.build.returncode===1&&!report.endpoint_audits);
check("nine original report source SHA256 identities",s.modules.every(module=>sha(input.math[s.original_source_blobs[module]])===report.source_modules_sha256[module]));
check("original request9/13 owner",same(report.requested_build_modules,[...s.modules].sort())&&same(report.requested_audit_projects,[s.project]));
const projection={};for(const name of ["schema","status","source_commit","mode","base","toolchain","verification_script_sha256","verification_support_sha256","allowed_axioms","requested_build_modules","requested_audit_projects","phases","errors"])projection[name]=report[name];projection.endpoint_audits=report.endpoint_audits||{};
check("bound exact raw-report projection",eq(projection,s.report_review.observed_projection)&&eq(projection,input.raw211_review.projection));
check("review exact saved identity",H.git(JSON.stringify(input.raw211_review,null,2)+"\n")===input.raw211_review_pin&&s.report_review.review_git_blob===input.raw211_review_pin);
check("no original FIRST/audit acceptance inferred",s.report_review.original_first_replays===0&&s.report_review.original_full_source_audits===0&&input.raw211_review.official_first_replays===0);
check("known8000-character tail is not reconstructed",report.phases.build.diagnostic_tail.length===8000&&!report.phases.build.diagnostic_tail.includes("ZeroGapTenFiveZeroNineIncomingReturn.lean:")&&input.raw211_review.earlier_10509_diagnostic_recovered===false);
check("pending keys and product hashes remain derived from actual original bytes",Object.keys(s.report_review.selected_product_records).length===21&&Object.values(s.report_review.selected_product_records).every(x=>x===null)&&Object.keys(s.report_review.original_pending_module_keys).length===3&&Object.values(s.report_review.original_pending_module_keys).every(x=>x===null));
check("bound metadata has no provider identity hole",["source_commit","base_commit","run_id","job_id","run_attempt"].every(k=>carrier[k]!==null)&&Object.values(carrier.artifact).every(x=>x!==null)&&s.report_review.all_selected_products_confirmed===true);

const currentRestore=ex(admission,"check_current_restore"),loadContext=ex(resume,"load_context");
check("explicit boolean before/after restoration phase",currentRestore.includes("after_native=False")&&currentRestore.includes('require(isinstance(after_native, bool)')&&currentRestore.includes("if not after_native:"));
check("before native exact7514 bytes required",currentRestore.includes('require(ledger_raw == validated["ledger_raw"]'));
check("after native only genuine baseline plus current nine keys",currentRestore.includes('current_ledger == {**validated["ledger"], **new_keys}')&&currentRestore.includes('len(new_keys) == 9')&&currentRestore.includes('validated["receipt"]["original_pending_module_keys"].items()'));
check("load_context forwards explicit phase",loadContext.includes("after_native=False")&&loadContext.includes("after_native=after_native"));
check("both after entry points forward phase",ex(resume,"validate_resume").includes("after_native=after")&&ex(resume,"main").includes('after_native=mode == "after"'));
check("all315 stat and byte checks retained",currentRestore.includes('old.installed_file_fingerprint(root, name) == fingerprint')&&currentRestore.includes('old.check_record(old.regular_bytes(root, name), validated["original_install_records"][name], name)'));
const copyPlan=ex(admission,"validate_copy_plan"),snapshot=ex(admission,"snapshot_preservation"),preservation=ex(admission,"validate_preservation"),canonical=ex(admission,"validate_canonical_completion");
check("all63 target paths absent before admitting originals",copyPlan.includes('for module in SPEC["modules"]')&&copyPlan.includes('not old.safe_path(root, name).exists()')&&copyPlan.includes('not old.safe_path(root, name).is_symlink()'));
check("copy plan exactly selected21 excludes partial2 and ledger",copyPlan.includes('len(validated["selected_products"]) == 21')&&copyPlan.includes('SPEC["rejected_partial_product_paths"]')&&copyPlan.includes('old.LEDGER not in validated["selected_products"]'));
check("copy plan forbids source and ledger writes",copyPlan.includes('"ledger_write_permitted": False')&&copyPlan.includes('"source_write_permitted": False'));
check("snapshot315 plus21 requires all42 remaining paths absent",snapshot.includes('len(remaining) == 42')&&snapshot.includes('len(pending) == 21')&&snapshot.includes('== 315')&&snapshot.includes('not old.safe_path(root, name).exists()'));
check("snapshot explicitly current stat epoch",snapshot.includes('"historical_original211_after336_claimed": False')&&snapshot.includes('"current_source_commit": current_intake["carrier_commit"]'));
check("full336 byte and complete stat equality",preservation.includes('for name, fingerprint in {**accepted, **pending}.items():')&&preservation.includes('old.installed_file_fingerprint(root, name) == fingerprint')&&preservation.includes('old.check_record(old.regular_bytes(root, name), identity'));
check("final378 complete coverage with original pending keys unchanged",preservation.includes('len(final_products) == 378')&&preservation.includes('new_keys[module] == key')&&preservation.includes('set(final) == set(baseline) | set(new_keys)'));
check("all9 FIRST and13 full source audits canonical",canonical.includes('replay["module_count"] == replay["requested_replay_count"] == 9')&&canonical.includes('replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0')&&canonical.includes('endpoint_entries_checked"] == 13'));
check("all requested sources and old8 imports bind report",canonical.includes('SPEC["modules"] + current.APPLICATION_IMPORTED_MODULES')&&canonical.includes('report["source_modules_sha256"][module]'));
check("old45 and reused3 build token guard exact",canonical.includes('current.APPLICATION_ACCEPTED_MODULES + SPEC["selected_modules"]')&&canonical.includes('r"(?<![A-Za-z0-9_.])"')&&canonical.includes('r"(?![A-Za-z0-9_.])"'));
check("six compilation evidence uses products rather than truncated log completeness",canonical.includes('len(after["final_product_records"]) == 378')&&canonical.includes('"remaining_build_authority": "ALL42_ABSENT_BEFORE_SUCCESSFUL_CANONICAL_BUILD_AND_PRESENT_AFTER"')&&canonical.includes('"displayed_build_log_may_be_truncated": True')&&!canonical.includes("all(any(has_module"));
check("runner installs only verified21 and no ledger",ex(resume,"main").includes('len(plan["files"]) == 21')&&ex(resume,"main").includes('assert name != old.LEDGER')&&ex(resume,"main").includes('old.install_exact(root, name, raw)'));
check("admission helper contains no compiler or process launcher",!/\bsubprocess\b|\bos\.system\s*\(|\bos\.exec/.test(admission));
check("resume helper contains no compiler or process launcher",!/\bsubprocess\b|\bos\.system\s*\(|\bos\.exec/.test(resume));
check("frozen reader and historical original211 core remain separate",admission.includes('SPEC["reader_authority"]')&&admission.includes('SPEC["historical_core"]')&&s.reader_authority.git_blob==="e36cd329194fd37247323802c77e99751f751b97"&&s.historical_core.git_blob==="e9326de5700ff96edd549802c4c774ab4629ae6f");
check("complete future physical member inventory checked",ex(admission,"read_future_carrier").includes('disk == set(files) | {"artifact-bindings.json"}')&&ex(admission,"read_future_carrier").includes('t._c.stream_record(t.safe_path(directory, name)) == pin'));
check("exact complete nested original211 subtree required",ex(admission,"read_future_carrier").includes('{prefix + name for name in original_binding["files"]} | {prefix + "artifact-bindings.json"}'));
check("actual raw215 records pinned but not native authority",ex(admission,"read_future_carrier").includes('for name, pin in p["raw_receipt_pins"].items()')&&carrier.native_outcomes_required===false);
const exported=new Set(["__file__","__name__"]);
for(const body of [core,f["target_constants.py"].text,...Object.values(input.authority).map(x=>x.text)]){
 for(const x of body.matchAll(/^(?:def|class)\s+([A-Za-z_]\w*)/gm))exported.add(x[1]);
 for(const x of body.matchAll(/^([A-Za-z_]\w*)\s*=/gm))exported.add(x[1]);
}
const callers=[preflight,checker,collector,imported,resume,admission].join("\n");
const apiNames=[...new Set([...callers.matchAll(/(?<![A-Za-z0-9_.])(?:t|current|old|c)\.([A-Za-z_]\w*)/g)].map(x=>x[1]))].sort();
check("all concrete inherited current APIs resolve",apiNames.every(n=>exported.has(n)),{count:apiNames.length,unresolved:apiNames.filter(n=>!exported.has(n))});
const main=ex(core,"main"),init=main.slice(main.indexOf("state = {"),main.indexOf("    write_receipt(receipt, state)"));
const assigned=new Set([...main.matchAll(/\bstate\["([^"]+)"\]\s*=/g)].map(x=>x[1]));
for(const x of init.matchAll(/"([^"]+)":/g))assigned.add(x[1]);
const intakeFields=[...new Set([...checker.matchAll(/\bintake\["([^"]+)"\]/g)].map(x=>x[1]))].sort();
check("all original final-checker intake fields assigned",intakeFields.every(k=>assigned.has(k)),{count:intakeFields.length,unresolved:intakeFields.filter(k=>!assigned.has(k))});
const resumeFields=[...new Set([...checker.matchAll(/\bresumed\["([^"]+)"\]/g)].map(x=>x[1]))];
const finalKeys=new Set([...ex(resume,"completion_result").matchAll(/"([^"]+)":/g)].map(x=>x[1]));
check("all new final continuation fields assigned",resumeFields.every(k=>finalKeys.has(k)),{count:resumeFields.length});
check("final checker binds original21 pending keys and336 preservation",checker.includes('"original_compiled_product_count": 21')&&checker.includes('"preserved_before_native_product_count": 336')&&checker.includes('resume.validate_resume(root, tmp, after=True, current_core=t)'));
check("imported full378 stat and ledger equality unchanged",checker.includes('fingerprints == full_audits["all378_product_fingerprints_before"] == full_audits["all378_product_fingerprints_after"]')&&imported.includes("assert after == before")&&checker.includes('full_audits["ledger_before"] == full_audits["ledger_after"]'));
check("all13 source/imported boundaries retain proof delimiter",preflight.includes('text.count(header + " := by") == 1')&&checker.includes('text.count(header + " := by") == 1')&&imported.includes('source.count(header + " := by") == 1'));
check("full imported examples emit no product objects",imported.includes('command = ["lake", "env", "lean", str(local)]')&&!imported.includes('["-o"')&&!imported.includes('["-i"'));

const resumePins=JSON.parse(resume.match(/PINS = (\{[\s\S]*?\n\})/)[1]);
check("resume exact current helper pins",eq(resumePins,{"restore_inputs.py":f["restore_inputs.py"].pin,"admit_compiled211.py":f["admit_compiled211.py"].pin,"target_constants.py":f["target_constants.py"].pin}));
const workflowPins=JSON.parse(workflow.match(/          pins=(\{[^\n]*\})/)[1]);
check("workflow exact six companion pins",Object.keys(workflowPins).length===6&&Object.entries(workflowPins).every(([n,pin])=>f[n].pin===pin));
check("preflight exact current admission and resume",preflight.includes(f["admit_compiled211.py"].pin)&&preflight.includes(f["resume_compiled211.py"].pin)&&preflight.includes("admission.require_bound_admission()"));
check("checker exact current resume pin",checker.includes(f["resume_compiled211.py"].pin));
check("collector exact current admission pin",collector.includes(f["admit_compiled211.py"].pin));
check("one physical original215 download only",(workflow.match(/uses: actions\/download-artifact@v4/g)||[]).length===1&&workflow.includes("steps.input_pins.outputs.carrier_id")&&workflow.includes("steps.input_pins.outputs.carrier_run"));
check("transport outputs come from bound actual215 fields",workflow.includes("carrier=a.SPEC['future_carrier']")&&workflow.includes("str(carrier['artifact']['id'])")&&workflow.includes("str(carrier['run_id'])"));
check("single canonical verifier and full imported invocation",(workflow.match(/python3 -B tools\/verify\.py/g)||[]).length===1&&(workflow.match(/\/run_imported_audits\.py\n/g)||[]).length===1);
check("prepare restore admit exact sequence",workflow.indexOf("resume_compiled211.py prepare")<workflow.indexOf('restore_inputs.py "$RUNNER_TEMP')&&workflow.indexOf('restore_inputs.py "$RUNNER_TEMP')<workflow.indexOf("resume_compiled211.py admit")&&workflow.indexOf("resume_compiled211.py admit")<workflow.indexOf("python3 -B tools/verify.py"));
check("after preservation precedes imported examples",workflow.indexOf("resume_compiled211.py after")<workflow.indexOf("run_imported_audits.py\n"));
check("total restoration budget300 remains",workflow.includes("timeout 300 bash -euo pipefail -c")&&workflow.includes("ulimit -t 300"));
check("native1800/imported900/8GiB/serial1/job60 unchanged",workflow.includes("timeout 1800 python3 -B tools/verify.py")&&workflow.includes("timeout 900 python3 -B")&&workflow.includes("ulimit -v 8388608")&&workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes('KERNEL_REPLAY_JOBS: "1"')&&workflow.includes("timeout-minutes: 60"));
check("source manifest resource record unchanged",eq(m.resource_limits,input.baseline_manifest.resource_limits)&&m.resource_limits.audit_file_wall_seconds===60);
check("isolated host and8GiB disk predicate retained",workflow.includes("RUNNER_ENVIRONMENT')=='github-hosted'")&&workflow.includes("usage.free>=8*1024**3"));
check("no stack or memory increase introduced",!workflow.includes("ulimit -s")&&!workflow.includes("8388609"));
check("whole physical carrier retained once",collector.includes('carrier_prefix = "original/compiled211-carrier/"')&&collector.includes('for name in sorted(set(original_files) | {"artifact-bindings.json"}):')&&collector.includes('copy(t.safe_path(carrier_directory, name), carrier_prefix + name, link_original=True)'));
check("logical208 remains only nested",collector.includes('prefix = carrier_prefix + carrier_spec["original208_view"]')&&!collector.includes('prefix = "original/continuation202/"'));
check("only immutable original copy uses links",ex(collector,"copy").split("\npaths =")[0]===ex(input.inverse.files.find(x=>x.name==="collect_evidence.py").baseline,"copy").split("\npaths =")[0]);
check("actual structured failure receipt retained when present",collector.includes('failure_name = t.APPLICATION_RUNTIME + "-compiled-prefix-failure.json"')&&collector.includes('if failure_path.exists() or failure_path.is_symlink():')&&collector.includes('copy(failure_path, failure_name)'));
check("three current preparation/admission/after receipts preserved",["compiled-prefix-preparation.json","compiled-prefix-intake.json","compiled-prefix-after.json"].every(n=>collector.includes(n)&&checker.includes(n)));
check("failure raw identity is emitted when present",collector.includes('"serotine90-actual-four-incoming-prefix-exclusions-compiled-prefix-failure.json")'));
check("raw215 export uses exact current carrier member and pin",collector.includes('future_report_name = carrier_spec["diagnostic_report"]')&&collector.includes('future_pin = carrier_spec["raw_receipt_pins"][future_report_name]')&&collector.includes('t.check_pin(future_raw, future_pin'));
check("bounded832939-byte17-chunk raw215 export",collector.includes("len(future_raw) == 832939")&&collector.includes("range(0, len(future_raw), 49152)")&&collector.includes("len(future_chunks) == 17")&&collector.includes('"schema": "p196-original215-selected-raw-base64-chunk-v1"'));
check("raw215 DATA no reserialization or mathematical acceptance",collector.includes('"json_reserialization": False')&&collector.includes('"new_original_acquisitions": 0')&&collector.includes('"mathematical_acceptance_claim": False'));
check("exact exported215 report original locator",carrier.diagnostic_report===p.next_raw_report_export.member&&eq(carrier.raw_receipt_pins[carrier.diagnostic_report],{bytes:p.next_raw_report_export.bytes,computed_git_blob:p.next_raw_report_export.computed_git_blob,sha256:p.next_raw_report_export.sha256}));
const chunks=[];for(let off=0;off<832939;off+=49152)chunks.push({offset:off,bytes:Math.min(49152,832939-off)});
check("independent DATA chunk arithmetic",chunks.length===17&&chunks.reduce((n,x)=>n+x.bytes,0)===832939&&chunks[16].offset===786432&&chunks[16].bytes===46507);
check("complete raw208 plus raw215 bounded export arithmetic",998559+832939===1831498&&23+chunks.length===40);
const baseline={priorA:"a",priorB:"b"},keys=Object.fromEntries(s.modules.map((n,i)=>[n,"key"+i]));
const pending=Object.fromEntries(s.selected_modules.map(n=>[n,keys[n]]));
function afterLedger(ledger,currentKeys,reused){return Object.keys(currentKeys).length===9&&!Object.keys(baseline).some(k=>k in currentKeys)&&eq(ledger,{...baseline,...currentKeys})&&Object.entries(reused).every(([n,k])=>currentKeys[n]===k);}
check("synthetic phase fixture baseline rejected as after",!afterLedger(baseline,keys,pending));
check("synthetic phase fixture exact nine-key extension accepted",afterLedger({...baseline,...keys},keys,pending));
check("synthetic phase fixture unrelated six-result key rejected",!afterLedger({...baseline,...keys,unrelatedSixKey:"x"},keys,pending));
check("synthetic phase fixture missing prior key rejected",!afterLedger({priorA:"a",...keys},keys,pending));
check("synthetic phase fixture changed reused key rejected",!afterLedger({...baseline,...keys},keys,{...pending,[s.selected_modules[0]]:"changed"}));
check("synthetic before epoch preserves exact raw bytes",JSON.stringify(baseline)!==JSON.stringify(baseline,null,2));
check("static pending key authority remains no synthetic runtime entries",s.report_review.pending_key_authority==="DERIVE_ONLY_FROM_THE_SAME_ORIGINAL_OLEAN_AND_TRACE_WITHOUT_LEDGER_INSERTION"&&!/\b(?:ledger|baseline)\[[^\]]+\]\s*=(?!=)/.test(admission));
check("no old helper main execution",!admission.includes("old.main(")&&!resume.includes("old.main(")&&!core.includes("_c.main("));
check("author execution scope remains source-only",input.execution.python_controller_executions===0&&input.execution.native_proof_executions===0&&input.execution.provider_calls===0&&input.execution.archive_acquisitions===0&&input.execution.refs===0);
return {schema:"p196-original211-compiled-continuation-author-result-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,check_count:checks.length,
files:Object.fromEntries(Object.entries(f).map(([n,r])=>[n,{git_blob:r.pin,bytes:H.bytes(r.text).length}])),
inverse:{files:12,stages,positions:occurrences},interfaces:{inherited_api_count:apiNames.length,intake_fields:intakeFields.length,continuation_fields:resumeFields.length,full_endpoints:13,explicit_arguments:182},
custody:{old_modules:45,old_products:315,pending_modules:3,pending_products:21,before_products:336,final_products:378,actual_imports:8,owners:24,remaining_builds:6,first_replays:9},
transport:{source:p.source_commit,run:p.run_id,job:p.job_id,artifact:p.artifact.id,payloads:19954,original_missing:29,view:"original/compiled211-carrier/",logical208_view:"original/compiled211-carrier/original/carrier211/original/continuation202/",raw215_bytes:832939,raw215_chunks:17},
base_null:m.base_commit===null,source_statements:sourceChecks,execution:input.execution};
}
