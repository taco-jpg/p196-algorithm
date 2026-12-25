function validate(data,H){
 const checks=[];const need=(ok,label)=>{checks.push({label,pass:!!ok});if(!ok)throw Error(label);};
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b)),F=data.files,P=JSON.parse(F["plan.json"]),R=JSON.parse(F["requirements.json"]),S=JSON.parse(F["expected/plan.json"]),I=data.inventory,E=data.endpoint,O=data.original,I0=data.original_requirements;
 const rows=new Map(R.destinations.map(r=>[r.path,r])),root="/workspace/scratch/41adaf5a294f",D=root+"/profile_localized_compact_separator/first_compile";
 need(R.destinations.length===rows.size&&rows.size===2132,"Exact unique restored paths");
 need(Object.keys(R.contents).length===1306,"Exact restored payload count");
 need(R.required_paths===2132&&R.distinct_payloads===1306,"Typed requirements summary");
 for(const r of R.destinations){need(r.path.startsWith(root+"/")&&!r.path.includes("/../"),"Canonical destination "+r.path);const c=R.contents[r.content_key];need(c&&r.sha256===r.content_key&&c.sha256===r.sha256&&c.bytes===r.bytes,"Exact payload binding "+r.path);}
 need(I0.destinations.length===1797&&Object.keys(I0.contents).length===1178,"Original accepted scope");
 for(const r of I0.destinations)need(eq(rows.get(r.path),r),"Unchanged original destination "+r.path);
 for(const [k,v]of Object.entries(I0.contents))need(eq(R.contents[k],v),"Unchanged original payload "+k);
 need(eq(R.artifacts,I0.artifacts)&&eq(R.runtime,I0.runtime),"Original artifact and runtime descriptors unchanged");
 const before=O.protected_inputs_before,after=O.protected_inputs_after;
 need(Object.keys(before).length===1798&&eq(before,after),"Genuine 1798 original before/after map");
 for(const [path,h]of Object.entries(before)){need(rows.get(path)?.sha256===h,"Original compile protection restored "+path);need(S.files[path.slice(root.length+1)]?.sha256===h,"Original compile protection frozen "+path);}
 need(I.module===P.module&&I.accepted_dependency_modules===85&&I.prospective_total_module_closure===86&&I.modules.length===85,"Exact actual import inventory scope");
 need(eq(I.direct_p196_imports,["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator"]),"Only accepted Compact direct import");
 const byName=new Map(I.modules.map(r=>[r.module,r])),seen=new Set(),todo=[...I.direct_p196_imports];while(todo.length){const n=todo.pop();if(seen.has(n))continue;need(byName.has(n),"No missing transitive import "+n);seen.add(n);todo.push(...byName.get(n).direct_p196_imports);}
 need(seen.size===85&&!seen.has(P.module),"85 genuine accepted imports; target distinct");
 for(const r of I.modules){need(eq(S.accepted_module_pins[r.module],{source:r.source_sha256,object:r.object_sha256}),"Same imported pair "+r.module);for(const k of ["source","object"]){const path=root+"/"+r[k];need(before[path]===r[k+"_sha256"]&&rows.get(path)?.sha256===r[k+"_sha256"]&&rows.get(path)?.bytes===r[k+"_bytes"],"Original imported bytes "+path);}}
 need(Object.keys(S.closures.ProfileLocalizedCompactSeparator).length===86,"Full closure 86");
 need(P.module_count===1&&P.endpoint_count===4&&eq(P.endpoints,E.qualified_endpoints)&&eq(E.endpoints,E.qualified_endpoints),"Exactly four actual qualified endpoints");
 need(eq(S.modules[0].endpoints,E.endpoints.map(n=>n.slice(E.namespace.length+1)))&&S.modules[0].namespace===E.namespace,"Short helper names preserve exact qualified audits");
 need(S.endpoint_count===4&&S.accepted_import_module_count===85,"Strict endpoint/import contract");
 need(Object.keys(S.files).length===2092&&P.official_plan_files===2092&&P.actual_official_expected_protection_entries===2262,"2092 relative plus 170 absolute protection keys");
 for(const [path,pin]of Object.entries(S.files)){const r=rows.get(root+"/"+path);need(!!r&&r.sha256===pin.sha256&&r.bytes===pin.bytes,"Every strict file restored "+path);}
 need(!R.destinations.some(r=>r.path.startsWith(D+"/hosted_official_runtime/")),"Fresh runtime is disjoint from every frozen original");
 need(rows.get(D+"/hosted_runtime/NATIVE_RUNTIME_READY.json")?.sha256===P.original_runtime_ready.sha256&&P.original_runtime_ready.bytes===4053,"Original READY retained");
 const named={"requirements_sha256":"requirements.json","restorer_sha256":"restore_inputs.py","workflow_sha256":"workflow.yml.draft","diagnostic_printer_sha256":"print_retained_diagnostics.py","official_plan_sha256":"expected/plan.json","wrapper_sha256":"expected/run_first_replay.py","freezer_sha256":"reference/freezer.py","template_sha256":"reference/run_first_replay.py.template","parent_source_inventory_sha256":"history/parent_source_inventory.json","scope_template_review_sha256":"independent_scope_template_review.json"};
 for(const [k,p]of Object.entries(named))need(P[k]===H.sha256(F[p]),"Named-file pin "+k);
 const constants=(s,n)=>{const m=s.match(new RegExp("^"+n+" = '([0-9a-f]{64})'","m"));need(!!m,"Literal "+n);return m[1];};
 need(constants(F["restore_inputs.py"],"REQUIREMENTS_SHA")===H.sha256(F["requirements.json"]),"Restorer requirement literal matches actual named file");
 need(constants(F["run_first_official.py"],"PLAN_SHA")===H.sha256(F["plan.json"]),"Coordinator plan literal matches actual named file");
 const C=F["run_first_official.py"];
 for(const s of ["review['accepted_dependencies'] == 85","review['protected_paths'] == 2132","review['original_protected_paths'] == 1797","len(parent_inventory['files']) == 90","invocation['fresh_endpoint_audits'] == 4","'endpoint_count': 4","len(closure) == 86","plan['official_plan_files'] + 170","EXACT_2132_SOURCE_BOUND_INPUTS_RESTORED","FIRST_SAME_OBJECT_OFFICIAL_REPLAY_AND_FOUR_IMPORTED_AUDITS"])need(C.includes(s),"Current coordinator consumer "+s);
 for(const s of ["ProfileCompactClauseCharacterization","profile_compact_clause_characterization","compact-clause-characterization","== 1895","== 1896","== 2194","== 87","== 89","ONE_ENDPOINT","AND_ONE_IMPORTED_AUDIT"])need(!C.includes(s),"No stale coordinator literal "+s);
 need(C.includes("set(values) <= {'propext', 'Classical.choice', 'Quot.sound'}")&&!C.includes("len(values) > 0"),"Axiom-free endpoint audits allowed");
 need(C.includes("invocation['official_replays'] == 1")&&C.includes("'official_replays': 0")&&C.includes("'source_recompiles': 0"),"One same-object replay and explicit zero source recompiles");
 need(C.includes("need(not evidence.exists()")&&C.includes("need(not ROOT.exists()"),"Original repeat and fresh workspace refusal");
 need(C.includes("for key in ('official_plan_sha256', 'wrapper_sha256', 'freezer_source_review_sha256')"),"Missing freezer peer refuses before restoration");
 const prepared=JSON.parse(F["history/parent_source_inventory.json"]),actual=JSON.parse(F["expected/original_hosted_compile_inventory.json"]),A=new Map(actual.files.map(r=>[r.path,r]));
 need(prepared.files.length===90&&actual.files.length===93,"90 prepared and 93 actual source files distinguished");
 for(const r of prepared.files)need(eq(A.get(r.path),r),"Actual checkout preserves prepared source "+r.path);
 need(P.freezer_source_review_sha256===null||/^[0-9a-f]{64}$/.test(P.freezer_source_review_sha256),"Freezer peer typed pending or genuinely bound");
 for(const k of ["actual_freezer_receipt","actual_official_run","actual_official_job","actual_official_artifact","actual_official_receipt"])need(P[k]===null,"Future actual slot remains null "+k);
 return{schema:"p196-localized-hosted-source-metadata-validation-v1",status:"PASS_SOURCE_TEXT_AND_METADATA_ONLY",checks,check_count:checks.length,subject_program_calls:0,compiler_calls:0,checker_calls:0,freezer_calls:0,restorations:0,decoder_calls:0,original_log_reads:0,archive_reads:0,ref_actions:0};
}