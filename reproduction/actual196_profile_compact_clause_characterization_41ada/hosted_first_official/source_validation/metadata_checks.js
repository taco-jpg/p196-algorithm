/* Source/metadata inspection only. No subject import, AST parser, filesystem restoration, proof, or process call. */
function(input,sha256,bytes){
 const checks=[],need=(name,value)=>{checks.push({name,pass:value===true});if(value!==true)throw Error(name);};
 const b=input.build,p=b.plan,req=b.requirements,e=input.expected,base=input.original_requirements,co=b.files['run_first_official.py'],rest=b.files['restore_inputs.py'];
 need('Host plan exact raw hash in coordinator',co.includes("PLAN_SHA = '"+sha256(b.files['plan.json'])+"'"));
 need('Restorer exact requirements hash',rest.includes("REQUIREMENTS_SHA = '"+sha256(b.files['requirements.json'])+"'"));
 for(const[path,key]of [['requirements.json','requirements_sha256'],['restore_inputs.py','restorer_sha256'],['workflow.yml.draft','workflow_sha256'],['print_retained_diagnostics.py','diagnostic_printer_sha256'],['history/parent_source_inventory.json','parent_source_inventory_sha256'],['expected/plan.json','official_plan_sha256'],['expected/run_first_replay.py','wrapper_sha256']])need('Named-file digest '+path,sha256(b.files[path])===p[key]);
 need('Original accepted freezer exact',b.blobs['reference/freezer.py'].sha256===p.freezer_sha256);
 need('Original accepted object exact',p.object_sha256===input.actual.object.sha256&&p.object_bytes===40872);
 need('Original compile receipt exact',p.compile_receipt_sha256===input.actual.compile_receipt.sha256);
 need('Actual 86/87 and one endpoint',p.accepted_dependencies===86&&p.target_closure===87&&p.module_count===1&&p.endpoint_count===1&&p.endpoints.length===1);
 need('Exact qualified endpoint',p.endpoints[0]===input.actual.namespace+'.'+input.actual.endpoints[0]);
 need('Correct direct imports in coordinator',co.includes("['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileSeparatorCharacterization',\n          'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator']"));
 need('No old direct-import literals',!co.includes('ProfileRankSoundness')&&!co.includes('ProfileReachDepth'));
 need('Single actual audit guard',co.includes("invocation['fresh_endpoint_audits'] == 1")&&co.includes("'endpoint_count': 1"));
 need('Original source inventory exact89',JSON.parse(b.files['history/parent_source_inventory.json']).files.length===89&&co.includes("len(parent_inventory['files']) == 89"));
 need('Original compile protection count exact1896',Object.keys(input.receipt.protected_inputs_before).length===1896);
 const rows=new Map(req.destinations.map(r=>[r.path,r]));
 need('2194 unique destinations',rows.size===req.destinations.length&&rows.size===2194);
 need('1327 original and appended payloads',Object.keys(req.contents).length===1327);
 for(const r of req.destinations){need('Typed destination '+r.path,Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{64}$/.test(r.sha256));need('Exact content mapping '+r.path,req.contents[r.content_key].sha256===r.sha256&&req.contents[r.content_key].bytes===r.bytes);}
 for(const r of base.destinations)need('Original destination unchanged '+r.path,JSON.stringify(rows.get(r.path))===JSON.stringify(r));
 for(const[k,v]of Object.entries(base.contents))need('Original payload locator unchanged '+k,JSON.stringify(req.contents[k])===JSON.stringify(v));
 for(const[path,value]of Object.entries(input.receipt.protected_inputs_before))need('Original actual compile protection '+path,rows.get(path)?.sha256===value);
 const ROOT=req.workspace_root,D=ROOT+'/profile_compact_clause_characterization/first_compile';
 need('Fresh runtime isolated',p.new_official_runtime_directory===D+'/hosted_official_runtime'&&!req.destinations.some(r=>r.path===p.new_official_runtime_directory||r.path.startsWith(p.new_official_runtime_directory+'/')));
 need('Original READY exact',rows.get(D+'/hosted_runtime/NATIVE_RUNTIME_READY.json').sha256===input.actual.original_ready.sha256&&rows.get(D+'/hosted_runtime/NATIVE_RUNTIME_READY.json').bytes===4093);
 need('2131 exact strict files',Object.keys(e.plan.files).length===2131&&p.official_plan_files===2131);
 need('2303 includes172 unnormalized imported-pair keys',p.actual_official_expected_protection_entries===2131+172&&co.includes("plan['official_plan_files'] + 172"));
 for(const[path,pin]of Object.entries(e.plan.files))need('Strict pin restored '+path,rows.get(ROOT+'/'+path)?.sha256===pin.sha256&&rows.get(ROOT+'/'+path)?.bytes===pin.bytes);
 for(const[k,v]of Object.entries(e.plan.accepted_module_pins))need('Actual import pair '+k,input.inventory.modules.some(r=>r.module===k&&r.source_sha256===v.source&&r.object_sha256===v.object));
 need('Same object added once to87 closure',Object.keys(e.plan.closures.ProfileCompactClauseCharacterization).length===87&&e.plan.closures.ProfileCompactClauseCharacterization[p.module].object===p.object_sha256);
 for(const row of input.coverage.checks)need('Freezer literal '+row.path,row.pass);
 need('All41 frozen literal reads covered',input.coverage.literal_reads===41);
 need('25 unchanged diagnostic roles',b.files['print_retained_diagnostics.py'].includes("'files_planned': len(selections)")&&input.printer_roles.length===25);
 need('Proof limits unchanged',p.per_stage_timeout_seconds===1200&&p.address_space_limit_bytes===8589934592&&p.lean_threads===1&&p.official_wrapper_invocation_limit===1);
 need('Read-only provider permissions',b.files['workflow.yml.draft'].includes('contents: read\n  actions: read')&&!b.files['workflow.yml.draft'].includes('contents: write'));
 need('Future freezer peer remains null',p.freezer_source_review_sha256===null&&co.indexOf("plan['freezer_source_review_sha256']")<co.indexOf('workspace, parent_inventory, provenance = context('));
 for(const k of ['actual_freezer_receipt','actual_official_run','actual_official_job','actual_official_artifact','actual_official_receipt'])need('Future field remains null '+k,p[k]===null);
 for(const [key,d]of Object.entries(b.derivations)){need('Exact source inverse recorded '+key,d.inverse_exact===true);let txt=input.derivation_outputs[key];for(const ed of [...d.edits].reverse()){need('Inverse exact occurrence '+key+' '+ed.old.slice(0,28),txt.split(ed.new).length-1===ed.count);txt=txt.split(ed.new).join(ed.old);}need('Exact parent hash '+key,sha256(txt)===d.parent_sha256);}
 return {schema:'p196-family-first-official-source-metadata-checks-v1',status:'PASS_SOURCE_ONLY_EXPECTED_BYTES',checks:checks.length,failed_checks:checks.filter(r=>!r.pass),original_paths:1895,actual_compile_paths:1896,restoration_paths:2194,distinct_payloads:1327,strict_plan_files:2131,prospective_protection_keys:2303,accepted_imports:86,target_closure:87,endpoint_count:1,functions_inspected_by_exact_text_only:true,AST_calls:0,subject_calls:0,freezer_calls:0,restorations:0,compiler_calls:0,checker_calls:0,original_log_reads:0,archive_reads:0,ref_actions:0};
}
