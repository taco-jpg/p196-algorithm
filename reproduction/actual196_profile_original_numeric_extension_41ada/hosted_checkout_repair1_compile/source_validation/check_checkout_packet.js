return function validateCheckoutRepair(data,H) {
 const checks=[],counts={},eq=(a,b)=>JSON.stringify(H.canonical(a))===JSON.stringify(H.canonical(b));
 function check(group,label,ok){counts[group]=(counts[group]||0)+1;checks.push({group,label,pass:!!ok});}
 const O=data.old,N=data.current,C=data.constants,plan=JSON.parse(N["plan.json"]),oldPlan=JSON.parse(O["plan.json"]);
 const req=JSON.parse(N["requirements.json"]),previous=JSON.parse(O["requirements.json"]);
 const inputs=JSON.parse(N["compile_source/harness/execution_inputs.json"]),oldInputs=JSON.parse(O["compile_source/harness/execution_inputs.json"]);
 const inv=JSON.parse(O["compile_source/harness/import_inventory.json"]),contract=JSON.parse(N["compile_source/first_compile_contract.json"]),index=data.index;
 const alias=C.root+"/"+C.D+"/source_api_review.json",dest=new Map(req.destinations.map(r=>[r.path,r])),inputMap=new Map(inputs.protected_files.map(r=>[r.path,r]));
 check("preservation","exact 3967 originals plus one alias",previous.destinations.length===3967&&req.destinations.length===3968&&dest.size===3968);
 check("preservation","original destination sequence unchanged",eq(previous.destinations,req.destinations.filter(r=>r.path!==alias)));
 check("preservation","all 2071 original locators unchanged",Object.keys(req.contents).length===2071&&eq(req.contents,previous.contents));
 check("preservation","original protected sequence unchanged",eq(oldInputs.protected_files,inputs.protected_files.filter(r=>r.path!==alias)));
 check("preservation","original artifacts and runtime unchanged",eq(req.artifacts,previous.artifacts)&&eq(req.runtime,previous.runtime));
 check("preservation","one source-review alias only",!previous.destinations.some(r=>r.path===alias)&&dest.get(alias)?.sha256===oldPlan.source_api_review_sha256&&dest.get(alias)?.bytes===6613);
 check("preservation","byte counts preserve all prior payloads",req.unique_bytes===previous.unique_bytes&&req.required_bytes===previous.required_bytes+6613);
 for(const r of previous.destinations)check("old_destinations",r.path,eq(dest.get(r.path),r));
 for(const r of req.destinations){const c=req.contents[r.content_key],p=inputMap.get(r.path);check("destinations",r.path,!!c&&c.sha256===r.sha256&&c.sha256===r.content_key&&c.bytes===r.bytes&&p?.sha256===r.sha256&&p?.bytes===r.bytes&&r.path.startsWith(C.root+"/"));}
 const expected=new Map(),kinds={};let direct=0,nested=0,directBytes=0;
 function add(row,label){check("original_git_locator",label,row.repository===C.repo&&/^[0-9a-f]{40}$/.test(row.blob)&&/^[0-9a-f]{64}$/.test(row.sha256)&&Number.isInteger(row.bytes)&&row.bytes>=0);const item={sha256:row.sha256,git_blob:row.blob,bytes:row.bytes};check("consistent_git_locator",label,!expected.has(row.sha256)||eq(expected.get(row.sha256),item));expected.set(row.sha256,item);}
 for(const [key,row]of Object.entries(req.contents)){check("payloads",key,key===row.sha256&&Number.isInteger(row.bytes)&&row.bytes>=0&&eq(row,previous.contents[key]));kinds[row.kind]=(kinds[row.kind]||0)+1;if(row.kind==="git_blob"){add(row,key);direct++;directBytes+=row.bytes;}else if(["gzip_decode","zip_member","base64_zip_member"].includes(row.kind)){add(row.carrier,key+"/carrier");nested++;}}
 check("bundle","exact original kinds",eq(kinds,{git_blob:1947,artifact_member:104,gzip_decode:5,zip_member:6,runtime_manifest_field:2,base64_zip_member:7}));
 check("bundle","1947 direct plus six additional carriers",direct===1947&&nested===18&&expected.size===1953&&directBytes===166020921);
 check("bundle","index original requirements",index.origin_requirements.sha256===H.identity(O["requirements.json"]).sha256&&index.origin_requirements.git_blob===H.identity(O["requirements.json"]).git_blob);
 check("bundle","index count and repository",index.repository===C.repo&&index.relative_directory==="checkout_payloads"&&index.entries.length===1953&&index.entry_count===1953);
 const seen=new Set();let total=0,max=0;for(const r of index.entries){check("bundle_entries",r.sha256,!seen.has(r.sha256)&&eq(r,expected.get(r.sha256)));seen.add(r.sha256);total+=r.bytes;max=Math.max(max,r.bytes);}
 check("bundle","exact bounded bytes",total===167102941&&total===index.total_payload_bytes&&max===8313348&&max===index.maximum_payload_bytes);
 const parts=[];for(const r of [...index.entries].sort((a,b)=>a.sha256<b.sha256?-1:a.sha256>b.sha256?1:0))parts.push(H.utf8("100644 "+r.sha256+"\0"),Uint8Array.from(r.git_blob.match(/../g).map(x=>parseInt(x,16))));
 const size=parts.reduce((n,p)=>n+p.length,0),header=H.utf8("tree "+size+"\0"),all=new Uint8Array(header.length+size);all.set(header);let at=header.length;for(const p of parts){all.set(p,at);at+=p.length;}
 check("bundle","independent original Git tree recomputation",H.digest1(all)===index.git_tree&&index.git_tree==="5c600235050276653d56ff89b2ef779ff374aa6f");
 const modules=new Map(inv.modules.map(r=>[r.module,r])),todo=[...inv.direct_p196_imports],reached=new Set();
 check("imports","92 genuine pairs and 93 prospective closure",modules.size===92&&inv.modules.length===92&&inv.accepted_dependency_modules===92&&inv.prospective_total_module_closure===93);
 check("imports","exact accepted direct imports",eq(inv.direct_p196_imports,["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNativeWitness","P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause"]));
 while(todo.length){const n=todo.pop();if(reached.has(n))continue;check("graph",n,modules.has(n));if(!modules.has(n))continue;reached.add(n);todo.push(...modules.get(n).direct_p196_imports);}
 check("imports","exact reachable set and no new target",reached.size===92&&[...modules.keys()].every(n=>reached.has(n))&&!reached.has(inv.module));
 for(const r of inv.modules){check("source_pair",r.module,dest.get(C.root+"/"+r.source)?.sha256===r.source_sha256&&dest.get(C.root+"/"+r.source)?.bytes===r.source_bytes);check("object_pair",r.module,dest.get(C.root+"/"+r.object)?.sha256===r.object_sha256&&dest.get(C.root+"/"+r.object)?.bytes===r.object_bytes);}

 for(const d of data.derivations){
  let text=O[d.path];check("derivative_parent",d.path,H.identity(text).sha256===d.parent.sha256);
  for(const op of d.operations){check("forward",d.path+"/"+op.label+"/before",H.identity(text).sha256===op.before.sha256&&op.old_text.length>0);const positions=[];for(let cursor=0;;){const n=text.indexOf(op.old_text,cursor);if(n<0)break;positions.push(n);cursor=n+op.old_text.length;}check("forward",d.path+"/"+op.label+"/positions",eq(positions,op.input_positions)&&positions.length===op.count);let output="",cursor=0;const out=[];for(const start of positions){output+=text.slice(cursor,start);out.push(output.length);output+=op.new_text;cursor=start+op.old_text.length;}output+=text.slice(cursor);check("forward",d.path+"/"+op.label+"/after",H.identity(output).sha256===op.after.sha256&&eq(out,op.output_positions));text=output;}
  check("forward",d.path+"/complete",text===N[d.path]&&H.identity(text).sha256===d.source.sha256);
  for(const op of [...d.operations].reverse()){for(const start of [...op.output_positions].reverse()){check("inverse",d.path+"/"+op.label+"/"+start,text.slice(start,start+op.new_text.length)===op.new_text);text=text.slice(0,start)+op.old_text+text.slice(start+op.new_text.length);}check("inverse",d.path+"/"+op.label+"/before",H.identity(text).sha256===op.before.sha256);}
  check("inverse",d.path+"/complete",text===O[d.path]);
 }
 const fields={requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",compile_contract_sha256:"compile_source/first_compile_contract.json",dependency_guard_sha256:"require_actual_dependencies.py",workflow_sha256:"workflow.yml.draft"};
 for(const [field,path]of Object.entries(fields))check("named_digest",field,plan[field]===H.identity(N[path]).sha256);
 for(const [field,path]of [["dependency_binding_sha256","dependency_binding.json"],["acceptance_contracts_sha256","acceptance_contracts.json"]])check("named_digest",field,plan[field]===H.identity(O[path]).sha256);
 for(const r of plan.compile_source_files){const p="compile_source/"+r.path,raw=N[p]??O[p],identity=raw===undefined?data.retainedByPath[p]:H.identity(raw);check("prepared_source_pin",p,identity?.sha256===r.sha256&&identity?.bytes===r.bytes);}
 const co=N["run_first_compile.py"],rs=N["restore_inputs.py"],helper=N["compile_source/harness/compile_new_module.py"],installer=N["install_new_source.py"],wf=N["workflow.yml.draft"],printer=N["print_retained_diagnostics.py"];
 function block(s,a,b){const i=s.indexOf(a),j=s.indexOf(b,i+1);return i>=0&&j>i?s.slice(i,j):null;}
 check("provider","entire context and identity gates unchanged",block(co,"def context(","def sanitized_environment(")===block(O["run_first_compile.py"],"def context(","def sanitized_environment("));
 check("provider","same API endpoint allowlist",co.includes("need(relative.startswith(('git/commits/', 'actions/runs')), 'Only dispatch metadata API')"));
 check("provider","one original request with same timeout",block(co,"def api(","def imported(").split(".open(request, timeout=60)").length-1===1);
 check("provider","same success response bound",co.includes("raw = response.read((8 << 20) + 1)")&&co.includes("need(len(raw) <= (8 << 20), 'Bounded metadata response')"));
 check("provider","bounded error JSON and message",co.includes("error_raw = error.read(4096)")&&co.includes("metadata['provider_message'] = message[:500]"));
 check("provider","token, authorization, and URL redaction",co.includes("message.replace(token, '<redacted>')")&&co.includes("github_pat_")&&co.includes("(?:bearer|authorization|token)")&&co.includes("'<url omitted>'"));
 check("provider","only selected numeric headers",co.includes("re.fullmatch('[0-9]{1,20}', value)")&&eq(plan.provider_http_failure_observability.selected_numeric_headers,["X-RateLimit-Limit","X-RateLimit-Remaining","X-RateLimit-Used","X-RateLimit-Reset","Retry-After"]));
 check("provider","no raw JSON or body echo",!co.includes("'error_raw':")&&!co.includes("'error_json':")&&!co.includes("print(error_raw")&&!co.includes("print(error_json"));
 check("provider","same exception stop with attached metadata",co.includes("error.p196_http_metadata = metadata\n        raise")&&co.includes("'provider_http_failure': getattr(error, 'p196_http_metadata', None)"));
 check("provider","same workflow permissions and checkout auth",block(wf,"permissions:","concurrency:")===block(O["workflow.yml.draft"],"permissions:","concurrency:")&&wf.includes("persist-credentials: false")&&!wf.includes(": write"));
 check("restorer","no Git API endpoint, fallback, or retry",!rs.includes("/git/blobs/")&&!rs.includes("def blob_response(")&&!rs.includes("self.opener")&&!rs.includes("time.sleep(")&&rs.includes("'network_fallback': False"));
 check("restorer","no symlinks and regular descriptor",rs.includes("os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW")&&rs.includes("os.O_RDONLY | os.O_NOFOLLOW, dir_fd=directory_fd")&&rs.includes("stat.S_ISREG(source_stat.st_mode)"));
 check("restorer","bounded read detects growth",rs.includes("incoming.read(min(1 << 20, row['bytes'] - count + 1))")&&rs.includes("count <= row['bytes']"));
 check("restorer","exact length SHA256 and Git identity",rs.includes("count == row['bytes'] and h.hexdigest() == row['sha256']")&&rs.includes("git_h.hexdigest() == row['blob']")&&rs.includes("hashlib.sha1(('blob ' + str(row['bytes']) + '\\x00').encode('ascii'))"));
 check("restorer","fresh exclusive local output",rs.includes("with partial.open('xb')")&&rs.includes("os.link(partial, path)"));
 check("restorer","exact current index size and hashes",rs.includes("CHECKOUT_INDEX_SHA = '"+H.identity(data.indexRaw).sha256+"'")&&rs.includes("CHECKOUT_INDEX_BYTES = "+H.identity(data.indexRaw).bytes)&&rs.includes("CHECKOUT_TREE = '"+index.git_tree+"'"));
 check("restorer","index bound before other input operations",rs.indexOf("        restorer.bind_checkout_inputs()")<rs.indexOf("        restorer.download_artifacts()"));
 for(const [a,b]of [["    def stream_file(","    def zip_handle("],["    def zip_handle(","    def zip_member("],["    def zip_member(","    def payload("],["    def payload(","    def download_artifacts("],["    def download_artifacts(","    def restore_runtime("]])check("unchanged_payload_handlers",a,block(rs,a,b)===block(O["restore_inputs.py"],a,b));

 check("mathematics","same original source and endpoint",plan.source_sha256===C.sourceSha&&plan.source_bytes===6994&&eq(plan.endpoints,oldPlan.endpoints)&&plan.endpoint_count===1&&plan.accepted_dependencies===92&&plan.target_closure===93);
 check("mathematics","actual accepted parents unchanged",eq(plan.accepted_parent_evidence,oldPlan.accepted_parent_evidence));
 check("freshness","new package branch workflow state",plan.package===C.prefix&&plan.branch===C.branch&&plan.workflow_path===C.workflow&&co.includes("D = ROOT / '"+C.D+"'")&&rs.includes(C.D+"/"+C.state));
 check("freshness","fresh compile paths, old imported paths preserved",helper.includes(C.staging)&&helper.includes(C.D)&&!helper.includes(C.oldD)&&installer.includes(C.D)&&!installer.includes(C.oldD));
 check("freshness","source-review copy still requires exact restored file",installer.includes("if dst==D/'source_api_review.json':\n  assert dst.is_file() and not dst.is_symlink() and dst.read_bytes()==raw"));
 check("prior_failure","zero-compile original explicitly bound",co.includes(data.failure.sha256)&&co.includes("original['target_compiler_calls'] == 0")&&co.includes("original['actual_object'] is None")&&co.includes("original['original_intake_closed'] is True"));
 check("prior_failure","prior check after provider context before restoration",co.indexOf("    verify_original_failure(package, plan, evidence)")>co.indexOf("    workspace, parent_inventory, provenance = context(")&&co.indexOf("    verify_original_failure(package, plan, evidence)")<co.indexOf("    guard_source = checked("));
 check("resource","same strict command except fresh helper",eq(plan.compiler_command,oldPlan.compiler_command.map(s=>s.replace(C.oldD,C.D)))&&plan.first_timeout_seconds===60&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144);
 check("resource","same strict flags and memory limit",helper.includes('"-j1"')&&helper.includes('"-DwarningAsError=true"')&&helper.includes("resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))"));
 check("resource","both 6994-byte current-source receipt guards",co.includes("source_snapshot = checked(stage / 'source.lean.snapshot', plan['source_sha256'], 6994)")&&co.includes("checked(TARGET, plan['source_sha256'], 6994)"));
 check("resource","one target compile only and successful-stage refusal",plan.hosted_target_compile_limit===1&&helper.includes('raise RuntimeError("reuse successful object")')&&plan.official_replays===0&&plan.old_import_compiles===0&&plan.old_proof_replays===0);
 check("digest_literals","plan",co.includes("PLAN_SHA = '"+H.identity(N["plan.json"]).sha256+"'"));
 check("digest_literals","requirements",rs.includes("REQUIREMENTS_SHA = '"+plan.requirements_sha256+"'"));
 check("digest_literals","contract",installer.includes(H.identity(N["compile_source/first_compile_contract.json"]).sha256));
 check("digest_literals","inputs",helper.includes(H.identity(N["compile_source/harness/execution_inputs.json"]).sha256));
 check("contract","current contract inputs and counts",contract.execution_inputs_sha256===plan.execution_inputs_sha256&&contract.harness_sha256===plan.harness_sha256&&contract.protected_paths===3968&&contract.new_source_review_copies===2&&req.execution_inputs_sha256===plan.execution_inputs_sha256);
 const selections=block(printer,"    selections = [","    emit({'kind': 'OWNED_DIAGNOSTIC_BEGIN'"),oldSelections=block(O["print_retained_diagnostics.py"],"    selections = [","    emit({'kind': 'OWNED_DIAGNOSTIC_BEGIN'");
 const roles=[...selections.matchAll(/\('([^']+)',/g)].map(m=>m[1]);
 check("diagnostic","same exact 23 ordered role expressions",selections===oldSelections&&roles.length===23&&new Set(roles).size===23);
 check("diagnostic","same 4MiB/16MiB/3072 bounds",printer.includes("MAX_FILE_BYTES = 4 * 1024 * 1024")&&printer.includes("MAX_TOTAL_BYTES = 16 * 1024 * 1024")&&printer.includes("CHUNK_BYTES = 3072"));
 check("diagnostic","new protocol and producer identity",printer.includes(C.protocol)&&plan.stdout_diagnostic.schema===C.protocol&&plan.stdout_diagnostic.sha256===H.identity(printer).sha256);
 for(const k of ["actual_compile_receipt","actual_compiled_only_report","actual_object","first_compile_artifact_id","first_compile_job_id","first_compile_run_id","first_compile_source_commit","independent_hosted_review_sha256","new_target_actual_compile_receipt","new_target_actual_object"])check("inert_actuals",k,plan[k]===null);
 for(const r of data.originalManifest.files)check("history",r.path,eq(data.retainedByPath["history/original_first_compile/"+r.path],{...r,path:"history/original_first_compile/"+r.path}));
 const failures=checks.filter(c=>!c.pass);
 return {schema:"p196-original-numeric-extension-checkout-repair-source-metadata-checks-v1",status:failures.length?"FAIL_SOURCE_METADATA":"PASS_SOURCE_METADATA",total_checks:checks.length,passed:checks.length-failures.length,failed:failures.length,counts,failures,all_checks:checks,subject_calls:0,AST_calls:0,restorer_calls:0,compiler_calls:0,checker_calls:0,original_log_reads:0,original_archive_reads:0,original_member_reads:0,decoder_calls:0,workflow_activations:0};
};