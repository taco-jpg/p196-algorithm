"use strict";
function verifyNative2Source(input) {
  const U = new Function(input.byte_utility.source + "\nreturn P196RawDataBytes;")();
  const identity = s => U.rawIdentity(U.utf8Encode(s));
  const git = s => identity(s).computed_git_blob;
  const F = input.source_files, T = input.constants, M = input.manifest, S = input.parent_spec;
  const checks = [], details = {};
  function stable(x) { if (Array.isArray(x)) return "[" + x.map(stable).join(",") + "]"; if (x && typeof x === "object") return "{" + Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",") + "}"; return JSON.stringify(x); }
  const eq = (a,b) => stable(a) === stable(b);
  function check(name, value) { if (!value) throw new Error("FAIL: " + name); checks.push({check:name,status:"PASS"}); }
  function contains(name, s, snippets) { check(name, snippets.every(x=>s.includes(x))); }
  function fn(s,name) { const start=s.indexOf("def "+name+"("); if(start<0) throw Error("Missing function "+name); const end=s.indexOf("\ndef ",start+1); return s.slice(start,end<0?s.length:end); }
  const occurrences = (s,x) => x==="" ? 0 : s.split(x).length-1;
  function apply(s,old,next,positions) { for (const p of [...positions].sort((a,b)=>b-a)) { if(s.slice(p,p+old.length)!==old) throw Error("Inverse position mismatch"); s=s.slice(0,p)+next+s.slice(p+old.length); } return s; }
  function imports(s) { return [...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]); }
  function arity(header) {
    let p=header.match(/^(?:theorem\s+[A-Za-z0-9_]+|example)/)[0].length, total=0;
    while(p<header.length) {
      const ch=header[p]; if(ch===":")break;
      if(!"({[".includes(ch)){p++;continue;}
      const close={"(":")","{":"}","[":"]"}[ch]; let depth=1,j=p+1;
      for(;j<header.length&&depth;j++){if(header[j]===ch)depth++;if(header[j]===close)depth--;}
      if(depth)throw Error("Unclosed Lean binder");
      const b=header.slice(p+1,j-1).match(/^([A-Za-z_][A-Za-z0-9_]*(?:\s+[A-Za-z_][A-Za-z0-9_]*)*)\s*:/);
      if(!b)throw Error("Unrecognized complete binder");
      total+=b[1].trim().split(/\s+/).length;p=j;
    }
    return total;
  }
  check("Exact19 source/data files",Object.keys(F).length===19);
  check("Fifteen runtime/data and four unchanged math/audit copies",Object.keys(F).filter(x=>!x.startsWith("sources/")&&!x.startsWith("audits/")).length===15);
  check("Utility exact reviewed Git identity",git(input.byte_utility.source)==="61094a018a439ca09337395e61977ffd1612c009");
  for(const [name,raw] of Object.entries(F)) check("Full UTF8 identity: "+name,eq(identity(raw),input.source_identities[name]));
  const Cmatch=F["target_constants.py"].match(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/);
  check("Complete exact constants JSON wrapper",Cmatch&&eq(JSON.parse(Cmatch[1]),T));
  check("Literal NULL manifest and exact spec JSON",eq(JSON.parse(F["candidate-inputs.json"]),M)&&eq(JSON.parse(F["foundation-parent-spec.json"]),S));
  check("Frozen two source identities",eq(T.APPLICATION_MODULES.map(m=>T.APPLICATION_BLOBS[m]),["5cd13eac750431f537675684831466c226b25506","210ae1c68db4f26908094d3a831105f7bab9fb85"]));
  check("Exact2 modules/6 ordered endpoints",T.APPLICATION_MODULES.length===2&&new Set(T.APPLICATION_MODULES).size===2&&T.APPLICATION_AUDITS.length===6&&new Set(T.APPLICATION_AUDITS).size===6);
  check("All public result/type/count domains are complete",["APPLICATION_PUBLIC_TYPES","APPLICATION_RESULT_TYPES","APPLICATION_EXPLICIT_ARGUMENT_COUNTS"].every(k=>eq(Object.keys(T[k]).sort(),[...T.APPLICATION_AUDITS].sort())));
  check("Explicit arities8/8/8/8/10/9 total51",eq(Object.values(T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),[8,8,8,8,10,9])&&Object.values(T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS).reduce((a,b)=>a+b,0)===51);
  check("Only accepted Foundation is a project input",eq(T.APPLICATION_IMPORTED_MODULES,[T.FOUNDATION])&&eq(T.APPLICATION_ACCEPTED_MODULES,[T.FOUNDATION])&&eq(T.APPLICATION_STANDARD_IMPORTS,[]));
  const sourceByModule={[T.FOUNDATION]:input.foundation_source};
  for(const row of T.APPLICATION_SOURCE_INPUTS){
    const rel=row.path.slice(T.APPLICATION_PACKET.length+1),raw=F[rel];
    sourceByModule[row.module]=raw;
    check("Unchanged selected source "+row.module,git(raw)===row.git_blob&&identity(raw).bytes===row.bytes&&row.canonical_path==="lean/"+row.module.replaceAll(".","/")+".lean");
  }
  check("Exact3-node source closure",T.APPLICATION_SOURCE_GRAPH.length===3&&eq(T.APPLICATION_SOURCE_GRAPH.map(x=>x.module),[T.FOUNDATION,...T.APPLICATION_MODULES]));
  for(const row of T.APPLICATION_SOURCE_GRAPH)check("Exact imports and source identity "+row.module,eq(imports(sourceByModule[row.module]),row.imports)&&git(sourceByModule[row.module])===row.git_blob&&identity(sourceByModule[row.module]).bytes===row.bytes);
  for(const module of T.APPLICATION_MODULES){
    check("Topological current dependency map "+module,eq(T.APPLICATION_FRESH_DEPENDENCIES[module],T.APPLICATION_IMPORTS[module].filter(d=>T.APPLICATION_MODULES.includes(d)))&&T.APPLICATION_IMPORTS[module].every(d=>d===T.FOUNDATION||T.APPLICATION_MODULES.indexOf(d)<T.APPLICATION_MODULES.indexOf(module)));
    const prints=[...sourceByModule[module].matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1].startsWith("P196.")?x[1]:module+"."+x[1]);
    check("Exact source axioms order "+module,eq(prints,T.APPLICATION_SOURCE_AUDITS[module])&&eq(prints,T.APPLICATION_ENDPOINTS[module]));
  }
  let examples=0, args=0;
  for(const row of T.APPLICATION_IMPORTED_AUDIT_INPUTS){
    const raw=F[row.path.slice(T.APPLICATION_PACKET.length+1)];
    check("Unchanged complete imported audit "+row.module,git(raw)===row.git_blob&&identity(raw).bytes===row.bytes);
    check("Full file example count "+row.module,[...raw.matchAll(/^example\b/gm)].length===row.endpoints.length);
    for(let j=0;j<row.endpoints.length;j++){
      const e=row.endpoints[j],header=T.APPLICATION_PUBLIC_TYPES[e],result=T.APPLICATION_RESULT_TYPES[e],example=header.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
      check("One full source header plus delimiter "+e,header.length>20&&occurrences(sourceByModule[row.module],header+" := by")===1);
      check("Complete nonempty result literal "+e,typeof result==="string"&&result.length>0&&header.endsWith(result));
      check("One exact full imported header plus delimiter "+e,row.full_example_headers[j]===example&&occurrences(raw,example+" := by")===1);
      check("Count complete explicit binders "+e,arity(header)===T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]&&arity(example)===row.explicit_arguments[j]);
      examples++;args+=arity(header);
    }
  }
  check("All6 imported statements preserve51 premises",examples===6&&args===51);
  check("Three nonempty support definitions",T.APPLICATION_SUPPORT_LITERALS.length===3&&T.APPLICATION_SUPPORT_LITERALS.every(x=>x.full_literal.length>0&&x.matching_source_modules.some(m=>sourceByModule[m].includes(x.full_literal))));
  const registry=JSON.parse(F["Registry.json"]),project=registry[T.APPLICATION_PROJECT];
  check("Registry exact owner/root/endpoints",Object.keys(registry).length===1&&project.id===T.APPLICATION_PROJECT&&eq(project.roots,T.APPLICATION_MODULES)&&eq(project.modules,T.APPLICATION_MODULES)&&eq(project.endpoints,T.APPLICATION_AUDITS)&&git(F["Registry.json"])===T.REGISTRY_BLOB);
  check("Registry endpoint module map",eq(project.endpoint_modules,Object.fromEntries(T.APPLICATION_MODULES.flatMap(m=>T.APPLICATION_ENDPOINTS[m].map(e=>[e,m])))));
  const inv=input.inverse;
  check("Complete19-file inverse scope",inv.files.length===19&&eq(inv.files.map(x=>x.file).sort(),Object.keys(F).sort()));
  let stages=0,positions=0;
  for(const p of inv.files){
    let cur=p.before_source;
    check("Inverse baseline identity "+p.file,eq(identity(cur),p.before_identity));
    for(const s of p.stages){
      if(git(cur)!==s.before_git_blob)throw Error("Before stage pin "+p.file);
      const next=apply(cur,s.old,s.new,s.positions);
      if(git(next)!==s.after_git_blob||apply(next,s.new,s.old,s.inverse_positions)!==cur)throw Error("Whole inverse stage "+p.file);
      cur=next;stages++;positions+=s.positions.length;
    }
    check("Complete forward and inverse "+p.file,cur===p.after_source&&cur===F[p.file]&&eq(identity(cur),p.after_identity));
  }
  check("Exact81 stages/91 positioned changes",stages===81&&positions===91);
  for(const p of inv.retained_function_derivations){
    let cur=p.before;
    check("Retained function original body "+p.function,input.baseline_core.source.includes(p.before)&&git(input.baseline_core.source)===p.baseline_git_blob);
    for(const s of p.stages){const a=s.before??s.old,b=s.after??s.new;cur=apply(cur,a,b,s.positions);}
    check("Exact inherited function derivation "+p.function,cur===p.after&&F["restore_inputs.py"].includes(p.after));
  }
  check("Exactly25 inherited canonical/imported changes",inv.retained_function_derivations.length===2&&inv.retained_function_derivations.reduce((n,x)=>n+x.stages.length,0)===25);
  check("Provider and original collector bytes retained literally",git(F["original251-provider.json"])===S.parent.provider_metadata_git_blob&&git(F["original251-collector-summary.json"])===S.parent.collector_summary_git_blob);
  const provider=JSON.parse(F["original251-provider.json"]),summary=JSON.parse(F["original251-collector-summary.json"]);
  const item=provider.artifacts[0];
  check("Exact actual251 provider identity",provider.total_count===1&&provider.artifacts.length===1&&item.id===17913087817&&item.size_in_bytes===1796851896&&item.digest==="sha256:"+S.parent.artifact.sha256&&item.workflow_run.id===51951266794&&item.workflow_run.head_sha===S.parent.source_commit);
  check("Actual251 unaccepted/incomplete scope is explicit",S.parent.conclusion==="failure"&&S.parent.status==="completed"&&S.current_native2.ready===false);
  check("Exact actual251 binding/member/absence metadata",eq(summary.binding,S.parent.binding)&&summary.copied_files===22993&&summary.missing.length===518&&eq(summary.missing,S.parent.expected_missing)&&summary.custody_errors.length===0&&summary.original247_complete===true&&summary.original239_complete===true);
  check("Whole251 ZIP/raw binding exact known pins",S.parent.artifact.bytes===1796851896&&S.parent.artifact.sha256==="1516763ccb6a735ec27f83df431eb05d6fa88487bc603104e80f5d07f3caf3f1"&&S.parent.binding.computed_git_blob==="700fd23dbb66b79c3c94d284cfc1149a6e591a7c"&&S.parent.expected_total_files===22994);
  check("Original239 source/count/binding pins are distinct",S.original239.source_commit==="c556a4e6b998547d83bde0213ac4786c4f48f85e"&&S.original239.binding.computed_git_blob==="a517dc5fa3430eaad81ed8c5aec94ab7471e8de3"&&S.original239.payload_files===22642&&S.original239.total_files===22643);
  check("Fixed nested239 route",S.original239_prefix==="original/original247/original/original239/");
  check("Exactly15 distinct selected raw paths",S.minimum_raw_members.length===15&&new Set(S.minimum_raw_members.map(x=>x.capsule_path)).size===15&&new Set(S.minimum_raw_members.map(x=>x.carrier_member)).size===15);
  for(const r of S.minimum_raw_members){
    check("Selected member custody route "+r.capsule_path,r.capsule_path==="authority/carrier-binding.json"?r.carrier_member==="artifact-bindings.json":r.carrier_member===S.original239_prefix+r.original239_member);
    check("No required current top-level product "+r.capsule_path,r.current_top_level_copy_required!==true);
  }
  const productRows=S.minimum_raw_members.filter(x=>x.role==="unchanged_accepted_product");
  check("Seven old products/14676363 exact bytes",productRows.length===7&&productRows.reduce((n,x)=>n+x.expected.bytes,0)===14676363&&productRows.every(x=>x.install===true));
  check("Exactly8 installation paths",S.minimum_raw_members.filter(x=>x.install===true).length===8&&T.APPLICATION_RETAINED_PRODUCT_PATHS.length===7&&T.APPLICATION_FRESH_PRODUCT_PATHS.length===14);
  check("Complete7 Foundation metadata matches constants",productRows.every(r=>T.FOUNDATION_PRODUCTS.some(p=>p.path===r.capsule_path&&p.bytes===r.expected.bytes&&p.sha256===r.expected.sha256)));
  check("Foundation source exact original8a865",git(input.foundation_source)==="8a865176625283648a8a20dd2411ed77670eb0a2"&&identity(input.foundation_source).sha256===T.FOUNDATION_SOURCE.sha256&&identity(input.foundation_source).bytes===218799);
  check("Accepted Foundation key exact24c10",T.FOUNDATION_KEY==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"&&eq(T.APPLICATION_ACCEPTED_KEYS,{[T.FOUNDATION]:T.FOUNDATION_KEY}));
  const ledgerRow=S.minimum_raw_members.find(r=>r.role==="genuine_original239_ledger");
  check("Original10148 raw ledger preserved/known absence",ledgerRow.expected.bytes===10148&&ledgerRow.expected.computed_git_blob==="f96ff5093e88ba8a05c919b83bb1702bd4e8c43c"&&ledgerRow.copy_original_bytes===true&&ledgerRow.foundation_entry_required_absent===true&&T.FOUNDATION_KNOWN_ABSENT_FROM_PARENT_LEDGER===true);
  const authorityRow=S.minimum_raw_members.find(r=>r.role==="separate_original_foundation_acceptance");
  check("92af fixed member with intentionally binding-derived identity",authorityRow.original239_member===S.original239_to_foundation_authority&&authorityRow.original239_member.endsWith("/92af-active-verification.json")&&eq(authorityRow.expected,{bytes:null,sha256:null,computed_git_blob:null})&&authorityRow.pin_resolution.length>0);
  check("Raw member/archive caps unchanged",S.bounds.single_raw_member_bytes===33554432&&S.bounds.total_raw_member_bytes===67108864&&S.bounds.archive_files===22994&&S.bounds.download_wall_seconds===300);
  for(const [name,raw] of [["authority/original239-verification.json",input.original239_verification_raw],["authority/original239-full-imported-audits.json",input.original239_imported_audits_raw]]){
    const r=S.minimum_raw_members.find(x=>x.capsule_path===name);
    check("Actual saved raw identity "+name,eq(identity(raw),r.expected));
  }
  const original=JSON.parse(input.original239_verification_raw),oldAudits=JSON.parse(input.original239_imported_audits_raw);
  check("Saved original239 is actual18 replay context, not Foundation replay authority",original.status==="passed"&&original.source_commit===S.original239.source_commit&&original.phases.kernel_replay.requested_replay_count===18&&!Object.hasOwn(original.phases.kernel_replay.accepted_module_keys,T.FOUNDATION));
  check("Actual239 source binding includes exact Foundation SHA",original.source_modules_sha256[T.FOUNDATION]===T.FOUNDATION_SOURCE.sha256);
  check("Saved imported report has29 full examples and441 records",oldAudits.full_example_count===29&&Object.keys(oldAudits.all441_product_fingerprints_before).length===441&&Object.keys(oldAudits.all441_product_fingerprints_after).length===441);
  for(const p of T.FOUNDATION_PRODUCTS)check("Both historical product identities "+p.path,["all441_product_fingerprints_before","all441_product_fingerprints_after"].every(k=>oldAudits[k][p.path].bytes===p.bytes&&oldAudits[k][p.path].sha256===p.sha256));
  check("Raw historical JSON is not reconstructed from rounded JS stats",input.qualification.raw_json_reserialized===false&&F["foundation_authority.py"].includes('import sys')&&!F["foundation_authority.py"].includes("json.dumps"));
  const core=F["restore_inputs.py"],auth=F["foundation_authority.py"],fetch=F["fetch_foundation_parent.py"],collect=F["collect_evidence.py"],pre=F["preflight.py"],runner=F["run_imported_audits.py"],workflow=F["workflow.yml"];
  check("Exact23 core functions",[...core.matchAll(/^def /gm)].length===23);
  check("Exact8 read-only admission functions",[...auth.matchAll(/^def /gm)].length===8);
  contains("Binding count correction preserves old/new schemas",auth,['len(outer_files) == outer["copied_files"] == p["expected_payloads"]','_binding_file_records(outer, "Original251", p["expected_payloads"])','_binding_file_records(original, "Original239", old["payload_files"])']);
  contains("Admission known/raw identity and full-binding checks",auth,["_identity_pin","selected_expected_records","c.record(raw)","MAX_RAW = 32 * 1024 * 1024","MAX_TOTAL = 64 * 1024 * 1024"]);
  contains("Admission ordinary original completion/replay authority",auth,['def _complete_report','replay["module_count"] == len(replay["accepted_module_keys"])','replay["incomplete_count"] == 0','t.FOUNDATION_KEY']);
  check("Read-only admission has no network/compiler/install invocation",!/\b(?:urlopen|requests\.|subprocess\.|exec\(|eval\(|shutil\.copy)/.test(auth));
  contains("Safe exact archive single-intake transport",fetch,['archive_endpoint_request_count"] = 1','archive_transfer_count"] = 1','current_parent_acquisitions"] = 1','old_provider_acquisitions','os.O_EXCL | os.O_NOFOLLOW','zipfile.ZipFile','selected_raw_files": 15']);
  check("One original archive endpoint call and no retry implementation",occurrences(fn(fetch,"main"),"_archive_response(token)")===1&&!/retry|Retry/.test(fetch));
  contains("Whole archive and selected member bounds enforced",fetch,['parent["artifact"]["bytes"]','parent["artifact"]["sha256"]','expected_total_files','MAX_TOTAL','MAX_RAW']);
  contains("Fresh direct admission precedes installation",fn(core,"prepare_restore_admit"),["a.authenticate_foundation(root, view)","validate_acquisition(tmp, archive, authority)","install_exact(root, name, raw)"]);
  check("Direct fresh authentication order",fn(core,"prepare_restore_admit").indexOf("a.authenticate_foundation(root, view)")<fn(core,"prepare_restore_admit").indexOf("install_exact(root, name, raw)"));
  contains("Only8 selected inputs can be installed",fn(core,"install_exact"),["set(APPLICATION_RETAINED_PRODUCT_PATHS) | {LEDGER}","os.O_EXCL | os.O_NOFOLLOW",'regular_bytes(root, name) == raw']);
  contains("After independently reauthenticates before interpreting current receipts",fn(core,"finish_after_and_check"),["authority = a.authenticate_foundation(root, view)","validate_intake(root, tmp, manifest_raw, manifest, authority)","validate_current_canonical(root, tmp, manifest, authority)","validate_full_imported(root, tmp, canonical)"]);
  contains("Current acquisition rehashes fullZIP independently",fn(core,"validate_acquisition"),["identity = f.archive_identity(archive)",'download["archive"] == identity','selection["files"] == authority["records"]']);
  contains("Current ledger is exact old plus only two actual FIRST keys",fn(core,"validate_current_canonical"),['ledger == {**parent["ledger"], **keys}','FOUNDATION not in parent["ledger"] and FOUNDATION not in ledger','replay["accepted_module_keys"] == keys','== 2','"accepted_unchanged_count"']);
  contains("Complete old7 and final21 byte/stat preservation",core,["old_after == intake[\"installed_dependency_fingerprints\"]","all7_product_fingerprints_before","all7_product_fingerprints_after","all21_product_fingerprints_after"]);
  contains("Imported comparison uses postcanonical current epoch",fn(core,"validate_full_imported"),['before == after == canonical["final_fingerprints"]','receipt["ledger_before"] == receipt["ledger_after"] == record(canonical["ledger_raw"])','len(rows) == 2','"ALL_SIX_FULL_IMPORTED_EXAMPLES_PASSED"']);
  contains("Full acceptance retained and compact stdout bounded",core,['acceptance_pin = write_receipt(acceptance_path, result)','"COMPACT_NATIVE2_ACCEPTANCE_V1"','len(text.encode("utf-8")) < 200000']);
  check("Current owner uses exact47438 checkout registry",core.includes('"git_blob": "47438c0ba613448b9180b9e8dd20017d7324a369"')&&git(input.current_owner.source)==="47438c0ba613448b9180b9e8dd20017d7324a369");
  check("Protected canonical verifier byte-exact10fbd",git(input.canonical_verifier.source)==="10fbd2b28ebef21370adac7f9a18f0a91632b5d3");
  for(const [name,pin] of Object.entries(input.helper_blobs))check("Exact helper closure "+name,git(F[name])===pin&&core.includes(JSON.stringify(name)+": "+JSON.stringify(pin)));
  check("All11 helpers and own core bound by manifest",Object.keys(input.helper_blobs).length===11&&eq(M.helper_blobs,input.helper_blobs)&&M.restorer_source_git_blob===git(core));
  const expected={
    schema:"p196-ten-thirteen-fourteen-eighteen-native2-application-v1",base_commit:null,restorer_source_git_blob:git(core),
    packet:T.APPLICATION_PACKET,runtime:T.APPLICATION_RUNTIME,registry_key:T.APPLICATION_PROJECT,registry_path:"lean/registry.d/"+T.APPLICATION_PROJECT+".json",workflow_path:T.APPLICATION_WORKFLOW,
    targets:T.APPLICATION_SOURCE_INPUTS,endpoints:T.APPLICATION_AUDITS,imported_audit_inputs:T.APPLICATION_IMPORTED_AUDIT_INPUTS,audit_explicit_argument_counts:T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,audit_public_types:T.APPLICATION_PUBLIC_TYPES,audit_result_types:T.APPLICATION_RESULT_TYPES,source_audit_declarations:T.APPLICATION_SOURCE_AUDITS,allowed_standard_imports:T.APPLICATION_STANDARD_IMPORTS,fresh_module_dependencies:T.APPLICATION_FRESH_DEPENDENCIES,source_graph:T.APPLICATION_SOURCE_GRAPH,full_support_literals:T.APPLICATION_SUPPORT_LITERALS,
    expected_new_modules:2,expected_new_builds:2,expected_first_replays:2,expected_full_endpoints:6,expected_explicit_arguments:51,expected_retained_modules:1,expected_retained_products:7,expected_installed_files_including_genuine_ledger:8,expected_fresh_products:14,expected_final_products:21,expected_imported_modules:1,retained_modules:T.APPLICATION_ACCEPTED_MODULES,retained_accepted_keys:T.APPLICATION_ACCEPTED_KEYS,required_foundation_source:T.FOUNDATION_SOURCE,required_foundation_products:T.FOUNDATION_PRODUCTS,current_foundation_owner:{path:"lean/registry.json",git_blob:"47438c0ba613448b9180b9e8dd20017d7324a369"},original239_genuine_ledger:T.ORIGINAL239_LEDGER,original_parent_selection:S,old_original_provider_acquisitions:0,current_parent_acquisitions:1,separate_capsule_acquisitions:0,complete_parent_archive_retention_required:true,helper_blobs:input.helper_blobs,protected_control_sha256:T.CONTROL_PINS,protected_control_paths:T.CONTROLS,source_assembly_index:T.SOURCE_ASSEMBLY_INDEX,source_peer_index:T.SOURCE_PEER_INDEX,canonical_verifier:T.CANONICAL_VERIFIER,source_validator:T.SOURCE_VALIDATOR,resource_limits:T.RESOURCE_LIMITS,ledger_policy:"COPY_ORIGINAL239_RAW_BYTES;ADD_ONLY_TWO_ACTUAL_FIRST_KEYS;FOUNDATION_STAYS_ABSENT",original_proof_reexecution_allowed:false,current_runtime_authority:{source_commit:null,run_id:null,job_id:null,receipt:null,keys:null,ready:false}
  };
  check("Complete52-field manifest domain",Object.keys(expected).length===52&&eq(Object.keys(expected).sort(),Object.keys(M).sort()));
  for(const k of Object.keys(expected))check("Independently derived manifest field "+k,eq(M[k],expected[k]));
  contains("Preflight exact immediate base and attempt1",pre,['GITHUB_RUN_ATTEMPT','== "1"','base_commit','expected_manifest','check_output']);
  contains("Preflight exact canonical additions and active copy",pre,["APPLICATION_SOURCE_INPUTS","APPLICATION_WORKFLOW",'manifest["registry_path"]',"workflow.yml","candidate-inputs.json"]);
  contains("Preflight rejects existing fresh target products",pre,["for path in t.build_paths(module):","not (root / path).exists() and not (root / path).is_symlink()"]);
  for(const [name,pin] of Object.entries(input.workflow_pins))check("Workflow exact literal pin "+name,git(F[name])===pin&&workflow.includes(pin));
  check("Workflow own source omitted from circular helper map",!Object.hasOwn(input.helper_blobs,"workflow.yml")&&!Object.hasOwn(input.helper_blobs,"candidate-inputs.json"));
  contains("Workflow distinct noncancelling serial limits",workflow,["cancel-in-progress: false","timeout 300","ulimit -v 8388608","ulimit -t 1800",'LEAN_NUM_THREADS: "1"',"timeout 1800"]);
  contains("Workflow same canonical verifier and exact root scope",workflow,["python3 -B tools/verify.py",'KERNEL_REPLAY_BATCH_SIZE: "1"',"run_imported_audits.py","check.py","collect_evidence.py"]);
  contains("Workflow always retains complete artifact",workflow,["if: always()","compression-level: 0","include-hidden-files: true","retention-days: 30"]);
  contains("Imported runner exact2/6/51 and21 fields",runner,["ALL_SIX_FULL_IMPORTED_EXAMPLES_PASSED","all21_product_fingerprints_before","all21_product_fingerprints_after","full_example_count","900","60"]);
  check("Imported runner does not request object output",!/\[\s*["']-o["']|["']--o=["']|["']--output["']/.test(runner));
  contains("Imported runner owned process group and cleanup",runner,["start_new_session=True","os.killpg","except BaseException:","output, cleanup = stop_group(process)","unexpected_residual_group"]);
  contains("Collector keeps unverified link before hash",fn(collect,"preserve_archive"),["UNVERIFIED_RAW_DIAGNOSTIC_NOT_ACCEPTANCE_AUTHORITY","os.link(source, target, follow_symlinks=False)","target = link_before_hash(archive, name)","identity = f.archive_identity(target, remaining)","promote(target, name, identity, True)"]);
  check("Archive link precedes full hash",fn(collect,"preserve_archive").indexOf("target = link_before_hash(archive, name)")<fn(collect,"preserve_archive").indexOf("identity = f.archive_identity(target, remaining)"));
  check("Partial link precedes hash too",fn(collect,"preserve_archive").indexOf("target = link_before_hash(partial, name)")<fn(collect,"preserve_archive").indexOf("sha = hashlib.sha256()"));
  contains("Unverified diagnostics never count as authenticated files",collect,["UNVERIFIED = {}",'"unverified_diagnostic_files": dict(sorted(UNVERIFIED.items()))',"actual == set(FILES) | set(UNVERIFIED) | {\"artifact-bindings.json\"}",'"native_acceptance_claimed_by_collector": False']);
  contains("Acquisition counter starts unknown and is read first",collect,["CURRENT_ACQUISITIONS = None",'("acquisition_accounting", preserve_acquisition_accounting)','"current_parent_acquisition_count_known": CURRENT_ACQUISITIONS is not None','"current_parent_acquisition_upper_bound": 1']);
  check("Accounting first in failure-isolated collection loop",fn(collect,"main").indexOf('"acquisition_accounting"')<fn(collect,"main").indexOf('"whole_original_archive"'));
  contains("Small raw receipt copied before counter parsing",fn(collect,"preserve_acquisition_accounting"),["target.write_bytes(raw)","FILES[name] = c.record(raw)",'receipt = c.parse_json(raw, "Current download accounting")',"type(count) is int and count in (0, 1)"]);
  check("No late reset or default measured zero",!collect.includes("CURRENT_ACQUISITIONS = 0")&&!fn(collect,"preserve_current").includes("CURRENT_ACQUISITIONS"));
  const pub=input.publication;
  check("Publication exact19 source paths/pins",pub.selected_runtime_files.length===19&&pub.selected_runtime_files.every(r=>{const n=r.path.slice(T.APPLICATION_PACKET.length+1);return F[n]!==undefined&&r.computed_git_blob===git(F[n])&&r.bytes===identity(F[n]).bytes;}));
  check("Exact five activation paths",pub.activation.paths.length===5&&pub.activation.exact_changed_path_count===5&&new Set(pub.activation.paths.map(x=>x.path)).size===5);
  check("Activation preserves NULL future base/authority",pub.activation.base_commit===null&&pub.activation.actual_future_source===null&&pub.activation.run===null&&pub.activation.artifact===null&&S.current_native2.ready===false);
  check("No source-only validation is presented as native",input.qualification.python_execution===0&&input.qualification.lean_execution===0&&input.qualification.controller_execution===0&&input.qualification.ref_mutations===0&&input.qualification.current251_archive_acquisitions===0);
  check("Unknown raw objects remain unclaimed",input.qualification.original239_ledger_bytes_locally_available===false&&input.qualification.original92af_raw_report_locally_available===false&&input.qualification.current251_full_binding_locally_available===false);
  function domainsValid(c){return ["APPLICATION_PUBLIC_TYPES","APPLICATION_RESULT_TYPES","APPLICATION_EXPLICIT_ARGUMENT_COUNTS"].every(k=>eq(Object.keys(c[k]).sort(),[...c.APPLICATION_AUDITS].sort()))&&c.APPLICATION_AUDITS.every(e=>typeof c.APPLICATION_RESULT_TYPES[e]==="string"&&c.APPLICATION_RESULT_TYPES[e].length>0);}
  for(const endpoint of T.APPLICATION_AUDITS){const bad=JSON.parse(JSON.stringify(T));delete bad.APPLICATION_RESULT_TYPES[endpoint];check("Missing result entry rejected: "+endpoint,!domainsValid(bad));}
  for(const endpoint of T.APPLICATION_AUDITS){const bad=JSON.parse(JSON.stringify(T));bad.APPLICATION_RESULT_TYPES[endpoint]="";check("Empty result literal rejected: "+endpoint,!domainsValid(bad));}
  function countValid(binding,count,current){return binding.files===count&&(!current||(Number.isInteger(binding.copied_files)&&binding.copied_files===count));}
  check("Historical absent copied_files accepted only with explicit22642 scope",countValid({files:22642},22642,false));
  check("Current absent copied_files rejected",!countValid({files:22993},22993,true));
  check("Historical wrong member count rejected",!countValid({files:22641},22642,false));
  check("Current wrong member counter rejected",!countValid({files:22993,copied_files:22992},22993,true));
  check("Explicit current count22993 accepted",countValid({files:22993,copied_files:22993},22993,true));
  details.scope={modules:2,builds:2,FIRST:2,source_endpoints:6,imported_examples:6,arguments:51,retained_products:7,installed_files:8,final_products:21};
  details.inverse={files:19,stages,positions,inherited_function_stages:25};
  details.source_identities=input.source_identities;
  details.parent={artifact_id:17913087817,raw_members:15,payloads:22993,total_files:22994,whole_archive_acquisitions_in_this_source_review:0};
  details.qualification=input.qualification;
  return {schema:"p196-native2-author-source-verification-v1",status:"PASS_SOURCE_ONLY",count:checks.length,checks,details};
}
