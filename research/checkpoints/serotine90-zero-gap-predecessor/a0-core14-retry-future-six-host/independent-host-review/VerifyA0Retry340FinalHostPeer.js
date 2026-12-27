function verifyA0Retry340FinalHostPeer(input,U) {
 const checks=[],check=(name,ok,detail)=>{if(!ok)throw Error(name+": "+detail);checks.push({name,status:"PASS",detail});};
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const eq=(a,b)=>U.equalLosslessValues(a,b),enc=o=>JSON.stringify(o,null,2)+"\n";
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 check("input",input.schema==="p196-a0-retry-actual340-final-independent-input-v1","Complete source-only review input; no original execution fixture.");
 check("held-whole-review",id(enc(input.prior_peer_input)).computed_git_blob==="7cc2ccf303420d25f9ac1882e1c43914add0a1ef"&&
   id(input.prior_peer_verifier).computed_git_blob==="a5847ef6f7374309b9ab2c56cc9d5a6c3e8ddb29"&&
   id(enc(input.prior_peer_result)).computed_git_blob==="50573e5d8addfb81b23df587bb6de0dcecb8fb04"&&input.prior_peer_result.checks_passed===82,
   "The completed whole-host82 boundary read and full executable input are immutable history; its missing LOG-export limitation is explicit.");
 check("no-old-rerun",input.prior_peer_not_reexecuted===true&&input.native_or_provider_fixture===null,
   "This final verifier does not rerun the previous82, author111/58/24, component or prefix suites.");
 check("export-input",id(enc(input.export_author_input)).computed_git_blob==="b2707b8613791740d99b86dffd43782c0dcf0e35",
   "The exact complete five-pair exporter source delta is supplied.");
 check("final-index",id(enc(input.final_author_index)).computed_git_blob==="92fc01f9cd1710c80d037b5ff4129f0bb66b2bab",
   "Final selected author consolidation is fixed.");
 check("contract",id(enc(input.frame_contract)).computed_git_blob==="7cf18e5b15c1fb396db17a099b462ad2ad48d6ef",
   "The complete separate-prefix framing and assembly contract is exact.");
 check("export40",input.export_author_reproduction.exact===true&&input.export_author_reproduction.checks===40&&
   input.export_author_reproduction.runs===1&&input.export_author_reproduction.record.computed_git_blob==="d7efa6531ffde2ee60d0fd133495fdf3ee42a3a5",
   "The new40-check source delta was reproduced exactly once; no actual exporter execution is claimed.");
 const A=input.prior_peer_input.author_full,D=input.export_author_input.inverse;
 const selected=new Map(A.generic_input.inverse.files.map(f=>[f.path,f.after]));
 for(const f of A.actual340_binding_input.delta.files)selected.set(f.path,f.after);
 for(const f of input.prior_peer_input.correction_author_full.inverse.files)selected.set(f.path,f.after);
 check("delta-counts",D.files.length===5&&D.full_pairs===5&&D.stages===11&&D.positions===12,"Only five control files change, with complete eleven-stage/twelve-position inverses.");
 for(const [j,f]of D.files.entries()){
   check("pair"+j+"-before",selected.get(f.path).body===f.before.body&&eq(id(f.before.body),pin(f.before.record))&&eq(id(f.after.body),pin(f.after.record)),
     "The new exporter begins at the exact selected whole-host82 predecessor.");
   let body=f.before.body;
   for(const st of f.stages){
     if(st.offset_units!=="UTF16_CODE_UNITS"||!st.old||!eq(id(body),pin(st.before)))throw Error("stage before");
     const positions=[];let p=0;
     while((p=body.indexOf(st.old,p))>=0){positions.push(p);p+=st.old.length;}
     if(!eq(positions,st.positions))throw Error("positions");
     for(const at of positions.slice().reverse())body=body.slice(0,at)+st.new+body.slice(at+st.old.length);
     if(!eq(id(body),pin(st.after)))throw Error("stage after");
   }
   check("pair"+j+"-forward",body===f.after.body,"All positioned edits reproduce the complete final source.");
   for(const st of f.stages.slice().reverse()){
     const positions=st.positions.map((p,k)=>p+k*(st.new.length-st.old.length));
     for(const at of positions.slice().reverse()){
       if(body.slice(at,at+st.new.length)!==st.new)throw Error("reverse span");
       body=body.slice(0,at)+st.old+body.slice(at+st.new.length);
     }
   }
   check("pair"+j+"-reverse",body===f.before.body,"Full exact predecessor is recovered without reconstructing omitted source.");
   selected.set(f.path,f.after);
 }
 const one=s=>{const rows=[...selected].filter(([p])=>p.endsWith(s));if(rows.length!==1)throw Error("unique "+s);return {path:rows[0][0],...rows[0][1]};};
 const H=one("/a0_retry_host.py"),S=one("/host-spec.json"),Q=one("/compact_companion.py"),W=one("/workflow.inactive.yml"),ACT=one("/run-activation.json");
 const h=H.body,s=JSON.parse(S.body),q=Q.body,w=W.body,act=JSON.parse(ACT.body);
 const before=suffix=>D.files.find(f=>f.path.endsWith(suffix)).before.body;
 const oldSpec=JSON.parse(before("/host-spec.json")),cfg=s.host_binding_export;
 check("fixed-selected",id(h).computed_git_blob==="dbe3ead432e4b5d4e9ebf0c918c1037e26b9296b"&&
   id(S.body).computed_git_blob==="daf6d0ab57aab490ca1a65a8c306265e4ca9493c"&&
   id(q).computed_git_blob==="42630a1aa9ad9db712a0ba8f8c459232a46c2821"&&
   id(w).computed_git_blob==="3a91d63ac3a39256da04a44be7d71055df0059da"&&
   id(ACT.body).computed_git_blob==="413e3f08593e0c450cca238f7c1a9135906fddaa",
   "All final control-file identities are fixed.");
 check("nine-unchanged-inputs",[...selected].filter(([p])=>!D.files.some(f=>f.path===p)).length===9&&
   one("/a0_core14.py").record.computed_git_blob==="78029eaa92cb8ab22e7c04bf6cf1169d8594c60f"&&
   one("/scope.json").record.computed_git_blob==="8e1f7e5f25ccd42d6a7b836a36db3ab7e6819b94",
   "Eight exact component files and the vetted transport helper remain literal.");
 const specWithoutExport={...s,output_raw_contract:oldSpec.output_raw_contract};delete specWithoutExport.host_binding_export;
 check("spec-only-export",eq(specWithoutExport,oldSpec),"No parent authority, native scope, resource ceiling, source or strict context changes.");
 const knownRaw={...s.output_raw_contract};delete knownRaw.host_binding_export;knownRaw.host_binding_status=oldSpec.output_raw_contract.host_binding_status;
 check("native31-contract",eq(knownRaw,oldSpec.output_raw_contract)&&eq(s.output_raw_contract.host_binding_export,cfg)&&
   s.output_raw_contract.success_files===31&&s.output_raw_contract.output_verifier==="70a49655cd73cb4afc3c0193911a2b9ab07b141b",
   "Native31 and its actual verifier are unchanged; these are two additional host originals.");
 check("exact-two",eq(cfg.members,["receipts/current-component-binding.json","receipts/materialized-component-binding.json"])&&
   cfg.maximum_files===2&&cfg.prefix==="A0_HOST_BINDING"&&cfg.receipt==="receipts/component-bindings-export.json",
   "No other path, source, stream or provider record is eligible for this exporter.");
 check("caps",cfg.per_file_bytes===1048576&&cfg.total_original_bytes===2097152&&cfg.console_bytes===4194304&&
   cfg.chunk_raw_bytes===12288&&cfg.chunk_base64_bytes===16384&&cfg.wall_seconds===20&&cfg.first_transfer_id===8200000000,
   "Two-file, per-file, raw-total, console, chunk and cooperative time bounds are fixed.");
 check("zero-credit",["native31_members_added","original_bytes_rewritten","missing_originals_synthesized","provider_requests","native_processes"].every(k=>cfg[k]===0),
   "No native31 additions, synthesized bindings, original rewrites, provider or native process.");
 const start=h.indexOf("\ndef export_original_component_bindings(spec, out):"),end=h.indexOf("\ndef collect(spec):");
 check("single-exporter",start>=0&&end>start&&h.indexOf("\ndef export_original_component_bindings(",start+1)<0,"One bounded separate original-binding exporter.");
 const E=h.slice(start,end),C=h.slice(end,h.indexOf("\ndef main():"));
 check("no-follow-original-reader",E.includes('file_record(path, cfg["per_file_bytes"], keep=True, tick=remaining)')&&
   E.includes('require(identity(raw) == record')&&E.includes('path = out / safe_relative(member)'),
   "The unchanged nofollow/epoch-safe reader supplies genuine complete bytes from the two fixed saved originals.");
 const transport=input.export_author_input.transport.raw;
 const fstart=transport.indexOf("def file_record("),fend=transport.indexOf("\ndef ",fstart+1),FR=transport.slice(fstart,fend);
 check("reader-epoch",id(transport).computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"&&
   FR.includes("os.O_NOFOLLOW")&&FR.includes("fingerprint")&&FR.includes("tick()"),
   "The full exact reused reader enforces regular/no-link/unchanged epochs and bounded chunk reads.");
 check("missing-is-absent",E.includes('if not path.exists() and not path.is_symlink():\n            missing.append(member)\n            continue')&&
   E.includes('"missing_originals": missing')&&E.includes('"missing_originals_synthesized": 0'),
   "A missing materialized binding after failure stays absent; no empty or substituted original is emitted.");
 check("raw-not-json-reserialized",E.includes("base64.b64encode(part).decode(\"ascii\")")&&
   !E.includes("json.loads(")&&E.includes('part = raw[number * cfg["chunk_raw_bytes"]:(number + 1) * cfg["chunk_raw_bytes"]]'),
   "Frames contain exact file bytes, never a reserialized original binding.");
 check("frame-join",E.includes('transfer = cfg["first_transfer_id"] + ordinal')&&
   E.includes('"member": member, "record": record, "chunks": chunks')&&E.includes('emit("BEGIN", header)')&&
   E.includes('"index": number, "count": chunks, "base64": encoded')&&
   E.includes('emit("COMPLETE", {**header, "status": "COMPLETE_ORIGINAL_BYTES"})'),
   "Fixed distinct IDs, complete identities, counts and indices allow strict BEGIN/CHUNK/COMPLETE joins.");
 check("only-complete-records",E.indexOf('files[member] = record')>E.indexOf('emit("COMPLETE"')&&
   E.includes('except BaseException as error:\n            errors.append('),
   "An interrupted or partial transfer does not enter the complete-file map.");
 check("budget-enforcement",E.includes('total += len(raw)')&&E.includes('total <= cfg["total_original_bytes"]')&&
   E.includes('len(encoded) <= cfg["chunk_base64_bytes"]')&&E.includes('emitted + size <= cfg["console_bytes"]')&&
   E.includes('time.monotonic() - started < cfg["wall_seconds"]')&&E.includes("print(line, flush=True)"),
   "Raw, encoded, console and elapsed bounds are checked during the fixed export.");
 check("retained-export-report",E.includes('record = new_json(out / cfg["receipt"], report, out)')&&
   E.includes('emit("EXPORT", {"schema": cfg["schema"], "receipt": cfg["receipt"],')&&
   E.includes('"record": record, "report": report')&&C.includes('"observed_original_component_bindings_export": files.get(spec["host_binding_export"]["receipt"])'),
   "The separate retained summary is byte-identified in LOG and complete primary custody.");
 check("before-large-hash",C.indexOf('exported = export_original_component_bindings(spec, out)')>
   C.indexOf('counts = {k: observed[k] for k in names}')&&
   C.indexOf('exported = export_original_component_bindings(spec, out)')<C.indexOf('for directory, dirs, names in os.walk(out'),
   "Small original bindings export after the measured request counter and before potentially large preservation hashes.");
 check("export-error-partial",C.includes('if exported["export_errors"]:')&&
   C.includes('errors.append({"phase": "original-component-bindings-export"')&&
   C.includes('"COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY"'),
   "Export failure propagates to honest partial collection; it cannot silently grant full custody.");
 check("export-no-network",!/\b(?:urllib|subprocess|requests|eval|exec)\b/.test(E)&&!E.includes("token")&&!E.includes("http"),
   "The exporter reads fixed local originals only; no signed URL, token, provider or native call.");
 const hostFile=D.files.find(f=>f.path===H.path);
 check("host-only-bounded-edits",hostFile.stages.length===5&&hostFile.stages[0].old==="import ast\n"&&
   hostFile.stages[0].new==="import ast\nimport base64\n"&&
   hostFile.stages[2].old==="\ndef collect(spec):"&&
   hostFile.stages[3].new.includes("export_original_component_bindings(spec, out)")&&
   hostFile.stages[4].new.includes("observed_original_component_bindings_export"),
   "Only the import, exact spec pin, exporter, collection call and receipt pointer are added.");
 check("binding-methods-unchanged",h.slice(h.indexOf("    def actual_component_binding("),h.indexOf("\ndef export_original_component_bindings("))===
   before("/a0_retry_host.py").slice(before("/a0_retry_host.py").indexOf("    def actual_component_binding("),before("/a0_retry_host.py").indexOf("\ndef collect(")),
   "Actual root/effective binding construction, native preparation/run/close and all caller limits remain literal.");
 check("key-repair-retained",h.includes('binding["A0_native_objects_installed_into_six"]')&&!h.includes('binding["A0_objects_installed_into_six"]'),
   "The exact primary-binding schema correction remains in the final host.");
 check("selector-only-pin",q===before("/compact_companion.py").replace("HOST = "+JSON.stringify(id(before("/a0_retry_host.py"))),"HOST = "+JSON.stringify(id(h))),
   "Bounded companion selection semantics remain unchanged and already retain the receipts prefix.");
 let expectedW=before("/workflow.inactive.yml");
 for(const f of [H,S,Q])expectedW=expectedW.replaceAll(id(before("/"+f.path.split("/").pop())).computed_git_blob,id(f.body).computed_git_blob);
 check("workflow-only-pins",w===expectedW,"No workflow permission, job limit, stage or upload-route change.");
 const oldAct=JSON.parse(before("/run-activation.json")),expectedAct={...oldAct,controller_git_blob:id(h).computed_git_blob,
   spec_git_blob:id(S.body).computed_git_blob,selector_git_blob:id(q).computed_git_blob,workflow_git_blob:id(w).computed_git_blob};
 check("inactive",eq(act,expectedAct)&&act.state==="INACTIVE_SOURCE_ONLY"&&act.base_commit===null&&
   act.root_host_review===null&&act.fresh_carrier_clearance===null,
   "Only current source identities propagate; Root base/review/clearance remain NULL.");
 check("truthful-parent-and-scope",s.parent.observed_host_status==="FAILED_NO_FULL_SIX_MODULE_ACCEPTANCE"&&
   s.parent.observed_acceptance_present===false&&eq(s.strict_input_selection,oldSpec.strict_input_selection)&&
   eq(s.companion.preserved_parent_current_prefixes,oldSpec.companion.preserved_parent_current_prefixes)&&
   eq(s.component.prior_budget,oldSpec.component.prior_budget),
   "Parent failure, strict25/60 A0 context, external admitted SixthOne custody and prior11/11/1200 budget are unchanged.");
 check("frame-contract-joins",eq(input.frame_contract.caps,cfg)&&
   eq(input.frame_contract.separate_original_members,cfg.members)&&input.frame_contract.native31_count_unchanged===31&&
   input.frame_contract.new_native_runs===0&&input.frame_contract.current_execution===null,
   "The exact decoder instructions describe source-only strict assembly, not genuine future observations.");
 check("operations",Object.values(input.operations).every(v=>v===0),"No provider/original/native/ref/Python/AST execution or unchanged-suite rerun.");
 return {schema:"p196-a0-retry-actual340-final-independent-checks-v1",status:"PASS_COMPLETE_SOURCE_ONLY_CURRENT_EXECUTION_UNBOUND",
   focused_export_checks:checks.length,checks_passed:checks.length,checks,retained_whole_host_checks:82,
   earlier_author_reproductions:{generic:111,actual340_binding:58,key_correction:24},new_author_reproduction:40,
   selected:{host:id(h),spec:id(S.body),selector:id(q),workflow:id(w),activation:id(ACT.body)},
   resolved_findings:["Exact collector-field alias corrected.","Both complete original host bindings now have bounded separate-prefix LOG export."],
   actual_output_fixture:null,native_acceptance:null,original_artifact_intake:null,
   qualification:"Complete prior host/interface review plus the exact bounded exporter delta. No old suite is repeated. Actual340 remains a failed six batch with a separately admitted full18 prefix retained outside A0. All current execution and output authority is still unobserved."};
}
