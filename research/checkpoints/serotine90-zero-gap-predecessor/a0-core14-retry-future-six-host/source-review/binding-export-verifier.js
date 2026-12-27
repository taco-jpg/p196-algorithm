function verifyA0OriginalBindingsExportSource(input,U) {
 const checks=[],expect=(name,ok,detail)=>{if(!ok)throw Error(name+": "+detail);checks.push({name,status:"PASS",detail});};
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),eq=(a,b)=>U.equalLosslessValues(a,b);
 const D=input.inverse;
 expect("source-only",input.schema==="p196-a0-original-bindings-export-source-input-v1"&&Object.values(input.operations).every(v=>v===0),"No original/provider/native/ref or synthetic runtime action.");
 expect("previous-index",eq(id(input.previous_index.raw),input.previous_index.record)&&input.previous_index.record.computed_git_blob==="5316b706820412c68f2bf1912fc95a9c3f9e6023","Complete prior one-key-corrected host remains explicit.");
 const P=JSON.parse(input.previous_index.raw);
 expect("five-pair-scope",D.full_pairs===5&&D.files.length===5&&D.stages===11&&D.positions===12,"Five complete pairs,11 stages and12 exact positions.");
 for(const[i,f]of D.files.entries()){
  expect("pair"+i+"-identity",eq(id(f.before.body),f.before.record)&&eq(id(f.after.body),f.after.record)&&P.publication.some(r=>r.path===f.path&&eq(r.record,f.before.record)),"Exact original and selected identities match the prior publication.");
  let body=f.before.body;
  for(const s of f.stages){
   if(!eq(id(body),s.before)||s.offset_units!=="UTF16_CODE_UNITS")throw Error("stage before");
   const pos=[];let p=0;while((p=body.indexOf(s.old,p))>=0){pos.push(p);p+=s.old.length;}
   if(!eq(pos,s.positions))throw Error("positions");
   for(const p of pos.slice().reverse())body=body.slice(0,p)+s.new+body.slice(p+s.old.length);
   if(!eq(id(body),s.after))throw Error("stage after");
  }
  expect("pair"+i+"-forward",body===f.after.body,"Every exact changed span reproduces the selected body.");
  for(const s of f.stages.slice().reverse()){
   const pos=s.positions.map((v,j)=>v+j*(s.new.length-s.old.length));
   for(const p of pos.slice().reverse()){
    if(body.slice(p,p+s.new.length)!==s.new)throw Error("inverse span");
    body=body.slice(0,p)+s.old+body.slice(p+s.new.length);
   }
  }
  expect("pair"+i+"-inverse",body===f.before.body,"Full preceding body is recovered without loss.");
 }
 const f=n=>{const rows=D.files.filter(r=>r.path.endsWith(n));if(rows.length!==1)throw Error(n);return rows[0];};
 const h=f("/a0_retry_host.py"),s=f("/host-spec.json"),q=f("/compact_companion.py"),w=f("/workflow.inactive.yml"),a=f("/run-activation.json");
 const S=JSON.parse(s.after.body),B=JSON.parse(s.before.body),cfg=S.host_binding_export;
 const expected={schema:"p196-a0-host-original-component-bindings-export-v1",members:["receipts/current-component-binding.json","receipts/materialized-component-binding.json"],receipt:"receipts/component-bindings-export.json",prefix:"A0_HOST_BINDING",per_file_bytes:1048576,total_original_bytes:2097152,console_bytes:4194304,chunk_raw_bytes:12288,chunk_base64_bytes:16384,wall_seconds:20,first_transfer_id:8200000000,maximum_files:2,native31_members_added:0,original_bytes_rewritten:0,missing_originals_synthesized:0,provider_requests:0,native_processes:0};
 expect("literal-contract",eq(cfg,expected)&&eq(S.output_raw_contract.host_binding_export,cfg),"Exactly two known originals,1MiB each/2MiB raw/4MiB console,12KiB raw chunks/16KiB base64,20 seconds.");
 expect("other-spec-literal",Object.keys(B).filter(k=>k!=="output_raw_contract").every(k=>eq(B[k],S[k]))&&Object.keys(S).length===Object.keys(B).length+1,"All parent, mathematical, native/resource, custody and selector contracts are literal.");
 expect("native31-literal",Object.keys(B.output_raw_contract).filter(k=>k!=="host_binding_status").every(k=>eq(B.output_raw_contract[k],S.output_raw_contract[k]))&&S.output_raw_contract.success_files===31,"Native31 count, decoder, verifier and all native exporter fields are unchanged.");
 expect("original-component",id(input.unchanged_component_index.raw).computed_git_blob==="e5059f7b70523a85d23d9532d0a2f3509509a577"&&S.component.index==="e5059f7b70523a85d23d9532d0a2f3509509a577","Repaired one-module2/full14/3-stage component remains unchanged.");
 const start=h.after.body.indexOf("\ndef export_original_component_bindings("),end=h.after.body.indexOf("\ndef collect(",start);
 const fn=h.after.body.slice(start,end);
 expect("single-function-addition",start>=0&&end>start&&h.stages.length===5&&!h.before.body.includes("def export_original_component_bindings("),"Only the new bounded exporter, import, specification pin and collector additions change host behavior.");
 expect("safe-inherited-reader",eq(id(input.transport.raw),input.transport.record)&&input.transport.record.computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"&&input.transport.raw.includes("def file_record(path, maximum, keep=False, tick=None):")&&input.transport.raw.includes("os.O_RDONLY | os.O_NOFOLLOW")&&input.transport.raw.includes("fingerprint(before) == fingerprint(end_fd)"),"Exact existing reader provides nofollow regular-file reads and before/open/after epoch equality.");
 expect("complete-bytes-read",fn.includes('file_record(path, cfg["per_file_bytes"], keep=True, tick=remaining)')&&fn.includes('require(identity(raw) == record')&&fn.includes('total += len(raw)')&&fn.includes('total <= cfg["total_original_bytes"]'),"Whole raw originals are read once under explicit identity/aggregate bounds before framing.");
 expect("absence-not-synthesized",fn.includes("if not path.exists() and not path.is_symlink():")&&fn.includes("missing.append(member)")&&fn.includes("continue")&&!fn.includes("new_bytes(")&&fn.includes('"missing_originals_synthesized": 0'),"Missing originals remain missing; no stand-in binding body is created.");
 expect("separate-frame-prefix",fn.includes('cfg["prefix"] + "_" + kind + " "')&&["BEGIN","CHUNK","COMPLETE","EXPORT"].every(k=>fn.includes('emit("'+k+'"'))&&!fn.includes("RAW_")&&!fn.includes("raw_exporter"),"Four separate A0_HOST_BINDING frame classes never alter native31 transfers.");
 expect("frame-context-and-identity",fn.includes('"member": member, "record": record, "chunks": chunks')&&fn.includes('"transfer_id": transfer')&&fn.includes('"source_commit": os.environ.get("GITHUB_SHA")')&&fn.includes('"run_id": os.environ.get("GITHUB_RUN_ID")')&&fn.includes('"attempt": os.environ.get("GITHUB_RUN_ATTEMPT")'),"Each BEGIN/COMPLETE carries exact member/record/count plus current source/run/attempt provenance.");
 expect("chunk-join",fn.includes('for number in range(chunks):')&&fn.includes('raw[number * cfg["chunk_raw_bytes"]:(number + 1) * cfg["chunk_raw_bytes"]]')&&fn.includes('base64.b64encode(part).decode("ascii")')&&fn.includes('"index": number, "count": chunks, "base64": encoded'),"Chunks preserve exact ordered raw bytes with explicit zero-based index/count.");
 expect("complete-before-record",fn.indexOf('emit("COMPLETE"')<fn.indexOf('files[member] = record')&&fn.includes('"status": "COMPLETE_ORIGINAL_BYTES"'),"A file is reported exported only after its entire original framing is emitted.");
 expect("time-and-console-bounds",fn.includes('time.monotonic() - started < cfg["wall_seconds"]')&&fn.includes('emitted + size <= cfg["console_bytes"]')&&fn.includes('len(encoded) <= cfg["chunk_base64_bytes"]')&&fn.includes('print(line, flush=True)'),"Every emission and file read observes finite source-level time and encoded-byte checks.");
 expect("no-token-or-provider",!/\bGH_TOKEN\b|\bGITHUB_TOKEN\b|urllib|requests\.|subprocess|Popen|os\.system|exec\(/.test(fn),"The new exporter reads no token, accesses no provider and starts no process.");
 expect("honest-partial-report",fn.includes('"PRESENT_ORIGINAL_BINDINGS_ONLY_NO_NATIVE_ACCEPTANCE"')&&fn.includes('"export_errors": errors')&&fn.includes('"native_acceptance_claimed": False')&&fn.includes('errors.append({"member": member, **failure_record(error)})'),"Errors and missing originals stay diagnostic, with no native-acceptance claim.");
 const call=h.after.body.indexOf("exported = export_original_component_bindings(spec, out)",end);
 const walk=h.after.body.indexOf("for directory, dirs, names in os.walk(out, followlinks=False)",end);
 expect("export-before-large-hashing",call>end&&walk>call&&h.after.body.indexOf("if events:",end)<call,"The small request counter remains first; raw bindings export precedes large custody hashes.");
 expect("summary-custody",fn.includes('new_json(out / cfg["receipt"], report, out)')&&h.after.body.includes('"observed_original_component_bindings_export": files.get(spec["host_binding_export"]["receipt"])'),"The summary is a distinct receipt included in primary inventory and the existing receipt selection prefix.");
 expect("error-custody",h.after.body.includes('errors.append({"phase": "original-component-bindings-export"')&&h.after.body.includes('"PARTIAL_OUTPUT_INVENTORY"'),"Exporter failures mark collection partial while preserving the actual original files.");
 expect("prior-key-repair-preserved",h.after.body.includes('binding["A0_native_objects_installed_into_six"]')&&!h.after.body.includes('binding["A0_objects_installed_into_six"]'),"The genuine producer-key correction remains selected.");
 expect("selector-pin-only",q.stages.length===1&&q.stages[0].old==="HOST = "+JSON.stringify(h.before.record)&&q.stages[0].new==="HOST = "+JSON.stringify(h.after.record),"No optional companion behavior changes beyond the exact host pin.");
 expect("workflow-pins-only",w.stages.length===3&&w.stages.every(v=>/^[a-f0-9]{40}$/.test(v.old)&&/^[a-f0-9]{40}$/.test(v.new)),"Workflow stages, permissions, limits and upload custody stay literal.");
 const aa=JSON.parse(a.after.body),ab=JSON.parse(a.before.body),names=new Set(["controller_git_blob","spec_git_blob","selector_git_blob","workflow_git_blob"]);
 expect("inactive-fields",Object.keys(ab).filter(k=>!names.has(k)).every(k=>eq(ab[k],aa[k]))&&aa.state==="INACTIVE_SOURCE_ONLY"&&aa.base_commit===null&&aa.root_host_review===null&&aa.fresh_carrier_clearance===null,"Only exact source pins change; future activation stays unbound.");
 return {schema:"p196-a0-original-bindings-export-source-checks-v1",status:"PASS_SOURCE_ONLY",checks_passed:checks.length,checks,selected:{host:h.after.record,spec:s.after.record,selector:q.after.record,workflow:w.after.record,activation:a.after.record},inverse:{pairs:5,stages:11,positions:12},native31_members:31,separate_original_members:2,original_requests:0,native_runs:0,ref_mutations:0,old_suites_rerun:0,python_ast_execution:0,synthetic_success_fixture:null};
}
