/* Independent source-only original205 recovery review.
Input: {blobs:{git_sha: exact UTF-8 Git text}} using the separately saved locators.
This program performs text/hash/inverse/interface checks only. It does not run
Python, Lean, a workflow, a provider request, or read an artifact payload. */
const H = (() => {
function utf8Bytes(text) {
  const out=[]; for (const c of text) { const p=c.codePointAt(0);
    if(p<128)out.push(p); else if(p<2048)out.push(192|(p>>>6),128|(p&63));
    else if(p<65536)out.push(224|(p>>>12),128|((p>>>6)&63),128|(p&63));
    else out.push(240|(p>>>18),128|((p>>>12)&63),128|((p>>>6)&63),128|(p&63));
  } return out;
}
function sha256Text(text) {
 const b=utf8Bytes(text),n=b.length,lo=(n*8)>>>0,hi=Math.floor(n/536870912);
 b.push(128);while(b.length%64!==56)b.push(0);
 for(let i=3;i>=0;i--)b.push((hi>>>(8*i))&255);
 for(let i=3;i>=0;i--)b.push((lo>>>(8*i))&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],ro=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let off=0;off<b.length;off+=64){
  const w=[];for(let t=0;t<16;t++)w[t]=((b[off+4*t]<<24)|(b[off+4*t+1]<<16)|(b[off+4*t+2]<<8)|b[off+4*t+3])>>>0;
  for(let t=16;t<64;t++){const a=w[t-15],z=w[t-2];w[t]=(w[t-16]+(ro(a,7)^ro(a,18)^(a>>>3))+w[t-7]+(ro(z,17)^ro(z,19)^(z>>>10)))>>>0;}
  let[a,c,d,e,f,g,h,j]=H;
  for(let t=0;t<64;t++){const t1=(j+(ro(f,6)^ro(f,11)^ro(f,25))+((f&g)^(~f&h))+K[t]+w[t])>>>0,t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}
  [a,c,d,e,f,g,h,j].forEach((x,i)=>H[i]=(H[i]+x)>>>0);
 }
 return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}

return {utf8Bytes,sha256Text}; })();
const G = (() => {
function sha1Bytes(input) {
 const n=input.length, size=Math.ceil((n+9)/64)*64;
 const data=new Uint8Array(size);data.set(input);data[n]=128;
 const bits=BigInt(n)*8n;for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(8*i))&255n);
 let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
 const rol=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,w=new Uint32Array(80);
 for(let off=0;off<size;off+=64){
  for(let i=0;i<16;i++){let p=off+4*i;w[i]=((data[p]<<24)|(data[p+1]<<16)|(data[p+2]<<8)|data[p+3])>>>0;}
  for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let a=h0,b=h1,c=h2,d=h3,e=h4;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}
   const temp=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30);b=a;a=temp;
  }
  h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
 }
 return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlobText(text,utf8Bytes) {
 const body=utf8Bytes(text),head=utf8Bytes("blob "+body.length+"\0");
 const both=new Uint8Array(head.length+body.length);both.set(head);both.set(body,head.length);
 return sha1Bytes(both);
}
return {gitBlobText}; })();
const gh = s => G.gitBlobText(s,H.utf8Bytes);
const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
const required = (x,m) => {if (!x) throw new Error(m);};
const blobs = input.blobs;
const ids = {
 helper:"a98c4482e1e198ae16debbeccdb4aefd1d226fc7",
 manifest:"34c94432da5ed6b2b4f5666ae0467b8c97a44d96",
 workflow:"65da3c4c10d4d46503d64a36a8910d5aa7ca6afb",
 inverse:"ce4718a723ca853d710bf3dfe4e96ad337236cc5",
 oldHelper:"823f2884fc17961265048c7e495c955dfe137f15",
 oldManifest:"ca0d416d8bf75c569ea9e410b706f1a90d777fa9",
 oldWorkflow:"860c4a66b45f25a46ed8cdafeef0e9eac0c060fe",
 runner:"0f22befed682b47c3c3d02d3bf097646db5ab331",
 bound205:"00fd81f083765205e7356dc4206291dec92c41f2",
 agents:"08af4a0f492127612e865341a43a1f9a8dc9037f",
 failure:"d6c78b0e4e1062b8bf405da4fe2f66b6783c4684",
 recovery:"28cd0c9c0ecf1a317195d3a35d231382aee66f4d",
 authorVerifier:"493c4205b68e79628832797616fd2506028545fc",
 authorInput:"30778820a3276fd37127dfaa4ca88f1a2cef1b49",
 authorResult:"1edea2da1f25cd22fd1832877ab6ee02a8814977"
};
const evidence = {}, checks=[];
function check(id, condition, detail) { required(condition,id);checks.push({id,status:"PASS",detail}); }
for (const [name,sha] of Object.entries(ids)) {
 const s=blobs[sha];required(typeof s==="string","Missing exact text "+name);
 required(gh(s)===sha,"Git identity differs "+name);
 evidence[name]={git_blob:sha,utf8_bytes:H.utf8Bytes(s).length,sha256:H.sha256Text(s)};
}
check("01_exact_text_inputs",true,{files:Object.keys(ids).length});
const raw=n=>blobs[ids[n]], parse=n=>JSON.parse(raw(n));
const helper=raw("helper"),oldHelper=raw("oldHelper"),w=raw("workflow"),runner=raw("runner");
const m=parse("manifest"),om=parse("oldManifest"),bound=parse("bound205"),failure=parse("failure");
const inv=parse("inverse"),r=parse("recovery");
function assignment(s,name) {
 const open=name+" = json.loads(r'''", i=s.indexOf(open);
 required(i>=0,"Missing JSON literal "+name);
 const j=s.indexOf("''')",i+open.length);
 required(j>=0,"Unclosed JSON literal "+name);
 return JSON.parse(s.slice(i+open.length,j));
}
const spec=assignment(helper,"SPEC"),oldSpec=assignment(oldHelper,"SPEC");
const recovery=assignment(helper,"RECOVERY205");
function funcs(s) {
 const a=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];
 return Object.fromEntries(a.map((x,i)=>[x[1],s.slice(x.index,i+1<a.length?a[i+1].index:s.length)]));
}
const f=funcs(helper),of=funcs(oldHelper);
function has(s,...pieces){return pieces.every(x=>s.includes(x));}
function positions(s,term) {
 const out=[];for(let i=s.indexOf(term);i>=0;i=s.indexOf(term,i+term.length))out.push(i);return out;
}
function stage(s,a,reverse=false) {
 const old=reverse?a.new:a.old,neu=reverse?a.old:a.new;
 const ps=reverse?a.positions.map((x,i)=>x+i*(a.new.length-a.old.length)):a.positions;
 required(gh(s)===(reverse?a.after_git_blob:a.before_git_blob),"Stage start hash");
 if(!reverse)required(same(positions(s,old),ps)&&ps.length===a.count,"Exact original positions");
 for(let i=ps.length-1;i>=0;i--){const q=ps[i];required(s.slice(q,q+old.length)===old,"Exact replacement bytes");s=s.slice(0,q)+neu+s.slice(q+old.length);}
 required(gh(s)===(reverse?a.before_git_blob:a.after_git_blob),"Stage result hash");return s;
}
const inverses=[];
for(const file of inv.files){
 let s=file.before;for(const a of file.stages)s=stage(s,a);
 required(s===file.after&&gh(s)===file.after_git_blob,"Whole forward inverse");
 for(const a of [...file.stages].reverse())s=stage(s,a,true);
 required(s===file.before&&gh(s)===file.before_git_blob,"Whole reverse inverse");
 inverses.push({name:file.name,before:file.before_git_blob,after:file.after_git_blob,
 stages:file.stages.length,occurrences:file.stages.reduce((n,x)=>n+x.count,0),forward:true,inverse:true});
}
check("02_full_three_file_inverses",same(inverses.map(x=>x.stages),[18,4,11])&&
 inverses.reduce((n,x)=>n+x.occurrences,0)===34,inverses);
const mapping=[["oldHelper","helper"],["oldManifest","manifest"],["oldWorkflow","workflow"]];
check("03_inverse_exact_source_files",inv.files.every((x,i)=>x.before===raw(mapping[i][0])&&x.after===raw(mapping[i][1])),"No truncated or surrogate source bodies");
const collectStage=inv.files[0].stages[16];let cs=collectStage.old;
for(const s of inv.collector_component_stages)cs=stage(cs,s);
required(cs===collectStage.new,"Whole collector component");
for(const s of [...inv.collector_component_stages].reverse())cs=stage(cs,s,true);
check("04_collector_ten_component_inverses",cs===collectStage.old&&inv.collector_component_stages.length===10,"Overlapping component evidence; not counted again among33 whole-file stages");
const unchanged=Object.keys(of).filter(k=>of[k]===f[k]);
const changed=Object.keys(of).filter(k=>of[k]!==f[k]);
const added=Object.keys(f).filter(k=>!(k in of));
check("05_function_preservation",Object.keys(of).length===25&&Object.keys(f).length===28&&
 unchanged.length===17&&same(changed,["validate_original202_content","expected_manifest","preflight","original_context","prepare","read_prepared","check_completion","collect_evidence"])&&
 same(added,["validate_archived_protected_files","authenticate_recovery_carrier","recovery_carrier_context"]),{unchanged,changed,added});
check("06_original_authority_unchanged",same(spec,oldSpec),"Original202 SPEC literal byte value unchanged");
check("07_recovery_literal_and_manifest",same(recovery,r)&&same(m.recovery_carrier205,r)&&same(m.protected_instruction_omission,r.historical_instruction),"External spec, inserted literal and both manifest projections agree");
const reversed=JSON.parse(JSON.stringify(m));delete reversed.recovery_carrier205;delete reversed.protected_instruction_omission;reversed.continuation_source_git_blob=ids.oldHelper;
check("08_manifest_only_reviewed_delta",same(reversed,om)&&m.base_commit===null,"Only helper pin plus two new recovery fields; base remains unbound");
reversed.base_commit=r.base_commit;
check("09_historical_bound_manifest",same(reversed,bound)&&gh(raw("bound205"))===r.manifest_git_blob,"Exact old actual205 manifest, not a reconstructed historical receipt");
check("10_actual205_metadata_binding",failure.source_commit===r.source_commit&&failure.run_id===r.run_id&&failure.job_id===r.job_id&&failure.run_attempt===1&&
 failure.artifact.id===r.artifact.id&&failure.artifact.size_in_bytes===r.artifact.bytes&&failure.artifact.digest==="sha256:"+r.artifact.sha256&&
 failure.error==="RuntimeError: Missing regular file: AGENTS.md"&&failure.status===r.status,"Saved original failure metadata agrees in full selected identity");
check("11_historical_instruction_identity",gh(raw("agents"))===r.historical_instruction.computed_git_blob&&H.utf8Bytes(raw("agents")).length===4678&&
 r.historical_instruction.source_commit===spec.source_commit,"Exact original202 Git AGENTS text; independent path-at-commit read is separately recorded");
check("12_singleton_omission",has(f.validate_archived_protected_files,'omitted = set(protected) - set(binding["files"])','== {"AGENTS.md"}')&&
 same(r.historical_instruction.required_omitted_protected_paths,["AGENTS.md"]),"No generalized protected-file fallback");
check("13_omission_not_filled",has(f.validate_archived_protected_files,'name not in binding["files"]','not t.safe_path(directory, name).exists()','not t.safe_path(directory, name).is_symlink()','"archive_member_present": False'),"Original archive omission remains explicit");
check("14_dual_current_instruction_authentication",has(f.validate_archived_protected_files,'raw = t.regular_bytes(checkout, name)','git_blob(raw) == historical["computed_git_blob"]','len(raw) == historical["bytes"]','t.check_record(raw, pin, "Original202 authenticated instruction identity")'),"Historical Git identity plus authenticated original intake bytes/SHA");
check("15_other_protected_members_archive_only",has(f.validate_archived_protected_files,'else:\n            t.check_record(t.regular_bytes(directory, name), pin,'),"Every non-AGENTS protected member still comes from archived202");
check("16_preflight_instruction_before_acquisition",has(f.preflight,'instruction_raw = t.regular_bytes(root, "AGENTS.md")','git_blob(instruction_raw) == RECOVERY205["historical_instruction"]["computed_git_blob"]'),"Preflight also pins current instruction bytes");
const ar=f.authenticate_recovery_carrier;
check("17_complete_carrier_schema_inventory",has(ar,'len(expected_missing) == RECOVERY205["expected_missing_count"] == 319','len(files) == 18439','binding["missing"] == expected_missing','binding["custody_errors"] == []','"artifact-bindings.json" not in files','not (set(expected_missing) & set(files))'),"Exact18439 bound payloads and319 absences");
check("18_complete_carrier_member_authentication",has(ar,'disk == set(files) | {"artifact-bindings.json"}','not path.is_symlink()','path.is_dir()','not Path(name).is_absolute()','".." not in Path(name).parts','stream_record(t.safe_path(directory, name)) == pin'),"Complete source code requires file inventory and per-member hashes; this peer does not acquire those members");
check("19_carrier_raw_receipts_and_old_sources",has(ar,'check_pin(raw, RECOVERY205["raw_receipt_pins"]["artifact-bindings.json"]','for name, pin in RECOVERY205["raw_receipt_pins"].items()','for name, blob in RECOVERY205["fixed_source_files"].items()','original_manifest == historical_expected'),"Pins actual raw carrier binding/intake and old source wrappers");
check("20_exact_original205_failure_stage",has(ar,'"source_module_compilations": 0, "kernel_replay_invocations": 0','"ledger_entries_synthesized": 0, "failed_at": "VALIDATING_ORIGINAL202"','"error": copy.deepcopy(RECOVERY205["failure"])','require(failure == {'),"No proof/import success inferred from failed205");
check("21_nested_original202_exactly_once",has(ar,'check_pin(nested_raw, SPEC["raw_receipt_pins"]["artifact-bindings.json"]','expected_names = set(nested_binding["files"]) | {"artifact-bindings.json"}','== expected_names','files[prefix + name] == pin','files[prefix + "artifact-bindings.json"] == record(nested_raw)'),"Nested original202 raw authority and complete member set retained");
check("22_authentication_before_installation",f.prepare.indexOf("authenticate_recovery_carrier(")<f.prepare.indexOf("authenticate_archive(")&&
 f.prepare.indexOf("authenticate_archive(")<f.prepare.indexOf("validate_original202_content(")&&
 f.prepare.indexOf("validate_original202_content(")<f.prepare.indexOf("t.install_exact("),"Carrier then nested original202 then historical content, before any installation");
check("23_exact315_plus_ledger_install",has(f.prepare,'len(install) == 316','not t.safe_path(root, name).exists()','not t.safe_path(root, name).is_symlink()','t.install_exact(root, name, t.regular_bytes(directory, name))','"installed315_fingerprints"'),"Only original315 byte products plus genuine ledger; new real stat epoch");
check("24_original_ledger_raw_pin",spec.raw_receipt_pins["lean/.lake/kernel-replay-ok.json"].bytes===7514&&
 spec.raw_receipt_pins["lean/.lake/kernel-replay-ok.json"].computed_git_blob==="32788c91bf6b1744dcfbd3671b64cac0702b2ddc"&&
 has(f.read_prepared,'check_pin(t.regular_bytes(root, t.LEDGER)','receipt["ledger"] == SPEC["raw_receipt_pins"][t.LEDGER]'),"No ledger union or invented replay key");
check("25_historical_missing_after_snapshot_preserved",has(f.read_prepared,'["original_after315_record_present"] is False','["original_final_acceptance_present"] is False')&&
 has(f.check_completion,'"original_imported_after315_existed": False','"original_final_acceptance_existed": False'),"Current snapshot is never presented as historical original-after315");
check("26_exact_scope_and_full_headers",same(m.source_modules,om.source_modules)&&same(m.source_git_blobs,om.source_git_blobs)&&
 same(m.audited_endpoints,om.audited_endpoints)&&same(m.explicit_argument_counts,om.explicit_argument_counts)&&
 same(m.complete_public_types,om.complete_public_types)&&same(m.complete_result_types,om.complete_result_types)&&
 m.source_modules.length===7&&m.audited_endpoints.length===20&&Object.values(m.explicit_argument_counts).reduce((a,b)=>a+b,0)===188,
 "All original seven sources,20 complete headers/result types and188 arguments retained");
check("27_import_partition",same(m.preserved_original_imported_ordinals,[0,1])&&same(m.current_imported_ordinals,[2,3,4,5,6])&&
 m.scope.preserved_original_imported_endpoints===5&&m.scope.current_imported_endpoints===15&&
 m.scope.current_source_module_compilations===0&&m.scope.current_kernel_replays===0,"Original5 complete examples preserved; only15 remaining");
check("28_audit2_only_separate_corrected_input",spec.corrected_audit.old_git_blob==="85adccb8cdfda3894b33b307e208b325bfc85051"&&
 spec.corrected_audit.new_git_blob==="06c14a43c24dc0eadcfb570f81f43b7620c46ad8"&&spec.corrected_audit.old_path!==spec.corrected_audit.new_path&&
 f.current_audit_inputs===of.current_audit_inputs&&f.validate_audit_source===of.validate_audit_source,"OldAudit2 kept; corrected input at separate path under unchanged full-header checker");
check("29_runner_byte_exact",gh(runner)===ids.runner&&inv.unchanged_runner_git_blob===ids.runner&&
 m.imported_runner_git_blob===ids.runner,"No continuation-runner source change");
check("30_runner_preserves_original_successes",has(runner,'for ordinal in c.SPEC["original_completed_ordinals"]','directory / "full-imported-audits"','for ordinal in c.SPEC["continuation_ordinals"]'),"Copies original0/1 sources/logs; only2–6 enter subprocess loop");
check("31_runner_commands_and_no_object_output",has(runner,'command = ["lake", "env", "lean", str(local)]','assert {p.name for p in work.iterdir()} == expected','assert all(p.is_file() and not p.is_symlink() for p in work.iterdir())')&&
 !runner.includes('["lake", "build"')&&!runner.includes('["lake", "env", "lean", "-o"'),"Imported examples only, expected14 text/log workfiles");
check("32_runner_real315_and_ledger_snapshots",has(runner,'before == prepared["installed315_fingerprints"]','assert after == before','assert t.regular_bytes(root, t.LEDGER) == ledger_before','receipt["all315_product_fingerprints_after"] = after'),"Actual current before/after stat pair and original ledger equality");
check("33_final_reauthenticates_both_layers",has(f.check_completion,'authenticate_recovery_carrier(Path(prepared["carrier_directory"])','authenticate_archive(Path(prepared["original_directory"])','validate_original202_content(root, directory, t, binding)','prepared["recovery_carrier"] == recovery_carrier_context'),"Full checks repeated before prospective acceptance");
check("34_final_complete_type_and_outcome_checks",has(f.check_completion,'validate_audit_source(t, row, raw)','outcome["endpoints"] == row["endpoints"]','outcome["explicit_arguments"] == row["explicit_arguments"]','outcome["returncode"] == 0','current["results"][:2] == original_results','[row["ordinal"] for row in current["new_results"]] == [2, 3, 4, 5, 6]'),"Full original/current result and source/log matching");
check("35_final_same_products_keys_and_ledger",has(f.check_completion,'after == prepared["installed315_fingerprints"]','== current["all315_product_fingerprints_before"]','== current["all315_product_fingerprints_after"]','ledger_raw == t.regular_bytes(directory, t.LEDGER)','t.regular_bytes(root, name) == t.regular_bytes(directory, name)','t.replay_key('),'Same-object key recomputation only; no official replay invocation');
check("36_original935_diagnostic_retained",spec.original_error.bytes===935||spec.original_error.log?.bytes===935||JSON.stringify(spec.original_error).includes('"bytes":935'),spec.original_error);
const intakePath='"original_intake_authority_path": "original/original205/original/original202/" + SPEC["original_intake"]';
check("37_corrected_public_intake_authority_path",f.check_completion.includes(intakePath)&&
 !f.check_completion.includes('"original_intake_authority_path": "original/original202/"'),"Concrete shallow-path defect fixed; no other acceptance-body change");
check("38_collector_one_complete_carrier",has(f.collect_evidence,'directory = tmp / (RUNTIME + "-original205-donor")','copy_file(path, "original/original205/" + name, original=True)','actual_original','expected_original != actual_original','"original_view_prefix": "original/original205/original/original202/"','"recovery_carrier_prefix": "original/original205/"'),"One retained205 tree includes unchanged nested202");
check("39_collector_instruction_evidence_separate",has(f.collect_evidence,'{t.LEDGER, "AGENTS.md"}','"historical_instruction_archive_omissions": ["AGENTS.md"]'),"New current instruction evidence separate from omitted historical member");
check("40_one_exact205_download", (w.match(/uses: actions\/download-artifact@v4/g)||[]).length===1&&
 has(w,"artifact-ids: 17891790786","run-id: 51895353563","-original205-donor")&&!w.includes("artifact-ids: 17889833128"),"No second original202 provider acquisition");
check("41_workflow_before_download_guards",w.indexOf(ids.helper)>=0&&w.indexOf(ids.helper)<w.indexOf("uses: actions/download-artifact@v4")&&
 w.indexOf("ast.parse")<w.indexOf("uses: actions/download-artifact@v4")&&has(w,ids.runner,"contents: read","actions: read"),"Exact helper/runner and syntax checks precede acquisition");
check("42_immediate_parent_source_scope",has(f.preflight,'parent == manifest["base_commit"]','set(changed) <= allowed','SPEC["corrected_audit"]["new_path"]','t.regular_bytes(root, SPEC["workflow"]) == t.regular_bytes(root, PACKET + "/" + WORKFLOW_NAME)'),"Same strict immediate-parent change list and active/archive workflow equality");
check("43_unchanged_resource_limits",same(m.resource_limits,om.resource_limits)&&same(m.resource_limits,spec.resources)&&
 m.resource_limits.virtual_memory_kib===8388608&&m.resource_limits.lean_num_threads===1&&
 has(w,"ulimit -v 8388608","ulimit -t 300","ulimit -t 900","timeout 300 python3 -B","timeout 900 python3 -B")&&
 has(runner,'limits["imported_audit_wall_seconds"] == 900','limits["audit_file_wall_seconds"] == 60','timeout=min(limits["audit_file_wall_seconds"], remaining)'),"300s restoration;900s imports;60s per file;8GiB;serial");
const ai=parse("authorInput");
check("44_author_input_raw_sources_match",ai.helper===helper&&ai.manifest===raw("manifest")&&ai.workflow===w&&
 ai.runner===runner&&same(ai.actual_failure_metadata,failure),"Author fixture uses exact independently fetched selected sources and original failure record");
const author=Function("input",raw("authorVerifier"))(ai);
check("45_author67_reproduced",author.status==="PASS"&&author.check_count===67&&
 JSON.stringify(author,null,2)+"\n"===raw("authorResult"),"Complete pure-JS static regression result reproduced exactly; no Python/Lean/controller execution");
return {
 schema:"p196-original205-recovery-independent-source-peer-v1",
 status:"PASS_SOURCE_ONLY_AFTER_EXACT_AUTHORITY_PATH_CORRECTION",
 check_count:checks.length,checks,evidence,inverses,
 inherited_functions:{unchanged,changed,added},
 scope:{original202_sources:7,original202_FIRST:7,original202_axiom_endpoints:20,
 preserved_imported_examples:5,current_imported_examples:15,current_imported_arguments:143,
 full_endpoints:20,full_arguments:188,current_source_compilations:0,current_FIRST:0,
 products:315,ledger_bytes:7514,carrier_bound_payloads:18439,carrier_exact_missing:319},
 boundary:{python_executed:false,lean_executed:false,artifact_acquired:false,provider_log_acquired:false,
 ref_mutated:false,base_commit:null,runtime_acceptance_pending:true}
};
