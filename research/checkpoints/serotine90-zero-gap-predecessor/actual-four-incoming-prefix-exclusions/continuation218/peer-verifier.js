"use strict";
// Independent source-only gate verification. No Python, Lean, provider, filesystem or network execution.
 const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=utf8(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+utf8(s).length+"\0"+s);


function sha256Text(s) {
 const a=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)), n=a.length;
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], R=(x,n)=>(x>>>n)|(x<<(32-n));
 a.push(128);while(a.length%64!==56)a.push(0);
 for(const word of [Math.floor(n/536870912),(n*8)>>>0])for(let k=3;k>=0;k--)a.push((word>>>(k*8))&255);
 for(let off=0;off<a.length;off+=64){
  const w=new Array(64);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}
  let [a0,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const t1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((R(a0,2)^R(a0,13)^R(a0,22))+((a0&b)^(a0&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a0;a0=(t1+t2)|0;}
  [a0,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)|0);
 }
 return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}

function literalAssignment(source,name){
 const re=new RegExp("^"+name+"\\s*=\\s*","m");const m=re.exec(source);if(!m)throw Error("Missing assignment "+name);
 let i=m.index+m[0].length;
 if(source.startsWith("json.loads(r'''",i)){const start=i+"json.loads(r'''".length,end=source.indexOf("''')",start);if(end<0)throw Error("Unclosed JSON");return JSON.parse(source.slice(start,end));}
 const skip=()=>{while(i<source.length){if(/\s/.test(source[i])){i++;continue;}if(source[i]==="#"){while(i<source.length&&source[i]!=="\n")i++;continue;}break;}};
 const parse=()=>{skip();const ch=source[i];
  if(ch==='"'||ch==="'"){const q=ch;let result="";i++;while(i<source.length){const c=source[i++];if(c===q)return result;if(c!=="\\"){result+=c;continue;}const e=source[i++];if(e==="n")result+="\n";else if(e==="r")result+="\r";else if(e==="t")result+="\t";else if(e==="b")result+="\b";else if(e==="f")result+="\f";else if(e==="u"||e==="x"){const n=e==="u"?4:2;const hex=source.slice(i,i+n);if(!/^[0-9a-fA-F]+$/.test(hex)||hex.length!==n)throw Error("Bad escape");result+=String.fromCharCode(parseInt(hex,16));i+=n;}else if(e==="\n"){}else if(e==="\\"||e===q||e==='"'||e==="'")result+=e;else throw Error("Unknown escape "+e);}throw Error("Unclosed string");}
  if(ch==="["||ch==="("){i++;const out=[],close=ch==="["?"]":")";skip();if(source[i]===close){i++;return out;}while(true){out.push(parse());skip();if(source[i]===close){i++;return out;}if(source[i++]!==",")throw Error("Missing comma "+name+" "+i);skip();if(source[i]===close){i++;return out;}}}
  if(ch==="{"){i++;const out={};skip();if(source[i]==="}"){i++;return out;}while(true){const key=parse();if(typeof key!=="string")throw Error("Nonstring dict key");skip();if(source[i++]!==":")throw Error("Missing colon");out[key]=parse();skip();if(source[i]==="}"){i++;return out;}if(source[i++]!==",")throw Error("Missing dict comma "+name+" "+i);skip();if(source[i]==="}"){i++;return out;}}}
  for(const [word,value]of [["None",null],["True",true],["False",false],["null",null],["true",true],["false",false]])if(source.startsWith(word,i)&&!/[a-zA-Z_0-9]/.test(source[i+word.length]||"")){i+=word.length;return value;}
  const n=/^-?\d+/.exec(source.slice(i));if(n){i+=n[0].length;const value=Number(n[0]);if(!Number.isSafeInteger(value))throw Error("Unsafe integer literal "+name);return value;}
  throw Error("Nonliteral assignment "+name+" at "+i+": "+source.slice(i,i+80));
 };return parse();
}


function verifyNineContinuation211(x){
 const checks=[],detail={},ck=(name,ok,evidence)=>{checks.push({name,pass:!!ok,evidence});if(!ok)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),has=(s,v)=>v.every(t=>s.includes(t));
 const funcs=s=>{const m=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];return Object.fromEntries(m.map((a,i)=>[a[1],s.slice(a.index,i+1<m.length?m[i+1].index:s.length)]));};
 const f=x.files,b=x.baselines;for(const [n,v]of Object.entries({...f,...Object.fromEntries(Object.entries(b).map(([k,v])=>["base:"+k,v]))}))if(git(v.content)!==v.git_blob)throw Error("identity "+n);
 ck("All complete source identities",true,{selected:Object.keys(f).length,baselines:Object.keys(b).length});
 const A=f.admission.content,R=f.resume.content,K=f.checker.content,P=f.preflight.content,E=f.collector.content,W=f.workflow.content,I=f.imported_runner.content;
 const af=funcs(A),rf=funcs(R),cf=funcs(f.core.content),oc=funcs(b.core.content),s=literalAssignment(A,"SPEC"),m=JSON.parse(f.manifest.content),om=JSON.parse(b.manifest.content);
 const t={},ot={};for(const [src,out]of [[f.constants.content,t],[b.constants.content,ot]])for(const z of src.matchAll(/^([A-Z_][A-Z_0-9]*)\s*=/gm))out[z[1]]=literalAssignment(src,z[1]);
 ck("Embedded spec exact",eq(s,x.spec),{schema:s.schema,status:s.status});
 ck("Sixteen inherited functions byte-exact",Object.keys(cf).length===17&&Object.keys(oc).length===17&&eq(Object.keys(cf).filter(k=>cf[k]!==oc[k]),["main"]),{unchanged:16});
 ck("Seventeen target constants preserved",Object.keys(t).length===18&&eq(Object.keys(t).filter(k=>!eq(t[k],ot[k])),["APPLICATION_BLOBS"]),{changed:"three source pins only"});
 ck("Three repaired source identities exact",s.source_repairs.length===3&&s.source_repairs.every(r=>ot.APPLICATION_BLOBS[r.module]===r.before&&t.APPLICATION_BLOBS[r.module]===r.after),s.source_repairs);
 const em=JSON.parse(JSON.stringify(om));em.base_commit=null;em.restorer_source_git_blob=f.core.git_blob;for(const row of em.targets)row.source_git_blob=t.APPLICATION_BLOBS[row.module];em.authority_helper_blobs[t.APPLICATION_PACKET+"/target_constants.py"]=f.constants.git_blob;
 ck("All37 manifest fields exact and baseNULL",Object.keys(m).length===37&&m.base_commit===null&&eq(em,m),Object.keys(m).filter(k=>!eq(m[k],om[k])));
 ck("Full13 public types and182 argument scope",t.APPLICATION_MODULES.length===9&&t.APPLICATION_AUDITS.length===13&&eq(Object.values(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),[23,10,10,23,10,10,10,23,10,10,23,10,10])&&
 ["APPLICATION_PUBLIC_TYPES","APPLICATION_RESULT_TYPES","APPLICATION_IMPORTED_AUDIT_INPUTS","APPLICATION_ENDPOINTS","APPLICATION_SOURCE_AUDITS"].every(k=>eq(t[k],ot[k])),{targets:9,source_audits:13,imported_examples:13,arguments:182});
 const seen=new Set(),closure=new Set();function visit(z){if(t.APPLICATION_MODULES.includes(z)){if(seen.has(z))return;seen.add(z);t.APPLICATION_IMPORTS[z].forEach(visit);}else if(!["Std","Lean"].includes(z)){if(closure.has(z))return;closure.add(z);if(!x.old_derived.APPLICATION_ACCEPTED_IMPORTS[z])throw Error("unknown dependency "+z);x.old_derived.APPLICATION_ACCEPTED_IMPORTS[z].forEach(visit);}}t.APPLICATION_MODULES.forEach(visit);
 ck("Actual old recursive closure eight",closure.size===8&&eq([...closure].sort(),[...t.APPLICATION_IMPORTED_MODULES].sort()),[...closure].sort());
 ck("Retained45/315/316/24 authority exact",m.expected_restored_project_modules===45&&m.expected_original_product_count===315&&m.expected_installed_file_count===316&&Object.keys(m.ownership_file_blobs).length===24&&eq(m.accepted_dependencies,x.old_derived.APPLICATION_ACCEPTED_KEYS)&&eq(m.imported_dependencies,x.old_derived.APPLICATION_IMPORTED_KEYS)&&m.live_ledger_donor==="continuation202",{actual_imports:8,retained_unimported:37,genuine_ledger_bytes:7514});
 const paths=z=>{const q=z.replace(/\./g,"/");return[".olean",".olean.hash",".ilean",".ilean.hash",".trace"].map(e=>"lean/.lake/build/lib/lean/"+q+e).concat([".c",".c.hash"].map(e=>"lean/.lake/build/ir/"+q+e));};
 const all=t.APPLICATION_MODULES.flatMap(paths),selected=s.selected_modules.flatMap(paths),partition=[...s.selected_product_paths,...s.missing_original_products,...s.rejected_partial_product_paths];
 ck("Original21/rejected2/missing40+2 partition",eq(selected,s.selected_product_paths)&&selected.length===21&&partition.length===63&&new Set(partition).size===63&&eq([...partition].sort(),[...all].sort())&&s.missing_original_products.length===40&&s.rejected_partial_product_paths.length===2&&s.missing_original_receipts.length===2,{selected:s.selected_modules,rejected:s.rejected_partial_product_paths});
 ck("Reused three sources unchanged and dependency closed",s.selected_modules.every(z=>t.APPLICATION_BLOBS[z]===ot.APPLICATION_BLOBS[z]&&t.APPLICATION_IMPORTS[z].every(d=>!t.APPLICATION_MODULES.includes(d)||s.selected_modules.includes(d))),s.selected_modules);

 const p=s.future_carrier,l=x.original215_locator;
 ck("Actual215 provider envelope equals saved original",p.source_commit===l.source_commit&&p.base_commit===l.base_commit&&p.source_tree===l.source_tree&&p.run_id===l.run_id&&p.job_id===l.job_id&&p.run_attempt===l.run_attempt&&p.artifact.id===l.artifact.id&&p.artifact.name===l.artifact.name&&p.artifact.bytes===l.artifact.size_in_bytes&&"sha256:"+p.artifact.sha256===l.artifact.digest,{run:p.run_id,artifact:p.artifact.id,bytes:p.artifact.bytes});
 ck("Actual215 inventory and all4 receipt pins exact",p.expected_bound_payloads===l.collector.copied_files&&eq(p.expected_missing,l.collector.missing)&&eq(p.expected_custody_errors,l.collector.custody_errors)&&eq(p.raw_receipt_pins,l.raw_receipt_identities.pins)&&eq(p.binding_pin,l.raw_receipt_identities.pins["artifact-bindings.json"]),{payloads:p.expected_bound_payloads,missing:p.expected_missing.length});
 ck("215 proof outcomes excluded",p.native_outcomes_required===false&&has(p.authority_qualification,["transport only","excluded from current admission"])&&has(K,['"unrelated_future_carrier_proof_results_admitted": 0']),null);
 const raw=x.original211_raw_report,report=JSON.parse(raw),projection={};for(const k of ["schema","status","source_commit","mode","base","toolchain","verification_script_sha256","verification_support_sha256","allowed_axioms","requested_build_modules","requested_audit_projects","phases","errors"])projection[k]=report[k];projection.endpoint_audits=report.endpoint_audits||{};
 ck("Raw original211 identity and exact reviewed projection",git(raw)==="5a88cc18637ab1ad653c16b05588226b24a42fb1"&&utf8(raw).length===834998&&sha256Text(raw)===s.report_review.raw_report_pin.sha256&&eq(projection,s.report_review.observed_projection),{review:s.report_review.review_git_blob});
 ck("All9 original report/source bindings independently checked",s.modules.every(z=>{const q=x.original_math[s.original_source_blobs[z]];return git(q)===s.original_source_blobs[z]&&sha256Text(q)===report.source_modules_sha256[z];}),{source_count:9});
 ck("Original failure remains pre-FIRST and pre-audit",report.status==="failed"&&eq(Object.keys(report.phases).sort(),["build","rules"])&&report.phases.rules.status==="passed"&&report.phases.build.status==="failed"&&report.phases.build.returncode===1&&!Object.keys(report.endpoint_audits||{}).length&&s.report_review.original_first_replays===0&&s.report_review.original_full_source_audits===0,{retained_diagnostic_characters:report.phases.build.diagnostic_tail.length});
 ck("Exact original211 absence inventory retained",eq([...s.missing_original_products,...s.missing_original_receipts].sort(),x.original211_collection.missing)&&x.original211_collection.copied_files===19474&&x.original211_collection.custody_errors.length===0,{missing:42});
 ck("Reader and historical/current cores kept separate",s.reader_authority.git_blob===x.reader_git&&s.historical_core.git_blob===b.core.git_blob&&s.current_core.git_blob===f.core.git_blob&&has(af.require_current_core,['current is not old','current.__name__ != "__main__"'])&&has(af.read_future_carrier,['disk == set(files) | {"artifact-bindings.json"}','t._c.stream_record(t.safe_path(directory, name)) == pin','"The complete original211 subtree is not preserved exactly"']),{reader:s.reader_authority.git_blob,historical:s.historical_core.git_blob,current:s.current_core.git_blob});
 ck("Original315 objects authenticated without historical stat fabrication",has(A,['old.regular_bytes(directory, name) == selected[module][name]','len(parent["ledger_raw"]) == 7514','"historical_after315_stat_claimed": False','"historical_original211_after336_claimed": False','"accepted_module_keys_added": {}']),null);
 ck("Admission copies exactly21 and no ledger or partial file",has(af.validate_copy_plan,['len(validated["selected_products"]) == 21','old.LEDGER not in validated["selected_products"]','not (set(validated["selected_products"]) & set(SPEC["rejected_partial_product_paths"]))','"ledger_write_permitted": False, "source_write_permitted": False'])&&has(rf.main,['old.install_exact(root, name, raw)','assert name != old.LEDGER']),null);
 ck("Current336 before snapshot and all42 other products absent",has(af.snapshot_preservation,['len(pending) == 21 and len(current_intake["installed_dependency_fingerprints"]) == 315','require(len(remaining) == 42','"EXACT336_FINGERPRINTS_BEFORE_NATIVE"','"historical_original211_after336_claimed": False']),{current_before:336});
 ck("Explicit phase ledger check repairs reported defect",has(af.check_current_restore,['after_native=False','isinstance(after_native, bool)','if not after_native:','ledger_raw == validated["ledger_raw"]','current_ledger == {**validated["ledger"], **new_keys}','len(new_keys) == 9','in validated["receipt"]["original_pending_module_keys"].items()']),{before:"exact7514 bytes",after:"baseline plus nine current keys"});
 ck("Both after paths propagate explicit phase",has(rf.load_context,['after_native=False','after_native=after_native'])&&rf.validate_resume.includes("current_core=current_core, after_native=after)")&&rf.main.includes('require_intake=mode != "prepare", after_native=mode == "after")'),null);
 ck("All315 direct fingerprints preserved in both phases",has(af.check_current_restore,['len(current_intake["installed_dependency_fingerprints"]) == 315','old.installed_file_fingerprint(root, name) == fingerprint','old.check_record(old.regular_bytes(root, name), validated["original_install_records"][name], name)']),null);
 ck("All336 retained bytes/stats and final378 enforced",has(af.validate_preservation,['len(accepted) == 315 and len(pending) == 21','for name, fingerprint in {**accepted, **pending}.items():','old.installed_file_fingerprint(root, name) == fingerprint','len(final_products) == 378','new_keys[module] == key','set(final) == set(baseline) | set(new_keys)']),{original_pending_keys_preserved:3});

 ck("Nine FIRSTs and13 source axiom audits exact",has(af.validate_canonical_completion,['replay["module_count"] == replay["requested_replay_count"] == 9','replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0','replay["accepted_module_keys"] == after["final_new_module_keys"]','report["phases"]["axioms"]["endpoint_entries_checked"] == 13','set(axioms) <= current.AXIOMS']),null);
 ck("Truncated log cannot reject a complete valid build",has(af.validate_canonical_completion,['len(remaining) == 6','len(after["final_product_records"]) == 378','"ALL42_ABSENT_BEFORE_SUCCESSFUL_CANONICAL_BUILD_AND_PRESENT_AFTER"','"displayed_build_log_may_be_truncated": True'])&&!af.validate_canonical_completion.includes('require(len(observed_new_builds) == 6'),{authority:"all42 absent before; canonical success; final378 actual records"});
 ck("Exact-token original build rejection retained",has(af.validate_canonical_completion,['(?<![A-Za-z0-9_.])','(?![A-Za-z0-9_.])','current.APPLICATION_ACCEPTED_MODULES + SPEC["selected_modules"]','"An accepted or reused compiled original was compiled again"']),{protected_modules:48});
 ck("Preparation and before/after receipt identities complete",has(rf.validate_preparation,['receipt == expected_preparation(context)'])&&has(rf.validate_restore_receipt,['receipt["admission"] == v["receipt"]','receipt["immutable_helpers"] == PINS','snapshot["accepted_product_fingerprints"] == context["intake"]["installed_dependency_fingerprints"]'])&&has(rf.validate_resume,['final == expected']),null);
 ck("Preflight direct-parent and exact9 additions",has(P,['git("rev-parse", "HEAD^") == os.environ["EXPECTED_PARENT"] == base','assert active == expected','"cat-file", "-e", base + ":" + name','== "A", name','admission.require_bound_admission()']),{canonical_additions:9,registry_additions:1});
 ck("Full literal headers and proof delimiters checked",has(P,['assert text.count(header + " := by") == 1','t.require_application_audit_contract(manifest, module, source)'])&&has(K,['assert text.count(header + " := by") == 1','outcome["returncode"] == 0'])&&has(I,['source.count(header + " := by") == 1']),null);
 ck("Imported runner and registry byte-identical",I===b.imported_runner.content&&f.registry.content===b.registry.content,{runner:f.imported_runner.git_blob,registry:f.registry.git_blob});
 ck("Imported examples preserve378 products and ledger",has(I,['assert len(before) == 378','command = ["lake", "env", "lean", str(local)]','assert after == before','t.regular_bytes(root,t.LEDGER) == ledger_before','timeout=min(limits["audit_file_wall_seconds"], remaining)'])&&has(K,['full_audits["full_example_count"] == 13 and len(full_audits["results"]) == 9','fingerprints == full_audits["all378_product_fingerprints_before"] == full_audits["all378_product_fingerprints_after"]']),{files:9,examples:13,no_product_output_flag:true});
 ck("Final checker requires continuation and exact ledger union",has(K,['resume.validate_resume(root, tmp, after=True, current_core=t)','resumed["current_final_products"] == 378','replay["accepted_module_keys"][module] == key == ledger[module]','ledger == {**original_ledger, **new_keys}']),null);
 ck("Complete acceptance preserved behind bounded stdout index",has(K,['json.dumps(result, indent=2) + "\\n"','"evidence_kind": "STDOUT_INDEX_OF_COMPLETE_ARTIFACT_ACCEPTANCE"','len(compact_stdout.encode("utf-8")) < 200000','"compiled_prefix_after": (tmp, t.APPLICATION_RUNTIME + "-compiled-prefix-after.json")']),null);
 ck("One physical carrier preserves every nested original",has(E,['carrier_prefix = "original/compiled211-carrier/"','for name in sorted(set(original_files) | {"artifact-bindings.json"}):','copy(t.safe_path(carrier_directory, name), carrier_prefix + name, link_original=True)','"original211": carrier_prefix + carrier_spec["original211_view"]','"continuation202": prefix','actual = copied.get(prefix + name)']),null);
 ck("Actual structured failure preserved conditionally",has(E,['failure_name = t.APPLICATION_RUNTIME + "-compiled-prefix-failure.json"','if failure_path.exists() or failure_path.is_symlink():','copy(failure_path, failure_name)'])&&(E.match(/compiled-prefix-failure\.json/g)||[]).length>=2,{no_success_missing_failure_record:true});
 ck("Three208 exports preserve raw bytes without new acquisition",has(E,['for key in ("intake", "imported", "acceptance")','t.check_pin(raw, pin, "Selected original208 raw export: "','chunk_size = 49152','"json_reserialization": False','"new_original_acquisitions": 0']),{records:3,bytes:998559,chunks:23});
 ck("One215 report export is bounded DATA only",has(E,['carrier_spec["diagnostic_report"]','t.check_pin(future_raw, future_pin, "Exact original215 raw report export")','len(future_raw) == 832939','assert len(future_chunks) == 17','"mathematical_acceptance_claim": False']),{report_bytes:832939,chunks:17});
 ck("One archive download and fixed canonical command", (W.match(/uses: actions\/download-artifact@v4/g)||[]).length===1&&has(W,['resume_compiled211.py prepare','resume_compiled211.py admit','resume_compiled211.py after','tools/verify.py --changed "$BASE_COMMIT" --report-json','original/carrier211/original/continuation202']),null);
 ck("Original resource caps and operation order preserved",has(W,['timeout-minutes: 60','ulimit -v 8388608','ulimit -t 1800','timeout 1800 python3 -B tools/verify.py','timeout 300 bash -euo pipefail','timeout 900 python3 -B','KERNEL_REPLAY_JOBS: "1"','LEAN_NUM_THREADS: "1"','if: always()'])&&W.indexOf('resume_compiled211.py admit')<W.indexOf('tools/verify.py --changed')&&W.indexOf('tools/verify.py --changed')<W.indexOf('resume_compiled211.py after'),{restore:300,native:1800,after:300,imported:900,perfile:60,memory_KiB:8388608,serial:1});
 ck("All selected source pins agree across host files",has(W,[f.admission.git_blob,f.resume.git_blob,f.checker.git_blob,f.preflight.git_blob,f.collector.git_blob,f.imported_runner.git_blob])&&has(P,[f.admission.git_blob,f.resume.git_blob])&&K.includes(f.resume.git_blob)&&E.includes(f.admission.git_blob)&&eq(literalAssignment(R,"PINS"),{"restore_inputs.py":f.core.git_blob,"admit_compiled211.py":f.admission.git_blob,"target_constants.py":f.constants.git_blob}),null);
 ck("Necessary-results scope remains explicit",has(K,['These necessary restrictions do not prove full-history realization, resolve the whole residual/F8 case, or resolve P196.']),null);

 const inv=x.inverse, inverseRows=[];let stageTotal=0,positionTotal=0;
 const names={"restore_inputs.py":"core","target_constants.py":"constants","candidate-inputs.json":"manifest","registry.json":"registry","run_imported_audits.py":"imported_runner","admit_compiled211.py":"admission","resume_compiled211.py":"resume","compiled211-admission-spec.json":"spec_file","check.py":"checker","preflight.py":"preflight","collect_evidence.py":"collector","workflow.yml":"workflow"};
 for(const row of inv.files){
  let z=row.baseline;if(git(z)!==row.before_git_blob||utf8(z).length!==row.before_utf8_bytes)throw Error("inverse baseline "+row.name);
  for(const h of row.stages){
   if(git(z)!==h.before_git_blob||h.positions.length!==h.occurrences)throw Error("stage input "+row.name);
   for(let i=h.positions.length-1;i>=0;i--){const at=h.positions[i];if(z.slice(at,at+h.old.length)!==h.old)throw Error("forward context "+row.name);z=z.slice(0,at)+h.new+z.slice(at+h.old.length);}
   if(git(z)!==h.after_git_blob)throw Error("stage output "+row.name);
   stageTotal++;positionTotal+=h.occurrences;
  }
  if(z!==row.selected||git(z)!==row.after_git_blob||utf8(z).length!==row.after_utf8_bytes||z!==f[names[row.name]].content)throw Error("selected "+row.name);
  for(const h of [...row.stages].reverse()){
   if(git(z)!==h.after_git_blob)throw Error("reverse input "+row.name);
   const positions=h.positions.map((at,i)=>at+i*(h.new.length-h.old.length));
   for(let i=positions.length-1;i>=0;i--){const at=positions[i];if(z.slice(at,at+h.new.length)!==h.new)throw Error("reverse context "+row.name);z=z.slice(0,at)+h.old+z.slice(at+h.new.length);}
   if(git(z)!==h.before_git_blob)throw Error("reverse output "+row.name);
  }
  if(z!==row.baseline)throw Error("whole inverse "+row.name);
  inverseRows.push({file:row.name,before_git_blob:row.before_git_blob,after_git_blob:row.after_git_blob,stages:row.stages.length,positions:row.stages.reduce((n,h)=>n+h.occurrences,0),full_forward:true,full_inverse:true});
 }
 ck("Twelve full-file forward and inverse pairs",inverseRows.length===12&&stageTotal===74&&positionTotal===75,{files:12,stages:stageTotal,positions:positionTotal});
 ck("All intermediate Git identities and final readbacks exact",inv.files.every(z=>f[names[z.name]].git_blob===z.after_git_blob),inverseRows);
 const defs=new Set(["__file__","__name__"]);
 for(const src of [f.core.content,f.constants.content,...Object.values(x.authority).map(z=>z.text)]){
  for(const z of src.matchAll(/^(?:def|class)\s+([A-Za-z_]\w*)/gm))defs.add(z[1]);
  for(const z of src.matchAll(/^([A-Za-z_]\w*)\s*=/gm))defs.add(z[1]);
 }
 const references=[...new Set([...([P,K,E,I,R,A].join("\n")).matchAll(/(?<![A-Za-z0-9_.])(?:t|current|old|c)\.([A-Za-z_]\w*)/g)].map(z=>z[1]))].sort();
 ck("All76 concrete inherited API references resolve",references.length===76&&references.every(n=>defs.has(n)),references);
 const main=cf.main,initial=main.slice(main.indexOf("state = {"),main.indexOf("    write_receipt(receipt, state)"));
 const assigns=new Set([...main.matchAll(/\bstate\["([^"]+)"\]\s*=/g)].map(z=>z[1]));
 for(const z of initial.matchAll(/"([^"]+)":/g))assigns.add(z[1]);
 const intake=[...new Set([...K.matchAll(/\bintake\["([^"]+)"\]/g)].map(z=>z[1]))].sort();
 ck("All37 current intake fields have actual writers",intake.length===37&&intake.every(n=>assigns.has(n)),intake);
 const resumed=[...new Set([...K.matchAll(/\bresumed\["([^"]+)"\]/g)].map(z=>z[1]))].sort();
 const resumeKeys=new Set([...rf.completion_result.matchAll(/"([^"]+)":/g)].map(z=>z[1]));
 ck("All7 continuation result fields have actual writers",resumed.length===7&&resumed.every(n=>resumeKeys.has(n)),resumed);
 const fullAudits=[], imports=[];
 function count(s,needle){return s.split(needle).length-1;}
 function binderNames(h){
  let i=h.indexOf("\n")+1;const out=[];
  while(i<h.length){
   while(/\s/.test(h[i]||""))i++;
   if(h[i]!=="(")break;
   let j=i,depth=0;for(;j<h.length;j++){if(h[j]==="(")depth++;if(h[j]===")"&&--depth===0)break;}
   if(j===h.length)throw Error("unclosed binder");
   const inner=h.slice(i+1,j),p=inner.indexOf(":");if(p<0)throw Error("missing binder colon");
   out.push(...inner.slice(0,p).trim().split(/\s+/));i=j+1;
  }return out;
 }
 for(const module of t.APPLICATION_MODULES){
  const source=x.math[t.APPLICATION_BLOBS[module]],im=[...source.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(z=>z[1]);
  if(git(source)!==t.APPLICATION_BLOBS[module])throw Error("source identity "+module);
  if(!eq(im,t.APPLICATION_IMPORTS[module]))throw Error("actual import graph "+module);
  imports.push({module,source_git_blob:git(source),imports:im});
  const ar=t.APPLICATION_IMPORTED_AUDIT_INPUTS.find(z=>z.module===module),audit=x.math[ar.git_blob];
  if(git(audit)!==ar.git_blob)throw Error("audit identity "+module);
  for(const endpoint of ar.endpoints){
   const h=t.APPLICATION_PUBLIC_TYPES[endpoint],result=t.APPLICATION_RESULT_TYPES[endpoint],nm=endpoint.split(".").pop(),args=binderNames(h);
   const example="example"+h.slice(("theorem "+nm).length)+" := by";
   if(count(source,h+" := by")!==1||count(audit,example)!==1||!h.endsWith(result)||args.length!==t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[endpoint])throw Error("full endpoint "+endpoint);
   const exactCall="  exact "+endpoint+" "+args.join(" ");
   if(!audit.includes(exactCall))throw Error("full applied call "+endpoint);
   fullAudits.push({module,endpoint,explicit_arguments:args.length,complete_source_header:true,complete_imported_example:true,complete_result:true});
  }
 }
 ck("Nine actual source imports match the frozen DAG",imports.length===9,imports);
 ck("Thirteen complete headers/results and imported calls match",fullAudits.length===13&&fullAudits.reduce((n,z)=>n+z.explicit_arguments,0)===182,fullAudits);
 const index=x.final_index,contract=x.final_contract;
 ck("Final author index and contract bind all12 exact files",Object.keys(index.files).length===12&&eq(index.files,contract.selected_files)&&Object.entries(index.files).every(([n,v])=>v.git_blob===f[names[n]].git_blob&&v.bytes===utf8(f[names[n]].content).length),{index:x.final_index_pin,contract:x.final_contract_pin});
 ck("Final contract scope and unbound base remain exact",contract.base_commit===null&&index.base_commit===null&&eq(contract.explicit_argument_counts,t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS)&&eq(contract.full_public_types,t.APPLICATION_PUBLIC_TYPES)&&eq(contract.full_result_types,t.APPLICATION_RESULT_TYPES)&&contract.scope.before_native_product_fingerprints===336&&contract.scope.after_native_products===378&&contract.scope.first_official_replays===9,{scope:contract.scope,unresolved:contract.unresolved});
 ck("Author373 result independently reproduced exactly",x.author_reproduced_exact&&x.author_result.check_count===373,{verifier:x.author_verifier_pin,input:x.author_input_pin,mechanical:x.author_mechanical_pin,checks:373});
 ck("All execution and evidence qualifications retained",x.execution.python_controller===0&&x.execution.lean===0&&x.execution.provider===0&&x.execution.archives===0&&x.execution.refs===0&&contract.unresolved.compressed_zip_hash_computed_by_helper===false,{execution:x.execution,actual_binary_intake:false,large_original208_receipts_independently_read:false});
 return {schema:"p196-original211-compiled-continuation-independent-peer-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,check_count:checks.length,files:Object.fromEntries(Object.entries(f).map(([k,v])=>[k,{git_blob:v.git_blob,bytes:utf8(v.content).length}])),inverse:{files:12,stages:stageTotal,positions:positionTotal,rows:inverseRows},interfaces:{api_count:references.length,intake_fields:intake.length,continuation_fields:resumed.length},source_audits:fullAudits,source_imports:imports,scope:contract.scope,source_only_qualifications:contract.unresolved,execution:x.execution};
}

function verifyFrozenNineContinuationPeer(input){
 if(git(input.author_input)!=="f1b1f8a06ce6a7e7b92a97d99f18a263d83f03bf"||git(input.author_verifier)!=="5105a9a8172ae873c3a88fd1a641adf60c1d0435"||git(input.author_mechanical)!=="0408f711ea4d0778346746c57e23edfe61cc30e5")throw Error("author input identity");
 if(git(input.final_index)!=="c0ac96c04188a102544653b6214dcf2364b80294"||git(input.final_contract)!=="7def4dd717472a2c5d2c6754b21aaf5cf4206b6c")throw Error("final metadata identity");
 const a=JSON.parse(input.author_input),files={},baselines={};
 const map={"restore_inputs.py":"core","target_constants.py":"constants","candidate-inputs.json":"manifest","registry.json":"registry","run_imported_audits.py":"imported_runner","admit_compiled211.py":"admission","resume_compiled211.py":"resume","compiled211-admission-spec.json":"spec_file","check.py":"checker","preflight.py":"preflight","collect_evidence.py":"collector","workflow.yml":"workflow"};
 for(const [name,r]of Object.entries(a.files))files[map[name]]={git_blob:r.pin,content:r.text};
 for(const name of ["restore_inputs.py","target_constants.py","candidate-inputs.json","registry.json","run_imported_audits.py"]){const r=a.inverse.files.find(r=>r.name===name);baselines[map[name]]={git_blob:r.before_git_blob,content:r.baseline};}
 const fn=Function(input.author_verifier+";return verifyOriginal211Continuation;")();
 const authorResult=fn(a),authorSaved=JSON.parse(input.author_mechanical);
 const x={files,baselines,spec:a.spec,old_derived:input.old_derived,original215_locator:a.provider215,original211_raw_report:a.raw211,original_math:a.math,original211_collection:input.original211_collection,reader_git:a.authority.reader.pin,inverse:a.inverse,authority:a.authority,math:a.math,final_index:JSON.parse(input.final_index),final_contract:JSON.parse(input.final_contract),final_index_pin:git(input.final_index),final_contract_pin:git(input.final_contract),author_result:authorResult,author_reproduced_exact:JSON.stringify(authorResult)===JSON.stringify(authorSaved),author_verifier_pin:git(input.author_verifier),author_input_pin:git(input.author_input),author_mechanical_pin:git(input.author_mechanical),execution:input.execution};
 return verifyNineContinuation211(x);
}
