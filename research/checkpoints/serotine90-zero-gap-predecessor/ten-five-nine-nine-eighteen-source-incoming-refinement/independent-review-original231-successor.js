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



function pythonFunctions(s){const ms=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(m=>({name:m[1],at:m.index}));const out={};for(let i=0;i<ms.length;i++){let end=i+1<ms.length?ms[i+1].at:s.length;const guard=s.indexOf("\nif __name__",ms[i].at);if(guard>=0&&guard<end)end=guard;out[ms[i].name]=s.slice(ms[i].at,end).trimEnd();}return out;}
function sortedJSON(x){if(Array.isArray(x))return "["+x.map(sortedJSON).join(",")+"]";if(x&&typeof x==="object")return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+sortedJSON(x[k])).join(",")+"}";return JSON.stringify(x);}


function verifyEighteen231Successor(input,complete=true){
 const checks=[],details={},ok=(name,condition,data={})=>{if(!condition)throw Error(name+": "+JSON.stringify(data));checks.push({name,status:"PASS",...data});};
 const eq=(a,b)=>sortedJSON(a)===sortedJSON(b),has=(s,...parts)=>parts.every(p=>s.includes(p)),journal=JSON.parse(input.inverse.text),f={...input.external_files};
 for(const [key,ref] of Object.entries(input.file_refs)){const row=journal.files.find(r=>r.name===ref.name);if(!row)throw Error("Unknown inverse file "+ref.name);f[key]={pin:row[ref.side==="baseline"?"before_git_blob":"after_git_blob"],text:row[ref.side]};}
 const txt=k=>f[k].text;
 const identities=Object.entries(f).map(([key,row])=>({key,pin:row.pin,actual:git(row.text),bytes:utf8(row.text).length}));
 ok("Every immutable input source matches its exact Git identity",identities.every(r=>r.pin===r.actual),{files:identities});
 const spec=JSON.parse(txt("newSpec")),oldSpec=literalAssignment(txt("admission"),"SPEC"),manifest=JSON.parse(txt("newManifest")),oldManifest=JSON.parse(txt("manifest")),idx=JSON.parse(txt("index")),diag=JSON.parse(txt("diagnosis"));
 const nf=pythonFunctions(txt("newAdmission")),of=pythonFunctions(txt("admission")),nc=pythonFunctions(txt("newCore")),oc=pythonFunctions(txt("core")),nr=pythonFunctions(txt("newRunner")),or=pythonFunctions(txt("runner"));
 ok("Bounded original231 failure precedes all Lean",diag.counts.Lean_processes===0&&diag.counts.first_replays===0&&diag.counts.imported_audits===0&&diag.counts.accepted_delta===0&&diag.future_carrier.id===17904017415);
 ok("Current mathematical source and full321 interface unchanged",eq(spec.current_source_blobs,oldSpec.current_source_blobs)&&eq(spec.modules,oldSpec.modules)&&eq(spec.current_imports,oldSpec.current_imports)&&eq(manifest.targets,oldManifest.targets)&&eq(manifest.audit_public_types,oldManifest.audit_public_types)&&eq(manifest.audit_result_types,oldManifest.audit_result_types)&&eq(manifest.imported_audit_inputs,oldManifest.imported_audit_inputs)&&Object.values(manifest.audit_explicit_argument_counts).reduce((a,b)=>a+b,0)===321&&manifest.endpoints.length===29);
 ok("Null manifest changes only exact CORE source binding",txt("newManifest")===txt("manifest").replace(f.core.pin,f.newCore.pin)&&manifest.base_commit===null&&Object.keys(manifest).length===39);
 ok("Selected constants registry and imported interface remain unchanged",manifest.authority_helper_blobs[idx.packet+"/target_constants.py"]===idx.runtime_files["target_constants.py"].git_blob&&spec.current_core.target_git_blob===idx.runtime_files["target_constants.py"].git_blob&&spec.current_core.registry_git_blob===idx.runtime_files["registry.json"].git_blob&&eq(manifest.imported_audit_inputs,oldManifest.imported_audit_inputs));


 const names=Object.keys(oc),sameCore=names.filter(n=>oc[n]===nc[n]);ok("Nineteen inherited CORE functions are byte exact",names.length===20&&Object.keys(nc).length===20&&sameCore.length===19&&names.filter(n=>!sameCore.includes(n)).join()==="main");
 let expectedCore=txt("core").replace('-compiled223-carrier-donor','-compiled231-carrier-donor').replace('/ "original/compiled215-carrier/original/compiled211-carrier/original/carrier211"','/ "original/compiled223-carrier/original/compiled215-carrier/original/compiled211-carrier/original/carrier211"').replace('The separately authenticated original223 carrier retains complete original218 and original215 ','The separately authenticated original231 carrier retains complete original223, original218 and original215 ');
 ok("Whole CORE changes only nested carrier path and explanatory text",expectedCore===txt("newCore"));
 const inherited=Object.keys(oldSpec).filter(k=>!["status","current_core","future_carrier","report_review"].includes(k));ok("All34 remaining historical SPEC fields are unchanged",inherited.length===34&&inherited.every(k=>eq(spec[k],oldSpec[k])));
 const sameFns=Object.keys(of).filter(k=>of[k]===nf[k]);ok("Sixteen admission functions retain exact source bodies",sameFns.length===16&&Object.keys(nf).length===21&&["check_current_restore","validate_copy_plan","snapshot_preservation","validate_preservation","validate_canonical_completion","_read_bound_directory"].every(k=>sameFns.includes(k)));
 ok("Complete original223 reader is preserved under ordinary rename",nf.read_original223_carrier===of.read_future_carrier.replace("def read_future_carrier(","def read_original223_carrier(").replace('SPEC["future_carrier"]','SPEC["original223"]'));
 const carrier=spec.original231,receipt=JSON.parse(txt("original231ReceiptIds"));
 ok("Actual231 immutable source run tree and reserved artifact match saved evidence",carrier.source_commit===diag.source&&carrier.source_tree===diag.tree&&carrier.base_commit===diag.base&&carrier.run_id===diag.run&&carrier.job_id===diag.job&&carrier.run_attempt===diag.attempt&&carrier.artifact.id===diag.future_carrier.id&&carrier.artifact.bytes===diag.future_carrier.bytes&&carrier.artifact.sha256===diag.future_carrier.sha256&&eq(carrier.binding_pin,diag.future_carrier.binding));
 ok("Current physical carrier is exactly original231 plus runtime directory",eq(spec.future_carrier,{...carrier,directory_name:spec.runtime+"-compiled231-carrier-donor"})&&carrier.native_acceptance===false&&carrier.native_outcomes_required===false);
 ok("Binding and failure raw identities match actual saved receipt index",eq(carrier.raw_receipt_pins,receipt.pins)&&receipt.source_commit===carrier.source_commit&&Number(receipt.run_id)===carrier.run_id);
 const failureText=JSON.stringify(carrier.expected_failure,null,2)+"\n";ok("Exact403 failure literal matches actual raw Git identity",utf8(failureText).length===403&&git(failureText)===carrier.raw_receipt_pins[carrier.failure_receipt].computed_git_blob&&has(txt("runner"),'path.write_text(json.dumps(failure, indent=2) + "\\n")'));
 ok("Every original231 missing product remains a required absence",carrier.expected_missing.length===450&&carrier.expected_missing.filter(x=>x.includes("/.lake/build/")).length===441&&carrier.expected_bound_payloads===21211&&carrier.expected_custody_errors.length===0&&eq(carrier.expected_missing,[...new Set(carrier.expected_missing)].sort())&&!carrier.expected_missing.some(x=>x.startsWith(carrier.original223_view)));


 ok("Full member guard retains exact inventory safety and byte checks",has(nf._read_bound_directory,'disk == set(files) | {"artifact-bindings.json"}','not path.is_symlink()','not Path(name).is_absolute()','".." not in Path(name).parts','t._c.stream_record(t.safe_path(directory, name)) == pin','binding["missing"] == p["expected_missing"]'));
 ok("Outer231 checks exact fixed source bodies and failure before nested admission",has(nf.read_future_carrier,'for name, pin in SPEC["original231_fixed_files"].items():','t.git_blob(t.regular_bytes(directory, name)) == pin','failure == p["expected_failure"]','nested = read_original223_carrier(')&&nf.read_future_carrier.indexOf('failure == p["expected_failure"]')<nf.read_future_carrier.indexOf('nested = read_original223_carrier('));
 ok("Nested223 complete subtree and every identity match outer carrier",has(nf.read_future_carrier,'{prefix + name for name in nested["binding"]["files"]}','binding["files"][prefix + name] == pin','nested["directory"] == directory / p["original223_view"].rstrip("/")','"carrier_raw_binding": raw'));
 ok("All nested view prefixes are exact joins without relocation",carrier.original223_view==="original/compiled223-carrier/"&&["original218_view","original215_view","original211_view","original208_view"].every(k=>carrier[k]===carrier.original223_view+spec.original223[k]));
 ok("Outer231 contributes no object ledger key or acceptance",has(nf.read_future_carrier,'return {**nested, "carrier": directory','"original231_failure": failure')&&nf.read_future_carrier.includes("No failed231 product, ledger, replay key or acceptance is admitted.")&&spec.selected_modules.length===3&&spec.selected_product_paths.length===21&&spec.rejected_partial_product_paths.length===2&&spec.missing_original_products.length===47);
 const oldFixed=Object.fromEntries(Object.values(idx.runtime_files).filter(r=>!r.path.endsWith("/candidate-inputs.json")).map(r=>[r.path,r.git_blob]));
 oldFixed[idx.workflow]=idx.runtime_files["workflow.yml"].git_blob;oldFixed[manifest.registry_path]=idx.runtime_files["registry.json"].git_blob;
 for(const row of idx.source_inventory)oldFixed[row.canonical_path]=row.source_git_blob;
 ok("Every pinned original231 runtime and mathematical source matches historical selection",eq(spec.original231_fixed_files,oldFixed));
 const recovery=JSON.parse(txt("raw223Recovery"));
 ok("Recovered223 report pin uses actual saved recovery evidence",spec.report_review.full_raw_body_reviewed===true&&spec.report_review.review_git_blob===f.raw223Recovery.pin&&eq(spec.report_review.raw_report_pin,recovery.original223_report)&&recovery.chunks===17&&recovery.status==="PASS_DATA_ONLY_NATIVE231_NOT_RUN");
 ok("Recovered223 projection is validated before unchanged semantic checks",has(nf.validate_original223_report,'report_projection(report) == reviewed["observed_projection"]','set(phases) == {"rules", "build"}','phases["rules"]["status"] == "passed"','report["errors"] == ["lake build failed"]','and not report.get("endpoint_audits")')&&spec.report_review.observed_projection.status==="failed"&&eq(spec.report_review.observed_projection.phases.build,spec.report_review.known_build_phase));
 ok("Unknown21 compiled identities and three pending keys stay null until intake",Object.keys(spec.report_review.selected_product_records).length===21&&Object.values(spec.report_review.selected_product_records).every(v=>v===null)&&Object.keys(spec.report_review.original_pending_module_keys).length===3&&Object.values(spec.report_review.original_pending_module_keys).every(v=>v===null));
 const addedReceipt='        "original231_failure": {**old.record(bundle["original231_failure_raw"]),\n                                "computed_git_blob": old.git_blob(bundle["original231_failure_raw"])},\n        "original231_native_started": False,\n';
 ok("Original223 validation changes only two honest carrier provenance fields",nf.validate_original223.replace(addedReceipt,"")===of.validate_original223);
 details.inherited_core_functions=sameCore;details.inherited_admission_functions=sameFns;details.unchanged_spec_fields=inherited;


 let expectedRunner=txt("runner").replace(f.core.pin,f.newCore.pin).replace(f.admission.pin,f.newAdmission.pin).replace('"logical208_view": a.SPEC["original223"]["original208_view"]','"logical208_view": a.SPEC["future_carrier"]["original208_view"]');
 ok("Whole runner changes only two pins and physical-relative208 view",txt("newRunner")===expectedRunner&&Object.keys(nr).length===8);
 ok("Single same-process restoration context and fresh after validation are retained",has(nr.main,'context = load_context(root, tmp,','after_native=mode == "after"','verified_context=context','a.check_current_restore(root, v, accepted_intake, context["manifest"], old, c,','after_native=False')&&has(nr.load_context,'bundle = admission.read_future_carrier(carrier, root, reader)','validated = admission.validate_original223(bundle, old)','after_native=after_native'));
 ok("Original7514 before and exact18 actual keys after remain enforced",has(nf.check_current_restore,'if not after_native:','new_keys','18')&&nf.check_current_restore===of.check_current_restore&&nf.validate_canonical_completion===of.validate_canonical_completion&&nf.validate_preservation===of.validate_preservation);
 ok("Preflight checks all four current continuation paths before acquisition",has(txt("newPreflight"),'for name, blob in t.CONTINUATION_PRODUCER["fixed_source_files"].items():','assert git("hash-object", name) == blob, name')&&txt("newWorkflow").indexOf("Check exact source additions")<txt("newWorkflow").indexOf("uses: actions/download-artifact@v4"));
 const pr=JSON.parse(txt("completeClosure")),fixed=spec.original208.fixed_source_files,map=new Set();
 for(const row of idx.source_inventory){map.add(row.canonical_path);map.add(row.source_checkpoint_path);map.add(row.audit.path);}
 for(const module of Object.keys(manifest.accepted_dependencies))map.add("lean/"+module.replaceAll(".","/")+".lean");
 for(const path of manifest.ownership_files)map.add(path);
 for(const path of Object.keys(manifest.support_file_blobs))map.add(path);
 for(const path of Object.keys(idx.required_checkout_authorities))map.add(path);
 for(const path of Object.keys(fixed))map.add(path);
 for(const row of Object.values(idx.runtime_files))map.add(row.path);
 map.add(manifest.registry_path);map.add(manifest.workflow_path);
 for(const path of ["tools/verify.py","tools/lean_source.py","lean/lakefile.lean","lean/lakefile.toml","lean/lake-manifest.json","lean/lean-toolchain","lean/registry.json","lean/registry_policy.json",".github/workflows/verify.yml","AGENTS.md"])map.add(path);
 const paths=[...map].sort(),wm=/sparse-checkout: \|\n((?: {12}.+\n)+)/.exec(txt("newWorkflow"));
 ok("Exact163 current paths are independently reconstructed",paths.length===163&&eq(paths,[...pr.required_concrete_paths].sort()));
 const patterns=wm?wm[1].trim().split("\n").map(x=>x.trim()):[];
 const covers=(path,ps)=>ps.some(p=>p==="**/AGENTS.md"?path==="AGENTS.md"||path.endsWith("/AGENTS.md"):p.endsWith("/")?path.startsWith(p.slice(1)):path===p.slice(1));
 ok("Exact23 sparse patterns cover complete current path reconstruction",patterns.length===23&&eq(patterns,pr.patterns)&&paths.every(path=>covers(path,patterns))&&has(txt("newWorkflow"),"fetch-depth: 2","sparse-checkout-cone-mode: false"));
 const missingOld=paths.filter(path=>!covers(path,idx.sparse_checkout.patterns));
 ok("Original20-pattern regression exposes exactly three fixed continuation omissions",eq(missingOld,[...pr.regression.old_omitted_paths].sort())&&missingOld.length===3&&Object.keys(fixed).filter(path=>!path.endsWith("/continue_original202.py")).every(path=>missingOld.includes(path)));
 const br=JSON.parse(txt("closureReview"));
 ok("Bounded six-reader classification remains exact and complete for its stated scope",br.check_count===26&&br.status==="PASS_BOUNDED_SOURCE_ONLY"&&eq(br.four_current_continuation_files,fixed)&&eq(br.omitted_paths_confirmed.sort(),missingOld)&&br.archive_only.length===3&&pr.bounded_independent_reader26===f.closureReview.pin);
 details.current_checkout_paths=paths;details.sparse_patterns=patterns;details.prior_omissions=missingOld;details.reader_classification=br;


 const oldCheck=pythonFunctions(txt("checker")),newCheck=pythonFunctions(txt("newChecker"));
 const checkStages=journal.files.find(r=>r.name==="check.py").stages;
 let expectedCheck=txt("checker");for(const s of checkStages)expectedCheck=expectedCheck.split(s.before).join(s.after);
 ok("Checker changes only resume identity and custody explanation",checkStages.length===3&&expectedCheck===txt("newChecker")&&Object.keys(oldCheck).every(k=>oldCheck[k]===newCheck[k]));
 const col=txt("newCollector"),oldCol=txt("collector"),colFns=pythonFunctions(col),oldColFns=pythonFunctions(oldCol);
 ok("Collector copy and path guards are unchanged",col.slice(col.indexOf("def copy("),col.indexOf("\npaths ="))===oldCol.slice(oldCol.indexOf("def copy("),oldCol.indexOf("\npaths =")));
 ok("Whole231 retention uses one owned carrier with exact nested views",has(col,'carrier_prefix = "original/compiled231-carrier/"','"original223": carrier_prefix + carrier_spec["original223_view"]','paths += list(t.CONTINUATION_PRODUCER["fixed_source_files"])')&&col.includes('if custody_errors:\n    raise RuntimeError'));
 ok("Recovered223 report remains an exact retained member",has(col,'original223_directory = carrier_directory / carrier_spec["original223_view"]','t.check_pin(original_raw, original_pin, "Exact recovered original223 raw report retained")','"repeated_raw_export_chunks": 0','"earlier_discarded_build_stdout_reconstructed": False')&&!col.includes("p196-original223-selected-raw-base64-chunk-v1"));
 const rawBlock=col.slice(col.indexOf("# Export current native authority"),col.lastIndexOf("\nif custody_errors:"));
 ok("Current raw export selects exactly three copied receipts with explicit byte limits",has(rawBlock,'"chunk_raw_bytes": 49152','"file_raw_bytes": 32 * 1024 * 1024','"total_raw_bytes": 64 * 1024 * 1024','t.APPLICATION_RUNTIME + "-verification.json"','t.APPLICATION_RUNTIME + "-acceptance.json"','t.APPLICATION_RUNTIME + "-full-imported-audits.json"','current_name not in copied','current_path.is_symlink()'));
 ok("Raw visibility rereads the preserved identity without JSON parsing",has(rawBlock,'current_raw = current_path.read_bytes()','t.record(current_raw) == copied[current_name]','current_identity == pins[current_name]','encoded = base64.b64encode(chunk)','"transport_identity": transport_identity','"json_reserialization": False')&&!/json\.loads|parse_json|read_text/.test(rawBlock));
 ok("Unavailable and oversized raw exports retain honest status",has(rawBlock,'"NO_PRESERVED_REGULAR_FILE"','"FILE_RAW_BYTE_LIMIT"','"TOTAL_RAW_BYTE_LIMIT"','"complete_file_retained": True','"complete_artifact_files_authoritative": True','"mathematical_acceptance_claim": False'));
 const wf=txt("newWorkflow"),oldWf=txt("workflow");
 ok("Exactly one actual231 archive acquisition is selected",([...wf.matchAll(/uses: actions\/download-artifact@v4/g)].length===1)&&has(wf,"(17904017415,51926415481,160545310905,1)","carrier['source_commit']=='4b0f59162f32f1c4a60604573d4a81b6cb100675'","-compiled231-carrier-donor")&&!wf.includes("(17901211101,51917189506"));
 const pinMap={"preflight.py":f.newPreflight.pin,"check.py":f.newChecker.pin,"collect_evidence.py":f.newCollector.pin,"run_imported_audits.py":f.imported.pin,"admit_compiled223.py":f.newAdmission.pin,"resume_compiled223.py":f.newRunner.pin};
 const wfMap=JSON.parse(/pins=(\{[^\n]+\})/.exec(wf)[1]);
 ok("All six pinned workflow bodies match the selected complete files",eq(wfMap,pinMap)&&wf.includes(f.newSpec.pin)&&spec.current_core.git_blob===f.newCore.pin&&literalAssignment(txt("newAdmission"),"SPEC").current_core.git_blob===f.newCore.pin);
 ok("Every current source identity is exact rather than an unbound descriptor",eq(literalAssignment(txt("newAdmission"),"SPEC"),spec)&&spec.current_core.target_git_blob===f.constants.pin&&spec.current_core.registry_git_blob===f.registry.pin&&has(txt("newPreflight"),f.newRunner.pin)&&has(txt("newChecker"),f.newRunner.pin));
 ok("All resource and native boundaries are unchanged",eq(spec.resources,oldSpec.resources)&&has(wf,'timeout-minutes: 60','LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"','timeout 300 python3 -B','timeout 1800 python3 -B tools/verify.py','timeout 900 python3 -B','ulimit -v 8388608','if: always()')&&pr.official_source_record===idx.sparse_checkout.official_source_record);
 const nStart=wf.indexOf("      - name: Run unchanged canonical verifier"),oStart=oldWf.indexOf("      - name: Run unchanged canonical verifier");
 ok("All canonical after imported and final evidence steps are byte exact",wf.slice(nStart)===oldWf.slice(oStart)&&nStart>0&&wf.includes("prepare_restore_admit"));
 ok("Imported full29 contract remains byte exact in all18 files",manifest.expected_fresh_modules===18&&manifest.expected_fresh_replays===18&&manifest.expected_audited_endpoints===29&&manifest.expected_original_product_count===315&&manifest.expected_installed_file_count===316&&manifest.expected_restored_project_modules===45&&manifest.expected_imported_project_modules===3&&manifest.ownership_files.length===24&&journal.unchanged.includes("run_imported_audits.py"));


 const originalReader=pythonFunctions(txt("oldReader")),hist=pythonFunctions(txt("historical215"));
 ok("Held reader boundaries retain current-file and archive-root separation",has(originalReader.read_completed_continuation,'p["fixed_source_files"]','regular_bytes(checkout, name) == regular_bytes(directory, name)')&&has(txt("historical215"),'read_carried_completed_continuation')&&JSON.parse(txt("readBoundary")).status==="BOUNDED_SOURCE_TRACE_COMPLETE_FULL_TRANSITIVE_CLOSURE_PENDING");
 const invRecords=[];let stageCount=0,positionCount=0;
 for(const row of journal.files){
  let forward=row.baseline;const stages=[];
  if(git(forward)!==row.before_git_blob||utf8(forward).length!==row.before_utf8_bytes)throw Error("Invalid inverse baseline: "+row.name);
  for(const s of row.stages){
   if(git(forward)!==s.before_git_blob||s.positions.length!==s.occurrences)throw Error("Invalid stage preimage: "+row.name+" "+s.label);
   const pp=s.positions;if(pp.some((p,i)=>!Number.isSafeInteger(p)||p<0||(i&&p<=pp[i-1])))throw Error("Unordered stage positions");
   for(let i=pp.length-1;i>=0;i--){const at=pp[i];if(forward.slice(at,at+s.before.length)!==s.before)throw Error("Stage old text mismatch");forward=forward.slice(0,at)+s.after+forward.slice(at+s.before.length);}
   if(git(forward)!==s.after_git_blob)throw Error("Invalid stage image: "+row.name+" "+s.label);
   stages.push({label:s.label,occurrences:s.occurrences,before:s.before_git_blob,after:s.after_git_blob});stageCount++;positionCount+=s.positions.length;
  }
  if(forward!==row.selected||git(forward)!==row.after_git_blob||utf8(forward).length!==row.after_utf8_bytes)throw Error("Invalid selected file "+row.name);
  let reverse=row.selected;
  for(const s of [...row.stages].reverse()){
   const shift=s.after.length-s.before.length;for(let i=s.positions.length-1;i>=0;i--){const at=s.positions[i]+i*shift;if(reverse.slice(at,at+s.after.length)!==s.after)throw Error("Inverse new text mismatch");reverse=reverse.slice(0,at)+s.before+reverse.slice(at+s.after.length);}
   if(git(reverse)!==s.before_git_blob)throw Error("Invalid inverse stage "+row.name);
  }
  if(reverse!==row.baseline)throw Error("Invalid recovered baseline "+row.name);
  invRecords.push({name:row.name,before:row.before_git_blob,after:row.after_git_blob,stages,forward_exact:true,inverse_exact:true});
 }
 ok("Complete51 stages56 positions replay forward and inverse exactly",stageCount===51&&positionCount===56&&journal.files.length===12&&journal.summary.changed_files===9&&git(input.inverse.text)===input.inverse.pin,{stage_count:stageCount,position_count:positionCount});
 ok("Every inverse baseline matches the immutable historical host index",journal.files.every(r=>idx.runtime_files[r.name].git_blob===r.before_git_blob));
 ok("Every complete selected inverse output matches independent frozen pins",journal.files.every(r=>input.expected_selected_pins[r.name]===r.after_git_blob)&&Object.keys(input.expected_selected_pins).length===12);
 ok("Exactly three inherited files are wholly unchanged",eq(journal.files.filter(r=>r.baseline===r.selected).map(r=>r.name),["target_constants.py","registry.json","run_imported_audits.py"])&&journal.base_commit===null);
 details.whole_file_inverses=invRecords;details.workflow_pins=pinMap;details.resources=spec.resources;details.raw_visibility_limits={chunk_bytes:49152,file_bytes:33554432,total_bytes:67108864};
 return {schema:"p196-original231-successor-independent-checks-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,checks,details,actions:input.actions,qualifications:["No Python, Lean, controller, provider, archive or ref execution.","The carrier is not yet acquired. Product bytes and pending replay keys remain runtime obligations.","Saved report recovery is source evidence, not a new independent provider intake.","Original231 failed before any Lean; it is transport custody only.","The historical20-pattern sparse review is retained with its concrete three-path omission and corrected23-pattern163-path scope."]};
}
