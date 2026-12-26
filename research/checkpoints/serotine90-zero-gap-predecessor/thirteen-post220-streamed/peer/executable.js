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


function pythonFunctions(s) {
  const ms=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(m=>({name:m[1],at:m.index}));
  const out={};for(let i=0;i<ms.length;i++){let end=i+1<ms.length?ms[i+1].at:s.length;const guard=s.indexOf('\nif __name__',ms[i].at);if(guard>=0&&guard<end)end=guard;out[ms[i].name]=s.slice(ms[i].at,end).trimEnd();}
  return out;
}

function sortedJSON(x) {
  if(Array.isArray(x))return "["+x.map(sortedJSON).join(",")+"]";
  if(x&&typeof x==="object")return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+sortedJSON(x[k])).join(",")+"}";
  return JSON.stringify(x);
}


function verifyPost220Host(a) {
 const checks=[],detail={},check=(name,ok,evidence={})=>{if(!ok)throw Error(name+": "+JSON.stringify(evidence));checks.push({name,status:"PASS",...evidence});};
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),se=(x,y)=>sortedJSON(x)===sortedJSON(y);
 const f={};for(const [k,v]of Object.entries(a.files)){check("Immutable text "+k,git(v.content)===v.git_blob&&utf8(v.content).length===v.utf8_bytes,{git_blob:v.git_blob,utf8_bytes:v.utf8_bytes});f[k]=v.content;}
 const inv=JSON.parse(f.inverse),curMap=a.current_file_keys;
 const reconstruct=(file,final)=>{
   let out=final;const stages=file.stages,trace=[];
   if(git(out)!==file.final_git_blob||utf8(out).length!==file.final_utf8_bytes)throw Error("Final file identity "+file.filename);
   for(let j=stages.length-1;j>=0;j--){
     const st=stages[j],pos=st.positions;
     if(git(out)!==st.after_git_blob)throw Error("Inverse after "+file.filename+" "+j);
     if(pos.some((x,i)=>!Number.isSafeInteger(x)||x<0||(i&&x<=pos[i-1])))throw Error("Position order");
     const delta=st.new_text.length-st.old_text.length;
     for(let k=pos.length-1;k>=0;k--){const at=pos[k]+k*delta;if(out.slice(at,at+st.new_text.length)!==st.new_text)throw Error("Inverse literal "+file.filename+" "+j);out=out.slice(0,at)+st.old_text+out.slice(at+st.new_text.length);}
     if(git(out)!==st.before_git_blob)throw Error("Inverse before "+file.filename+" "+j);
   }
   const baseline=out;if(git(out)!==file.baseline_git_blob||utf8(out).length!==file.baseline_utf8_bytes)throw Error("Baseline identity");
   for(let j=0;j<stages.length;j++){
     const st=stages[j];if(git(out)!==st.before_git_blob)throw Error("Forward before");
     for(let k=st.positions.length-1;k>=0;k--){const at=st.positions[k];if(out.slice(at,at+st.old_text.length)!==st.old_text)throw Error("Forward literal");out=out.slice(0,at)+st.new_text+out.slice(at+st.old_text.length);}
     if(git(out)!==st.after_git_blob)throw Error("Forward after");trace.push({ordinal:j+1,label:st.label,positions:st.positions.length,before:st.before_git_blob,after:st.after_git_blob});
   }
   if(out!==final)throw Error("Full forward comparison");return {baseline,trace};
 };
 const inverseRows=[],baselines={};for(const file of inv.files){const key=curMap[file.filename];if(!key||!(key in f))throw Error("Missing selected inverse file "+file.filename);const r=reconstruct(file,f[key]);baselines[file.filename]=r.baseline;inverseRows.push({filename:file.filename,baseline:file.baseline_git_blob,final:file.final_git_blob,stages:r.trace.length,positions:r.trace.reduce((s,x)=>s+x.positions,0),trace:r.trace});}
 for(const row of inv.unchanged_components||[]){const key=curMap[row.filename];if(!key||git(f[key])!==row.git_blob)throw Error("Unchanged component differs "+row.filename);}
 detail.inverse=inverseRows;
 check("Every complete file inverse and forward",inverseRows.length>=13,{files:inverseRows.length,stages:inverseRows.reduce((n,r)=>n+r.stages,0),positions:inverseRows.reduce((n,r)=>n+r.positions,0)});
 const core=pythonFunctions(f.core),oldcore=pythonFunctions(f.baselineCore),ad=pythonFunctions(f.admission),run=pythonFunctions(f.runner),stream=pythonFunctions(f.stream);
 const changed=Object.keys(oldcore).filter(n=>oldcore[n]!==core[n]);
 check("Fourteen inherited CORE function bodies unchanged",Object.keys(oldcore).length===15&&Object.keys(core).length===15&&eq(changed,["main"]),{changed,unchanged:Object.keys(oldcore).filter(n=>n!=="main")});
 const getConstants=src=>{const out={};for(const m of src.matchAll(/^([A-Z][A-Z_0-9]*)\s*=/gm))out[m[1]]=literalAssignment(src,m[1]);return out;};
 const c=getConstants(f.constants),oldc=getConstants(f.baselineConstants);
 const differences=Object.keys(oldc).filter(n=>!eq(oldc[n],c[n]));
 check("Target source and full public types unchanged",Object.keys(c).length===19&&eq(differences,["APPLICATION_PACKET","APPLICATION_RUNTIME","APPLICATION_WORKFLOW","APPLICATION_IMPORTED_AUDIT_INPUTS"]),{differences,constants:Object.keys(c).length});
 const oldPacket=oldc.APPLICATION_PACKET,newPacket=c.APPLICATION_PACKET,oldRuntime=oldc.APPLICATION_RUNTIME,newRuntime=c.APPLICATION_RUNTIME;
 const overlay=x=>typeof x==="string"?x.split(oldPacket).join(newPacket).split(oldRuntime).join(newRuntime).split(a.files.baselineConstants.git_blob).join(a.files.constants.git_blob).split(a.files.baselineCore.git_blob).join(a.files.core.git_blob):Array.isArray(x)?x.map(overlay):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[overlay(k),overlay(v)])):x;
 const manifest=JSON.parse(f.manifest),expected=overlay(JSON.parse(f.baselineManifest));expected.base_commit=null;
 check("Complete NULL manifest is exact historical envelope overlay",Object.keys(manifest).length===37&&se(manifest,expected)&&manifest.base_commit===null,{fields:Object.keys(manifest)});
 const arities=[12,23,22,26,0,30,12,21,23,26,0,28,12,19,12,27,28,28,12,12];
 check("Exact thirteen targets and twenty full headers",c.APPLICATION_MODULES.length===13&&Object.keys(c.APPLICATION_AUDITS).length===20&&eq(Object.values(c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),arities)&&arities.reduce((a,b)=>a+b,0)===373&&eq(manifest.audit_public_types,c.APPLICATION_PUBLIC_TYPES)&&eq(manifest.audit_result_types,c.APPLICATION_RESULT_TYPES),{arities,total:373});
 check("Accepted authority and ordered ownership envelope preserved",manifest.expected_imported_project_modules===29&&manifest.expected_restored_project_modules===38&&manifest.expected_original_product_count===266&&manifest.expected_installed_file_count===267&&manifest.ownership_files.length===23&&Object.keys(manifest.accepted_dependencies).length===38&&Object.keys(manifest.authority_helper_blobs).length===9&&manifest.live_ledger_donor==="centralone",{accepted:38,imports:29,products:266,files:267,owners:23,helpers:9});
 const spec=JSON.parse(f.spec),ss=JSON.parse(f.streamSpec);
 detail.source_inventory=c.APPLICATION_MODULES.map(m=>({module:m,source_git_blob:c.APPLICATION_BLOBS[m],imports:c.APPLICATION_IMPORTS[m],endpoints:c.APPLICATION_ENDPOINTS[m]}));
 check("Exact original226 and original220 metadata only",spec.original226.artifact.id===17901178292&&spec.expected226_payloads===19527&&spec.expected220_payloads===19494&&spec.original220_failed_module===null&&spec.original220_compiler_location===null&&spec.historical_after294_claimed===false,{original226:spec.original226,original220:spec.original220});
 const retained=spec.retained_product_sets;
 const retainedExpected=["cdc48d052b4be0e6fb5536ba6f4be95ac78b4889","ea4012b96675e27403b6cdb61553cc9f2f7bcc42","feb16ddf6b8e450faddb664f55e033895ee58117","76ef6652cc6f6a71e9bd8000e73cde0c3d58c9a0","dec2fcc3358dbc7ca0fbaa8f3e4d8043d9ca4338"];
 check("Exactly five unchanged compiled sets and thirty-five products",retained.length===5&&retained.every((r,i)=>r.source.computed_git_blob===retainedExpected[i]||r.source.git_blob===retainedExpected[i])&&retained.every(r=>Object.keys(r.products).length===7)&&retained.reduce((n,r)=>n+Object.keys(r.products).length,0)===35,{modules:retained.map(r=>r.module)});
 const pending=spec.pending_modules;
 check("Eight pending modules are the complete topological complement",pending.length===8&&new Set(pending).size===8&&se([...pending,...retained.map(r=>r.module)].sort(),c.APPLICATION_MODULES.slice().sort())&&pending.every((m,i)=>(c.APPLICATION_FRESH_DEPENDENCIES[m]||[]).every(d=>!pending.includes(d)||pending.indexOf(d)<i)),{pending});


 const has=(text,...parts)=>parts.every(x=>text.includes(x)),count=(s,needle)=>s.split(needle).length-1;
 check("One complete historical authentication precedes all restoration",count(run.prepare_restore_admit,"a.authenticate_original226(")===1&&run.prepare_restore_admit.indexOf("a.authenticate_original226(")<run.prepare_restore_admit.indexOf("c.main(live)")&&run.prepare_restore_admit.indexOf("c.main(live)")<run.prepare_restore_admit.indexOf("c.install_exact(root, name, raw)"),{order:["authenticate226→220→213→194","restore266","admit35","measure301"]});
 check("Live process token is mandatory and not serialized restoration authority",has(f.core,"_LIVE_CONTEXT_TOKEN = object()",'verified_context.get("live_context_token") is _LIVE_CONTEXT_TOKEN')&&has(ad.authenticate_original226,'"live_context_token": c._LIVE_CONTEXT_TOKEN')&&has(run.prepare_restore_admit,'live["live_context_token"] is c._LIVE_CONTEXT_TOKEN')&&!ad.read_completed_intake.includes('"live_context_token":')&&!run.validate_resume.includes("c.main("));
 check("Exact source and manifest context is rebound before use",has(run.current_context,'Path(c.__file__).resolve(strict=True) == packet / "restore_inputs.py"','a.require_current(c)','manifest == c.expected_manifest(')&&has(ad.require_current,'c.APPLICATION_MODULES','c.APPLICATION_BLOBS')&&has(core.main,'manifest == expected_manifest(git_blob(runner_raw), base)'));
 check("Complete outer226 member bytes and exact nested projections authenticated",has(ad.authenticate_original226,'19527, c, True','require_nested(outer["files"]','carrier.validate_carrier213(d213, root, admission, historical)','require_nested(files, SPEC["nested213_prefix"]')&&has(ad.read_binding,'stream_member(directory, name, pin, c)','disk == set(files) | {"artifact-bindings.json"}','not path.is_symlink()'));
 check("Historical194 helper root is authentic archive and unchanged",has(f.historicalAdmission,'authorities = t.load_authorities(directory)','parser = t.load_pinned_parser(directory)')&&has(f.historicalCarrier,'admission.validate_compiled194_original(nested_bundle, t)','Original213/current canonical control differs')&&has(ad.authenticate_original226,'load_historical(d220, "restore_inputs.py", c)','load_historical(d220, "admit_compiled194.py", c)','load_historical(d220, "validate_carrier213.py", c)'));
 check("Original220 report remains rules-only incomplete with no invented diagnosis",has(ad.authenticate_original226,'report["status"] == "incomplete"','report["phases"] == {"rules": {"errors": [], "status": "passed"}}','report["errors"] == [] and not report.get("endpoint_audits")','"failed_module": None, "compiler_location": None','"historical_original220_after294_claimed": False'));
 check("Five source/object sets authenticated without keys being accepted",has(ad.authenticate_original226,'len(products) == 35','data == v["selected_products"][name]','keys[module] = c.replay_key(products[stem + ".olean"], products[stem + ".trace"])','"accepted_module_keys_added": {}','all(m not in v["ledger"] for m in c.APPLICATION_MODULES)'));
 check("Complete original inventory distinguishes thirty-five present and fifty-six absent",has(ad.authenticate_original226,'set(files) & all_products == set(products)','set(binding["missing"]) & all_products == all_products - set(products)','("acceptance.json", "full-imported-audits.json", "compiled-prefix-after.json")'));
 check("Original pre-native ledger is exact genuine6535 bytes",spec.original_ledger.bytes===6535&&has(ad.authenticate_original226,'ledger_raw == v["ledger_raw"]','full_record(ledger_raw, c) == SPEC["original_ledger"]')&&has(run.prepare_restore_admit,'c.regular_bytes(root, c.LEDGER) == live["ledger_raw"]'));
 check("Restoration and admission install only original bytes into absent target paths",has(core.main,'install_exact(root, name, data)','Intake created a fresh target product')&&has(run.prepare_restore_admit,'name != c.LEDGER','not c.safe_path(root, name).exists() and not c.safe_path(root, name).is_symlink()','c.install_exact(root, name, raw)'));
 check("Every installed pending product advances durable copy progress",has(run.prepare_restore_admit,'progress["copied_paths"].append(name)','c.write_receipt(progress_path, progress)','a.snapshot_current301(root, c, live, manifest, manifest_raw)','except BaseException as error:','"FAILED_CLOSED_NO_ACCEPTANCE"'));


 check("Read-only after path cannot reinstall or reauthenticate histories",!run.validate_resume.includes("authenticate_original226")&&!run.validate_resume.includes("install_exact")&&!ad.read_completed_intake.includes("validate_carrier213")&&!ad.read_completed_intake.includes("validate_compiled194_original")&&has(run.validate_resume,'a.read_completed_intake(root, temporary, c)','expected = completion_result(context, c, a)','assert actual == expected'));
 check("Read-only checks rebind current sources controls and original product metadata",has(ad.read_completed_intake,'PRODUCT_PINS','current_manifest','original_pending_module_keys','original_ledger')&&has(ad.validate_current_preservation,'c.installed_file_fingerprint(root, name) == fingerprint','c.check_record(c.regular_bytes(root, name), expected','snapshot["protected_checkout_files"]','snapshot["protected_absent_agents_files"]'));
 check("Real current301 before epoch preserved and final357 remeasured",has(ad.validate_current_preservation,'len(accepted) == 266','len(pending) == 35','"historical_after294_claimed"] is False','len(products) == len(fingerprints) == 357','"all357_product_fingerprints": fingerprints'));
 check("Phase-aware ledger requires only baseline plus13 actual object keys after",has(ad.validate_current_preservation,'if after:','keys[module] = c.replay_key(','all(keys[m] == key for m,key in prior["original_pending_module_keys"].items())','set(ledger) == set(context["ledger"]) | set(keys)','all(ledger[m] == key for m,key in context["ledger"].items())','all(ledger[m] == key for m,key in keys.items())','ledger_raw == context["ledger_raw"] and ledger == context["ledger"]'));
 const pins=literalAssignment(f.runner,"PINS");
 for(const [name,key]of Object.entries(curMap))if(name in pins)check("Runner pins "+name,pins[name]===a.files[key].git_blob,{pin:pins[name]});
 check("Scope resource limits are unchanged",se(spec.resources,{overall_wall_seconds:1800,internal_work_seconds:1790,child_terminate_grace_seconds:5,virtual_memory_kib:8388608,lean_num_threads:1})&&se(ss.resources,spec.resources),{resources:spec.resources});
 check("Stream specification is tied to current exact sources and pending order",se(ss.sources,spec.sources)&&se(ss.retained_product_sets,spec.retained_product_sets)&&se(ss.pending_modules,spec.pending_modules)&&ss.controller_integration_complete===true&&ss.base_commit===null);
 check("Eight streamed builds precede unchanged canonical verification",has(stream.main,'for module in spec["pending_modules"]:', '["lake", "build", module]', '"--rules-only"', '"--changed", spec["base_commit"]')&&stream.main.indexOf('for module in spec["pending_modules"]:')<stream.main.indexOf('"unchanged canonical verification"'));
 check("All pending products must be absent and retained products remain exact",has(stream.main,'all(not p.exists() and not p.is_symlink() for p in product_paths(root, module))','len(protected) == 35','identity(root / name) == pin','identity(ledger) == spec["original_ledger"]','Provisional build changed official replay ledger'));
 check("Canonical verifier source and full13 source identities are pinned",has(stream.main,'spec["canonical_verifier"]["git_blob"]','identity(root / row["path"])["computed_git_blob"] == row["git_blob"]','pending_keys_created_by_wrapper','mathematical_acceptance_claim'));
 check("Direct owned logs preserve complete stdout and stderr",has(stream.main,'with path.open("xb", buffering=0) as output:','stdout=output','stderr=subprocess.STDOUT','start_new_session=True','step["raw_log_identity"] = identity(path)')&&has(stream.atomic_json,'os.fsync(out.fileno())','os.replace(temp, path)'));
 check("Cleanup reaches descendants even if leader already reaped",has(stream.terminate,'def group_exists():','os.killpg(proc.pid, 0)','os.killpg(proc.pid, signal.SIGTERM)','os.killpg(proc.pid, signal.SIGKILL)','proc.wait(timeout=','while group_exists():')&&!has(stream.terminate,'if proc.poll() is not None:'));
 check("Cleanup finally precedes raw-log hashing and lingering group cannot pass",has(stream.main,'finally:','if proc is not None:','group_survived = terminate(','code == 0 and not group_survived','"FAILED_OR_INTERRUPTED_NO_ACCEPTANCE"')&&stream.main.indexOf('group_survived = terminate(')<stream.main.indexOf('step["raw_log_identity"] = identity(path)'));
 check("Existing overall deadline memory and serial controls remain explicit",has(stream.main,'deadline = started + spec["resources"]["internal_work_seconds"]','resource.getrlimit(resource.RLIMIT_AS)','soft != resource.RLIM_INFINITY and soft <= memory_limit','os.environ["LEAN_NUM_THREADS"] = "1"','code = 124','signal.signal(signal.SIGTERM, stop_requested)'));
 check("Stream result checks cover ten stages exact commands and complete products",has(ad.validate_streamed_completion,'len(progress["steps"]) == 10','SPEC["pending_modules"][i - 1]','["lake", "build", module]','"complete_products"','replay["requested_replay_count"] == 13','endpoint_entries_checked"] == 20'));


 check("Accepted and reused compilation rejected across all ten full raw logs",has(ad.validate_streamed_completion,'for i, step in enumerate(progress["steps"]):','logs.append(raw.decode("utf-8", errors="replace"))','for text in logs for line in text.splitlines()','forbidden = c.APPLICATION_ACCEPTED_MODULES + SELECTED','("Built ", "Rebuilt ", "Building ", "Compiling ")'));
 check("Canonical full FIRST and axiom results mandatory",has(ad.validate_streamed_completion,'replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0','replay["accepted_module_keys"] == preserved["final_new_module_keys"]','audit["requested"] == c.APPLICATION_AUDITS','set(a) <= c.AXIOMS','report["source_modules_sha256"][module]'));
 check("Canonical aliases written only after validated completion",has(run.main,'completion_result(','canonical-verification.json','09.log')&&has(run.validate_resume,'assert actual == expected','RUNTIME + "-verification.json"','RUNTIME + "-verification.log"'));
 check("Full imported audit delimiters and all twenty arities exact",has(f.imported,'source.count(header + " := by") == 1','len(inputs) == 13','== 373','ALL_TWENTY_FULL_IMPORTED_EXAMPLES_PASSED')&&has(f.imported,'[12,23,22,26,0,30,12,21,23,26,0,28,12,19,12,27,28,28,12,12]'));
 check("Imported examples are read-only to all357 products and the ledger",has(f.imported,'command = ["lake", "env", "lean", str(local)]','assert len(before) == 357','assert after == before','assert t.regular_bytes(root,t.LEDGER) == ledger_before','"all357_product_fingerprints_after"','"kernel_replay_invocations":0')&&!f.imported.includes('"-o"'));
 check("Imported limits remain900 total and60 per file",has(f.imported,'limits["imported_audit_wall_seconds"] == 900','limits["audit_file_wall_seconds"] == 60','timeout=min(limits["audit_file_wall_seconds"], remaining)','assert time.monotonic() <= audit_deadline'));
 check("Final checker revalidates continuation and all full imported examples",has(f.checker,'validate_resume(root, tmp, after=True','all357_product_fingerprints_before','all357_product_fingerprints_after','text.count(header + " := by") == 1','full_example_count','373'));
 check("Full acceptance artifact precedes compact stdout",f.checker.indexOf('acceptance.json").write_text')<f.checker.indexOf('compact_acceptance = {')&&has(f.checker,'COMPACT_ACCEPTANCE_THIRTEEN_SOURCE_V1','assert len(compact_stdout.encode("utf-8")) < 200000','Complete acceptance.json in the original artifact remains authoritative.'));
 check("Current preflight includes exact source audit registry and14-path activation guards",has(f.preflight,'git', 'diff','registry','APPLICATION_PUBLIC_TYPES','APPLICATION_IMPORTED_AUDIT_INPUTS','13','14')&&has(f.preflight,'ast.parse','expected_manifest','HEAD^'));
 const sparseLines=f.workflow.split("\n"),si=sparseLines.findIndex(x=>x.trim()==="sparse-checkout: |"),patterns=[];
 for(let i=si+1;i<sparseLines.length&&/^\s+\//.test(sparseLines[i]);i++)patterns.push(sparseLines[i].trim().slice(1));
 const covered=x=>patterns.some(p=>p.endsWith("/")?x.startsWith(p):x===p);
 const required=[...new Set([...manifest.targets.flatMap(t=>[t.source_path,t.source_checkpoint_path]),...manifest.imported_audit_inputs.map(t=>t.path),...manifest.ownership_files,...Object.keys(manifest.support_file_blobs),...Object.keys(manifest.authority_helper_blobs),manifest.registry_path,manifest.workflow_path,"AGENTS.md","tools/verify.py","tools/lean_source.py","tools/kernel_replay.py","lean/lakefile.toml","lean/lake-manifest.json","lean/lean-toolchain",".github/workflows/verify.yml"])];
 const agents=new Set(["AGENTS.md"]);for(const path of required){const parts=path.split("/");parts.pop();while(parts.length){agents.add(parts.join("/")+"/AGENTS.md");parts.pop();}}
 detail.sparse={patterns,required_paths:required,ancestor_instructions:[...agents],uncovered:required.filter(x=>!covered(x)),uncovered_ancestors:[...agents].filter(x=>!covered(x))};
 check("Sparse checkout covers every current filesystem route and instruction ancestor",patterns.length===22&&detail.sparse.uncovered.length===0&&detail.sparse.uncovered_ancestors.length===0&&has(f.workflow,'fetch-depth: 2','sparse-checkout-cone-mode: false'),{paths:required.length,ancestors:agents.size,patterns:patterns.length});
 check("Sparse historical source loads are archive-relative",has(f.historicalAdmission,'t.load_authorities(directory)','t.load_pinned_parser(directory)')&&has(f.historicalCarrier,'load_original213_module(directory, "restore_inputs.py"','admission.read_compiled194_original(nested_directory, root, t)')&&has(f.admission,'load_historical(d220, "restore_inputs.py"'));
 check("Workflow preserves single exact carrier acquisition",count(f.workflow,"fetch_original226.py\"")>=1&&has(f.workflow,'actions: read','contents: read','cancel-in-progress: false','timeout-minutes: 60')&&count(f.workflow,'python3 -B "$packet/fetch_original226.py"')<=1&&!f.workflow.includes('fetch_original213.py"'));
 check("Workflow keeps restored scopes and native resource limits exact",has(f.workflow,'ulimit -v 8388608','timeout 1800','timeout 900','timeout 300','LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"','prepare_restore_admit'));
 check("Always collector and upload preserve failure evidence",has(f.workflow,'if: always()','actions/upload-artifact@v4')&&count(f.workflow,'if: always()')>=2&&has(f.collector,'compiled226.zip','compiled226','custody_errors','owned_streamed_files'));
 check("Collector retains original carrier and complete stream directory",has(f.collector,'19527','original/compiled226/','original/compiled226.zip','streamed_directory.rglob("*")','"streamed-build/" + relative','streamed_records[relative] = copied.get(name)')&&has(f.collector,'original220_failed_module','original220_compiler_location'));
 detail.limitations=["Source-only independent review; no Python/controller/Lean execution.","Original226 archive and binary products were not acquired or independently rehashed by this peer.","All runtime predicates,13 FIRSTs,20 full audits and actual301/357 observations remain mandatory.","Original220 incomplete rules-only report supplies no compiler stderr/location or historical after294 snapshot."];
 return {schema:"p196-post220-independent-host-peer-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,check_count:checks.length,details:detail,actions:{controller_execution:0,python_execution:0,lean_execution:0,native_replay:0,provider_acquisition:0,archive_acquisition:0,ref_mutation:0}};
}
