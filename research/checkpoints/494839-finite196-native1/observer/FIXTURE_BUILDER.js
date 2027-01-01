function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function padHash(b){const n=Math.ceil((b.length+9)/64)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;const dv=new DataView(a.buffer);dv.setUint32(n-8,Math.floor(b.length/536870912));dv.setUint32(n-4,(b.length*8)>>>0);return a;}
function hexHash(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(80),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+4*i);for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return hexHash(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=r(x,7)^r(x,18)^(x>>>3),s1=r(y,17)^r(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const S1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0,S0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}H=[a,b,c,d,e,f,g,h].map((x,i)=>(x+H[i])>>>0);}return hexHash(H);}
function textPin(s){const b=utf8(s),h=utf8("blob "+b.length+"\0"),g=new Uint8Array(h.length+b.length);g.set(h);g.set(b,h.length);return{git_blob:sha1(g),bytes:b.length,sha256:sha256(b)};}

function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!==typeof b)return false;if(typeof a!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>equal(x,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return equal(ak,bk)&&ak.every(k=>equal(a[k],b[k]));}

function canonical(v){if(v===null||typeof v!=="object")return JSON.stringify(v);if(Array.isArray(v))return"["+v.map(canonical).join(",")+"]";return"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";}

function bytesPin(a){if(!(a instanceof Uint8Array))throw Error("Expected original Uint8Array");const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return{git_blob:sha1(b),bytes:a.length,sha256:sha256(a)};}
function decodeUtf8Strict(a){const out=[];for(let i=0;i<a.length;){const x=a[i++];let n,c,min;if(x<128){out.push(String.fromCharCode(x));continue;}if(x>=194&&x<=223){n=1;c=x&31;min=128;}else if(x>=224&&x<=239){n=2;c=x&15;min=2048;}else if(x>=240&&x<=244){n=3;c=x&7;min=65536;}else throw Error("UTF8 lead");if(i+n>a.length)throw Error("UTF8 truncated");for(let j=0;j<n;j++){const y=a[i++];if((y&192)!==128)throw Error("UTF8 continuation");c=(c<<6)|(y&63);}if(c<min||c>1114111||(c>=55296&&c<=57343))throw Error("UTF8 scalar");out.push(String.fromCodePoint(c));}return out.join("");}

function buildFinite196Native1Fixture(materials,spec={}){
 const plan=JSON.parse(materials.planRaw),files=new Map(),clone=v=>JSON.parse(JSON.stringify(v));
 const encode=v=>JSON.stringify(v,null,2)+"\n";
 const put=(path,raw)=>files.set(path,typeof raw==="string"?utf8(raw):new Uint8Array(raw));
 const save=(path,value)=>put(path,encode(value));
 const pin=path=>bytesPin(files.get(path));
 const runId=plan.expected_run.id,head=plan.expected_run.head,temp="/synthetic/runner";
 const command=(out,src)=>[temp+"/native311-runtime-"+runId+"/lean-4.19.0-linux/bin/lean","-j","1","-o",temp+"/p196-finite196-native1-"+runId+"/"+out,src];
 const reports=t=>t.audits.map(declaration=>({declaration,axioms:["propext","Classical.choice","Quot.sound"]}));
 const printed=t=>reports(t).map(r=>"'"+r.declaration+"' depends on axioms: ["+r.axioms.join(", ")+"]").join("\n")+"\n";
 const bin=(kind,index)=>new Uint8Array([0,255,...utf8("SYNTHETIC_ONLY "+kind+" "+index)]);
 const results=[],uninvoked=[],typeResults=[],entered=[],ready=new Set(plan.expected_restore.providers.map(p=>p.module));
 let stopped=!!spec.preEntry;
 if(!spec.preEntry){
   put("ACTIVATE.json",encode(JSON.parse(canonical(plan.original_activation))));
   save("ACTIVATION_CUSTODY.json",{activation:plan.frozen.activation,head,run_id:runId,attempt:1,run_number:1,stage_commit:plan.expected_run.stage,controller:plan.frozen.controller,workflow:plan.frozen.workflow,manifest:plan.frozen.manifest,release:plan.frozen.release,peer:plan.frozen.control_peer,activation_only_added_file:true});
   put("MANIFEST.json",materials.manifestRaw);
   save("INPUTS_VERIFIED.json",plan.expected_inputs_verified);
   const restored=clone(plan.expected_restore);
   if(spec.tamperRestore)restored.providers[0].qualification={status:"SYNTHETIC_UNAPPROVED_SCOPE"};
   save("RESTORED_QUALIFIED.json",restored);
   save("RUNTIME.json",plan.expected_runtime);
   save("EVIDENCE_WRITE_PREFLIGHT.json",textPin(encode({schema:"P196_FINITE196_NATIVE1_WRITE_PREFLIGHT_V1",run_id:runId,source_invocations:0})));
 }
 for(const t of plan.targets){
   const d="source_"+t.index,td=d+"_public_types",obj=d+"/"+t.module.split(".").at(-1)+".olean";
   if(spec.preEntry)continue;
   if(stopped){const u={module:t.module,source:t.source,status:"EXPLICIT_UNINVOKED",reason:"Controller stopped before this source entry",compiler_invocations:0};save(d+"/UNINVOKED.json",u);uninvoked.push(u);continue;}
   const blocked=t.imports.filter(m=>!["Std","Lean"].includes(m)&&!ready.has(m));
   if(blocked.length){const u={index:t.index,module:t.module,source:t.source,status:"EXPLICIT_UNINVOKED",blocked_imports:blocked,compiler_invocations:0};save(d+"/UNINVOKED.json",u);uninvoked.push(u);continue;}
   put(d+"/SOURCE.lean.txt",materials.subjects[t.index].sourceRaw);
   save(d+"/SOURCE_CONSUMED.json",{status:"CONSUMED_BEFORE_PROCESS_ENTRY",target:t,command:command(obj,t.relative_source),limits:plan.limits,role:"new_guard_source",historical_object_reused:false,reentry_allowed:false,unknown_outcome_requires_preservation:true});
   entered.push(d+"/SOURCE_CONSUMED.json");
   save(d+"/PROCESS_STARTED.json",{role:"new_guard_source",module:t.module,pid:1000+t.index,source:t.source,dependency_cache_compiler_invocations:0,new_guard_source_compiler_invocations:1});
   if(spec.partialAt===t.index){stopped=true;continue;}
   const sourcePass=!(spec.sourceReject||[]).includes(t.index);
   put(d+"/STDOUT.txt",sourcePass?printed(t):"SYNTHETIC REJECTED ELABORATION\n'"+t.audits[0]+"' depends on axioms: [sorryAx]\n");
   put(d+"/STDERR.txt","");put(obj,bin("source-object",t.index));
   const sp=pin(d+"/STDOUT.txt"),ep=pin(d+"/STDERR.txt");
   const receipt={schema:"P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1",module:t.module,source:t.source,status:sourcePass?"PASS":"REJECTED",exit_code:sourcePass?0:1,elapsed_seconds:0.125,limits:plan.limits,role:"new_guard_source",original_invocations:1,dependency_cache_compiler_invocations:0,new_guard_source_compiler_invocations:1,historical_object_reused:false,historical_registry_or_ledger_writes:0,stdout:{bytes:sp.bytes,sha256:sp.sha256},stderr:{bytes:ep.bytes,sha256:ep.sha256},adoptable_object:sourcePass,candidate_object:pin(obj)};
   if(sourcePass)receipt.printed_axioms=reports(t);
   save(d+"/RECEIPT.json",receipt);
   const qualified={index:t.index,module:t.module,source:t.source,original:receipt,status:receipt.status,usable_fresh_object:false,historical_object_reused:false,historical_registry_or_ledger_writes:0};
   if(sourcePass){
     const auditPass=!(spec.typeReject||[]).includes(t.index),cmd=command(td+"/Audit.olean",t.public_type_audit.relative_source);
     put(td+"/AUDIT.lean.txt",materials.subjects[t.index].driverRaw);
     save(td+"/AUDIT_ENTRY.json",{schema:"P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1",source:t.public_type_audit.source,command:cmd,limits:plan.limits,original_subject_proof_recompilations:0,accepted_provider_source_invocations:0,separate_official_object_checker:false,automatic_retry_allowed:false});
     put(td+"/STDOUT.txt",auditPass?printed(t):"SYNTHETIC TYPE REJECTION\n'"+t.audits[0]+"' depends on axioms: [sorryAx]\n");
     put(td+"/STDERR.txt","");if(auditPass)put(td+"/Audit.olean",bin("type-object",t.index));
     const tr={schema:"P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1",status:auditPass?"PASS":"REJECTED",exit_code:auditPass?0:1,source:t.public_type_audit.source,elapsed_seconds:0.0625,command:cmd,limits:plan.limits,public_type_count:t.public_type_audit.public_type_count,structure_field_count:0,stdout:pin(td+"/STDOUT.txt"),stderr:pin(td+"/STDERR.txt"),original_subject_proof_recompilations:0,accepted_provider_source_invocations:0,separate_official_object_checker:false};
     if(auditPass)tr.printed_axioms=reports(t);
     save(td+"/RECEIPT.json",tr);typeResults.push(tr);qualified.imported_type_audit=tr;
     if(auditPass){qualified.usable_fresh_object=true;ready.add(t.module);}else qualified.status="IMPORT_TYPE_AUDIT_REJECTED";
   }
   save(d+"/QUALIFIED_RECEIPT.json",qualified);results.push(qualified);
 }
 const partial=spec.preEntry||Number.isInteger(spec.partialAt);
 const exitCode=!partial&&results.length===6&&results.every(r=>r.usable_fresh_object)?0:1;
 if(partial)save("CONTROLLER_FAILURE.json",{error_type:"SyntheticFixtureStop",message:"FABRICATED TEST EVIDENCE ONLY",traceback:"No native execution occurred.",automatic_retry_allowed:false,consumed_markers:entered.sort()});
 else save("BATCH_RECEIPT.json",{schema:"P196_FINITE196_NATIVE1_BATCH_RECEIPT_V1",manifest:plan.frozen.manifest,run_id:runId,head,results,uninvoked,type_results:typeResults,source_compiler_invocations:entered.length,imported_type_compiler_invocations:typeResults.length,prior_provider_compiler_invocations:0,prior_type_reexecutions:0,old_original_endpoint_requests:0,automatic_retry_allowed:false});
 const doc=value=>{const raw=encode(value);return{pin:textPin(raw),raw};};
 const rows=[...files.keys()].sort().map(path=>({path,pin:pin(path)}));
 const tree=textPin("SYNTHETIC_TREE "+canonical(rows)).git_blob;
 const inventory=doc({schema:"P196_FINITE196_NATIVE1_ORIGINAL_MEMBER_INVENTORY_V1",status:"ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED",run_id:runId,head,native_exit_code:exitCode,raw_tree:tree,files:rows,file_count:rows.length,unique_blob_count:new Set(rows.map(r=>r.pin.git_blob)).size,total_bytes:rows.reduce((n,r)=>n+r.pin.bytes,0),prior_provider_binaries_in_current_artifact:0,prior_provider_qualification_unchanged:true});
 const result=doc({schema:"P196_FINITE196_NATIVE1_RESULT_V1",status:exitCode===0?"PASS":"NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE",run_id:runId,head,attempt:1,run_number:1,native_exit_code:exitCode,manifest:plan.frozen.manifest,controller:plan.frozen.controller,inventory:inventory.pin,raw_tree:tree,members:rows.length,publication_counts:{fixture:true},git_ref_changes:0,old_original_endpoint_requests:0,native_qualification:"FABRICATED OBSERVER TEST ONLY"});
 const run=doc({id:runId,head_sha:head,repository:{full_name:plan.repository},head_branch:"main",event:"push",path:plan.workflow_path,run_attempt:1,run_number:1,status:"completed",conclusion:exitCode===0?"success":"failure"});
 const jobs=doc({total_count:1,jobs:[{id:123456789,run_id:runId,head_sha:head,name:plan.expected_run.job_name,status:"completed",run_attempt:1,conclusion:exitCode===0?"success":"failure",steps:[{name:plan.expected_run.source_step,status:"completed",conclusion:exitCode===0?"success":"failure"}]}]});
 const activation={raw:materials.activationRaw,pin:textPin(materials.activationRaw)};
 const custody=doc({schema:"P196_FINITE196_NATIVE1_ROOT_CUSTODY_V1",status:"ROOT_AUTHENTICATED_CURRENT_NATIVE_EVIDENCE",repository:plan.repository,run_id:runId,job_id:123456789,head,documents:{run:run.pin,jobs:jobs.pin,result:result.pin,inventory:inventory.pin,activation:activation.pin},original_job_log:textPin("SYNTHETIC LOG ONLY\n"),result_record:{pin:result.pin,result:JSON.parse(result.raw)},complete_current_member_access:true});
 const input={schema:"P196_FINITE196_NATIVE1_OBSERVER_INPUT_V1",documents:{run,jobs,result,inventory,activation,custody}};
 let reads=0;
 const readMember=async(path)=>{reads++;const raw=files.get(path);if(!raw)throw Error("Fixture member missing");const b=new Uint8Array(raw);if(spec.corruptObject&&path==="source_0/"+plan.targets[0].module.split(".").at(-1)+".olean")b[0]^=1;return b;};
 return{input,readMember,memberCount:files.size,getReads:()=>reads,synthetic_only:true};
}
