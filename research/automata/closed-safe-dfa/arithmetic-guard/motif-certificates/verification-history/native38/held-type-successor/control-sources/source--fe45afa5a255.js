/* Pure current-byte observer. No network, compiler, provider, native process, activation or ref action. */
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

const EXPECTED_HELD_TYPE1_PLAN={"git_blob":"3d189ad74cadccc4641c555ea127a0390abda4a0","bytes":310909,"sha256":"23c331d654e6a8c0aef6b1c70cd02a21a6adcec6b6cdd454e4ffa5cff0bb4714"};

async function verifyHeldNative38Type1(planRaw,input,readMember){
 const checks=[],refs={},docs={},members=new Map(),values=new Map(),dispositions=[],candidates=[];
 let readCount=0,plan=null,typeEntries=0,completeTypeReceipts=0,allRead=false;
 const need=(label,pass)=>{checks.push({label,pass:!!pass});if(!pass)throw Error(label);};
 const eq=(label,a,b)=>need(label,equal(a,b));
 const pinOK=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
 const readDoc=(label,w,expected)=>{need(label+" complete UTF8",w&&typeof w.raw==="string"&&pinOK(w.pin));eq(label+" whole bytes",textPin(w.raw),w.pin);if(expected)eq(label+" frozen pin",w.pin,expected);return JSON.parse(w.raw);};
 const auditRows=(label,text,names,allowed)=>{const rows=[],re=/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs;let z;while((z=re.exec(text))!==null)rows.push({declaration:z[1],axioms:z[2]===undefined?[]:z[2].split(",").map(v=>v.trim()).filter(Boolean)});eq(label+" exact ordered audits",rows.map(r=>r.declaration),names);need(label+" only allowed axioms",rows.every(r=>r.axioms.every(v=>allowed.includes(v)))&&!text.includes("sorryAx"));return rows;};
 const mJSON=path=>{need("JSON member "+path,values.has(path));return JSON.parse(decodeUtf8Strict(values.get(path)));};
 const mText=path=>{need("text member "+path,values.has(path));return decodeUtf8Strict(values.get(path));};
 const pinAt=path=>{need("original member exists "+path,members.has(path));return members.get(path);};
 const printed=v=>[...v.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(z=>z[1]);
 try{
  eq("exact reviewed plan bytes",textPin(planRaw),EXPECTED_HELD_TYPE1_PLAN);plan=JSON.parse(planRaw);
  eq("plan schema",plan.schema,"P196_HELD_NATIVE38_TYPE1_OBSERVER_PLAN_V1");
  eq("bound actual-origin plan",plan.status,"BOUND_ORIGINAL_TYPE_ONLY_EVIDENCE_PENDING_REVIEWED_OBSERVATION");
  need("exact input schema",input&&input.schema===plan.input_contract.schema&&input.documents);
  eq("exact input document keys",Object.keys(input.documents).sort(),[...plan.input_contract.documents].sort());
  need("original byte reader supplied",typeof readMember==="function");
  for(const k of plan.input_contract.documents){docs[k]=readDoc(k,input.documents[k],k==="inventory"?plan.expected_inventory:k==="activation"?plan.frozen.activation:k==="member_readback"?plan.complete_member_readback:null);refs[k]=input.documents[k].pin;}
  const run=docs.run,jobs=docs.jobs,result=docs.result,inv=docs.inventory,rb=docs.member_readback,cu=docs.custody,a=docs.activation,R=plan.expected_type_run,m=plan.manifest;
  need("real complete type-run origin",R&&Number.isSafeInteger(R.id)&&Number.isSafeInteger(R.job_id)&&/^[0-9a-f]{40}$/.test(R.head)&&/^[0-9a-f]{40}$/.test(R.stage));
  eq("exact two held subjects",[m.subjects.map(s=>s.index),m.counts.held_subjects,m.counts.new_sources,m.counts.public_types,m.counts.ordered_audits,m.counts.source_consumption_delta],[[0,1],2,0,2,2,0]);
  eq("exact current terminal run",[run.id,run.head_sha,run.run_attempt,run.run_number,run.status],[R.id,R.head,1,1,"completed"]);
  need("terminal native success or preserved failure",["success","failure"].includes(run.conclusion));
  if("head_branch" in run)eq("main current run",run.head_branch,"main");
  if("event" in run)eq("push current run",run.event,"push");
  if("path" in run)eq("exact workflow route",run.path,plan.workflow_path);
  need("sole actual job",Array.isArray(jobs.jobs)&&jobs.jobs.length===1);if("total_count" in jobs)eq("optional total_count",jobs.total_count,1);
  const j=jobs.jobs[0];eq("exact current terminal job",[j.id,j.run_id,j.name,j.status,j.conclusion],[R.job_id,R.id,R.job_name,"completed",run.conclusion]);
  if("head_sha" in j)eq("optional job head",j.head_sha,R.head);if("run_attempt" in j)eq("optional job attempt",j.run_attempt,1);
  need("exact actual type-only job step",Array.isArray(j.steps)&&j.steps.filter(t=>t.name===R.type_step&&t.status==="completed"&&["success","failure"].includes(t.conclusion)).length===1);
  eq("Root custody schema/status/origin",[cu.schema,cu.status,cu.repository,cu.run_id,cu.job_id,cu.head],[plan.input_contract.custody_schema,plan.input_contract.custody_status,plan.repository,R.id,R.job_id,R.head]);
  need("Root complete original-byte custody",cu.complete_current_member_access===true&&pinOK(cu.original_job_log));
  eq("Root exact five authenticated document keys",Object.keys(cu.documents).sort(),["activation","inventory","jobs","result","run"]);
  for(const k of ["run","jobs","result","inventory","activation"])eq("Root authenticated "+k,cu.documents[k],refs[k]);
  eq("Root full member readback",cu.member_readback,refs.member_readback);eq("Root saved original result record",cu.result_record,{pin:refs.result,result});
  eq("exact original activation object",a,plan.original_activation);eq("activation stage",a.stage_commit,R.stage);
  eq("reviewed activation scope",[a.schema,a.status,a.controller,a.manifest,a.workflow,a.peer,a.release,a.source_count,a.full_public_type_count,a.ordered_audit_count,a.prior_provider_compiler_invocations_authorized,a.automatic_retry_allowed],["P196_HELD_NATIVE38_TYPE1_ACTIVATION_V1","ROOT_ACTIVATED_HELD_SOURCE_FULL_TYPE_ONLY",plan.frozen.controller,plan.frozen.manifest,plan.frozen.workflow,plan.frozen.control_peer,plan.frozen.release,0,2,2,0,false]);
  need("recorded integer native exit",Number.isSafeInteger(result.native_exit_code));
  const nativePass=result.native_exit_code===0;
  eq("native result identity",[result.schema,result.status,result.run_id,result.head,result.attempt,result.run_number],["P196_HELD_NATIVE38_TYPE1_RESULT_V1",nativePass?"PASS":"NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE",R.id,R.head,1,1]);
  eq("terminal workflow agrees with native exit",run.conclusion,nativePass?"success":"failure");
  eq("native result frozen controls",[result.controller,result.manifest],[plan.frozen.controller,plan.frozen.manifest]);eq("native result inventory",result.inventory,refs.inventory);
  eq("native result side-effect limits",[result.git_ref_changes,result.old_original_endpoint_requests],[0,0]);
  eq("native inventory identity",[inv.schema,inv.status,inv.run_id,inv.head,inv.native_exit_code],["P196_HELD_NATIVE38_TYPE1_ORIGINAL_MEMBER_INVENTORY_V1","ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED",R.id,R.head,result.native_exit_code]);
  eq("result exact preserved tree",[result.raw_tree,result.members],[inv.raw_tree,inv.file_count]);
  need("complete original tree identity",/^[0-9a-f]{40}$/.test(inv.raw_tree));eq("prior object scope",[inv.prior_provider_binaries_in_current_artifact,inv.prior_provider_qualification_unchanged],[0,true]);
  need("complete current file array",Array.isArray(inv.files)&&inv.files.length===inv.file_count);
  for(const row of inv.files){need("safe unique current member "+row.path,typeof row.path==="string"&&row.path.length>0&&!row.path.split("/").some(v=>v===""||v==="."||v==="..")&&!members.has(row.path)&&pinOK(row.pin));members.set(row.path,row.pin);}
  eq("exact current member names",[...members.keys()].sort(),[...plan.complete_member_paths].sort());
  eq("complete byte totals",[members.size,new Set(inv.files.map(r=>r.pin.git_blob)).size,inv.files.reduce((n,r)=>n+r.pin.bytes,0)],[inv.file_count,inv.unique_blob_count,inv.total_bytes]);
  eq("Root readback identity",[rb.schema,rb.status,rb.inventory],[plan.input_contract.member_readback_schema,plan.input_contract.member_readback_status,refs.inventory]);
  eq("Root readback totals",[rb.file_count,rb.unique_blob_count,rb.total_bytes],[inv.file_count,inv.unique_blob_count,inv.total_bytes]);
  need("Root physical original-byte commit",/^[0-9a-f]{40}$/.test(rb.physical_commit));need("complete Root readback file array",Array.isArray(rb.files)&&rb.files.length===members.size);
  const rseen=new Set();for(const row of rb.files){need("one Root readback per original member "+row.path,members.has(row.path)&&!rseen.has(row.path));rseen.add(row.path);eq("Root expected pin "+row.path,row.pin,members.get(row.path));eq("Root full actual bytes "+row.path,row.actual,row.pin);}
  for(const row of inv.files){const raw=await readMember(row.path,row.pin);need("Uint8Array original member "+row.path,raw instanceof Uint8Array);eq("complete current bytes "+row.path,bytesPin(raw),row.pin);values.set(row.path,raw);readCount++;}
  eq("all current member bytes read",readCount,inv.file_count);allRead=true;
  eq("semantically exact reencoded activation member",mJSON("ACTIVATE.json"),a);
  eq("original activation custody",mJSON("ACTIVATION_CUSTODY.json"),{activation:plan.frozen.activation,head:R.head,run_id:R.id,attempt:1,run_number:1,stage_commit:R.stage,controller:plan.frozen.controller,workflow:plan.frozen.workflow,manifest:plan.frozen.manifest,release:plan.frozen.release,peer:plan.frozen.control_peer,activation_only_added_file:true});
  const hasFailure=members.has("CONTROLLER_FAILURE.json");
  if(hasFailure){const failure=mJSON("CONTROLLER_FAILURE.json");need("preserved controller failure",typeof failure.error_type==="string"&&typeof failure.message==="string"&&typeof failure.traceback==="string");eq("failure side-effect scope",[failure.automatic_retry_allowed,failure.source_compiler_invocations,failure.source_consumption_delta],[false,0,0]);need("failure has nonzero native exit",!nativePass);}
  const globalStages=["MANIFEST.json","HELD_SOURCE_AUTHORITY.json","INPUTS_VERIFIED.json","RESTORED_QUALIFIED.json","RUNTIME.json"];
  if(members.has("MANIFEST.json")){eq("exact frozen manifest member",pinAt("MANIFEST.json"),plan.frozen.manifest);eq("whole frozen manifest object",mJSON("MANIFEST.json"),m);}
  if(members.has("HELD_SOURCE_AUTHORITY.json"))eq("exact old original authority",mJSON("HELD_SOURCE_AUTHORITY.json"),plan.expected_source_authority);
  if(members.has("INPUTS_VERIFIED.json"))eq("complete reviewed intake",mJSON("INPUTS_VERIFIED.json"),plan.expected_inputs_verified);
  if(members.has("RESTORED_QUALIFIED.json"))eq("all42 original qualified copies",mJSON("RESTORED_QUALIFIED.json"),plan.expected_restore);
  if(members.has("RUNTIME.json"))eq("official exact runtime",mJSON("RUNTIME.json"),plan.expected_runtime);
  const old={};
  for(const [path,w]of Object.entries(plan.original_source_records)){
   const original=m.subjects.flatMap(s=>s.complete_subject_evidence.original_members).find(r=>r.path===path);
   need("old source evidence locator "+path,!!original);eq("old source immutable evidence pin "+path,w.pin,original.pin);eq("old source evidence complete bytes "+path,textPin(w.raw),w.pin);old[path]=path.endsWith(".json")?JSON.parse(w.raw):w.raw;
  }
  const finalReceipts=[];
  for(const s of m.subjects){
   const i=s.index,d=s.corrected_type_descriptor,e=s.complete_subject_evidence,of="source_"+i,otf=of+"_public_types",sf="held_"+i,tf=sf+"_public_types";
   const sr=old[of+"/RECEIPT.json"],oq=old[of+"/QUALIFIED_RECEIPT.json"],ot=old[otf+"/RECEIPT.json"],cons=old[of+"/SOURCE_CONSUMED.json"],started=old[of+"/PROCESS_STARTED.json"],so=old[of+"/STDOUT.txt"],se=old[of+"/STDERR.txt"];
   eq("old source original PASS identity "+i,[sr.schema,sr.status,sr.exit_code,sr.module,sr.source,sr.candidate_object,sr.adoptable_object],["P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1","PASS",0,s.module,s.source,s.held_object,true]);
   eq("old source single process scope "+i,[sr.original_invocations,sr.new_guard_source_compiler_invocations,sr.dependency_cache_compiler_invocations,sr.historical_object_reused],[1,1,0,false]);
   eq("old source stdout bytes "+i,sr.stdout,{bytes:textPin(so).bytes,sha256:textPin(so).sha256});eq("old source stderr bytes "+i,sr.stderr,{bytes:textPin(se).bytes,sha256:textPin(se).sha256});
   const sourceAudits=auditRows("original source "+i,so,d.audits,plan.allowed_axioms);eq("original parsed source axioms "+i,sr.printed_axioms,sourceAudits);
   eq("original rejected qualification retained "+i,[oq.original,oq.imported_type_audit,oq.status,oq.usable_fresh_object],[sr,ot,"IMPORT_TYPE_AUDIT_REJECTED",false]);
   eq("old failed driver retained "+i,[ot.status,ot.source],["REJECTED",e.driver]);need("old type failed without credit "+i,ot.exit_code!==0&&e.driver.git_blob!==d.source.git_blob);
   eq("old source consumption remains closed "+i,[cons.status,cons.reentry_allowed,cons.target,started.source,started.module,started.new_guard_source_compiler_invocations,started.dependency_cache_compiler_invocations],["CONSUMED_BEFORE_PROCESS_ENTRY",false,s.original_target,s.source,s.module,1,0]);
   eq("whole original source bytes "+i,textPin(old[of+"/SOURCE.lean.txt"]),s.source);eq("whole original failed driver bytes "+i,textPin(old[otf+"/AUDIT.lean.txt"]),s.original_driver);
   eq("literal source audit commands "+i,printed(old[of+"/SOURCE.lean.txt"]).map(n=>n.includes(".")?n:s.namespace+"."+n),d.audits);
   const typePath=tf+"/AUDIT.lean.txt",entryPath=tf+"/AUDIT_ENTRY.json",receiptPath=tf+"/RECEIPT.json",qPath=sf+"/QUALIFIED_TYPE_RECEIPT.json",objectPath=tf+"/Audit.olean",uninvokedPath=tf+"/UNINVOKED.json",unresolvedPath=tf+"/UNRESOLVED.json";
   if(members.has(sf+"/HELD_SOURCE.lean.txt"))eq("exact literal held source pin "+i,pinAt(sf+"/HELD_SOURCE.lean.txt"),s.source);
   if(members.has(typePath)){eq("exact literal corrected driver pin "+i,pinAt(typePath),s.corrected_driver);const text=mText(typePath);eq("literal full-type audit commands "+i,printed(text),d.audits);eq("corrected driver imports only held subject "+i,[...text.matchAll(/^import\s+([^\s]+)/gm)].map(z=>z[1]),[s.module]);need("complete imported example literal "+i,text.includes(s.complete_public_type.complete_imported_example));}
   if(members.has(sf+"/MOUNTED_HELD.json")){
    const mount=mJSON(sf+"/MOUNTED_HELD.json"),mountPath=mount.isolated_object_path,mountCopy={...mount};delete mountCopy.isolated_object_path;
    need("isolated exact held object path "+i,typeof mountPath==="string"&&mountPath.endsWith("/held-native38-type1-isolated-imports-"+R.id+"/"+s.module.replaceAll(".","/")+".olean"));
    eq("unchanged held object mount only "+i,mountCopy,{schema:"P196_HELD_NATIVE38_TYPE1_MOUNT_V1",index:i,module:s.module,source:s.source,object:s.held_object,original_authority:m.original_authority,corrected_driver:d.source,qualified_provider:false,source_compiler_invocations:0,source_consumption_delta:0,exposed_to_unrelated_fresh_sources:false});
   }
   if(!members.has(entryPath)){
    need("no receipt without actual type entry "+i,!members.has(receiptPath)&&!members.has(qPath)&&!members.has(objectPath)&&!members.has(unresolvedPath));
    if(members.has(uninvokedPath)){
     eq("explicit unchanged type uninvoked "+i,mJSON(uninvokedPath),{status:"TYPE_EXPLICIT_UNINVOKED",index:i,source:d.source,reason:"Controller stopped before corrected type entry",compiler_invocations:0});
     need("uninvoked marker accompanies controller failure "+i,hasFailure&&!nativePass);
     dispositions.push({index:i,module:s.module,source:s.source,held_object:s.held_object,driver:d.source,status:"TYPE_EXPLICIT_UNINVOKED",type_invocations:0,admission_candidate:false,marker:pinAt(uninvokedPath),source_consumption_delta:0});
    }else{
     need("missing type evidence is retained only as unresolved failure "+i,hasFailure&&!nativePass);
     dispositions.push({index:i,module:s.module,source:s.source,held_object:s.held_object,driver:d.source,status:"NO_TYPE_ENTRY_EVIDENCE",type_invocations:0,admission_candidate:false,source_consumption_delta:0});
    }
    continue;
   }
   typeEntries++;need("type entry has all prerequisite stages "+i,globalStages.every(p=>members.has(p)));
   need("type entry has exact mounted source and driver "+i,members.has(sf+"/MOUNTED_HELD.json")&&members.has(sf+"/HELD_SOURCE.lean.txt")&&members.has(typePath));
   need("entered type is not explicitly uninvoked "+i,!members.has(uninvokedPath));
   const ent=mJSON(entryPath);
   eq("type entry schema/source/scope "+i,[ent.schema,ent.source,ent.limits,ent.original_subject_proof_recompilations,ent.accepted_provider_source_invocations,ent.separate_official_object_checker,ent.automatic_retry_allowed],["P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1",d.source,plan.limits,0,0,false,false]);
   need("one exact Lean full-type command "+i,Array.isArray(ent.command)&&ent.command.length===6&&typeof ent.command[0]==="string");
   const cmd=ent.command,suffix="/native311-runtime-"+R.id+"/lean-4.19.0-linux/bin/lean",root=cmd[0].slice(0,cmd[0].length-suffix.length);
   need("official actual executable path "+i,cmd[0].endsWith(suffix)&&root.startsWith("/"));
   eq("complete exact full-type command "+i,cmd,[root+suffix,"-j","1","-o",root+"/p196-held-native38-type1-"+R.id+"/"+objectPath,d.relative_source]);
   if(!members.has(receiptPath)){
    need("incomplete actual type entry has explicit marker "+i,hasFailure&&!nativePass&&members.has(unresolvedPath)&&!members.has(qPath));
    eq("exact incomplete type marker "+i,mJSON(unresolvedPath),{status:"TYPE_ENTRY_WITHOUT_COMPLETE_RECEIPT",index:i,source:d.source,reason:"Preserve actual partial entry; no retry or admission is authorized"});
    dispositions.push({index:i,module:s.module,source:s.source,held_object:s.held_object,driver:d.source,status:"TYPE_ENTRY_WITHOUT_COMPLETE_RECEIPT",type_invocations:1,admission_candidate:false,entry:pinAt(entryPath),marker:pinAt(unresolvedPath),source_consumption_delta:0});
    continue;
   }
   need("complete receipt excludes unresolved marker "+i,!members.has(unresolvedPath));
   const tr=mJSON(receiptPath),out=mText(tf+"/STDOUT.txt"),err=mText(tf+"/STDERR.txt");
   completeTypeReceipts++;
   need("measured full-type disposition "+i,["PASS","REJECTED","TIMEOUT"].includes(tr.status)&&Number.isSafeInteger(tr.exit_code));
   eq("complete type receipt scope "+i,[tr.schema,tr.source,tr.command,tr.limits,tr.public_type_count,tr.structure_field_count,tr.original_subject_proof_recompilations,tr.accepted_provider_source_invocations,tr.separate_official_object_checker],["P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1",d.source,cmd,plan.limits,1,0,0,0,false]);
   need("measured nonnegative type time "+i,Number.isFinite(tr.elapsed_seconds)&&tr.elapsed_seconds>=0);
   eq("actual complete type output pins "+i,[tr.stdout,tr.stderr],[pinAt(tf+"/STDOUT.txt"),pinAt(tf+"/STDERR.txt")]);
   let typeAudits=null,typeObj=null;
   if(tr.status==="PASS"){
    eq("actual successful type exit "+i,tr.exit_code,0);need("successful type has no audit error "+i,!Object.hasOwn(tr,"audit_error"));
    typeAudits=auditRows("corrected full types "+i,out,d.audits,plan.allowed_axioms);eq("actual exact printed type axioms "+i,tr.printed_axioms,typeAudits);
    typeObj=pinAt(objectPath);need("actual nonempty imported-type object "+i,typeObj.bytes>0);
   }else{
    need("rejected type cannot claim admission "+i,!nativePass);
    if(tr.status==="REJECTED")need("rejection is a real process/object/audit failure "+i,tr.exit_code!==0||!members.has(objectPath)||typeof tr.audit_error==="string");
   }
   let q=null;
   if(members.has(qPath)){
    q=mJSON(qPath);const passed=tr.status==="PASS",tp={run_id:R.id,head:R.head,stage:R.stage,attempt:1,run_number:1};
    eq("exact source/type origins and unchanged-object final receipt "+i,q,{schema:"P196_HELD_NATIVE38_TYPE1_QUALIFIED_RECEIPT_V1",status:passed?"HELD_SOURCE_AND_CORRECTED_TYPE_PASS_CANDIDATE":"HELD_TYPE_AUDIT_REJECTED",index:i,subject:s,manifest:plan.frozen.manifest,original_authority:m.original_authority,source_provenance:e.original_run,fresh_type_provenance:tp,imported_type_audit:tr,type_object:passed?typeObj:null,held_source_object_unchanged:true,qualified_dependency_objects_unchanged:true,admission_candidate:passed,admitted_by_runner:false,source_compiler_invocations:0,source_consumption_delta:0,imported_type_compiler_invocations:1,provider_compiler_invocations:0,old_original_endpoint_requests:0,automatic_retry_allowed:false});
    finalReceipts.push(q);
   }else need("unfinished post-type custody retains controller failure "+i,hasFailure&&!nativePass);
   const qualified=tr.status==="PASS"&&q!==null;
   const status=qualified?"HELD_SOURCE_AND_CORRECTED_TYPE_PASS_CANDIDATE":tr.status==="PASS"?"TYPE_PASS_FINAL_OBJECT_CUSTODY_UNRESOLVED":tr.status==="TIMEOUT"?"TYPE_TIMEOUT":"TYPE_REJECTED";
   dispositions.push({index:i,module:s.module,source:s.source,held_object:s.held_object,driver:d.source,status,type_invocations:1,admission_candidate:qualified,entry:pinAt(entryPath),receipt:pinAt(receiptPath),qualified_type_receipt:q?pinAt(qPath):null,source_consumption_delta:0});
   if(qualified)candidates.push({index:i,module:s.module,source:s.source,object:s.held_object,status:"ACTUAL_ORIGINAL_SOURCE_AND_SEPARATE_CORRECTED_TYPES_PASS",
    original_run:e.original_run,imported_type_original_run:{run_id:R.id,job_id:R.job_id,head:R.head,stage:R.stage,attempt:1,run_number:1},
    driver:d.source,public_types:1,structure_fields:0,ordered_source_audits:d.audits,ordered_type_audits:d.audits,
    printed_source_axioms:sourceAudits,printed_type_axioms:typeAudits,
    original_source_API:s.original_source_API,original_source_peer:s.original_source_peer,
    corrected_type_contract:{contract:m.contract,manifest:plan.frozen.manifest,subject_index:i,
     driver_repair_peer:s.driver_repair_peer,driver_inverse:s.driver_inverse,complete_public_type:s.complete_public_type},
    imports:s.original_target.imports,
    original_source_receipt:plan.original_source_records[of+"/RECEIPT.json"].pin,
    original_qualified_rejection:plan.original_source_records[of+"/QUALIFIED_RECEIPT.json"].pin,
    original_failed_type_receipt:plan.original_source_records[otf+"/RECEIPT.json"].pin,
    original_object_member:e.original_object,
    corrected_type_receipt:pinAt(receiptPath),corrected_type_entry:pinAt(entryPath),
    corrected_type_stdout:pinAt(tf+"/STDOUT.txt"),corrected_type_stderr:pinAt(tf+"/STDERR.txt"),
    corrected_type_object_member:{path:objectPath,pin:typeObj},
    held_mount:pinAt(sf+"/MOUNTED_HELD.json"),qualified_type_receipt:pinAt(qPath),
    source_authority:m.original_authority,current_authority:m.current_authority,
    source_consumption_delta:0,source_recompilations:0,provider_recompilations:0,old_failed_driver_credit:0,
    current_member_readback:refs.member_readback,
    qualification_scope:"Original Native38 source proof/object plus this distinct actual corrected complete imported-type gate. Original source API and peer retain their rejected driver; the separately reviewed exact driver inverse and corrected type contract supply the new type identity. No source replay, source consumption or extension of prior provider scopes. Root alone may adopt."});
  }
  eq("one recorded disposition per held source",dispositions.map(x=>x.index),[0,1]);
  need("at most two independent type entries",typeEntries<=2&&completeTypeReceipts<=typeEntries);
  need("no source consumption or process-entry artifacts",[...members.keys()].every(path=>!/(?:^|\/)(?:SOURCE_CONSUMED|PROCESS_STARTED)\.json$/.test(path)&&!path.startsWith("source_")));
  const expectedObjects=m.subjects.filter(s=>members.has("held_"+s.index+"_public_types/AUDIT_ENTRY.json")&&members.has("held_"+s.index+"_public_types/Audit.olean")).map(s=>"held_"+s.index+"_public_types/Audit.olean").sort();
  eq("only current imported-type objects in current evidence",inv.files.filter(r=>r.path.endsWith(".olean")).map(r=>r.path).sort(),expectedObjects);
  const entryPaths=[...members.keys()].filter(p=>p.endsWith("/AUDIT_ENTRY.json")).sort();
  eq("no unrelated type entries",entryPaths,m.subjects.filter(s=>members.has("held_"+s.index+"_public_types/AUDIT_ENTRY.json")).map(s=>"held_"+s.index+"_public_types/AUDIT_ENTRY.json").sort());
  if(members.has("BATCH_RECEIPT.json")){
   eq("complete separate type-only batch",mJSON("BATCH_RECEIPT.json"),{schema:"P196_HELD_NATIVE38_TYPE1_BATCH_RECEIPT_V1",manifest:plan.frozen.manifest,run_id:R.id,head:R.head,results:finalReceipts,source_compiler_invocations:0,source_consumption_delta:0,imported_type_compiler_invocations:finalReceipts.length,prior_provider_compiler_invocations:0,prior_type_reexecutions:0,old_original_endpoint_requests:0,automatic_retry_allowed:false});
   eq("complete batch contains both independent final receipts",finalReceipts.map(q=>q.index),[0,1]);
   eq("complete batch type count",typeEntries,2);eq("complete batch receipt count",completeTypeReceipts,2);
   eq("batch aggregate native exit",nativePass,finalReceipts.every(q=>q.admission_candidate));
  }else need("missing final batch is preserved failure only",hasFailure&&!nativePass);
  if(nativePass)need("native success has two qualified final type gates",members.has("BATCH_RECEIPT.json")&&candidates.length===2&&!hasFailure);
  const unresolved=dispositions.filter(x=>["NO_TYPE_ENTRY_EVIDENCE","TYPE_ENTRY_WITHOUT_COMPLETE_RECEIPT","TYPE_PASS_FINAL_OBJECT_CUSTODY_UNRESOLVED"].includes(x.status));
  const uninvoked=dispositions.filter(x=>x.status==="TYPE_EXPLICIT_UNINVOKED");
  const rejected=dispositions.filter(x=>["TYPE_REJECTED","TYPE_TIMEOUT"].includes(x.status));
  const complete=unresolved.length===0;
  return{schema:"P196_HELD_NATIVE38_TYPE1_OBSERVATION_V1",
   status:complete?(candidates.length?"VERIFIED_COMPLETE_TYPE_ONLY_PARTITION_WITH_ADMISSION_CANDIDATES":"VERIFIED_COMPLETE_TYPE_ONLY_PARTITION_NO_ADMISSIONS"):"VERIFIED_PARTIAL_TYPE_ONLY_EVIDENCE_PENDING_CLOSURE",
   plan:EXPECTED_HELD_TYPE1_PLAN,documents:refs,run_id:R.id,job_id:R.job_id,head:R.head,
   current_authority:m.current_authority,original_source_authority:m.original_authority,
   type_origin:{run_id:R.id,job_id:R.job_id,head:R.head,stage:R.stage,attempt:1,run_number:1},
   comparisons:checks.length,findings:[],checks,all_current_members_read:allRead,current_member_count:readCount,
   complete_partition:complete,type_dispositions:dispositions,qualification_candidates:complete?candidates:[],
   completed_candidate_evidence:complete?[]:candidates,uninvoked,rejected,unresolved,
   counts:{selected_held_sources:2,actual_source_entries:0,actual_type_entries:typeEntries,
    complete_type_receipts:completeTypeReceipts,admission_candidates:complete?candidates.length:0,
    full_public_types:complete?candidates.length:0,ordered_audits:complete?candidates.length:0,
    rejected:rejected.length,uninvoked:uninvoked.length,unresolved:unresolved.length,
    source_consumption_delta:0,current_excluded_source_count:1146},
   source_consumption_delta:0,provider_union_performed:false,
   execution:{actual_native_or_provider_execution_by_verifier:0,original_endpoint_requests:0,refs:0}};
 }catch(error){return{schema:"P196_HELD_NATIVE38_TYPE1_OBSERVATION_V1",status:"INVALID_HELD_TYPE_EVIDENCE",
  plan:EXPECTED_HELD_TYPE1_PLAN,documents:refs,comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,
  error:String(error),all_current_members_read:allRead,current_member_count:readCount,complete_partition:false,
  type_dispositions:dispositions,qualification_candidates:[],completed_candidate_evidence:[],
  source_consumption_delta:0,provider_union_performed:false,
  execution:{actual_native_or_provider_execution_by_verifier:0,original_endpoint_requests:0,refs:0}};}
}
