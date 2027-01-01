/* Pure result observer. No network, compiler, controller, subprocess, ref or ledger action. readMember reads already recovered original bytes only. */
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
async function observeOriginalGuard19(planRaw,input,readMember){
 const pp={git_blob:"41fb5ca9f87e7b387ef41319646a26b565e041ae",bytes:165824,sha256:"d18f39ec073024be14037853cfe8ab74962fe14f855c8b8e05a2e30715ca83f2"};
 if(!equal(textPin(planRaw),pp))throw Error("Immutable expected plan mismatch");
 const P=JSON.parse(planRaw),checks=[],findings=[],notes=[],rows=[],candidates=[],consumed=[],cat=new Map(),verified=new Map(),js=new Map(),O=input&&input.origin;
 const artifactMode=input&&input.custody_mode==="PINNED_ARTIFACT_DUPLICATE_CARRIERS_OMITTED",omissionWitnesses=[];
 function ok(name,pass){const r={name,pass:!!pass};checks.push(r);if(!r.pass)findings.push(r);return r.pass;}
 const eq=(n,a,b)=>ok(n,equal(a,b)),zero=(n,o,ks)=>ok(n,ks.every(k=>o[k]===0)),pin=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const valid=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
 const dig=v=>{const p=textPin(canonical(v));return{sha256:p.sha256,bytes:p.bytes};};
 const safe=p=>typeof p==="string"&&p.length&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&!p.split("/").some(x=>!x||x==="."||x==="..");
 const finite=x=>typeof x==="number"&&Number.isFinite(x)&&x>=0;
 function done(status,complete){return{schema:"P196_GUARD19_RESULT_OBSERVER_REPORT_V1",status,custody_mode:artifactMode?"PINNED_ARTIFACT_DUPLICATE_CARRIERS_OMITTED":"COMPLETE_ORIGINAL_BYTES",original_decoded_log_acquired:artifactMode?false:null,omission_witnesses:omissionWitnesses,expected_plan:pp,origin:O||null,comparisons:checks.length,checks,findings,notes,individual_dispositions:rows,consumed_source_identities:consumed,source_and_type_verified_candidates:candidates,adoptable_new_sources:complete&&findings.length===0?candidates:[],complete_batch_and_cache_verified:complete&&findings.length===0,prior_scope:{copied_contract:58,native_contract:37,external_original_named_audits_contract:21,new_external_full_type_credit:0,omitted_original_qualified_objects_not_revoked:28},observer_actions:{source_provider_controller_or_audit_execution:0,endpoint_requests:0,ref_changes:0,ledger_writes:0},qualification:"Root supplies authenticated original custody. Expected contract values are not evidence. Candidates require actual complete source/type/object evidence; no broader external scope or orbit/cofinality conclusion."};}
 if(!ok("Bound actual Root custody",input&&input.schema==="P196_GUARD19_ORIGINAL_RESULT_INPUT_V1"&&O&&Number.isSafeInteger(O.run_id)&&O.run_id>0&&Number.isSafeInteger(O.job_id)&&O.job_id>0&&/^[0-9a-f]{40}$/.test(O.activation_commit||"")&&/^[0-9a-f]{40}$/.test(O.stage_commit||"")&&O.attempt===1&&O.original_job_completed===true&&valid(O.root_custody_record)&&valid(O.original_inventory)&&O.root_authenticated_original_custody===true&&O.complete_output_inventory===true&&O.original_run_reexecutions===0&&(artifactMode?(Number.isSafeInteger(O.original_endpoint_reacquisitions)&&O.original_endpoint_reacquisitions>=0):O.original_endpoint_reacquisitions===0)))return done("UNBOUND_LIVE_EVIDENCE_NO_ADOPTION",false);
 if(!ok("Declared custody mode",input.custody_mode===undefined||input.custody_mode==="COMPLETE_ORIGINAL_BYTES"||artifactMode))return done("UNKNOWN_CUSTODY_MODE_NO_ADOPTION",false);
 if(!ok("Local reader and complete catalogue",typeof readMember==="function"&&Array.isArray(input.members)))return done("INVALID_INPUT_NO_ADOPTION",false);
 for(const r of input.members)if(ok("Unique safe member "+String(r.path),safe(r.path)&&valid(r.pin)&&!cat.has(r.path)))cat.set(r.path,r.pin);
 if(findings.length)return done("INVALID_CATALOGUE_NO_ADOPTION",false);
 const limit=input.max_member_bytes===undefined?67108864:input.max_member_bytes;
 if(!ok("Bounded per-member memory",Number.isSafeInteger(limit)&&limit>0&&limit<=268435456))return done("INVALID_READ_BOUND_NO_ADOPTION",false);
 const exists=p=>cat.has(p);
 async function bytes(path,want,required=true){
  if(!exists(path)){if(required)ok("Exists "+path,false);return null;}
  const p=cat.get(path);if(want&&!eq("Exact expected pin "+path,pin(p),pin(want)))return null;
  if(!ok("Size bound "+path,p.bytes<=limit))return null;
  try{const b=await readMember(path,p.bytes),q=bytesPin(b);if(!eq("Original bytes "+path,q,pin(p)))return null;verified.set(path,q);return b;}catch(e){ok("Local byte read "+path+": "+String(e),false);return null;}
 }
 async function json(path,want,required=true){
  if(js.has(path))return js.get(path);
  if(exists(path)&&cat.get(path).bytes>8388608){ok("JSON size bound "+path,false);return null;}
  const b=await bytes(path,want,required);if(b===null)return null;
  try{const v=JSON.parse(decodeUtf8Strict(b));js.set(path,v);return v;}catch(e){ok("JSON/UTF8 "+path,false);return null;}
 }
 async function stream(path,want){const b=await bytes(path,null);if(b===null)return null;const p=verified.get(path);ok("Receipt stream identity "+path,want&&p.bytes===want.bytes&&p.sha256===want.sha256&&(want.git_blob===undefined||p.git_blob===want.git_blob));return b;}
 function audits(raw,names,label){try{const t=decodeUtf8Strict(raw),rx=/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs,a=[];let m;while((m=rx.exec(t)))a.push({declaration:m[1],axioms:m[2]===undefined?[]:m[2].split(",").map(x=>x.trim()).filter(Boolean)});eq(label+" ordered audit names",a.map(x=>x.declaration),names);ok(label+" allowed axioms",!t.includes("sorryAx")&&a.every(r=>r.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));return a;}catch(e){ok(label+" UTF8 audit parse",false);return null;}}


 let recoveryRows=null;
 const expectedCatalogue={schema:"P196_GUARD19_RETAINED_ORIGINAL_OBJECT_CARRIERS_V1",descriptor:P.guard18_snapshot,rows:P.providers.map(x=>x.transport)};
 const expectedCataloguePin={git_blob:"2f8c686c047d4dbb425657eab279b779cb1c8532",bytes:39763,sha256:"35bcc20c0dafd43cc96145c77258157bbcab54453843b50b044068ce0ecc2afc"};
 if(artifactMode){
  const R=input.artifact_recovery,before=findings.length;
  ok("Exact Root-authenticated artifact recovery binding",R&&R.schema==="P196_GUARD19_PINNED_ARTIFACT_CUSTODY_V1"&&
    O.run_id===53021627327&&O.job_id===164176009816&&O.activation_commit==="7ef6c9c8360672fd8058a93b540b408f06e7dc3a"&&
    R.artifact_id===18353680191&&R.artifact_zip_bytes===15954500&&R.artifact_zip_sha256==="ab255220be3fdf24c68e1fc6b01e626b9120036c5a40cf63276aad7622773d46"&&
    equal(pin(R.recovery_script),{git_blob:"3a63b6423141b9f9283c03658d79288d3974e0cd",bytes:4828,sha256:"fc119a4d4173d94442aa8f10f1ff57e5d81114cf731f71573ef99485a9e283a9"})&&equal(pin(R.recovery_workflow),{git_blob:"4d3d8e3a4de9ae7298820dc2ccedd09955d41706",bytes:6404,sha256:"4e5c9684259222032e5eaaf53473f4a45ee297d3b05066c51df9e43977c8cc93"})&&
    valid(R.recovery_script)&&valid(R.recovery_workflow)&&valid(R.recovery_custody_record)&&valid(R.report?.pin)&&
    R.report.path==="RECOVERY_REPORT.json"&&Number.isSafeInteger(R.recovery_run_id)&&R.recovery_run_id>0&&Number.isSafeInteger(R.recovery_job_id)&&R.recovery_job_id>0&&
    R.root_authenticated_recovery===true&&R.original_decoded_log_acquired===false&&R.source_or_provider_or_audit_execution===0);
  if(findings.length!==before)return done("UNBOUND_ARTIFACT_RECOVERY_NO_ADOPTION",false);
  let report=null;
  try{
    if(!ok("Recovery report bounded <=8MiB",R.report.pin.bytes<=8388608))return done("INVALID_RECOVERY_REPORT_NO_ADOPTION",false);
    const raw=await readMember(R.report.path,R.report.pin.bytes);
    if(!eq("Actual recovered inventory-report bytes",bytesPin(raw),pin(R.report.pin)))return done("INVALID_RECOVERY_REPORT_NO_ADOPTION",false);
    report=JSON.parse(decodeUtf8Strict(raw));
  }catch(e){ok("Read verified recovery report: "+String(e),false);return done("INVALID_RECOVERY_REPORT_NO_ADOPTION",false);}
  ok("Exact recovery report origin/artifact",report.schema==="P196_ORIGINAL_GUARD19_ARTIFACT_RECOVERY_V1"&&report.original_run===O.run_id&&report.original_head===O.activation_commit&&
    report.artifact_id===R.artifact_id&&report.artifact_zip_bytes===R.artifact_zip_bytes&&report.artifact_zip_sha256===R.artifact_zip_sha256&&report.recovery_run===R.recovery_run_id&&
    report.source_or_provider_or_audit_execution===0&&report.original_run_retry===false&&Array.isArray(report.inventory));
  if(!Array.isArray(report.inventory))return done("INVALID_RECOVERY_INVENTORY_NO_ADOPTION",false);
  recoveryRows=new Map();
  const allow=new Map(P.providers.map(p=>[p.transport.retained_path,p.transport.payload]));
  allow.set("prior_object_carriers/CARRIER_CATALOG.json",expectedCataloguePin);
  for(const r of report.inventory){
    const validRow=safe(r.path)&&valid(r)&&!recoveryRows.has(r.path)&&typeof r.emitted==="boolean";
    ok("Unique complete recovered original member "+String(r.path),validRow);if(!validRow)continue;
    recoveryRows.set(r.path,r);
    eq("Recovered inventory equals original member catalogue "+r.path,pin(r),pin(cat.get(r.path)));
    ok("Recovery omission classification "+r.path,r.emitted===!r.path.startsWith("prior_object_carriers/")&&r.scope===(r.emitted?"original artifact bytes":"copied prior carrier, identity retained"));
    if(!r.emitted)ok("Only exact predetermined duplicate omitted "+r.path,allow.has(r.path)&&equal(pin(r),pin(allow.get(r.path))));
    ok("Recovery original member size bound "+r.path,r.bytes<=32*1024*1024);
  }
  ok("Whole original recovered inventory counts",report.files===report.inventory.length&&report.files===cat.size&&report.files<=10000&&
    report.original_raw_bytes===report.inventory.reduce((n,r)=>n+r.bytes,0)&&report.original_raw_bytes<=256*1024*1024&&
    report.emitted_files===report.inventory.filter(r=>r.emitted).length&&finite(report.emitted_original_zlib_bytes)&&report.emitted_original_zlib_bytes<=4*1024*1024);
  if(findings.length!==before)return done("ARTIFACT_CUSTODY_MISMATCH_NO_ADOPTION",false);
  notes.push("Original decoded job log was not acquired. Root authenticated the pinned original artifact and read-only recovery. Every original file was digest-verified by the exact recovery script; only fixed duplicate prior carriers and their catalogue may use inventory witnesses. New source/type/object evidence always uses recovered bytes.");
 }
 async function priorCarrier(p){
  if(!artifactMode)return(await bytes(p.transport.retained_path,p.transport.payload))!==null;
  const r=recoveryRows.get(p.transport.retained_path);
  const pass=ok("Artifact inventory witnesses duplicate prior carrier "+p.module,r&&r.emitted===false&&equal(pin(r),pin(p.transport.payload)));
  if(pass)omissionWitnesses.push({path:r.path,pin:pin(r),module:p.module,source:p.source,object:p.object,kind:"PINNED_ORIGINAL_ARTIFACT_DIGEST_WITNESS",report:input.artifact_recovery.report.pin,independent_observer_byte_read:false});
  return pass;
 }
 async function priorCatalogue(){
  if(!artifactMode)return await json("prior_object_carriers/CARRIER_CATALOG.json",null,false);
  const path="prior_object_carriers/CARRIER_CATALOG.json",r=recoveryRows.get(path);
  if(!ok("Artifact inventory witnesses exact original catalogue",r&&r.emitted===false&&equal(pin(r),expectedCataloguePin)))return null;
  omissionWitnesses.push({path,pin:pin(r),kind:"DETERMINISTIC_ORIGINAL_CATALOGUE_PLUS_PINNED_ARTIFACT_DIGEST",report:input.artifact_recovery.report.pin,independent_observer_byte_read:false});
  return expectedCatalogue;
 }

 const act=await json("ACTIVATE.json"),cust=await json("ACTIVATION_CUSTODY.json"),m=await json("MANIFEST.json",P.manifest),sel=await json("SELECTION.json",P.selection),authority=await json("AUTHORITY.json",P.frozen.authority);
 if(!ok("Actual control documents",!!act&&!!cust&&!!m&&!!sel&&!!authority))return done("MISSING_CONTROLS_NO_ADOPTION",false);
 eq("Exact activation",act,{schema:"P196_ORIGINAL_GUARD_ACTIVATION_V1",status:"ROOT_ACTIVATED",task:P.task,controller:P.frozen.controller,authority:P.frozen.authority,manifest:P.manifest,selection:P.selection,workflow:P.frozen.workflow,stage_commit:O.stage_commit,automatic_retry_allowed:false});
 eq("Custody whole activation",cust.whole_activation,act);
 eq("Exact prepared stage files",cust.stage_files,[{path:P.checkpoint_root+"/CONTROLLER.py",pin:P.frozen.controller},{path:P.checkpoint_root+"/AUTHORITY.json",pin:P.frozen.authority},{path:P.checkpoint_root+"/MANIFEST.json",pin:P.manifest},{path:P.checkpoint_root+"/SELECTION.json",pin:P.selection},{path:P.workflow_path,pin:P.frozen.workflow}]);
 ok("Actual activation/run linkage",cust.activation_commit===O.activation_commit&&cust.stage_commit===O.stage_commit&&cust.run_id===O.run_id&&cust.run_attempt===1&&cust.compiler_invocations===0);
 for(const k of ["controller","authority","workflow"])eq("Custody "+k,cust[k],P.frozen[k]);
 const run=cust.whole_run_metadata||{},commit=cust.whole_activation_commit||{};
 ok("Original workflow metadata",run.id===O.run_id&&run.head_sha===O.activation_commit&&run.event==="push"&&run.head_branch==="main"&&run.run_attempt===1&&run.run_number===1&&run.repository?.full_name===P.repository&&run.path===P.workflow_path);
 ok("Sole added activation child",commit.sha===O.activation_commit&&equal((commit.parents||[]).map(x=>x.sha),[O.stage_commit])&&Array.isArray(commit.files)&&commit.files.length===1&&commit.files[0].filename===P.activation_path&&commit.files[0].status==="added"&&commit.files[0].sha===verified.get("ACTIVATE.json")?.git_blob);
 const rt=await json("RUNTIME.json",null,false);
 if(rt)eq("Exact runtime receipt",rt,{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0});
 const restored=[],ready=new Set();
 for(const p of P.providers){
  const before=findings.length,r=await json(p.restore_receipt_path,null,false);
  if(!r){ok("Prior copy receipt "+p.module,false);continue;}
  eq("Unchanged whole original qualification "+p.module,dig(r),p.expected_restore_record_digest);
  const payloadOK=await priorCarrier(p);
  if(p.transport.kind==="EXACT_ZLIB_ORIGINAL_OBJECT")ok("Exact Foundation compressed/raw relation",p.module==="P196.Foundations.LychrelDigitSums"&&p.transport.payload.git_blob==="2872ff56eb3ebb460810ea86a150f475adc8d97a"&&p.transport.payload.bytes===4623361&&p.object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3"&&p.object.bytes===13922984);
  else ok("Raw carrier identity "+p.module,p.transport.kind==="EXACT_RAW_GIT_OBJECT"&&equal(p.transport.payload,p.object));
  restored.push(r);if(payloadOK&&findings.length===before)ready.add(p.module);
 }
 const catalogue=await priorCatalogue(),subset=await json("RESTORED_GUARD18_SUBSET.json",null,false);
 eq("Exact58 retained carrier catalogue",catalogue,{schema:"P196_GUARD19_RETAINED_ORIGINAL_OBJECT_CARRIERS_V1",descriptor:P.guard18_snapshot,rows:P.providers.map(x=>x.transport)});
 eq("Complete58 copy receipt",subset,{schema:"P196_ORIGINAL_GUARD19_EXACT_SUBSET_COPY_RESULT_V1",descriptor:P.guard18_snapshot,rows:restored,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0});
 ok("Exactly58 prior objects copied",ready.size===58&&restored.length===58);
 notes.push(artifactMode?"The verified original artifact inventory witnesses the exact58 duplicate payloads and exact original catalogue; all58 original restoration/source-object qualification records are independently byte-read. Foundation compressed/raw identity and57 raw identities remain unchanged. No new provider byte-read or decompression claim.":"The exact Foundation compressed bytes preserve the prior qualified compressed-to-raw identity relation. This observer makes no new decompression claim. All57 raw carriers are verified one at a time; external named-audit scope is unchanged.");
 const failure=await json("CONTROLLER_FAILURE.json",null,false),batch=await json("BATCH_RECEIPT.json",null,false),cache=await json("FRESH_CACHE_MANIFEST.json",null,false);
 const complete=!!batch&&!!cache&&!failure,entered=[],uninvoked=[],typeResults=[],fresh=[];
 const markerPaths=new Set(P.targets.flatMap(t=>["source_"+t.index+"/SOURCE_CONSUMED.json","source_"+t.index+"/PROCESS_STARTED.json",t.type_folder+"/AUDIT_ENTRY.json"]));
 for(const path of cat.keys())if(/(?:SOURCE_CONSUMED|PROCESS_STARTED|AUDIT_ENTRY)\.json$/.test(path)&&!path.startsWith("control_evidence/"))ok("No unexpected entry marker "+path,markerPaths.has(path));

 for(const t of P.targets){
  const f="source_"+t.index,paths={consumed:f+"/SOURCE_CONSUMED.json",started:f+"/PROCESS_STARTED.json",receipt:f+"/RECEIPT.json",qualified:f+"/QUALIFIED_RECEIPT.json",uninvoked:f+"/UNINVOKED.json"},row={index:t.index,module:t.module,source:t.source,status:"OUTCOME_UNKNOWN",evidence:{}},before=findings.length;
  const blocked=t.imports.filter(x=>!P.official_sdk_modules.includes(x)&&!ready.has(x)),hasConsumed=exists(paths.consumed);
  if(hasConsumed)consumed.push({index:t.index,module:t.module,source:t.source,marker:cat.get(paths.consumed),reentry_allowed:false});
  const u=await json(paths.uninvoked,null,false);
  if(u){
   row.status=complete?"EXPLICIT_UNINVOKED":"EXPLICIT_UNINVOKED_CONTROL_ABORT";
   ok("Uninvoked exact identity "+t.module,u.status==="EXPLICIT_UNINVOKED"&&u.module===t.module&&equal(u.source,t.source)&&u.role===t.role);
   ok("Uninvoked has no source/type entry "+t.module,!hasConsumed&&!exists(paths.started)&&!exists(paths.receipt)&&!exists(paths.qualified)&&!exists(t.type_folder+"/AUDIT_ENTRY.json"));
   if(complete)eq("Exact dependency-block row "+t.module,u,{index:t.index,module:t.module,source:t.source,role:t.role,status:"EXPLICIT_UNINVOKED",blocked_imports:blocked,compiler_invocations:0});
   else if(u.reason!==undefined)ok("Controller-abort uninvoked reason "+t.module,u.reason==="Controller stopped before this scope-entry consumption marker");
   uninvoked.push(u);row.evidence.uninvoked=cat.get(paths.uninvoked);rows.push(row);continue;
  }
  const c=await json(paths.consumed,null,false);
  if(!c){row.status="NO_EXPLICIT_ENTRY_DISPOSITION";ok("Complete batch has explicit disposition "+t.module,!complete);rows.push(row);continue;}
  const started=await json(paths.started,null,false),sr=await json(paths.receipt,null,false),q=await json(paths.qualified,null,false);
  row.status=started?"STARTED_OUTCOME_UNKNOWN":"CONSUMED_OUTCOME_UNKNOWN";
  ok("Consumption exact target and policy "+t.module,c.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&equal(dig(c.target),t.whole_target_digest)&&equal(c.limits,P.limits)&&c.role===t.role&&c.historical_object_reused===false&&c.reentry_allowed===false&&c.unknown_outcome_requires_preservation===true);
  const command=c.command,suffix="/native311-runtime-"+O.run_id+"/lean-4.19.0-linux/bin/lean";
  let prefix=null;if(Array.isArray(command)&&typeof command[0]==="string"&&command[0].endsWith(suffix))prefix=command[0].slice(0,-suffix.length);
  ok("Exact original Lean command root "+t.module,prefix!==null&&prefix.startsWith("/")&&!prefix.split("/").includes(".."));
  const outRoot=(prefix||"")+"/p196-original-guard19-"+O.run_id;
  eq("One exact source command "+t.module,command,[(prefix||"")+suffix,"-j","1","-o",outRoot+"/"+t.source_object_path,t.relative_source]);
  if(started)ok("Actual process-start witness "+t.module,started.role===t.role&&started.module===t.module&&equal(started.source,t.source)&&Number.isSafeInteger(started.pid)&&started.pid>0&&started.dependency_cache_compiler_invocations===0&&started.new_guard_source_compiler_invocations===1);
  ok("No blocked import entered "+t.module,blocked.length===0);
  if(!started||!sr||!q){ok("Complete entered-source evidence "+t.module,!complete);row.evidence={consumed:cat.get(paths.consumed),started:cat.get(paths.started)||null,receipt:cat.get(paths.receipt)||null,qualified:cat.get(paths.qualified)||null};rows.push(row);continue;}
  await bytes(t.source_path,t.source);
  const sout=await stream(f+"/STDOUT.txt",sr.stdout),serr=await stream(f+"/STDERR.txt",sr.stderr);
  ok("Exact source receipt and one-entry scope "+t.module,sr.schema==="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1"&&sr.module===t.module&&equal(sr.source,t.source)&&sr.role===t.role&&equal(sr.limits,P.limits)&&Number.isInteger(sr.exit_code)&&finite(sr.elapsed_seconds)&&sr.original_invocations===1&&sr.dependency_cache_compiler_invocations===0&&sr.new_guard_source_compiler_invocations===1&&sr.historical_object_reused===false&&sr.historical_registry_or_ledger_writes===0);
  ok("Actual source disposition "+t.module,["PASS","REJECTED","TIMEOUT"].includes(sr.status));
  ok("Exact final qualification "+t.module,q.index===t.index&&q.module===t.module&&equal(q.source,t.source)&&q.role===t.role&&equal(q.original,sr)&&q.historical_object_reused===false&&q.historical_registry_or_ledger_writes===0&&q.evidence_kind===t.evidence_kind);
  entered.push(q);row.status=q.status;
  row.evidence={consumed:cat.get(paths.consumed),started:cat.get(paths.started),source_receipt:cat.get(paths.receipt),qualified_receipt:cat.get(paths.qualified),source_stdout:cat.get(f+"/STDOUT.txt"),source_stderr:cat.get(f+"/STDERR.txt")};
  if(sr.status!=="PASS"){
   ok("Source failure never ready "+t.module,q.status===sr.status&&q.usable_fresh_object===false&&sr.adoptable_object===false&&!q.imported_type_audit&&!exists(t.type_folder+"/AUDIT_ENTRY.json"));
   row.status=sr.status;rows.push(row);continue;
  }
  ok("Source PASS exact object and exit "+t.module,sr.exit_code===0&&sr.adoptable_object===true&&valid(sr.candidate_object));
  if(sout)eq("Source printed audits "+t.module,sr.printed_axioms,audits(sout,t.ordered_audits,"source "+t.module));
  const obj=valid(sr.candidate_object)?await bytes(t.source_object_path,sr.candidate_object):null;

  const ae=await json(t.type_folder+"/AUDIT_ENTRY.json",null,false),ar=await json(t.type_folder+"/RECEIPT.json",null,false);
  await bytes(t.type_folder+"/AUDIT.lean.txt",t.driver.source);
  if(!ae||!ar){ok("Complete source PASS has imported gate "+t.module,!complete);row.status="SOURCE_PASS_TYPE_OUTCOME_UNKNOWN";rows.push(row);continue;}
  ok("Exact imported audit-entry scope "+t.module,ae.schema==="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1"&&equal(ae.source,t.driver.source)&&equal(ae.limits,P.limits)&&ae.original_subject_proof_recompilations===0&&ae.accepted_provider_source_invocations===0&&ae.separate_official_object_checker===false&&ae.automatic_retry_allowed===false);
  const tc=[(prefix||"")+suffix,"-j","1","-o",outRoot+"/"+t.type_folder+"/Audit.olean",t.driver.relative_source];
  eq("Exact imported audit command "+t.module,ae.command,tc);
  const tout=await stream(t.type_folder+"/STDOUT.txt",ar.stdout),terr=await stream(t.type_folder+"/STDERR.txt",ar.stderr);
  ok("Imported receipt exact contract "+t.module,ar.schema==="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1"&&equal(ar.source,t.driver.source)&&equal(ar.command,tc)&&equal(ar.limits,P.limits)&&ar.public_type_count===t.driver.public_type_count&&ar.structure_field_count===(t.driver.structure_field_count||0)&&Number.isInteger(ar.exit_code)&&finite(ar.elapsed_seconds)&&ar.original_subject_proof_recompilations===0&&ar.accepted_provider_source_invocations===0&&ar.separate_official_object_checker===false&&["PASS","REJECTED","TIMEOUT"].includes(ar.status));
  eq("Final retains exact imported receipt "+t.module,q.imported_type_audit,ar);typeResults.push(ar);
  row.evidence.type_receipt=cat.get(t.type_folder+"/RECEIPT.json");row.evidence.type_entry=cat.get(t.type_folder+"/AUDIT_ENTRY.json");row.evidence.type_stdout=cat.get(t.type_folder+"/STDOUT.txt");row.evidence.type_stderr=cat.get(t.type_folder+"/STDERR.txt");
  if(ar.status!=="PASS"){
   ok("Imported failure excludes readiness "+t.module,q.status==="IMPORT_TYPE_AUDIT_REJECTED"&&q.usable_fresh_object===false);
   row.status="IMPORT_TYPE_AUDIT_REJECTED";row.inner_type_status=ar.status;row.held_original_object=sr.candidate_object;rows.push(row);continue;
  }
  ok("Imported PASS exit/audit object "+t.module,ar.exit_code===0&&exists(t.type_folder+"/Audit.olean"));
  if(tout)eq("Imported printed audits "+t.module,ar.printed_axioms,audits(tout,t.driver.audits,"type "+t.module));
  await bytes(t.type_folder+"/Audit.olean",null);
  ok("Only whole source/type PASS ready "+t.module,q.status==="PASS"&&q.usable_fresh_object===true&&obj!==null&&serr!==null&&terr!==null);
  if(findings.length===before){
   ready.add(t.module);
   fresh.push({module:t.module,fresh:{object:sr.candidate_object,source:t.source,index:t.index,origin:"ORIGINAL_GUARD19_SOURCE_BUILD"}});
   candidates.push({index:t.index,module:t.module,source:t.source,object:sr.candidate_object,status:"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS",original_run:{run_id:O.run_id,job_id:O.job_id,head:O.activation_commit,attempt:1},public_types:t.driver.public_type_count,ordered_source_audits:t.ordered_audits,ordered_type_audits:t.driver.audits,driver:t.driver.source,evidence:row.evidence,object_member:{path:t.source_object_path,pin:verified.get(t.source_object_path)},scope:"Fresh source plus exact imported public types; original prior provider scopes preserved",source_peer:t.closed_source_peer});
  }
  rows.push(row);
 }
 if(!complete){
  if(failure)ok("Failure record preserves no-retry scope",failure.schema==="P196_ORIGINAL_GUARD_CONTROLLER_FAILURE_V1"&&failure.automatic_retry_allowed===false&&failure.historical_registry_or_ledger_writes===0);
  notes.push("A controller-failure record or incomplete BATCH/cache prevents automatic adoption. Individually verified candidates are preservation-only pending separate Root qualification. Missing markers do not prove a safe replay or an uninvoked outcome.");
  return done("INCOMPLETE_ORIGINAL_EVIDENCE_PRESERVE_ONLY",false);
 }

 ok("Batch exact origin/control identities",batch.schema==="P196_ORIGINAL_GUARD19_COMPLETE_BATCH_V1"&&batch.task===P.task&&equal(batch.selection,P.selection)&&equal(batch.manifest,P.manifest)&&equal(batch.guard18_snapshot,P.guard18_snapshot)&&batch.run_id===O.run_id&&batch.head===O.activation_commit&&batch.attempt===1);
 eq("Batch exact entered results",batch.results,entered);eq("Batch exact uninvoked rows",batch.uninvoked,uninvoked);eq("Batch exact imported receipts",batch.imported_type_audit_results,typeResults);eq("Batch exact58 original rows",batch.restored_original_cache,restored);
 const native=restored.filter(r=>r.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS"),external=restored.filter(r=>r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS");
 eq("Batch external original scopes",batch.root361_restored_original_cache,external);
 ok("Complete one-entry accounting",entered.length+uninvoked.length===5&&batch.new_guard_source_compiler_invocations===entered.length&&batch.source_compiler_invocations===entered.length&&batch.imported_type_audit_compiler_invocations===typeResults.length&&typeResults.length===entered.filter(r=>r.original.status==="PASS").length&&batch.prior_fresh_objects_copied===37&&batch.root361_objects_copied===21);
 zero("Batch zero replay/old acquisition",batch,["restored_provider_compiler_invocations","dependency_cache_compiler_invocations","root361_new_full_public_type_audits","prior_passed_type_audit_reexecutions","quarantined_original_objects_copied","quarantined_original_proof_recompilations","quarantined_imported_type_audit_compiler_invocations","old_original_endpoint_requests","old_archive_downloads","historical_registry_or_ledger_writes"]);
 ok("Batch original authority unchanged",batch.global_prior_qualification_scope_unchanged===true&&batch.automatic_retry_allowed===false&&batch.separate_official_object_checker===false);
 ok("Fresh-cache shape/counts",cache.schema==="P196_ORIGINAL_GUARD19_FRESH_CACHE_V1"&&equal(cache.guard18_snapshot,P.guard18_snapshot)&&cache.prior_ready_object_count===58&&cache.copied_dependency_count===58&&cache.native_objects_copied===37&&cache.root361_objects_copied===21&&cache.required_prior_object_bytes===44989448&&cache.omitted_qualified_objects===28&&cache.global_prior_qualification_scope_unchanged===true);
 eq("Cache exact native originals",cache.native_restored_rows,native);eq("Cache exact external originals",cache.root361_restored_rows,external);eq("Cache exact combined original rows",cache.restored_rows,restored);eq("Cache legacy rebuild rows intentionally empty",cache.rows,[]);eq("Cache exact fresh source/type-qualified objects",cache.verified_new_guard_objects,fresh);
 zero("Cache zero replay/old acquisition",cache,["root361_new_full_public_type_audits","dependency_compiler_invocations","restored_provider_compiler_invocations","prior_passed_type_audit_reexecutions","historical_registry_or_ledger_writes","old_original_endpoint_requests","old_archive_downloads","quarantined_original_objects_copied","quarantined_original_proof_recompilations"]);
 ok("Complete source batch has runtime receipt",rt!==null);
 return done(findings.length?"EVIDENCE_MISMATCH_NO_ADOPTION":"VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES",true);
}
