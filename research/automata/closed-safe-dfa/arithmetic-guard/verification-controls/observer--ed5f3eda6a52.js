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
async function observeOriginalGuard38(planRaw,input,readMember){
 const pp={"git_blob":"ab726663d7e85bae4f6f3952da5b1fd40f630951","bytes":1172005,"sha256":"f9dd85864bc71bec935064c7615d32eb03b0339e0ed70212e9df6b63c483f2fa"};
 if(!equal(textPin(planRaw),pp))throw Error("Immutable expected plan mismatch");
 const P=JSON.parse(planRaw),checks=[],findings=[],notes=[],rows=[],candidates=[],consumed=[],cat=new Map(),verified=new Map(),js=new Map(),O=input&&input.origin;
 const omissionMode=input&&input.custody_mode==="ORIGINAL_LOG_EXPLICIT_PRIOR_CARRIERS_OMITTED",omissionWitnesses=[];
 function ok(name,pass){const r={name,pass:!!pass};checks.push(r);if(!r.pass)findings.push(r);return r.pass;}
 const eq=(n,a,b)=>ok(n,equal(a,b)),zero=(n,o,ks)=>ok(n,ks.every(k=>o[k]===0)),pin=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const valid=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
 const dig=v=>{const p=textPin(canonical(v));return{sha256:p.sha256,bytes:p.bytes};};
 const safe=p=>typeof p==="string"&&p.length&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&!p.split("/").some(x=>!x||x==="."||x==="..");
 const finite=x=>typeof x==="number"&&Number.isFinite(x)&&x>=0;
 function done(status,complete){return{schema:"P196_GUARD38_RESULT_OBSERVER_REPORT_V1",status,custody_mode:omissionMode?"ORIGINAL_LOG_EXPLICIT_PRIOR_CARRIERS_OMITTED":"COMPLETE_ORIGINAL_BYTES",original_decoded_log_acquired:O?.original_decoded_log_acquired??null,omission_witnesses:omissionWitnesses,expected_plan:pp,origin:O||null,comparisons:checks.length,checks,findings,notes,individual_dispositions:rows,consumed_source_identities:consumed,source_and_type_verified_candidates:candidates,adoptable_new_sources:complete&&findings.length===0?candidates:[],complete_batch_and_cache_verified:complete&&findings.length===0,prior_scope:P.prior_scope,observer_actions:{source_provider_controller_or_audit_execution:0,endpoint_requests:0,ref_changes:0,ledger_writes:0},qualification:"Root supplies authenticated original custody. Expected contract values are not evidence. Candidates require actual complete source/type/object evidence; no broader external scope or orbit/cofinality conclusion."};}
 if(P.status!=="EXACT_FROZEN_CONTROL_EXPECTATIONS_NOT_LIVE_EVIDENCE")return done("EXPECTED_PLAN_NOT_FROZEN_NO_ADOPTION",false);
 if(!ok("Bound actual Root custody",input&&input.schema==="P196_GUARD38_ORIGINAL_RESULT_INPUT_V1"&&O&&Number.isSafeInteger(O.run_id)&&O.run_id>0&&Number.isSafeInteger(O.job_id)&&O.job_id>0&&/^[0-9a-f]{40}$/.test(O.activation_commit||"")&&/^[0-9a-f]{40}$/.test(O.stage_commit||"")&&O.attempt===1&&O.original_job_completed===true&&valid(O.root_custody_record)&&valid(O.original_inventory)&&O.root_authenticated_original_custody===true&&O.complete_output_inventory===true&&O.original_run_reexecutions===0&&O.original_endpoint_reacquisitions===0&&(!omissionMode||O.original_decoded_log_acquired===true)))return done("UNBOUND_LIVE_EVIDENCE_NO_ADOPTION",false);
 if(!ok("Declared custody mode",input.custody_mode===undefined||input.custody_mode==="COMPLETE_ORIGINAL_BYTES"||omissionMode))return done("UNKNOWN_CUSTODY_MODE_NO_ADOPTION",false);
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



 const expectedCatalogue={...P.prior_catalogue_metadata,rows:P.providers.map(p=>p.catalogue_row)};
 const expectedPrior=P.providers.map(p=>({path:p.transport.retained_path,pin:p.transport.payload})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const inventoryBefore=findings.length;
 const actualCatalogue=await json("prior_object_carriers/CARRIER_CATALOG.json",P.prior_carrier_catalog,false);
 const cloudInventory=await json(P.omission_inventory_path,null,false);
 if(!ok("Actual prior catalogue and final retention inventory",actualCatalogue!==null&&cloudInventory!==null))return done("MISSING_PRIOR_RETENTION_EVIDENCE_NO_ADOPTION",false);
 eq("Complete exact prior catalogue bytes and contents",actualCatalogue,expectedCatalogue);
 ok("Final inventory actual origin and fixed scope",
   cloudInventory.schema===P.omission_inventory_schema&&cloudInventory.task===P.task&&
   cloudInventory.run_id===O.run_id&&cloudInventory.head===O.activation_commit&&
   cloudInventory.scope==="PRIOR38_PROVIDER_PAYLOADS_ONLY"&&
   cloudInventory.configured===true&&cloudInventory.complete===true&&
   cloudInventory.artifact_retention===true&&cloudInventory.new_source_type_object_payloads_omitted===0&&
    cloudInventory.new_external_archive_acquisitions===0&&cloudInventory.first_carrier_objects===0&&cloudInventory.first_carrier_import===undefined&&
   cloudInventory.source_or_provider_or_type_execution===0);
 eq("Exact emitted catalogue inventory linkage",cloudInventory.catalogue,{path:"prior_object_carriers/CARRIER_CATALOG.json",pin:P.prior_carrier_catalog});
 eq("Exact expected38 prior paths",cloudInventory.expected,expectedPrior);
 eq("Exact actual38 retained paths",cloudInventory.retained_and_omitted,expectedPrior);
 eq("No missing prior path in complete result",cloudInventory.missing,[]);
 ok("Actual prior counts and payload bytes",cloudInventory.expected_count===38&&cloudInventory.omitted_count===38&&cloudInventory.omitted_payload_bytes===20377817);
 if(findings.length!==inventoryBefore)return done("PRIOR_RETENTION_CUSTODY_MISMATCH_NO_ADOPTION",false);
 const priorWitnesses=new Map();
 if(Array.isArray(cloudInventory.retained_and_omitted))for(const r of cloudInventory.retained_and_omitted){
   const matched=P.providers.find(p=>p.transport.retained_path===r.path);
   ok("Only exact predetermined prior witness "+String(r.path),matched&&safe(r.path)&&!priorWitnesses.has(r.path)&&equal(pin(r.pin),pin(matched.transport.payload)));
   eq("Prior witness matches complete original member catalogue "+r.path,pin(cat.get(r.path)),pin(r.pin));
   priorWitnesses.set(r.path,r.pin);
 }
 if(omissionMode){
   const markers=input.omission_markers;
   if(ok("Complete original omission markers",Array.isArray(markers)&&markers.length===38)){
     const markerMap=new Map();
     for(const r of markers){
       const expected=r&&priorWitnesses.get(r.path);
       ok("Exact one original omission marker "+String(r?.path),r&&safe(r.path)&&!markerMap.has(r.path)&&expected&&
         equal(r,{path:r.path,pin:expected,artifact_bytes_retained:true,catalogue:P.prior_carrier_catalog,reason:"EXACT_PRIOR_PROVIDER_DUPLICATE"}));
       if(r&&typeof r.path==="string")markerMap.set(r.path,r);
     }
     eq("All38 marker paths equal inventory",Array.from(markerMap.keys()).sort(),expectedPrior.map(r=>r.path).sort());
   }
 }
 if(findings.length!==inventoryBefore)return done("PRIOR_RETENTION_CUSTODY_MISMATCH_NO_ADOPTION",false);
 notes.push("The final inventory is actual original controller output, not the expected catalogue. It proves only that exact prior payloads were retained and cloud chunks intentionally omitted. New source/type/object evidence is never substituted by these witnesses. Root supplies authenticated original custody.");
 async function priorCarrier(p){
   if(!omissionMode)return(await bytes(p.transport.retained_path,p.transport.payload))!==null;
   const witness=priorWitnesses.get(p.transport.retained_path);
   const pass=ok("Actual final inventory witnesses prior carrier "+p.module,witness&&equal(pin(witness),pin(p.transport.payload)));
   if(pass)omissionWitnesses.push({path:p.transport.retained_path,pin:pin(witness),module:p.module,source:p.source,object:p.object,kind:"FROZEN_ORIGINAL_CONTROLLER_ARTIFACT_RETENTION_WITH_EXPLICIT_CLOUD_OMISSION",inventory:{path:P.omission_inventory_path,pin:verified.get(P.omission_inventory_path)},catalogue:P.prior_carrier_catalog,independent_observer_byte_read:false,new_provider_source_type_credit:0});
   return pass;
 }
 async function priorCatalogue(){return actualCatalogue;}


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
 const historyBefore=findings.length,h35=P.historical_guard35_pre_entry_failure;
 eq("Current manifest exact historical35 pre-entry snapshot",m.guard35_pre_entry_snapshot,P.guard35_pre_entry_snapshot);
 eq("Current authority exact historical35 pre-entry snapshot",authority.guard35_pre_entry_snapshot,P.guard35_pre_entry_snapshot);
 const closed35=await json(h35.paths.closure,P.guard35_pre_entry_snapshot.closure);
 const failed35=await json(h35.paths.controller_failure,P.guard35_pre_entry_snapshot.controller_failure);
 if(!closed35||!failed35)return done("MISSING_HISTORICAL35_PRE_ENTRY_RECORD_NO_ADOPTION",false);
 ok("Historical35 exact Root pre-entry authority",
   closed35.schema==="P196_ROOT_ORIGINAL35_PRE_ENTRY_CLOSURE_V1"&&
   closed35.status==="CLOSED_ORIGINAL35_PRE_ENTRY_FAILURE_ZERO_SOURCE_OR_TYPE_ENTRY"&&
   closed35.repository===P.repository&&closed35.task==="root494839-original-guard35"&&
   closed35.run_id===53101158695&&closed35.job_id===164434244347&&
   closed35.attempt===1&&closed35.workflow_run_number===1&&
   closed35.source_result_partition_complete===false&&
   closed35.comparisons===27&&Array.isArray(closed35.checks)&&closed35.checks.length===27&&
   closed35.checks.every(r=>r.ok===true)&&equal(closed35.findings,[]));
 eq("Historical35 exact zero-entry and zero-credit facts",closed35.execution_facts,{
   failed_in_validate_inputs_before_restoration:true,official_sdk_install_started:false,
   source_processes:0,provider_processes:0,imported_type_processes:0,consumed_source_ids:[],
   new_object_admissions:0,new_full_type_admissions:0,actual_result_observer_invocations:0});
 eq("Historical35 unchanged current960 context",closed35.unchanged_consumption_context,h35.current_consumption_context);
 eq("Historical35 unchanged qualified pool",closed35.unchanged_qualified_pool,h35.qualified_pool);
 eq("Historical35 exact failure linkage",closed35.controller_failure,P.guard35_pre_entry_snapshot.controller_failure);
 ok("Historical35 no retry and no process entry",
   failed35.schema==="P196_ORIGINAL_GUARD_CONTROLLER_FAILURE_V1"&&
   failed35.error_type==="RuntimeError"&&equal(failed35.confirmed_process_starts,[])&&
   equal(failed35.consumed_markers,[])&&failed35.automatic_retry_allowed===false&&
   failed35.historical_registry_or_ledger_writes===0&&
   failed35.message==="Fourteen original blocked identities stay unentered; only the four exact reviewed proof-only successors replace their current owners");
 eq("Historical35 exact19 unentered source and driver identities",closed35.unentered_selected_sources,h35.unentered_selected_sources);
 if(findings.length!==historyBefore)return done("HISTORICAL35_PRE_ENTRY_RECORD_MISMATCH_NO_ADOPTION",false);
 notes.push("Historical original35 is an exact Root-closed pre-entry failure with zero source, provider or type processes, zero consumed identities, and no admissions. It is not a complete source partition or a restoration result. Current38 still requires its own full original source/type/object and BATCH/cache evidence.");

 const inputBefore=findings.length,iv=await json(P.current_inputs_verified.path);
 if(!iv)return done("MISSING_CURRENT_INPUT_VERIFICATION_NO_ADOPTION",false);
 eq("Current manifest exact980 consumption context",m.current_consumption_context,P.current_consumption_context);
 eq("Current authority exact980 consumption context",authority.current_consumption_context,P.current_consumption_context);
 eq("Current manifest exact original29 zero-admission snapshot",m.guard29_consumption_snapshot,P.guard29_consumption_snapshot);
 eq("Current authority exact original29 zero-admission snapshot",authority.guard29_consumption_snapshot,P.guard29_consumption_snapshot);
 eq("Current manifest exact original30 admission snapshot",m.guard30_consumption_snapshot,P.guard30_consumption_snapshot);
 eq("Current authority exact original30 admission snapshot",authority.guard30_consumption_snapshot,P.guard30_consumption_snapshot);
 eq("Current manifest exact original31 admission snapshot",m.guard31_consumption_snapshot,P.guard31_consumption_snapshot);
 eq("Current authority exact original31 admission snapshot",authority.guard31_consumption_snapshot,P.guard31_consumption_snapshot);
 eq("Current manifest exact original32 admission snapshot",m.guard32_consumption_snapshot,P.guard32_consumption_snapshot);
 eq("Current authority exact original32 admission snapshot",authority.guard32_consumption_snapshot,P.guard32_consumption_snapshot);
 eq("Current manifest exact original33 zero-admission snapshot",m.guard33_consumption_snapshot,P.guard33_consumption_snapshot);
 eq("Current authority exact original33 zero-admission snapshot",authority.guard33_consumption_snapshot,P.guard33_consumption_snapshot);
 eq("Current manifest exact original34 admission snapshot",m.guard34_consumption_snapshot,P.guard34_consumption_snapshot);
 eq("Current authority exact original34 admission snapshot",authority.guard34_consumption_snapshot,P.guard34_consumption_snapshot);
 eq("Current manifest exact original36 admission snapshot",m.guard36_consumption_snapshot,P.guard36_consumption_snapshot);
 eq("Current authority exact original36 admission snapshot",authority.guard36_consumption_snapshot,P.guard36_consumption_snapshot);
 eq("Current manifest historical original36 manifest",m.historical_original36_manifest,P.historical_original36_manifest);
 eq("Current authority historical original36 manifest",authority.historical_original36_manifest,P.historical_original36_manifest);
 eq("Current manifest exact original37 admission snapshot",m.guard37_consumption_snapshot,P.guard37_consumption_snapshot);
 eq("Current authority exact original37 admission snapshot",authority.guard37_consumption_snapshot,P.guard37_consumption_snapshot);
 eq("Current manifest historical original37 manifest",m.historical_original37_manifest,P.historical_original37_manifest);
 eq("Current authority historical original37 manifest",authority.historical_original37_manifest,P.historical_original37_manifest);
 await json("ROOT_ORIGINAL37_ADOPTION.json",P.guard37_consumption_snapshot.adoption);
 await json("ROOT_ORIGINAL37_CUSTODY.json",P.guard37_consumption_snapshot.custody);
 await json("ROOT_CURRENT980.json",P.current_consumption_context);
 eq("Actual current input verification",iv,{
  status:P.current_inputs_verified.status,selection:m.selection,
  source_bundle:m.source_bundle,public_types:m.public_types,
  prior_descriptor:m.prior_descriptor,saved_carrier_catalog:m.saved_carrier_catalog,
  current_consumption_context:P.current_consumption_context,
  guard23_snapshot:m.guard23_snapshot,
  guard24_consumption_snapshot:m.guard24_consumption_snapshot,
  guard25_consumption_snapshot:m.guard25_consumption_snapshot,
  adopted_guard25_descriptor:m.adopted_guard25_descriptor,
  guard26_consumption_snapshot:m.guard26_consumption_snapshot,
  adopted_guard26_descriptor:m.adopted_guard26_descriptor,
  guard27_consumption_snapshot:m.guard27_consumption_snapshot,
  adopted_guard27_descriptor:m.adopted_guard27_descriptor,
  guard28_consumption_snapshot:m.guard28_consumption_snapshot,
  guard29_consumption_snapshot:P.guard29_consumption_snapshot,
  guard30_consumption_snapshot:P.guard30_consumption_snapshot,
  adopted_guard30_descriptor:m.adopted_guard30_descriptor,
  guard31_consumption_snapshot:P.guard31_consumption_snapshot,
  adopted_guard31_descriptor:m.adopted_guard31_descriptor,
  guard32_consumption_snapshot:P.guard32_consumption_snapshot,
  guard33_consumption_snapshot:P.guard33_consumption_snapshot,
  guard34_consumption_snapshot:P.guard34_consumption_snapshot,
  guard35_pre_entry_snapshot:P.guard35_pre_entry_snapshot,
  guard36_consumption_snapshot:P.guard36_consumption_snapshot,
  adopted_guard36_descriptor:m.adopted_guard36_descriptor,
  historical_original36_manifest:P.historical_original36_manifest,
  historical_original37_manifest:P.historical_original37_manifest,
  guard37_consumption_snapshot:P.guard37_consumption_snapshot,
  adopted_guard37_descriptor:m.adopted_guard37_descriptor,
  adopted_guard34_descriptor:m.adopted_guard34_descriptor,
  adopted_guard32_descriptor:m.adopted_guard32_descriptor,
  adopted_guard28_descriptor:m.adopted_guard28_descriptor,
  saved_affine_descriptor:m.saved_affine_descriptor,saved_affine_snapshot:m.saved_affine_snapshot,
  current_owner_qualification:m.current_owner_qualification,
  current_dependency_bindings:m.current_dependency_bindings,
  providers_to_copy:77,saved_git_providers_to_copy:77,first_carrier_provider_to_copy:0,
  native_providers_to_copy:52,external_providers_to_copy:25,provider_object_bytes:47937200,
  new_external_archive_acquisitions_planned:0,new_sources:10,new_source_bytes:86723,
  new_full_public_types:20,new_ordered_source_audits:17,
  excluded_previously_entered_or_qualified_source_ids:980,
  restored_provider_compiler_invocations:0,prior_passed_type_audit_reexecutions:0,
  external_new_full_public_type_credit:0,old_archive_downloads:0,
  old_original_endpoint_requests:0,historical_registry_or_ledger_writes:0});
 if(findings.length!==inputBefore)return done("CURRENT_INPUT_VERIFICATION_MISMATCH_NO_ADOPTION",false);
 notes.push("Original29 zero-admission history is a closed immutable Root qualification. Only its exact current emitted snapshot/context/count are observed here; prior29 authority bytes are not asserted to be in this output and no prior object/type credit is created.");
 notes.push("Original33 zero-admission history is a closed immutable Root qualification. Exact current emitted snapshot/context/count are observed without any new provider/type credit or renewed original endpoint access.");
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
 const catalogue=await priorCatalogue(),subset=await json("RESTORED_GUARD23_SUBSET.json",null,false);
 eq("Exact38 retained carrier catalogue",catalogue,expectedCatalogue);
 eq("Complete38 copy receipt",subset,{schema:"P196_ORIGINAL_GUARD24_EXACT_SUBSET_COPY_RESULT_V1",descriptor:P.prior_descriptor,catalogue:P.prior_carrier_catalog,rows:restored,original_qualification_scope_unchanged:true,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,new_external_archive_acquisitions:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0});
 ok("Exactly38 prior objects copied",ready.size===38&&restored.length===38);
 notes.push(omissionMode?"The actual final retention inventory and exact38 original omission markers witness only predetermined prior payloads; all38 actual restoration records and the whole catalogue are independently byte-read. Foundation compressed/raw identity and37 raw identities, including Normalize, retain original scopes. No new provider byte-read, decompression, or audit credit.":"The exact Foundation compressed bytes preserve the prior qualified compressed-to-raw identity relation. This observer makes no new decompression claim. All37 raw carriers are verified one at a time; Normalize retains six original named audits and zero new complete-public-type credit.");

 const ap=P.adopted_guard25,additionalBefore=findings.length;
 const addedDescriptor=await json(ap.descriptor_path,ap.descriptor);
 const addedRecord=await json(ap.restore_receipt_path,null,false);
 const addedResult=await json(ap.result_path,null,false);
 eq("Exact added saved-object descriptor",addedDescriptor&&addedDescriptor.provider,ap.provider);
 eq("Exact added restore record",addedRecord,ap.expected_restore_record);
 eq("Exact separate original25 copy result",addedResult,ap.expected_result);
 const addedObject=await bytes(ap.retained.path,ap.retained.pin);
 await bytes(ap.source_path,ap.provider.source);await bytes(ap.driver_path,ap.provider.driver);
 const oldDocs={};for(const [name,r]of Object.entries(ap.authorities))oldDocs[name]=await json(r.path,r.pin);
 const oldEvidence={};for(const [name,r]of Object.entries(ap.evidence))oldEvidence[name]=await bytes(r.path,r.pin);
 let oldQualified=null,oldSource=null,oldType=null,oldConsumed=null;
 try{
  if(oldEvidence.qualified_receipt)oldQualified=JSON.parse(decodeUtf8Strict(oldEvidence.qualified_receipt));
  if(oldEvidence.source_receipt)oldSource=JSON.parse(decodeUtf8Strict(oldEvidence.source_receipt));
  if(oldEvidence.type_receipt)oldType=JSON.parse(decodeUtf8Strict(oldEvidence.type_receipt));
  if(oldEvidence.consumed)oldConsumed=JSON.parse(decodeUtf8Strict(oldEvidence.consumed));
 }catch(e){ok("Original25 preserved receipt JSON",false);}
 const admitted=oldDocs.adoption?.source_and_type_admissions?.[0];
 if(admitted)eq("Exact original25 full qualification row",textPin(canonical(admitted)+"\n"),ap.provider.qualification.whole_row_digest);
 else ok("Original25 admitted row exists",false);
 ok("Original25 admission scope",oldDocs.adoption?.status==="COMPLETE_ORIGINAL_PARTITION_ONE_SOURCE_AND_FULL_TYPES_ADMITTED"&&oldDocs.adoption?.source_and_type_admissions?.length===1&&oldDocs.adoption?.provider_recompilations===0);
 eq("Original25 whole qualified source0",oldQualified,oldDocs.batch?.results?.[0]);
 eq("Original25 whole prior38 rows",oldDocs.batch?.restored_original_cache,restored);
 eq("Original25 cached prior38 rows",oldDocs.cache?.restored_rows,restored);
 ok("Original source0 qualified source and imported type PASS",oldQualified?.status==="PASS"&&oldQualified?.usable_fresh_object===true&&oldSource?.status==="PASS"&&oldSource?.exit_code===0&&oldType?.status==="PASS"&&oldType?.exit_code===0&&oldType?.public_type_count===10);
 eq("Original qualification retains complete source receipt",oldQualified?.original,oldSource);
 eq("Original qualification retains complete type receipt",oldQualified?.imported_type_audit,oldType);
 eq("Original source0 exact copied source",oldSource?.source,ap.provider.source);
 eq("Original source0 exact copied object",oldSource?.candidate_object,ap.provider.object);
 eq("Original source0 exact full-type driver",oldType?.source,ap.provider.driver);
 eq("Original consumed source target",oldConsumed?.target?.source,ap.provider.source);
 eq("Original runtime preserved",oldDocs.runtime,{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0});
 if(oldEvidence.source_stdout){const r=audits(oldEvidence.source_stdout,ap.provider.ordered_audits,"Preserved original25 source");eq("Original clean source audit report",oldSource?.printed_axioms,r);}
 if(oldEvidence.type_stdout){const r=audits(oldEvidence.type_stdout,ap.provider.ordered_audits,"Preserved original25 types");eq("Original clean type audit report",oldType?.printed_axioms,r);}
 eq("Final inventory exact added retained object",cloudInventory.adopted_guard25_saved_object,{...ap.retained,retained:true,fully_emitted:true,copy_result:verified.get(ap.result_path),complete:true});
 ok("Added saved object is never an omission witness",!priorWitnesses.has(ap.retained.path)&&!expectedPrior.some(r=>r.path===ap.retained.path));
 if(addedRecord)restored.push(addedRecord);
 if(addedObject!==null&&findings.length===additionalBefore)ready.add(ap.provider.module);
 ok("Exactly39 prior objects after separate copy",ready.size===39&&restored.length===39);
 notes.push("The additional RunPairing object is an exact original25 source/type-qualified object. Its bytes and provenance are read in full; it receives no new theorem or public-type credit and is never a current source entry. Only the original38 payload paths may use omission witnesses.");

 let addedResult26=null;
 {
 const ap=P.adopted_guard26,additionalBefore=findings.length;
 const addedDescriptor=await json(ap.descriptor_path,ap.descriptor);
 const addedRecord=await json(ap.restore_receipt_path,null,false);
 const addedResult=addedResult26=await json(ap.result_path,null,false);
 eq("Exact added saved-object descriptor",addedDescriptor&&addedDescriptor.provider,ap.provider);
 eq("Exact added restore record",addedRecord,ap.expected_restore_record);
 eq("Exact separate original26 copy result",addedResult,ap.expected_result);
 const addedObject=await bytes(ap.retained.path,ap.retained.pin);
 await bytes(ap.source_path,ap.provider.source);await bytes(ap.driver_path,ap.provider.driver);
 const oldDocs={};for(const [name,r]of Object.entries(ap.authorities))oldDocs[name]=await json(r.path,r.pin);
 const oldEvidence={};for(const [name,r]of Object.entries(ap.evidence))oldEvidence[name]=await bytes(r.path,r.pin);
 let oldQualified=null,oldSource=null,oldType=null,oldConsumed=null;
 try{
  if(oldEvidence.qualified_receipt)oldQualified=JSON.parse(decodeUtf8Strict(oldEvidence.qualified_receipt));
  if(oldEvidence.source_receipt)oldSource=JSON.parse(decodeUtf8Strict(oldEvidence.source_receipt));
  if(oldEvidence.type_receipt)oldType=JSON.parse(decodeUtf8Strict(oldEvidence.type_receipt));
  if(oldEvidence.consumed)oldConsumed=JSON.parse(decodeUtf8Strict(oldEvidence.consumed));
 }catch(e){ok("Original26 preserved receipt JSON",false);}
 const admitted=oldDocs.adoption?.source_and_type_admissions?.[0];
 if(admitted)eq("Exact original26 full qualification row",textPin(canonical(admitted)+"\n"),ap.provider.qualification.whole_row_digest);
 else ok("Original26 admitted row exists",false);
 ok("Original26 admission scope",oldDocs.adoption?.status==="COMPLETE_ORIGINAL_PARTITION_ONE_SOURCE_AND_FULL_TYPES_ADMITTED"&&oldDocs.adoption?.source_and_type_admissions?.length===1&&oldDocs.adoption?.provider_recompilations===0);
 eq("Original26 whole qualified source0",oldQualified,oldDocs.batch?.results?.[0]);
 eq("Original26 whole prior39 rows",oldDocs.batch?.restored_original_cache,restored);
 eq("Original26 cached prior39 rows",oldDocs.cache?.restored_rows,restored);
 ok("Original source0 qualified source and imported type PASS",oldQualified?.status==="PASS"&&oldQualified?.usable_fresh_object===true&&oldSource?.status==="PASS"&&oldSource?.exit_code===0&&oldType?.status==="PASS"&&oldType?.exit_code===0&&oldType?.public_type_count===8);
 eq("Original qualification retains complete source receipt",oldQualified?.original,oldSource);
 eq("Original qualification retains complete type receipt",oldQualified?.imported_type_audit,oldType);
 eq("Original source0 exact copied source",oldSource?.source,ap.provider.source);
 eq("Original source0 exact copied object",oldSource?.candidate_object,ap.provider.object);
 eq("Original source0 exact full-type driver",oldType?.source,ap.provider.driver);
 eq("Original consumed source target",oldConsumed?.target?.source,ap.provider.source);
 eq("Original runtime preserved",oldDocs.runtime,{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0});
 if(oldEvidence.source_stdout){const r=audits(oldEvidence.source_stdout,ap.provider.ordered_audits,"Preserved original26 source");eq("Original clean source audit report",oldSource?.printed_axioms,r);}
 if(oldEvidence.type_stdout){const r=audits(oldEvidence.type_stdout,ap.provider.ordered_audits,"Preserved original26 types");eq("Original clean type audit report",oldType?.printed_axioms,r);}
 eq("Final inventory exact added retained object",cloudInventory.adopted_guard26_saved_object,{...ap.retained,retained:true,fully_emitted:true,copy_result:verified.get(ap.result_path),complete:true});
 ok("Added saved object is never an omission witness",!priorWitnesses.has(ap.retained.path)&&!expectedPrior.some(r=>r.path===ap.retained.path));
 if(addedRecord)restored.push(addedRecord);
 if(addedObject!==null&&findings.length===additionalBefore)ready.add(ap.provider.module);
 ok("Exactly40 prior objects after separate copy",ready.size===40&&restored.length===40);
 notes.push("The additional RunControl object is an exact original26 source/type-qualified object. Its bytes and provenance are read in full; it receives no new theorem or public-type credit and is never a current source entry. Only the original38 payload paths may use omission witnesses.");
 }

 let addedResult27=null;
 {
 const ap=P.adopted_guard27,additionalBefore=findings.length;
 const addedDescriptor=await json(ap.descriptor_path,ap.descriptor);
 const addedRecord=await json(ap.restore_receipt_path,null,false);
 const addedResult=addedResult27=await json(ap.result_path,null,false);
 eq("Exact added saved-object descriptor",addedDescriptor&&addedDescriptor.provider,ap.provider);
 eq("Exact added restore record",addedRecord,ap.expected_restore_record);
 eq("Exact separate original27 copy result",addedResult,ap.expected_result);
 const addedObject=await bytes(ap.retained.path,ap.retained.pin);
 await bytes(ap.source_path,ap.provider.source);await bytes(ap.driver_path,ap.provider.driver);
 const oldDocs={};for(const [name,r]of Object.entries(ap.authorities))oldDocs[name]=await json(r.path,r.pin);
 const oldEvidence={};for(const [name,r]of Object.entries(ap.evidence))oldEvidence[name]=await bytes(r.path,r.pin);
 let oldQualified=null,oldSource=null,oldType=null,oldConsumed=null;
 try{
  if(oldEvidence.qualified_receipt)oldQualified=JSON.parse(decodeUtf8Strict(oldEvidence.qualified_receipt));
  if(oldEvidence.source_receipt)oldSource=JSON.parse(decodeUtf8Strict(oldEvidence.source_receipt));
  if(oldEvidence.type_receipt)oldType=JSON.parse(decodeUtf8Strict(oldEvidence.type_receipt));
  if(oldEvidence.consumed)oldConsumed=JSON.parse(decodeUtf8Strict(oldEvidence.consumed));
 }catch(e){ok("Original27 preserved receipt JSON",false);}
 const admitted=oldDocs.adoption?.source_and_type_admissions?.[0];
 if(admitted)eq("Exact original27 full qualification row",textPin(canonical(admitted)+"\n"),ap.provider.qualification.whole_row_digest);
 else ok("Original27 admitted row exists",false);
 ok("Original27 admission scope",oldDocs.adoption?.status==="EXACT_ORIGINAL_PARTITION_ADOPTED"&&oldDocs.adoption?.source_and_type_admissions?.length===1&&oldDocs.adoption?.provider_recompilations===0);
 eq("Original27 whole qualified source0",oldQualified,oldDocs.batch?.results?.[0]);
 eq("Original27 whole prior40 rows",oldDocs.batch?.restored_original_cache,restored);
 eq("Original27 cached prior40 rows",oldDocs.cache?.restored_rows,restored);
 ok("Original source0 qualified source and imported type PASS",oldQualified?.status==="PASS"&&oldQualified?.usable_fresh_object===true&&oldSource?.status==="PASS"&&oldSource?.exit_code===0&&oldType?.status==="PASS"&&oldType?.exit_code===0&&oldType?.public_type_count===24);
 eq("Original qualification retains complete source receipt",oldQualified?.original,oldSource);
 eq("Original qualification retains complete type receipt",oldQualified?.imported_type_audit,oldType);
 eq("Original source0 exact copied source",oldSource?.source,ap.provider.source);
 eq("Original source0 exact copied object",oldSource?.candidate_object,ap.provider.object);
 eq("Original source0 exact full-type driver",oldType?.source,ap.provider.driver);
 eq("Original consumed source target",oldConsumed?.target?.source,ap.provider.source);
 eq("Original runtime preserved",oldDocs.runtime,{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0});
 if(oldEvidence.source_stdout){const r=audits(oldEvidence.source_stdout,ap.provider.ordered_audits,"Preserved original27 source");eq("Original clean source audit report",oldSource?.printed_axioms,r);}
 if(oldEvidence.type_stdout){const r=audits(oldEvidence.type_stdout,ap.provider.ordered_audits,"Preserved original27 types");eq("Original clean type audit report",oldType?.printed_axioms,r);}
 eq("Final inventory exact added retained object",cloudInventory.adopted_guard27_saved_object,{...ap.retained,retained:true,fully_emitted:true,copy_result:verified.get(ap.result_path),complete:true});
 ok("Added saved object is never an omission witness",!priorWitnesses.has(ap.retained.path)&&!expectedPrior.some(r=>r.path===ap.retained.path));
 if(addedRecord)restored.push(addedRecord);
 if(addedObject!==null&&findings.length===additionalBefore)ready.add(ap.provider.module);
 ok("Exactly41 prior objects after separate copy",ready.size===41&&restored.length===41);
 notes.push("The additional ProfileFragments object is an exact original27 source/type-qualified object. Its bytes and provenance are read in full; it receives no new theorem or public-type credit and is never a current source entry. Only the original38 payload paths may use omission witnesses.");
 }

 let addedResult28=null;
 {
 const ap=P.adopted_guard28,additionalBefore=findings.length;
 const addedDescriptor=await json(ap.descriptor_path,ap.descriptor);
 const addedRecord=await json(ap.restore_receipt_path,null,false);
 const addedResult=addedResult28=await json(ap.result_path,null,false);
 eq("Exact added saved-object descriptor",addedDescriptor&&addedDescriptor.provider,ap.provider);
 eq("Exact added restore record",addedRecord,ap.expected_restore_record);
 eq("Exact separate original28 copy result",addedResult,ap.expected_result);
 const addedObject=await bytes(ap.retained.path,ap.retained.pin);
 await bytes(ap.source_path,ap.provider.source);await bytes(ap.driver_path,ap.provider.driver);
 const oldDocs={};for(const [name,r]of Object.entries(ap.authorities))oldDocs[name]=await json(r.path,r.pin);
 const oldEvidence={};for(const [name,r]of Object.entries(ap.evidence))oldEvidence[name]=await bytes(r.path,r.pin);
 let oldQualified=null,oldSource=null,oldType=null,oldConsumed=null;
 try{
  if(oldEvidence.qualified_receipt)oldQualified=JSON.parse(decodeUtf8Strict(oldEvidence.qualified_receipt));
  if(oldEvidence.source_receipt)oldSource=JSON.parse(decodeUtf8Strict(oldEvidence.source_receipt));
  if(oldEvidence.type_receipt)oldType=JSON.parse(decodeUtf8Strict(oldEvidence.type_receipt));
  if(oldEvidence.consumed)oldConsumed=JSON.parse(decodeUtf8Strict(oldEvidence.consumed));
 }catch(e){ok("Original28 preserved receipt JSON",false);}
 const admitted=oldDocs.adoption?.source_and_type_admissions?.[0];
 if(admitted)eq("Exact original28 full qualification row",textPin(canonical(admitted)+"\n"),ap.provider.qualification.whole_row_digest);
 else ok("Original28 admitted row exists",false);
 ok("Original28 admission scope",oldDocs.adoption?.status==="EXACT_ORIGINAL_PARTITION_ADOPTED"&&oldDocs.adoption?.source_and_type_admissions?.length===1&&oldDocs.adoption?.provider_recompilations===0);
 ok("Original28 admitted partition retains one PASS, one rejection and four uninvoked",oldDocs.adoption?.original_provider_count===41&&oldDocs.adoption?.provider_count_after_admission===42&&oldDocs.adoption?.consumed?.length===2&&oldDocs.adoption?.rejected_sources?.length===1&&oldDocs.adoption?.uninvoked?.length===4&&oldDocs.adoption?.new_external_archive_acquisitions===0);
 eq("Original28 whole qualified source0",oldQualified,oldDocs.batch?.results?.[0]);
 eq("Original28 whole prior41 rows",oldDocs.batch?.restored_original_cache,restored);
 eq("Original28 cached prior41 rows",oldDocs.cache?.restored_rows,restored);
 ok("Original source0 qualified source and imported type PASS",oldQualified?.status==="PASS"&&oldQualified?.usable_fresh_object===true&&oldSource?.status==="PASS"&&oldSource?.exit_code===0&&oldType?.status==="PASS"&&oldType?.exit_code===0&&oldType?.public_type_count===18);
 eq("Original qualification retains complete source receipt",oldQualified?.original,oldSource);
 eq("Original qualification retains complete type receipt",oldQualified?.imported_type_audit,oldType);
 eq("Original source0 exact copied source",oldSource?.source,ap.provider.source);
 eq("Original source0 exact copied object",oldSource?.candidate_object,ap.provider.object);
 eq("Original source0 exact full-type driver",oldType?.source,ap.provider.driver);
 eq("Original consumed source target",oldConsumed?.target?.source,ap.provider.source);
 eq("Original runtime preserved",oldDocs.runtime,{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0});
 if(oldEvidence.source_stdout){const r=audits(oldEvidence.source_stdout,ap.provider.ordered_audits,"Preserved original28 source");eq("Original clean source audit report",oldSource?.printed_axioms,r);}
 if(oldEvidence.type_stdout){const r=audits(oldEvidence.type_stdout,ap.provider.ordered_audits,"Preserved original28 types");eq("Original clean type audit report",oldType?.printed_axioms,r);}
 eq("Final inventory exact added retained object",cloudInventory.adopted_guard28_saved_object,{...ap.retained,retained:true,fully_emitted:true,copy_result:verified.get(ap.result_path),complete:true});
 ok("Added saved object is never an omission witness",!priorWitnesses.has(ap.retained.path)&&!expectedPrior.some(r=>r.path===ap.retained.path));
 if(addedRecord)restored.push(addedRecord);
 if(addedObject!==null&&findings.length===additionalBefore)ready.add(ap.provider.module);
 ok("Exactly42 prior objects after separate copy",ready.size===42&&restored.length===42);
 notes.push("The additional PhysicalProfileSuccessor object is an exact original28 source/type-qualified object. Its bytes and provenance are read in full; it receives no new theorem or public-type credit and is never a current source entry. Only the original38 payload paths may use omission witnesses.");
 }



 let affineResult=null;
 {
 const ap=P.saved_affine,affineBefore=findings.length;
 const descriptor=await json(ap.descriptor_path,ap.descriptor);
 eq("Exact affine descriptor providers",descriptor?.providers,ap.providers);
 affineResult=await json(ap.result_path,null,false);
 eq("Exact separately restored affine result",affineResult,ap.expected_result);
 const old={};for(const [name,r]of Object.entries(ap.authorities))old[name]=await json(r.path,r.pin);
 eq("Exact five original affine qualification rows",old.adoption?.providers,ap.providers.map(p=>p.original_row));
 ok("Original affine adoption and zero new credit",old.adoption?.status==="FOUR_EXACT_ORIGINAL_COPIES_AND_ONE_FRESH_DEPENDENCY_ARTIFACT_READY"&&old.adoption?.comparisons===203&&old.adoption?.findings?.length===0&&old.adoption?.provider_count===5&&old.adoption?.object_bytes===2079136&&old.adoption?.new_mathematical_credit===0&&old.adoption?.new_full_type_credit===0);
 eq("Original affine adoption custody",old.adoption?.custody,ap.authorities.custody.pin);
 eq("Original affine adoption verification",old.adoption?.verification,ap.authorities.verification.pin);
 ok("Original affine restoration is separately completed",old.custody?.run_id===53064314278&&old.custody?.job_id===164316522205&&old.custody?.attempt===1&&old.custody?.status==="completed"&&old.custody?.conclusion==="success");
 eq("Original affine inventory custody",old.custody?.inventory,ap.authorities.inventory.pin);
 eq("Original affine result custody",old.custody?.actual_result,ap.authorities.original_result.pin);
 ok("Original affine historical acquisition and invocation counts are not current actions",old.original_result?.status==="FOUR_ORIGINAL_COPIES_AND_FRESH_GUARDS_ARTIFACT_READY"&&old.original_result?.original_archive_acquisitions===1&&old.original_result?.unchanged_guards_source_invocations===1&&old.original_result?.fresh_guards_import_audit_attempts===1&&old.original_result?.copied_provider_source_type_invocations===0&&old.original_result?.new_mathematical_credit===0&&old.original_result?.new_full_public_type_credit===0);
 eq("Original affine runtime",old.runtime,{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0});
 const inventoryMembers=new Map((old.inventory?.files||[]).map(r=>[r.path,r.pin])),guardRaw={};
 for(const r of ap.original_guard_evidence){eq("Original Guards member identity "+r.original_path,inventoryMembers.get(r.original_path),r.pin);guardRaw[r.original_path]=await bytes(r.path,r.pin);}
 let gs=null,ga=null;
 try{if(guardRaw["source_0/RECEIPT.json"])gs=JSON.parse(decodeUtf8Strict(guardRaw["source_0/RECEIPT.json"]));if(guardRaw["fresh_guards_audit/RECEIPT.json"])ga=JSON.parse(decodeUtf8Strict(guardRaw["fresh_guards_audit/RECEIPT.json"]));}catch(e){ok("Preserved Guards receipt JSON",false);}
 const gp=ap.providers[4];
 eq("Original Guards dependency receipt",gs,old.original_result?.fresh_guards?.source_build_receipt);
 eq("Original Guards named audit receipt",ga,old.original_result?.fresh_guards?.named_artifact_audit);
 ok("Guards remains a dependency artifact and named audit only",gs?.status==="PASS"&&gs?.exit_code===0&&gs?.role==="dependency_cache_rebuild"&&ga?.status==="PASS"&&ga?.exit_code===0&&ga?.public_type_count===0);
 eq("Guards exact unchanged source",gs?.source,gp.source);eq("Guards exact separately produced object",gs?.candidate_object,gp.object);
 for(const [prefix,r]of [["source_0",gs],["fresh_guards_audit",ga]])for(const name of ["stdout","stderr"]){const raw=guardRaw[prefix+"/"+name.toUpperCase()+".txt"];if(raw){const p=bytesPin(raw);ok("Original Guards receipt stream "+prefix+"/"+name,r&&r[name]&&p.bytes===r[name].bytes&&p.sha256===r[name].sha256&&(r[name].git_blob===undefined||p.git_blob===r[name].git_blob));}}
 if(guardRaw["fresh_guards_audit/STDOUT.txt"]&&guardRaw["fresh_guards_audit/STDERR.txt"]){const out=guardRaw["fresh_guards_audit/STDOUT.txt"],err=guardRaw["fresh_guards_audit/STDERR.txt"],both=new Uint8Array(out.length+err.length);both.set(out);both.set(err,out.length);eq("Five original Guards named audit reports",ga?.printed_axioms,audits(both,gp.original_row.named_audits,"Preserved original affine Guards"));}
 ok("No recovered original Guards object or extra proof credit",gp.original_row.original_object_identity===null&&gp.original_row.fresh_object_original_key_equality_claimed===false&&gp.original_row.full_public_type_count===0&&gp.original_row.source_body_changes===0&&gp.original_row.new_mathematical_credit===0&&gp.original_row.new_full_type_credit===0);
 const retained=[];
 for(let j=0;j<ap.providers.length;j++){
  const p=ap.providers[j],prior=findings.length,r=await json("restored_"+p.index+"/RESTORE_RECEIPT.json",null,false);
  eq("Exact affine copied record "+p.module,r,ap.expected_records[j]);
  const object=await bytes(p.retained_path,p.object),source=await bytes(p.source_retained_path,p.source);
  eq("Affine original full qualification digest "+p.module,textPin(canonical(old.adoption?.providers?.[j])+"\n"),p.qualification.whole_row_digest);
  eq("Affine source original member "+p.module,inventoryMembers.get(p.original_source_member.path),p.source);
  eq("Affine object original member "+p.module,inventoryMembers.get(p.original_object_member.path),p.object);
  if(j<4){const q=old.original_result?.original_copies?.[j];ok("Exact original affine object and accepted key "+p.module,q?.status==="EXACT_ORIGINAL_OBJECT_COPIED"&&q?.source_or_type_invocations===0&&q?.module===p.module&&equal(q?.source,p.source)&&equal(q?.object,p.object)&&q?.recomputed_key===p.original_row.original_accepted_key&&q?.recomputed_key===p.original_row.recomputed_original_key);}
  ok("Affine current zero proof credit "+p.module,p.qualification.new_full_type_credit===0&&p.qualification.new_mathematical_credit===0&&p.original_row.original_scope_unchanged===true&&p.original_row.new_full_type_credit===0&&p.original_row.new_mathematical_credit===0);
  ok("Affine object never omitted "+p.module,!priorWitnesses.has(p.retained_path)&&!expectedPrior.some(x=>x.path===p.retained_path));
  retained.push({path:p.retained_path,pin:p.object,retained:true,fully_emitted:true});
  if(r)restored.push(r);
  if(object!==null&&source!==null&&findings.length===prior&&prior===affineBefore)ready.add(p.module);
 }
 eq("All five affine objects fully retained and emitted",cloudInventory.separately_restored_affine_objects,{objects:retained,copy_result:verified.get(ap.result_path),complete:true});
 ok("Exactly47 prior providers after separate affine copies",restored.length===47&&ready.size===47);
 notes.push("All five affine objects and sources are byte-verified. Four retain exact original accepted identities. Guards retains its already-produced unchanged-source dependency-artifact and five-name audit scope; its original object identity remains unknown. No current source/type/provider replay, archive acquisition or new mathematical/full-type credit is inferred.");
 }


 let addedResult30=null;
 {
 const ap=P.adopted_guard30,additionalBefore=findings.length;
 const descriptor=await json(ap.descriptor_path,ap.descriptor);
 eq("Exact original30 added-provider descriptor",descriptor?.providers,ap.providers);
 eq("Exact original30 target and partition authority",descriptor&&{targets:descriptor.original_targets,partition:descriptor.original_partition,manifest:descriptor.original_manifest},{targets:ap.original_targets,partition:ap.original_partition,manifest:ap.original_manifest});
 addedResult30=await json(ap.result_path,null,false);
 eq("Exact two-object original30 copy result",addedResult30,ap.expected_result);
 const old={};for(const [name,r]of Object.entries(ap.authorities))old[name]=await json(r.path,r.pin);
 const adoption=old.adoption,custody=old.custody,inventory=old.inventory,b=old.batch,k=old.cache;
 ok("Original30 exact two-admission authority",adoption?.schema==="P196_GUARD30_ROOT_ORIGINAL_PARTITION_ADOPTION_V1"&&adoption?.status==="VERIFIED_ORIGINAL_PARTITION_TWO_SOURCE_AND_TYPE_ADMISSIONS"&&adoption?.comparisons===1448&&adoption?.findings?.length===0&&adoption?.original_provider_count===47&&adoption?.provider_count_after_admission===49&&adoption?.source_and_type_admissions?.length===2&&adoption?.rejected_sources?.length===2&&adoption?.consumed?.length===4&&adoption?.uninvoked?.length===10&&adoption?.provider_recompilations===0&&adoption?.new_external_archive_acquisitions===0&&adoption?.new_original_object_bytes===536560);
 eq("Original30 adoption custody",adoption?.custody,ap.authorities.custody.pin);
 eq("Original30 adoption inventory",adoption?.inventory,ap.authorities.inventory.pin);
 eq("Original30 adopted observer result",adoption?.observer_result,ap.observation);
 eq("Original30 adopted observer peer",adoption?.observer_peer,ap.observer_peer);
 eq("Original30 exact consumed partition",adoption?.consumed,ap.original_partition.consumed);
 eq("Original30 exact uninvoked identities",adoption?.uninvoked?.map(x=>x.source),ap.original_partition.uninvoked_sources);
 ok("Original30 complete once-acquired custody",custody?.schema==="P196_GUARD30_ROOT_ORIGINAL_CUSTODY_V1"&&custody?.status==="COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION"&&custody?.root_authenticated_original_custody===true&&custody?.complete_output_inventory===true&&custody?.run_id===adoption?.origin?.run_id&&custody?.run_id===b?.run_id&&custody?.job_id===adoption?.origin?.job_id&&custody?.activation_commit===adoption?.origin?.activation_commit&&custody?.activation_commit===b?.head&&custody?.attempt===1&&adoption?.origin?.attempt===1&&b?.attempt===1);
 for(const name of ["inventory","batch","cache"])eq("Original30 custody "+name,custody?.[name],ap.authorities[name].pin);
 eq("Original30 original manifest",custody?.manifest,ap.original_manifest);
 zero("Original30 custody no original reacquisition",custody?.execution_facts||{},["original_endpoint_reacquisitions","original_run_reexecutions","artifact_archive_downloads","restored_provider_compiler_invocations"]);
 eq("Original30 complete inventory counts",inventory?.counts,{files:228,chunks:477,raw_bytes:10918042,binary_files:13});
 ok("Original30 complete unique member inventory",inventory?.published_unique_blobs===207&&inventory?.files?.length===228);
 ok("Original30 batch/cache schemas",b?.schema==="P196_ORIGINAL_GUARD30_COMPLETE_BATCH_V1"&&k?.schema==="P196_ORIGINAL_GUARD30_FRESH_CACHE_V1");
 eq("Original30 whole prior47 rows",b?.restored_original_cache,restored);
 eq("Original30 cached prior47 rows",k?.restored_rows,restored);
 eq("Original30 batch manifest",b?.manifest,ap.original_manifest);
 eq("Original30 exact entered indices",b?.results?.map(x=>x.index),[0,1,2,3]);
 eq("Original30 exact entered outcomes",b?.results?.map(x=>x.status),["PASS","PASS","REJECTED","REJECTED"]);
 eq("Original30 exact uninvoked indices",b?.uninvoked?.map(x=>x.index),[4,5,6,7,8,9,10,11,12,13]);
 eq("Original30 uninvoked sources",b?.uninvoked?.map(x=>x.source),ap.original_partition.uninvoked_sources);
 ok("Original30 measured invocation counts retained",b?.source_compiler_invocations===4&&b?.new_guard_source_compiler_invocations===4&&b?.imported_type_audit_compiler_invocations===2&&b?.restored_provider_compiler_invocations===0&&b?.dependency_cache_compiler_invocations===0);
 for(const [name,record]of [["batch",b],["cache",k]])zero("Original30 "+name+" zero prior replay",record||{},["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes"]);
 eq("Original30 no legacy rebuild rows",k?.rows,[]);
 eq("Original30 exact two fresh original objects",k?.verified_new_guard_objects,ap.providers.map((p,j)=>({module:p.module,fresh:{source:p.source,object:p.object,index:j,origin:"ORIGINAL_GUARD30_SOURCE_BUILD"}})));
 eq("Original30 preserved runtime",old.runtime,{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0});
 const originalMembers=new Map((inventory?.files||[]).map(r=>[r.path,r.pin]));
 ok("Original30 unique original paths",originalMembers.size===228);
 for(const [path,name]of [["control_evidence/BATCH_RECEIPT.json","batch"],["control_evidence/FRESH_CACHE_MANIFEST.json","cache"],["control_evidence/RUNTIME.json","runtime"]])eq("Original30 control member "+path,originalMembers.get(path),ap.authorities[name].pin);
 for(const name of ["guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","guard29_consumption_snapshot","saved_affine_snapshot"]){
  eq("Original30 batch unchanged "+name,b?.[name],P[name]);eq("Original30 cache unchanged "+name,k?.[name],P[name]);
 }
 const sharedOK=findings.length===additionalBefore,retained=[];
 for(let j=0;j<ap.providers.length;j++){
  const p=ap.providers[j],prior=findings.length,expected=ap.expected_records[j],r=await json(ap.restore_receipt_paths[j],null,false);
  eq("Exact original30 copied record "+p.module,r,expected);
  const object=await bytes(p.retained_path,p.object),source=await bytes(ap.source_paths[j],p.source),driver=await bytes(ap.driver_paths[j],p.driver);
  const ev={};for(const [name,entry]of Object.entries(ap.evidence[j]))ev[name]=await bytes(entry.path,entry.pin);
  let consumed0=null,started0=null,source0=null,qualified0=null,type0=null,entry0=null;
  try{
   if(ev.consumed)consumed0=JSON.parse(decodeUtf8Strict(ev.consumed));
   if(ev.started)started0=JSON.parse(decodeUtf8Strict(ev.started));
   if(ev.source_receipt)source0=JSON.parse(decodeUtf8Strict(ev.source_receipt));
   if(ev.qualified_receipt)qualified0=JSON.parse(decodeUtf8Strict(ev.qualified_receipt));
   if(ev.type_receipt)type0=JSON.parse(decodeUtf8Strict(ev.type_receipt));
   if(ev.type_entry)entry0=JSON.parse(decodeUtf8Strict(ev.type_entry));
  }catch(e){ok("Original30 preserved receipt JSON "+p.module,false);}
  const admitted=adoption?.source_and_type_admissions?.[j];
  if(admitted)eq("Original30 complete qualification digest "+p.module,textPin(canonical(admitted)+"\n"),p.qualification.whole_row_digest);else ok("Original30 full qualification row "+p.module,false);
  for(const key of ["module","source","object","driver"])eq("Original30 admitted "+key+" "+p.module,admitted?.[key],p[key]);
  eq("Original30 qualified receipt "+p.module,qualified0,b?.results?.[j]);
  eq("Original30 qualified source receipt "+p.module,qualified0?.original,source0);
  eq("Original30 qualified full-type receipt "+p.module,qualified0?.imported_type_audit,type0);
  eq("Original30 imported receipt result "+p.module,type0,b?.imported_type_audit_results?.[j]);
  eq("Original30 consumed whole target "+p.module,consumed0?.target,ap.original_targets[j]);
  ok("Original30 one source entry "+p.module,consumed0?.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed0?.reentry_allowed===false&&consumed0?.unknown_outcome_requires_preservation===true&&started0?.module===p.module&&equal(started0?.source,p.source)&&started0?.new_guard_source_compiler_invocations===1&&started0?.dependency_cache_compiler_invocations===0&&started0?.pid>0);
  ok("Original30 whole source/type PASS "+p.module,qualified0?.status==="PASS"&&qualified0?.usable_fresh_object===true&&source0?.schema==="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1"&&source0?.status==="PASS"&&source0?.exit_code===0&&source0?.adoptable_object===true&&source0?.original_invocations===1&&source0?.new_guard_source_compiler_invocations===1&&source0?.dependency_cache_compiler_invocations===0&&source0?.historical_object_reused===false&&type0?.schema==="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1"&&type0?.status==="PASS"&&type0?.exit_code===0&&type0?.public_type_count===p.public_type_count&&type0?.structure_field_count===0&&type0?.accepted_provider_source_invocations===0&&type0?.original_subject_proof_recompilations===0);
  eq("Original30 exact source identity "+p.module,source0?.source,p.source);eq("Original30 exact object identity "+p.module,source0?.candidate_object,p.object);eq("Original30 exact type driver "+p.module,type0?.source,p.driver);
  eq("Original30 source limits "+p.module,source0?.limits,P.limits);eq("Original30 type limits "+p.module,type0?.limits,P.limits);
  ok("Original30 exact type entry "+p.module,entry0?.schema==="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1"&&equal(entry0?.source,p.driver)&&equal(entry0?.command,type0?.command)&&equal(entry0?.limits,P.limits)&&entry0?.automatic_retry_allowed===false);
  eq("Original30 source audit-name scope "+p.module,admitted?.ordered_source_audits,p.ordered_audits);eq("Original30 type audit-name scope "+p.module,admitted?.ordered_type_audits,p.ordered_audits);
  ok("Original30 unchanged qualification and no new credit "+p.module,p.index===47+j&&p.original_index===j&&admitted?.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"&&admitted?.public_types===p.public_type_count&&p.public_type_count===[9,6][j]&&p.ordered_audits.length===[4,5][j]&&p.qualification.new_public_type_credit===0&&p.archive_acquisitions===0);
  eq("Original30 admitted evidence locators "+p.module,admitted?.evidence,p.evidence);eq("Original30 original object member "+p.module,admitted?.object_member,p.original_object_member);
  for(const original of p.original_members)eq("Original30 original member "+original.path,originalMembers.get(original.path),original.pin);
  for(const [label,receipt]of [["source",source0],["type",type0]])for(const name of ["stdout","stderr"]){
   const raw=ev[label+"_"+name];if(raw){const q=bytesPin(raw),want=receipt?.[name];ok("Original30 receipt stream "+p.module+" "+label+" "+name,want&&q.bytes===want.bytes&&q.sha256===want.sha256&&(want.git_blob===undefined||q.git_blob===want.git_blob));}
  }
  for(const [label,receipt]of [["source",source0],["type",type0]])if(ev[label+"_stdout"]&&ev[label+"_stderr"]){const out=ev[label+"_stdout"],err=ev[label+"_stderr"],both=new Uint8Array(out.length+err.length);both.set(out);both.set(err,out.length);eq("Original30 clean ordered "+label+" audits "+p.module,receipt?.printed_axioms,audits(both,p.ordered_audits,"Preserved original30 "+label+" "+p.module));}
  ok("Original30 copied module dependency order "+p.module,!ready.has(p.module)&&p.imports.every(n=>ready.has(n)||P.official_sdk_modules.includes(n)));
  ok("Original30 objects never use omission witnesses "+p.module,!priorWitnesses.has(p.retained_path)&&!expectedPrior.some(x=>x.path===p.retained_path));
  retained.push({path:p.retained_path,pin:p.object,retained:true,fully_emitted:true});
  if(r)restored.push(r);
  if(sharedOK&&object!==null&&source!==null&&driver!==null&&findings.length===prior)ready.add(p.module);
 }
 eq("Both original30 objects fully retained and emitted",cloudInventory.adopted_guard30_saved_objects,{objects:retained,copy_result:verified.get(ap.result_path),complete:true});
 ok("Exactly49 prior providers after two original30 copies",restored.length===49&&ready.size===49);
 notes.push("Both additional original30 objects, their source and complete type-driver texts, exact original receipts and streams are read in full. They retain the original15 full types and9 audits without new proof credit, and never use the original38 payload-omission shortcut.");
 }



 let addedResult31=null;
 {
 const ap=P.adopted_guard31,additionalBefore=findings.length;
 const descriptor=await json(ap.descriptor_path,ap.descriptor);
 eq("Exact original31 added-provider descriptor",descriptor?.providers,ap.providers);
 eq("Exact original31 target and partition authority",descriptor&&{targets:descriptor.original_targets,partition:descriptor.original_partition,manifest:descriptor.original_manifest},{targets:ap.original_targets,partition:ap.original_partition,manifest:ap.original_manifest});
 addedResult31=await json(ap.result_path,null,false);
 eq("Exact one-object original31 copy result",addedResult31,ap.expected_result);
 const old={};for(const [name,r]of Object.entries(ap.authorities))old[name]=await json(r.path,r.pin);
 const adoption=old.adoption,custody=old.custody,inventory=old.inventory,b=old.batch,k=old.cache;
 ok("Original31 exact one-admission authority",adoption?.schema==="P196_GUARD31_ROOT_ORIGINAL_PARTITION_ADOPTION_V1"&&adoption?.status==="VERIFIED_ORIGINAL_PARTITION_ONE_SOURCE_AND_TYPE_ADMISSION"&&adoption?.comparisons===1658&&adoption?.findings?.length===0&&adoption?.original_provider_count===49&&adoption?.provider_count_after_admission===50&&adoption?.source_and_type_admissions?.length===1&&adoption?.rejected_sources?.length===1&&adoption?.consumed?.length===2&&adoption?.uninvoked?.length===12&&adoption?.provider_recompilations===0&&adoption?.new_external_archive_acquisitions===0&&adoption?.new_original_object_bytes===544112);
 eq("Original31 adoption custody",adoption?.custody,ap.authorities.custody.pin);
 eq("Original31 adoption inventory",adoption?.inventory,ap.authorities.inventory.pin);
 eq("Original31 adopted observer result",adoption?.observer_result,ap.observation);
 eq("Original31 adopted observer peer",adoption?.observer_peer,ap.observer_peer);
 eq("Original31 exact consumed partition",adoption?.consumed,ap.original_partition.consumed);
 eq("Original31 exact uninvoked identities",adoption?.uninvoked?.map(x=>x.source),ap.original_partition.uninvoked_sources);
 ok("Original31 complete once-acquired custody",custody?.schema==="P196_GUARD31_ROOT_ORIGINAL_CUSTODY_V1"&&custody?.status==="COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION"&&custody?.root_authenticated_original_custody===true&&custody?.complete_output_inventory===true&&custody?.run_id===adoption?.origin?.run_id&&custody?.run_id===b?.run_id&&custody?.job_id===adoption?.origin?.job_id&&custody?.activation_commit===adoption?.origin?.activation_commit&&custody?.activation_commit===b?.head&&custody?.attempt===1&&adoption?.origin?.attempt===1&&b?.attempt===1);
 for(const name of ["inventory","batch","cache"])eq("Original31 custody "+name,custody?.[name],ap.authorities[name].pin);
 eq("Original31 original manifest",custody?.manifest,ap.original_manifest);
 zero("Original31 custody no original reacquisition",custody?.execution_facts||{},["original_endpoint_reacquisitions","original_run_reexecutions","artifact_archive_downloads","restored_provider_compiler_invocations"]);
 eq("Original31 complete inventory counts",inventory?.counts,{files:245,chunks:532,raw_bytes:12683917,binary_files:13});
 ok("Original31 complete unique member inventory",Array.isArray(inventory?.published_unique_blobs)&&inventory.published_unique_blobs.length===222&&inventory?.files?.length===245);
 ok("Original31 batch/cache schemas",b?.schema==="P196_ORIGINAL_GUARD31_COMPLETE_BATCH_V1"&&k?.schema==="P196_ORIGINAL_GUARD31_FRESH_CACHE_V1");
 eq("Original31 whole prior49 rows",b?.restored_original_cache,restored);
 eq("Original31 cached prior49 rows",k?.restored_rows,restored);
 eq("Original31 batch manifest",b?.manifest,ap.original_manifest);
 eq("Original31 exact entered indices",b?.results?.map(x=>x.index),[0,1]);
 eq("Original31 exact entered outcomes",b?.results?.map(x=>x.status),["PASS","REJECTED"]);
 eq("Original31 exact uninvoked indices",b?.uninvoked?.map(x=>x.index),[2,3,4,5,6,7,8,9,10,11,12,13]);
 eq("Original31 uninvoked sources",b?.uninvoked?.map(x=>x.source),ap.original_partition.uninvoked_sources);
 ok("Original31 measured invocation counts retained",b?.source_compiler_invocations===2&&b?.new_guard_source_compiler_invocations===2&&b?.imported_type_audit_compiler_invocations===1&&b?.restored_provider_compiler_invocations===0&&b?.dependency_cache_compiler_invocations===0);
 for(const [name,record]of [["batch",b],["cache",k]])zero("Original31 "+name+" zero prior replay",record||{},["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes"]);
 eq("Original31 no legacy rebuild rows",k?.rows,[]);
 eq("Original31 exact one fresh original object",k?.verified_new_guard_objects,ap.providers.map((p,j)=>({module:p.module,fresh:{source:p.source,object:p.object,index:j,origin:"ORIGINAL_GUARD31_SOURCE_BUILD"}})));
 eq("Original31 preserved runtime",old.runtime,{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0});
 const originalMembers=new Map((inventory?.files||[]).map(r=>[r.path,r.pin]));
 ok("Original31 unique original paths",originalMembers.size===245);
 for(const [path,name]of [["control_evidence/BATCH_RECEIPT.json","batch"],["control_evidence/FRESH_CACHE_MANIFEST.json","cache"],["control_evidence/RUNTIME.json","runtime"]])eq("Original31 control member "+path,originalMembers.get(path),ap.authorities[name].pin);
 for(const name of ["guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","guard29_consumption_snapshot","guard30_consumption_snapshot","saved_affine_snapshot"]){
  eq("Original31 batch unchanged "+name,b?.[name],P[name]);eq("Original31 cache unchanged "+name,k?.[name],P[name]);
 }
 const sharedOK=findings.length===additionalBefore,retained=[];
 for(let j=0;j<ap.providers.length;j++){
  const p=ap.providers[j],prior=findings.length,expected=ap.expected_records[j],r=await json(ap.restore_receipt_paths[j],null,false);
  eq("Exact original31 copied record "+p.module,r,expected);
  const object=await bytes(p.retained_path,p.object),source=await bytes(ap.source_paths[j],p.source),driver=await bytes(ap.driver_paths[j],p.driver);
  const ev={};for(const [name,entry]of Object.entries(ap.evidence[j]))ev[name]=await bytes(entry.path,entry.pin);
  let consumed0=null,started0=null,source0=null,qualified0=null,type0=null,entry0=null;
  try{
   if(ev.consumed)consumed0=JSON.parse(decodeUtf8Strict(ev.consumed));
   if(ev.started)started0=JSON.parse(decodeUtf8Strict(ev.started));
   if(ev.source_receipt)source0=JSON.parse(decodeUtf8Strict(ev.source_receipt));
   if(ev.qualified_receipt)qualified0=JSON.parse(decodeUtf8Strict(ev.qualified_receipt));
   if(ev.type_receipt)type0=JSON.parse(decodeUtf8Strict(ev.type_receipt));
   if(ev.type_entry)entry0=JSON.parse(decodeUtf8Strict(ev.type_entry));
  }catch(e){ok("Original31 preserved receipt JSON "+p.module,false);}
  const admitted=adoption?.source_and_type_admissions?.[j];
  if(admitted)eq("Original31 complete qualification digest "+p.module,textPin(canonical(admitted)+"\n"),p.qualification.whole_row_digest);else ok("Original31 full qualification row "+p.module,false);
  for(const key of ["module","source","object","driver"])eq("Original31 admitted "+key+" "+p.module,admitted?.[key],p[key]);
  eq("Original31 qualified receipt "+p.module,qualified0,b?.results?.[j]);
  eq("Original31 qualified source receipt "+p.module,qualified0?.original,source0);
  eq("Original31 qualified full-type receipt "+p.module,qualified0?.imported_type_audit,type0);
  eq("Original31 imported receipt result "+p.module,type0,b?.imported_type_audit_results?.[j]);
  eq("Original31 consumed whole target "+p.module,consumed0?.target,ap.original_targets[j]);
  ok("Original31 one source entry "+p.module,consumed0?.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed0?.reentry_allowed===false&&consumed0?.unknown_outcome_requires_preservation===true&&started0?.module===p.module&&equal(started0?.source,p.source)&&started0?.new_guard_source_compiler_invocations===1&&started0?.dependency_cache_compiler_invocations===0&&started0?.pid>0);
  ok("Original31 whole source/type PASS "+p.module,qualified0?.status==="PASS"&&qualified0?.usable_fresh_object===true&&source0?.schema==="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1"&&source0?.status==="PASS"&&source0?.exit_code===0&&source0?.adoptable_object===true&&source0?.original_invocations===1&&source0?.new_guard_source_compiler_invocations===1&&source0?.dependency_cache_compiler_invocations===0&&source0?.historical_object_reused===false&&type0?.schema==="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1"&&type0?.status==="PASS"&&type0?.exit_code===0&&type0?.public_type_count===p.public_type_count&&type0?.structure_field_count===0&&type0?.accepted_provider_source_invocations===0&&type0?.original_subject_proof_recompilations===0);
  eq("Original31 exact source identity "+p.module,source0?.source,p.source);eq("Original31 exact object identity "+p.module,source0?.candidate_object,p.object);eq("Original31 exact type driver "+p.module,type0?.source,p.driver);
  eq("Original31 source limits "+p.module,source0?.limits,P.limits);eq("Original31 type limits "+p.module,type0?.limits,P.limits);
  ok("Original31 exact type entry "+p.module,entry0?.schema==="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1"&&equal(entry0?.source,p.driver)&&equal(entry0?.command,type0?.command)&&equal(entry0?.limits,P.limits)&&entry0?.automatic_retry_allowed===false);
  eq("Original31 source audit-name scope "+p.module,admitted?.ordered_source_audits,p.ordered_audits);eq("Original31 type audit-name scope "+p.module,admitted?.ordered_type_audits,p.ordered_audits);
  ok("Original31 unchanged qualification and no new credit "+p.module,p.index===49+j&&p.original_index===j&&admitted?.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"&&admitted?.public_types===p.public_type_count&&p.public_type_count===13&&p.ordered_audits.length===11&&p.qualification.new_public_type_credit===0&&p.archive_acquisitions===0);
  eq("Original31 admitted evidence locators "+p.module,admitted?.evidence,p.evidence);eq("Original31 original object member "+p.module,admitted?.object_member,p.original_object_member);
  for(const original of p.original_members)eq("Original31 original member "+original.path,originalMembers.get(original.path),original.pin);
  for(const [label,receipt]of [["source",source0],["type",type0]])for(const name of ["stdout","stderr"]){
   const raw=ev[label+"_"+name];if(raw){const q=bytesPin(raw),want=receipt?.[name];ok("Original31 receipt stream "+p.module+" "+label+" "+name,want&&q.bytes===want.bytes&&q.sha256===want.sha256&&(want.git_blob===undefined||q.git_blob===want.git_blob));}
  }
  for(const [label,receipt]of [["source",source0],["type",type0]])if(ev[label+"_stdout"]&&ev[label+"_stderr"]){const out=ev[label+"_stdout"],err=ev[label+"_stderr"],both=new Uint8Array(out.length+err.length);both.set(out);both.set(err,out.length);eq("Original31 clean ordered "+label+" audits "+p.module,receipt?.printed_axioms,audits(both,p.ordered_audits,"Preserved original31 "+label+" "+p.module));}
  ok("Original31 copied module dependency order "+p.module,!ready.has(p.module)&&p.imports.every(n=>ready.has(n)||P.official_sdk_modules.includes(n)));
  ok("Original31 objects never use omission witnesses "+p.module,!priorWitnesses.has(p.retained_path)&&!expectedPrior.some(x=>x.path===p.retained_path));
  retained.push({path:p.retained_path,pin:p.object,retained:true,fully_emitted:true});
  if(r)restored.push(r);
  if(sharedOK&&object!==null&&source!==null&&driver!==null&&findings.length===prior)ready.add(p.module);
 }
 eq("The original31 Growth object fully retained and emitted",cloudInventory.adopted_guard31_saved_objects,{objects:retained,copy_result:verified.get(ap.result_path),complete:true});
 ok("Exactly50 prior providers after one original31 Growth copy",restored.length===50&&ready.size===50);
 notes.push("The additional original31 Growth object, its source and complete type-driver text, exact original receipts and streams are read in full. It retains the original13 full types and11 audits without new proof credit, and never uses the original38 payload-omission shortcut.");
 }



 let addedResult32=null;
 {
 const ap=P.adopted_guard32,additionalBefore=findings.length;
 const descriptor=await json(ap.descriptor_path,ap.descriptor);
 eq("Exact original32 added-provider descriptor",descriptor?.providers,ap.providers);
 eq("Exact original32 target and partition authority",descriptor&&{targets:descriptor.original_targets,partition:descriptor.original_partition,manifest:descriptor.original_manifest},{targets:ap.original_targets,partition:ap.original_partition,manifest:ap.original_manifest});
 addedResult32=await json(ap.result_path,null,false);
 eq("Exact four-object original32 copy result",addedResult32,ap.expected_result);
 const old={};for(const [name,r]of Object.entries(ap.authorities))old[name]=await json(r.path,r.pin);
 const adoption=old.adoption,custody=old.custody,inventory=old.inventory,b=old.batch,k=old.cache;
 ok("Original32 exact four-admission authority",adoption?.schema==="P196_GUARD32_ROOT_ORIGINAL_PARTITION_ADOPTION_V1"&&adoption?.status==="VERIFIED_ORIGINAL_PARTITION_FOUR_SOURCE_AND_TYPE_ADMISSIONS"&&adoption?.comparisons===2106&&adoption?.findings?.length===0&&adoption?.original_provider_count===50&&adoption?.provider_count_after_admission===54&&adoption?.source_and_type_admissions?.length===4&&adoption?.rejected_sources?.length===2&&adoption?.consumed?.length===6&&adoption?.uninvoked?.length===11&&adoption?.provider_recompilations===0&&adoption?.new_external_archive_acquisitions===0&&adoption?.new_original_object_bytes===2132680);
 eq("Original32 adoption custody",adoption?.custody,ap.authorities.custody.pin);
 eq("Original32 adoption inventory",adoption?.inventory,ap.authorities.inventory.pin);
 eq("Original32 adopted observer result",adoption?.observer_result,ap.observation);
 eq("Original32 adopted observer peer",adoption?.observer_peer,ap.observer_peer);
 eq("Original32 exact consumed partition",adoption?.consumed,ap.original_partition.consumed);
 eq("Original32 exact uninvoked identities",adoption?.uninvoked?.map(x=>x.source),ap.original_partition.uninvoked_sources);
 ok("Original32 complete once-acquired custody",custody?.schema==="P196_GUARD32_ROOT_ORIGINAL_CUSTODY_V1"&&custody?.status==="COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION"&&custody?.root_authenticated_original_custody===true&&custody?.complete_output_inventory===true&&custody?.run_id===adoption?.origin?.run_id&&custody?.run_id===b?.run_id&&custody?.job_id===adoption?.origin?.job_id&&custody?.activation_commit===adoption?.origin?.activation_commit&&custody?.activation_commit===b?.head&&custody?.attempt===1&&adoption?.origin?.attempt===1&&b?.attempt===1);
 for(const name of ["inventory","batch","cache"])eq("Original32 custody "+name,custody?.[name],ap.authorities[name].pin);
 eq("Original32 original manifest",custody?.manifest,ap.original_manifest);
 zero("Original32 custody no original reacquisition",custody?.execution_facts||{},["original_endpoint_reacquisitions","original_run_reexecutions","artifact_archive_downloads","restored_provider_compiler_invocations"]);
 eq("Original32 complete inventory counts",inventory?.counts,{files:315,chunks:698,raw_bytes:16239878,binary_files:20});
 ok("Original32 complete unique member inventory",Array.isArray(inventory?.published_unique_blobs)&&inventory.published_unique_blobs.length===279&&inventory?.files?.length===315);
 ok("Original32 batch/cache schemas",b?.schema==="P196_ORIGINAL_GUARD32_COMPLETE_BATCH_V1"&&k?.schema==="P196_ORIGINAL_GUARD32_FRESH_CACHE_V1");
 eq("Original32 whole prior50 rows",b?.restored_original_cache,restored);
 eq("Original32 cached prior50 rows",k?.restored_rows,restored);
 eq("Original32 batch manifest",b?.manifest,ap.original_manifest);
 eq("Original32 exact entered indices",b?.results?.map(x=>x.index),[0,1,2,3,4,15]);
 eq("Original32 exact entered outcomes",b?.results?.map(x=>x.status),["PASS","PASS","PASS","REJECTED","REJECTED","PASS"]);
 eq("Original32 exact uninvoked indices",b?.uninvoked?.map(x=>x.index),[5,6,7,8,9,10,11,12,13,14,16]);
 eq("Original32 uninvoked sources",b?.uninvoked?.map(x=>x.source),ap.original_partition.uninvoked_sources);
 ok("Original32 measured invocation counts retained",b?.source_compiler_invocations===6&&b?.new_guard_source_compiler_invocations===6&&b?.imported_type_audit_compiler_invocations===4&&b?.restored_provider_compiler_invocations===0&&b?.dependency_cache_compiler_invocations===0);
 for(const [name,record]of [["batch",b],["cache",k]])zero("Original32 "+name+" zero prior replay",record||{},["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes"]);
 eq("Original32 no legacy rebuild rows",k?.rows,[]);
 eq("Original32 exact four fresh original objects",k?.verified_new_guard_objects,ap.providers.map((p,j)=>({module:p.module,fresh:{source:p.source,object:p.object,index:p.original_index,origin:"ORIGINAL_GUARD32_SOURCE_BUILD"}})));
 eq("Original32 preserved runtime",old.runtime,{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0});
 const originalMembers=new Map((inventory?.files||[]).map(r=>[r.path,r.pin]));
 ok("Original32 unique original paths",originalMembers.size===315);
 for(const [path,name]of [["control_evidence/BATCH_RECEIPT.json","batch"],["control_evidence/FRESH_CACHE_MANIFEST.json","cache"],["control_evidence/RUNTIME.json","runtime"]])eq("Original32 control member "+path,originalMembers.get(path),ap.authorities[name].pin);
 for(const name of ["guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","guard29_consumption_snapshot","guard30_consumption_snapshot","guard31_consumption_snapshot","saved_affine_snapshot"]){
  eq("Original32 batch unchanged "+name,b?.[name],P[name]);eq("Original32 cache unchanged "+name,k?.[name],P[name]);
 }
 const sharedOK=findings.length===additionalBefore,retained=[];
 for(let j=0;j<ap.providers.length;j++){
  const p=ap.providers[j],prior=findings.length,expected=ap.expected_records[j],r=await json(ap.restore_receipt_paths[j],null,false);
  eq("Exact original32 copied record "+p.module,r,expected);
  const object=await bytes(p.retained_path,p.object),source=await bytes(ap.source_paths[j],p.source),driver=await bytes(ap.driver_paths[j],p.driver);
  const ev={};for(const [name,entry]of Object.entries(ap.evidence[j]))ev[name]=await bytes(entry.path,entry.pin);
  let consumed0=null,started0=null,source0=null,qualified0=null,type0=null,entry0=null;
  try{
   if(ev.consumed)consumed0=JSON.parse(decodeUtf8Strict(ev.consumed));
   if(ev.started)started0=JSON.parse(decodeUtf8Strict(ev.started));
   if(ev.source_receipt)source0=JSON.parse(decodeUtf8Strict(ev.source_receipt));
   if(ev.qualified_receipt)qualified0=JSON.parse(decodeUtf8Strict(ev.qualified_receipt));
   if(ev.type_receipt)type0=JSON.parse(decodeUtf8Strict(ev.type_receipt));
   if(ev.type_entry)entry0=JSON.parse(decodeUtf8Strict(ev.type_entry));
  }catch(e){ok("Original32 preserved receipt JSON "+p.module,false);}
  const admitted=adoption?.source_and_type_admissions?.[j];
  if(admitted)eq("Original32 complete qualification digest "+p.module,textPin(canonical(admitted)+"\n"),p.qualification.whole_row_digest);else ok("Original32 full qualification row "+p.module,false);
  for(const key of ["module","source","object","driver"])eq("Original32 admitted "+key+" "+p.module,admitted?.[key],p[key]);
  eq("Original32 qualified receipt "+p.module,qualified0,b?.results?.find(x=>x.index===p.original_index));
  eq("Original32 qualified source receipt "+p.module,qualified0?.original,source0);
  eq("Original32 qualified full-type receipt "+p.module,qualified0?.imported_type_audit,type0);
  eq("Original32 imported receipt result "+p.module,type0,b?.imported_type_audit_results?.[j]);
  eq("Original32 consumed whole target "+p.module,consumed0?.target,ap.original_targets[j]);
  ok("Original32 one source entry "+p.module,consumed0?.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed0?.reentry_allowed===false&&consumed0?.unknown_outcome_requires_preservation===true&&started0?.module===p.module&&equal(started0?.source,p.source)&&started0?.new_guard_source_compiler_invocations===1&&started0?.dependency_cache_compiler_invocations===0&&started0?.pid>0);
  ok("Original32 whole source/type PASS "+p.module,qualified0?.status==="PASS"&&qualified0?.usable_fresh_object===true&&source0?.schema==="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1"&&source0?.status==="PASS"&&source0?.exit_code===0&&source0?.adoptable_object===true&&source0?.original_invocations===1&&source0?.new_guard_source_compiler_invocations===1&&source0?.dependency_cache_compiler_invocations===0&&source0?.historical_object_reused===false&&type0?.schema==="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1"&&type0?.status==="PASS"&&type0?.exit_code===0&&type0?.public_type_count===p.public_type_count&&type0?.structure_field_count===0&&type0?.accepted_provider_source_invocations===0&&type0?.original_subject_proof_recompilations===0);
  eq("Original32 exact source identity "+p.module,source0?.source,p.source);eq("Original32 exact object identity "+p.module,source0?.candidate_object,p.object);eq("Original32 exact type driver "+p.module,type0?.source,p.driver);
  eq("Original32 source limits "+p.module,source0?.limits,P.limits);eq("Original32 type limits "+p.module,type0?.limits,P.limits);
  ok("Original32 exact type entry "+p.module,entry0?.schema==="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1"&&equal(entry0?.source,p.driver)&&equal(entry0?.command,type0?.command)&&equal(entry0?.limits,P.limits)&&entry0?.automatic_retry_allowed===false);
  eq("Original32 source audit-name scope "+p.module,admitted?.ordered_source_audits,p.ordered_audits);eq("Original32 type audit-name scope "+p.module,admitted?.ordered_type_audits,p.ordered_audits);
  ok("Original32 unchanged qualification and no new credit "+p.module,p.index===50+j&&p.original_index===[0,1,2,15][j]&&admitted?.index===p.original_index&&admitted?.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"&&admitted?.public_types===p.public_type_count&&p.public_type_count===[15,6,7,1][j]&&p.ordered_audits.length===[11,5,4,1][j]&&p.qualification.new_public_type_credit===0&&p.archive_acquisitions===0);
  eq("Original32 admitted evidence locators "+p.module,admitted?.evidence,p.evidence);eq("Original32 original object member "+p.module,admitted?.object_member,p.original_object_member);
  for(const original of p.original_members)eq("Original32 original member "+original.path,originalMembers.get(original.path),original.pin);
  for(const [label,receipt]of [["source",source0],["type",type0]])for(const name of ["stdout","stderr"]){
   const raw=ev[label+"_"+name];if(raw){const q=bytesPin(raw),want=receipt?.[name];ok("Original32 receipt stream "+p.module+" "+label+" "+name,want&&q.bytes===want.bytes&&q.sha256===want.sha256&&(want.git_blob===undefined||q.git_blob===want.git_blob));}
  }
  for(const [label,receipt]of [["source",source0],["type",type0]])if(ev[label+"_stdout"]&&ev[label+"_stderr"]){const out=ev[label+"_stdout"],err=ev[label+"_stderr"],both=new Uint8Array(out.length+err.length);both.set(out);both.set(err,out.length);eq("Original32 clean ordered "+label+" audits "+p.module,receipt?.printed_axioms,audits(both,p.ordered_audits,"Preserved original32 "+label+" "+p.module));}
  ok("Original32 copied module dependency order "+p.module,!ready.has(p.module)&&p.imports.every(n=>ready.has(n)||P.official_sdk_modules.includes(n)));
  ok("Original32 objects never use omission witnesses "+p.module,!priorWitnesses.has(p.retained_path)&&!expectedPrior.some(x=>x.path===p.retained_path));
  retained.push({path:p.retained_path,pin:p.object,retained:true,fully_emitted:true});
  if(r)restored.push(r);
  if(sharedOK&&object!==null&&source!==null&&driver!==null&&findings.length===prior)ready.add(p.module);
 }
 eq("The four original32 objects fully retained and emitted",cloudInventory.adopted_guard32_saved_objects,{objects:retained,copy_result:verified.get(ap.result_path),complete:true});
 ok("Exactly54 prior providers after four original32 copies",restored.length===54&&ready.size===54);
 notes.push("The four additional original32 objects, their source and complete type-driver texts, exact original receipts and streams are read in full. They retain29 original full types and21 audits without new proof credit. Original source indices0,1,2,15 remain distinct from four-row admission/type order, and none uses the original38 payload-omission shortcut.");
 }


 let addedResult34=null;
 {
 const ap=P.adopted_guard34,additionalBefore=findings.length;
 const descriptor=await json(ap.descriptor_path,ap.descriptor);
 eq("Exact original34 added-provider descriptor",descriptor?.providers,ap.providers);
 eq("Exact original34 target and partition authority",descriptor&&{targets:descriptor.original_targets,partition:descriptor.original_partition,manifest:descriptor.original_manifest},{targets:ap.original_targets,partition:ap.original_partition,manifest:ap.original_manifest});
 addedResult34=await json(ap.result_path,null,false);
 eq("Exact four-object original34 copy result",addedResult34,ap.expected_result);
 const old={};for(const [name,r]of Object.entries(ap.authorities))old[name]=await json(r.path,r.pin);
 const adoption=old.adoption,custody=old.custody,inventory=old.inventory,b=old.batch,k=old.cache;
 ok("Original34 exact four-admission authority",adoption?.schema==="P196_GUARD34_ROOT_ORIGINAL_PARTITION_ADOPTION_V1"&&adoption?.status==="VERIFIED_ORIGINAL_PARTITION_FOUR_SOURCE_AND_TYPE_ADMISSIONS"&&adoption?.comparisons===2614&&adoption?.findings?.length===0&&adoption?.original_provider_count===54&&adoption?.provider_count_after_admission===58&&adoption?.source_and_type_admissions?.length===4&&adoption?.rejected_sources?.length===1&&adoption?.consumed?.length===5&&adoption?.uninvoked?.length===14&&adoption?.provider_recompilations===0&&adoption?.new_external_archive_acquisitions===0&&adoption?.new_original_object_bytes===1188328);
 eq("Original34 adoption custody",adoption?.custody,ap.authorities.custody.pin);
 eq("Original34 adoption inventory",adoption?.inventory,ap.authorities.inventory.pin);
 eq("Original34 adopted observer result",adoption?.observer_result,ap.observation);
 eq("Original34 adopted observer peer",adoption?.observer_peer,ap.observer_peer);
 eq("Original34 exact consumed partition",adoption?.consumed,ap.original_partition.consumed);
 eq("Original34 exact uninvoked identities",adoption?.uninvoked?.map(x=>x.source),ap.original_partition.uninvoked_sources);
 ok("Original34 complete once-acquired custody",custody?.schema==="P196_GUARD34_ROOT_ORIGINAL_CUSTODY_V1"&&custody?.status==="COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION"&&custody?.root_authenticated_original_custody===true&&custody?.complete_output_inventory===true&&custody?.run_id===adoption?.origin?.run_id&&custody?.run_id===b?.run_id&&custody?.job_id===adoption?.origin?.job_id&&custody?.activation_commit===adoption?.origin?.activation_commit&&custody?.activation_commit===b?.head&&custody?.attempt===1&&adoption?.origin?.attempt===1&&b?.attempt===1);
 for(const name of ["inventory","batch","cache"])eq("Original34 custody "+name,custody?.[name],ap.authorities[name].pin);
 eq("Original34 original manifest",custody?.manifest,ap.original_manifest);
 zero("Original34 custody no original reacquisition",custody?.execution_facts||{},["original_endpoint_reacquisitions","original_run_reexecutions","artifact_archive_downloads","restored_provider_compiler_invocations"]);
 eq("Original34 complete inventory counts",inventory?.counts,{files:375,chunks:824,raw_bytes:18966501,binary_files:24});
 ok("Original34 complete unique member inventory",Array.isArray(inventory?.published_unique_blobs)&&inventory.published_unique_blobs.length===328&&inventory?.files?.length===375);
 ok("Original34 batch/cache schemas",b?.schema==="P196_ORIGINAL_GUARD34_COMPLETE_BATCH_V1"&&k?.schema==="P196_ORIGINAL_GUARD34_FRESH_CACHE_V1");
 eq("Original34 whole prior54 rows",b?.restored_original_cache,restored);
 eq("Original34 cached prior54 rows",k?.restored_rows,restored);
 eq("Original34 batch manifest",b?.manifest,ap.original_manifest);
 eq("Original34 exact entered indices",b?.results?.map(x=>x.index),[0,1,2,15,16]);
 eq("Original34 exact entered outcomes",b?.results?.map(x=>x.status),["PASS","PASS","REJECTED","PASS","PASS"]);
 eq("Original34 exact uninvoked indices",b?.uninvoked?.map(x=>x.index),[3,4,5,6,7,8,9,10,11,12,13,14,17,18]);
 eq("Original34 uninvoked sources",b?.uninvoked?.map(x=>x.source),ap.original_partition.uninvoked_sources);
 ok("Original34 measured invocation counts retained",b?.source_compiler_invocations===5&&b?.new_guard_source_compiler_invocations===5&&b?.imported_type_audit_compiler_invocations===4&&b?.restored_provider_compiler_invocations===0&&b?.dependency_cache_compiler_invocations===0);
 for(const [name,record]of [["batch",b],["cache",k]])zero("Original34 "+name+" zero prior replay",record||{},["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes"]);
 eq("Original34 no legacy rebuild rows",k?.rows,[]);
 eq("Original34 exact four fresh original objects",k?.verified_new_guard_objects,ap.providers.map((p,j)=>({module:p.module,fresh:{source:p.source,object:p.object,index:p.original_index,origin:"ORIGINAL_GUARD34_SOURCE_BUILD"}})));
 eq("Original34 preserved runtime",old.runtime,{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0});
 const originalMembers=new Map((inventory?.files||[]).map(r=>[r.path,r.pin]));
 ok("Original34 unique original paths",originalMembers.size===375);
 for(const [path,name]of [["control_evidence/BATCH_RECEIPT.json","batch"],["control_evidence/FRESH_CACHE_MANIFEST.json","cache"],["control_evidence/RUNTIME.json","runtime"]])eq("Original34 control member "+path,originalMembers.get(path),ap.authorities[name].pin);
 for(const name of ["guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","guard29_consumption_snapshot","guard30_consumption_snapshot","guard31_consumption_snapshot","guard32_consumption_snapshot","guard33_consumption_snapshot","saved_affine_snapshot"]){
  eq("Original34 batch unchanged "+name,b?.[name],P[name]);eq("Original34 cache unchanged "+name,k?.[name],P[name]);
 }
 const sharedOK=findings.length===additionalBefore,retained=[];
 for(let j=0;j<ap.providers.length;j++){
  const p=ap.providers[j],prior=findings.length,expected=ap.expected_records[j],r=await json(ap.restore_receipt_paths[j],null,false);
  eq("Exact original34 copied record "+p.module,r,expected);
  const object=await bytes(p.retained_path,p.object),source=await bytes(ap.source_paths[j],p.source),driver=await bytes(ap.driver_paths[j],p.driver);
  const ev={};for(const [name,entry]of Object.entries(ap.evidence[j]))ev[name]=await bytes(entry.path,entry.pin);
  let consumed0=null,started0=null,source0=null,qualified0=null,type0=null,entry0=null;
  try{
   if(ev.consumed)consumed0=JSON.parse(decodeUtf8Strict(ev.consumed));
   if(ev.started)started0=JSON.parse(decodeUtf8Strict(ev.started));
   if(ev.source_receipt)source0=JSON.parse(decodeUtf8Strict(ev.source_receipt));
   if(ev.qualified_receipt)qualified0=JSON.parse(decodeUtf8Strict(ev.qualified_receipt));
   if(ev.type_receipt)type0=JSON.parse(decodeUtf8Strict(ev.type_receipt));
   if(ev.type_entry)entry0=JSON.parse(decodeUtf8Strict(ev.type_entry));
  }catch(e){ok("Original34 preserved receipt JSON "+p.module,false);}
  const admitted=adoption?.source_and_type_admissions?.[j];
  if(admitted)eq("Original34 complete qualification digest "+p.module,textPin(canonical(admitted)+"\n"),p.qualification.whole_row_digest);else ok("Original34 full qualification row "+p.module,false);
  for(const key of ["module","source","object","driver"])eq("Original34 admitted "+key+" "+p.module,admitted?.[key],p[key]);
  eq("Original34 qualified receipt "+p.module,qualified0,b?.results?.find(x=>x.index===p.original_index));
  eq("Original34 qualified source receipt "+p.module,qualified0?.original,source0);
  eq("Original34 qualified full-type receipt "+p.module,qualified0?.imported_type_audit,type0);
  eq("Original34 imported receipt result "+p.module,type0,b?.imported_type_audit_results?.[j]);
  eq("Original34 consumed whole target "+p.module,consumed0?.target,ap.original_targets[j]);
  ok("Original34 one source entry "+p.module,consumed0?.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed0?.reentry_allowed===false&&consumed0?.unknown_outcome_requires_preservation===true&&started0?.module===p.module&&equal(started0?.source,p.source)&&started0?.new_guard_source_compiler_invocations===1&&started0?.dependency_cache_compiler_invocations===0&&started0?.pid>0);
  ok("Original34 whole source/type PASS "+p.module,qualified0?.status==="PASS"&&qualified0?.usable_fresh_object===true&&source0?.schema==="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1"&&source0?.status==="PASS"&&source0?.exit_code===0&&source0?.adoptable_object===true&&source0?.original_invocations===1&&source0?.new_guard_source_compiler_invocations===1&&source0?.dependency_cache_compiler_invocations===0&&source0?.historical_object_reused===false&&type0?.schema==="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1"&&type0?.status==="PASS"&&type0?.exit_code===0&&type0?.public_type_count===p.public_type_count&&type0?.structure_field_count===0&&type0?.accepted_provider_source_invocations===0&&type0?.original_subject_proof_recompilations===0);
  eq("Original34 exact source identity "+p.module,source0?.source,p.source);eq("Original34 exact object identity "+p.module,source0?.candidate_object,p.object);eq("Original34 exact type driver "+p.module,type0?.source,p.driver);
  eq("Original34 source limits "+p.module,source0?.limits,P.limits);eq("Original34 type limits "+p.module,type0?.limits,P.limits);
  ok("Original34 exact type entry "+p.module,entry0?.schema==="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1"&&equal(entry0?.source,p.driver)&&equal(entry0?.command,type0?.command)&&equal(entry0?.limits,P.limits)&&entry0?.automatic_retry_allowed===false);
  eq("Original34 source audit-name scope "+p.module,admitted?.ordered_source_audits,p.ordered_audits);eq("Original34 type audit-name scope "+p.module,admitted?.ordered_type_audits,p.ordered_audits);
  ok("Original34 unchanged qualification and no new credit "+p.module,p.index===54+j&&p.original_index===[0,1,15,16][j]&&admitted?.index===p.original_index&&admitted?.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"&&admitted?.public_types===p.public_type_count&&p.public_type_count===[2,6,3,1][j]&&p.ordered_audits.length===[2,6,2,1][j]&&p.qualification.new_public_type_credit===0&&p.archive_acquisitions===0);
  eq("Original34 admitted evidence locators "+p.module,admitted?.evidence,p.evidence);eq("Original34 original object member "+p.module,admitted?.object_member,p.original_object_member);
  for(const original of p.original_members)eq("Original34 original member "+original.path,originalMembers.get(original.path),original.pin);
  for(const [label,receipt]of [["source",source0],["type",type0]])for(const name of ["stdout","stderr"]){
   const raw=ev[label+"_"+name];if(raw){const q=bytesPin(raw),want=receipt?.[name];ok("Original34 receipt stream "+p.module+" "+label+" "+name,want&&q.bytes===want.bytes&&q.sha256===want.sha256&&(want.git_blob===undefined||q.git_blob===want.git_blob));}
  }
  for(const [label,receipt]of [["source",source0],["type",type0]])if(ev[label+"_stdout"]&&ev[label+"_stderr"]){const out=ev[label+"_stdout"],err=ev[label+"_stderr"],both=new Uint8Array(out.length+err.length);both.set(out);both.set(err,out.length);eq("Original34 clean ordered "+label+" audits "+p.module,receipt?.printed_axioms,audits(both,p.ordered_audits,"Preserved original34 "+label+" "+p.module));}
  ok("Original34 copied module dependency order "+p.module,!ready.has(p.module)&&p.imports.every(n=>ready.has(n)||P.official_sdk_modules.includes(n)));
  ok("Original34 objects never use omission witnesses "+p.module,!priorWitnesses.has(p.retained_path)&&!expectedPrior.some(x=>x.path===p.retained_path));
  retained.push({path:p.retained_path,pin:p.object,retained:true,fully_emitted:true});
  if(r)restored.push(r);
  if(sharedOK&&object!==null&&source!==null&&driver!==null&&findings.length===prior)ready.add(p.module);
 }
 eq("The four original34 objects fully retained and emitted",cloudInventory.adopted_guard34_saved_objects,{objects:retained,copy_result:verified.get(ap.result_path),complete:true});
 ok("Exactly58 prior providers after four original34 copies",restored.length===58&&ready.size===58);
 notes.push("The four additional original34 objects, their source and complete type-driver texts, exact original receipts and streams are read in full. They retain12 original full types and11 audits without new proof credit. Original source indices0,1,15,16 remain distinct from four-row admission/type order, and none uses the original38 payload-omission shortcut.");
 }


 let addedResult36=null;
 {
 const ap=P.adopted_guard36,additionalBefore=findings.length;
 const descriptor=await json(ap.descriptor_path,ap.descriptor);
 eq("Exact original36 added-provider descriptor",descriptor?.providers,ap.providers);
 ok("Original36 descriptor closed-adoption binding",descriptor?.adoption_bound===true);
 eq("Original36 exact all-eight authority snapshot",descriptor?.authorities,P.guard36_consumption_snapshot);
 eq("Original36 historical35 remains separate",descriptor?.historical35_pre_entry_snapshot,P.guard35_pre_entry_snapshot);
 eq("Exact original36 target and partition authority",descriptor&&{targets:descriptor.original_targets,partition:descriptor.original_partition,manifest:descriptor.original_manifest},{targets:ap.original_targets,partition:ap.original_partition,manifest:ap.original_manifest});
 addedResult36=await json(ap.result_path,null,false);
 eq("Exact one-object original36 copy result",addedResult36,ap.expected_result);
 const old={};for(const [name,r]of Object.entries(ap.authorities))old[name]=await json(r.path,r.pin);
 const adoption=old.adoption,custody=old.custody,inventory=old.inventory,b=old.batch,k=old.cache;
 ok("Original36 exact one-admission authority",adoption?.schema==="P196_GUARD36_ROOT_ORIGINAL_PARTITION_ADOPTION_V1"&&adoption?.status==="VERIFIED_ORIGINAL_PARTITION_ONE_SOURCE_AND_TYPE_ADMISSION"&&adoption?.comparisons===2957&&adoption?.findings?.length===0&&adoption?.original_provider_count===58&&adoption?.provider_count_after_admission===59&&adoption?.source_and_type_admissions?.length===1&&adoption?.rejected_sources?.length===1&&adoption?.consumed?.length===2&&adoption?.uninvoked?.length===17&&adoption?.provider_recompilations===0&&adoption?.new_external_archive_acquisitions===0&&adoption?.new_original_object_bytes===278872);
 eq("Original36 adoption custody",adoption?.custody,ap.authorities.custody.pin);
 eq("Original36 adoption inventory",adoption?.inventory,ap.authorities.inventory.pin);
 eq("Original36 adopted observer result",adoption?.observer_result,ap.observation);
 eq("Original36 adopted observer peer",adoption?.observer_peer,ap.observer_peer);
 eq("Original36 exact consumed partition",adoption?.consumed,ap.original_partition.consumed);
 eq("Original36 exact uninvoked identities",adoption?.uninvoked?.map(x=>x.source),ap.original_partition.uninvoked_sources);
 ok("Original36 complete once-acquired custody",custody?.schema==="P196_ROOT_ORIGINAL36_CUSTODY_V1"&&custody?.status==="COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION"&&custody?.root_authenticated_original_custody===true&&custody?.complete_output_inventory===true&&custody?.run_id===adoption?.origin?.run_id&&custody?.run_id===b?.run_id&&custody?.job_id===adoption?.origin?.job_id&&custody?.activation_commit===adoption?.origin?.activation_commit&&custody?.activation_commit===b?.head&&custody?.attempt===1&&adoption?.origin?.attempt===1&&b?.attempt===1);
 for(const name of ["inventory","batch","cache"])eq("Original36 custody "+name,custody?.[name],ap.authorities[name].pin);
 eq("Original36 original manifest",custody?.manifest,ap.original_manifest);
 zero("Original36 custody no original reacquisition",custody?.execution_facts||{},["original_endpoint_reacquisitions","original_run_reexecutions","artifact_archive_downloads","restored_provider_compiler_invocations"]);
 eq("Original36 complete inventory counts",inventory?.counts,{files:402,chunks:889,raw_bytes:21052695,binary_files:22});
 ok("Original36 complete unique member inventory",Array.isArray(inventory?.published_unique_blobs)&&inventory.published_unique_blobs.length===352&&inventory?.files?.length===402);
 ok("Original36 batch/cache schemas",b?.schema==="P196_ORIGINAL_GUARD36_COMPLETE_BATCH_V1"&&k?.schema==="P196_ORIGINAL_GUARD36_FRESH_CACHE_V1");
 eq("Original36 whole prior58 rows",b?.restored_original_cache,restored);
 eq("Original36 cached prior58 rows",k?.restored_rows,restored);
 eq("Original36 batch manifest",b?.manifest,ap.original_manifest);
 eq("Original36 exact entered indices",b?.results?.map(x=>x.index),[0,1]);
 eq("Original36 exact entered outcomes",b?.results?.map(x=>x.status),["PASS","REJECTED"]);
 eq("Original36 exact uninvoked indices",b?.uninvoked?.map(x=>x.index),[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]);
 eq("Original36 uninvoked sources",b?.uninvoked?.map(x=>x.source),ap.original_partition.uninvoked_sources);
 ok("Original36 measured invocation counts retained",b?.source_compiler_invocations===2&&b?.new_guard_source_compiler_invocations===2&&b?.imported_type_audit_compiler_invocations===1&&b?.restored_provider_compiler_invocations===0&&b?.dependency_cache_compiler_invocations===0);
 for(const [name,record]of [["batch",b],["cache",k]])zero("Original36 "+name+" zero prior replay",record||{},["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes"]);
 eq("Original36 no legacy rebuild rows",k?.rows,[]);
 eq("Original36 exact one fresh original object",k?.verified_new_guard_objects,ap.providers.map((p,j)=>({module:p.module,fresh:{source:p.source,object:p.object,index:p.original_index,origin:"ORIGINAL_GUARD36_SOURCE_BUILD"}})));
 eq("Original36 preserved runtime",old.runtime,{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0});
 const originalMembers=new Map((inventory?.files||[]).map(r=>[r.path,r.pin]));
 ok("Original36 unique original paths",originalMembers.size===402);
 for(const [path,name]of [["control_evidence/BATCH_RECEIPT.json","batch"],["control_evidence/FRESH_CACHE_MANIFEST.json","cache"],["control_evidence/RUNTIME.json","runtime"]])eq("Original36 control member "+path,originalMembers.get(path),ap.authorities[name].pin);
 for(const name of ["guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","guard29_consumption_snapshot","guard30_consumption_snapshot","guard31_consumption_snapshot","guard32_consumption_snapshot","guard33_consumption_snapshot","guard34_consumption_snapshot","saved_affine_snapshot"]){
  eq("Original36 batch unchanged "+name,b?.[name],P[name]);eq("Original36 cache unchanged "+name,k?.[name],P[name]);
 }
 const sharedOK=findings.length===additionalBefore,retained=[];
 for(let j=0;j<ap.providers.length;j++){
  const p=ap.providers[j],prior=findings.length,expected=ap.expected_records[j],r=await json(ap.restore_receipt_paths[j],null,false);
  eq("Exact original36 copied record "+p.module,r,expected);
  const object=await bytes(p.retained_path,p.object),source=await bytes(ap.source_paths[j],p.source),driver=await bytes(ap.driver_paths[j],p.driver);
  const ev={};for(const [name,entry]of Object.entries(ap.evidence[j]))ev[name]=await bytes(entry.path,entry.pin);
  let consumed0=null,started0=null,source0=null,qualified0=null,type0=null,entry0=null;
  try{
   if(ev.consumed)consumed0=JSON.parse(decodeUtf8Strict(ev.consumed));
   if(ev.started)started0=JSON.parse(decodeUtf8Strict(ev.started));
   if(ev.source_receipt)source0=JSON.parse(decodeUtf8Strict(ev.source_receipt));
   if(ev.qualified_receipt)qualified0=JSON.parse(decodeUtf8Strict(ev.qualified_receipt));
   if(ev.type_receipt)type0=JSON.parse(decodeUtf8Strict(ev.type_receipt));
   if(ev.type_entry)entry0=JSON.parse(decodeUtf8Strict(ev.type_entry));
  }catch(e){ok("Original36 preserved receipt JSON "+p.module,false);}
  const admitted=adoption?.source_and_type_admissions?.[j];
  if(admitted)eq("Original36 complete qualification digest "+p.module,textPin(canonical(admitted)+"\n"),p.qualification.whole_row_digest);else ok("Original36 full qualification row "+p.module,false);
  for(const key of ["module","source","object","driver"])eq("Original36 admitted "+key+" "+p.module,admitted?.[key],p[key]);
  eq("Original36 qualified receipt "+p.module,qualified0,b?.results?.find(x=>x.index===p.original_index));
  eq("Original36 qualified source receipt "+p.module,qualified0?.original,source0);
  eq("Original36 qualified full-type receipt "+p.module,qualified0?.imported_type_audit,type0);
  eq("Original36 imported receipt result "+p.module,type0,b?.imported_type_audit_results?.[j]);
  eq("Original36 consumed whole target "+p.module,consumed0?.target,ap.original_targets[j]);
  ok("Original36 one source entry "+p.module,consumed0?.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed0?.reentry_allowed===false&&consumed0?.unknown_outcome_requires_preservation===true&&started0?.module===p.module&&equal(started0?.source,p.source)&&started0?.new_guard_source_compiler_invocations===1&&started0?.dependency_cache_compiler_invocations===0&&started0?.pid>0);
  ok("Original36 whole source/type PASS "+p.module,qualified0?.status==="PASS"&&qualified0?.usable_fresh_object===true&&source0?.schema==="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1"&&source0?.status==="PASS"&&source0?.exit_code===0&&source0?.adoptable_object===true&&source0?.original_invocations===1&&source0?.new_guard_source_compiler_invocations===1&&source0?.dependency_cache_compiler_invocations===0&&source0?.historical_object_reused===false&&type0?.schema==="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1"&&type0?.status==="PASS"&&type0?.exit_code===0&&type0?.public_type_count===p.public_type_count&&type0?.structure_field_count===0&&type0?.accepted_provider_source_invocations===0&&type0?.original_subject_proof_recompilations===0);
  eq("Original36 exact source identity "+p.module,source0?.source,p.source);eq("Original36 exact object identity "+p.module,source0?.candidate_object,p.object);eq("Original36 exact type driver "+p.module,type0?.source,p.driver);
  eq("Original36 source limits "+p.module,source0?.limits,P.limits);eq("Original36 type limits "+p.module,type0?.limits,P.limits);
  ok("Original36 exact type entry "+p.module,entry0?.schema==="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1"&&equal(entry0?.source,p.driver)&&equal(entry0?.command,type0?.command)&&equal(entry0?.limits,P.limits)&&entry0?.automatic_retry_allowed===false);
  eq("Original36 source audit-name scope "+p.module,admitted?.ordered_source_audits,p.ordered_audits);eq("Original36 type audit-name scope "+p.module,admitted?.ordered_type_audits,p.ordered_audits);
  ok("Original36 unchanged qualification and no new credit "+p.module,p.index===58+j&&p.original_index===[0][j]&&admitted?.index===p.original_index&&admitted?.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"&&admitted?.public_types===p.public_type_count&&p.public_type_count===[5][j]&&p.ordered_audits.length===[4][j]&&p.qualification.new_public_type_credit===0&&p.archive_acquisitions===0);
  eq("Original36 admitted evidence locators "+p.module,admitted?.evidence,p.evidence);eq("Original36 original object member "+p.module,admitted?.object_member,p.original_object_member);
  for(const original of p.original_members)eq("Original36 original member "+original.path,originalMembers.get(original.path),original.pin);
  for(const [label,receipt]of [["source",source0],["type",type0]])for(const name of ["stdout","stderr"]){
   const raw=ev[label+"_"+name];if(raw){const q=bytesPin(raw),want=receipt?.[name];ok("Original36 receipt stream "+p.module+" "+label+" "+name,want&&q.bytes===want.bytes&&q.sha256===want.sha256&&(want.git_blob===undefined||q.git_blob===want.git_blob));}
  }
  for(const [label,receipt]of [["source",source0],["type",type0]])if(ev[label+"_stdout"]&&ev[label+"_stderr"]){const out=ev[label+"_stdout"],err=ev[label+"_stderr"],both=new Uint8Array(out.length+err.length);both.set(out);both.set(err,out.length);eq("Original36 clean ordered "+label+" audits "+p.module,receipt?.printed_axioms,audits(both,p.ordered_audits,"Preserved original36 "+label+" "+p.module));}
  ok("Original36 copied module dependency order "+p.module,!ready.has(p.module)&&p.imports.every(n=>ready.has(n)||P.official_sdk_modules.includes(n)));
  ok("Original36 objects never use omission witnesses "+p.module,!priorWitnesses.has(p.retained_path)&&!expectedPrior.some(x=>x.path===p.retained_path));
  retained.push({path:p.retained_path,pin:p.object,retained:true,fully_emitted:true});
  if(r)restored.push(r);
  if(sharedOK&&object!==null&&source!==null&&driver!==null&&findings.length===prior)ready.add(p.module);
 }
 eq("The original36 object fully retained and emitted",cloudInventory.adopted_guard36_saved_objects,{objects:retained,copy_result:verified.get(ap.result_path),complete:true});
 ok("Exactly59 prior providers after one original36 copy",restored.length===59&&ready.size===59);
 notes.push("The additional original36 object, its source and complete type-driver text, exact original receipts and streams are read in full. It retains5 original full types and4 audits without new proof credit. Original source index0 remains distinct from restoration index58; the object and evidence never use the original38 payload-omission shortcut.");
 }


 let addedResult37=null;
 {
 const ap=P.adopted_guard37,additionalBefore=findings.length;
 const descriptor=await json(ap.descriptor_path,ap.descriptor);
 eq("Exact original37 added-provider descriptor",descriptor?.providers,ap.providers);
 ok("Original37 descriptor closed-adoption binding",descriptor?.adoption_bound===true);
 eq("Original37 exact all-eight authority snapshot",descriptor?.authorities,P.guard37_consumption_snapshot);
 eq("Original37 historical35 remains separate",descriptor?.historical35_pre_entry_snapshot,P.guard35_pre_entry_snapshot);
 eq("Exact original37 target and partition authority",descriptor&&{targets:descriptor.original_targets,partition:descriptor.original_partition,manifest:descriptor.original_manifest},{targets:ap.original_targets,partition:ap.original_partition,manifest:ap.original_manifest});
 addedResult37=await json(ap.result_path,null,false);
 eq("Exact eighteen-object original37 copy result",addedResult37,ap.expected_result);
 const old={};for(const [name,r]of Object.entries(ap.authorities))old[name]=await json(r.path,r.pin);
 const adoption=old.adoption,custody=old.custody,inventory=old.inventory,b=old.batch,k=old.cache;
 eq("Original37 whole adopted authority",adoption,descriptor?.expected_original_adoption);
 eq("Original37 whole authenticated archive custody",custody,descriptor?.expected_root_custody);
 ok("Original37 exact eighteen-admission authority",adoption?.schema==="P196_GUARD37_ROOT_ORIGINAL_PARTITION_ADOPTION_V1"&&adoption?.status==="VERIFIED_ORIGINAL_PARTITION_EIGHTEEN_SOURCE_AND_TYPE_ADMISSIONS"&&adoption?.comparisons===4294&&adoption?.findings?.length===0&&adoption?.original_provider_count===59&&adoption?.provider_count_after_admission===77&&adoption?.source_and_type_admissions?.length===18&&adoption?.rejected_sources?.length===0&&adoption?.consumed?.length===18&&adoption?.uninvoked?.length===0&&adoption?.provider_recompilations===0&&adoption?.original_native_archive_acquisitions===0&&adoption?.evidence_recovery_archive_acquisitions===1&&adoption?.new_original_object_bytes===9004424);
 eq("Original37 adoption custody",adoption?.custody,ap.authorities.custody.pin);
 eq("Original37 adoption inventory",adoption?.inventory,ap.authorities.inventory.pin);
 eq("Original37 adopted observer result",adoption?.observer_result,ap.observation);
 eq("Original37 adopted observer peer",adoption?.observer_peer,ap.observer_peer);
 eq("Original37 exact consumed partition",adoption?.consumed,ap.original_partition.consumed);
 eq("Original37 exact uninvoked identities",adoption?.uninvoked?.map(x=>x.source),ap.original_partition.uninvoked_sources);
 ok("Original37 authenticated complete archive custody",custody?.schema==="P196_ROOT_ORIGINAL37_AUTHENTICATED_ARCHIVE_CUSTODY_V1"&&custody?.status==="AUTHENTICATED_COMPLETE_ORIGINAL_BYTES"&&adoption?.origin?.root_authenticated_original_custody===true&&adoption?.origin?.complete_output_inventory===true&&custody?.origin?.run_id===53109759010&&custody?.origin?.run_id===adoption?.origin?.run_id&&custody?.origin?.run_id===b?.run_id&&custody?.origin?.job_id===164460838351&&custody?.origin?.job_id===adoption?.origin?.job_id&&custody?.origin?.activation_commit==="cb37a5aeea25109135c4d9b6c822d32f6242cfde"&&custody?.origin?.activation_commit===adoption?.origin?.activation_commit&&custody?.origin?.activation_commit===b?.head&&custody?.origin?.attempt===1&&adoption?.origin?.attempt===1&&b?.attempt===1);
 eq("Original37 custody inventory",custody?.inventory,ap.authorities.inventory.pin);
 eq("Original37 historical recovered archive identity",custody?.archive,descriptor?.physical_evidence?.archive);
 ok("Original37 one historical evidence recovery and no current replay",custody?.original_log_acquired===false&&custody?.artifact_download_requests===1&&custody?.original_endpoint_reacquisitions===0&&custody?.original_run_reexecutions===0&&custody?.source_provider_type_reexecutions===0);
 ok("Original37 complete ZIP-member inventory",inventory?.schema==="P196_ORIGINAL37_COMPLETE_ZIP_MEMBER_INVENTORY_V1"&&inventory?.status==="COMPLETE_EXACT_ORIGINAL_ARTIFACT_MEMBERS_PRESERVED"&&inventory?.file_count===699&&inventory?.total_uncompressed_bytes===55270189&&inventory?.unique_blob_count===572&&inventory?.files?.length===699&&equal(inventory?.omissions,[])&&inventory?.original_decoded_log_acquired===false);
 eq("Original37 exact retained inventory count contract",descriptor?.original_inventory_counts,{files:699,raw_bytes:55270189});
 eq("Original37 original inventory archive",inventory?.archive,custody?.archive);
 ok("Original37 batch/cache schemas",b?.schema==="P196_ORIGINAL_GUARD37_COMPLETE_BATCH_V1"&&k?.schema==="P196_ORIGINAL_GUARD37_FRESH_CACHE_V1");
 eq("Original37 whole prior59 rows",b?.restored_original_cache,restored);
 eq("Original37 cached prior59 rows",k?.restored_rows,restored);
 eq("Original37 batch manifest",b?.manifest,ap.original_manifest);
 eq("Original37 exact entered indices",b?.results?.map(x=>x.index),Array.from({length:18},(_,j)=>j));
 eq("Original37 exact entered outcomes",b?.results?.map(x=>x.status),Array(18).fill("PASS"));
 eq("Original37 exact uninvoked indices",b?.uninvoked?.map(x=>x.index),[]);
 eq("Original37 uninvoked sources",b?.uninvoked?.map(x=>x.source),ap.original_partition.uninvoked_sources);
 ok("Original37 measured invocation counts retained",b?.source_compiler_invocations===18&&b?.new_guard_source_compiler_invocations===18&&b?.imported_type_audit_compiler_invocations===18&&b?.imported_type_audit_results?.length===18&&b?.restored_provider_compiler_invocations===0&&b?.dependency_cache_compiler_invocations===0);
 for(const [name,record]of [["batch",b],["cache",k]])zero("Original37 "+name+" zero prior replay",record||{},["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes"]);
 eq("Original37 no legacy rebuild rows",k?.rows,[]);
 eq("Original37 exact eighteen fresh original objects",k?.verified_new_guard_objects,ap.providers.map((p,j)=>({module:p.module,fresh:{source:p.source,object:p.object,index:p.original_index,origin:"ORIGINAL_GUARD37_SOURCE_BUILD"}})));
 eq("Original37 preserved runtime",old.runtime,{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0});
 const originalMembers=new Map((inventory?.files||[]).map(r=>[r.path,r.pin]));
 ok("Original37 unique original paths",originalMembers.size===699);
 for(const [path,name]of [["control_evidence/BATCH_RECEIPT.json","batch"],["control_evidence/FRESH_CACHE_MANIFEST.json","cache"],["control_evidence/RUNTIME.json","runtime"]])eq("Original37 control member "+path,originalMembers.get(path),ap.authorities[name].pin);
 for(const name of ap.inherited_snapshot_fields){
  eq("Original37 batch unchanged "+name,b?.[name],P[name]);eq("Original37 cache unchanged "+name,k?.[name],P[name]);
 }
 ok("Original37 complete copied scope",ap.providers.length===18&&ap.original_targets.length===18&&ap.providers.reduce((n,p)=>n+p.public_type_count,0)===70&&ap.providers.reduce((n,p)=>n+p.ordered_audits.length,0)===57);
 const sharedOK=findings.length===additionalBefore,retained=[];
 for(let j=0;j<ap.providers.length;j++){
  const p=ap.providers[j],prior=findings.length,expected=ap.expected_records[j],r=await json(ap.restore_receipt_paths[j],null,false);
  eq("Exact original37 copied record "+p.module,r,expected);
  const object=await bytes(p.retained_path,p.object),source=await bytes(ap.source_paths[j],p.source),driver=await bytes(ap.driver_paths[j],p.driver);
  const ev={};for(const [name,entry]of Object.entries(ap.evidence[j]))ev[name]=await bytes(entry.path,entry.pin);
  let consumed0=null,started0=null,source0=null,qualified0=null,type0=null,entry0=null;
  try{
   if(ev.consumed)consumed0=JSON.parse(decodeUtf8Strict(ev.consumed));
   if(ev.started)started0=JSON.parse(decodeUtf8Strict(ev.started));
   if(ev.source_receipt)source0=JSON.parse(decodeUtf8Strict(ev.source_receipt));
   if(ev.qualified_receipt)qualified0=JSON.parse(decodeUtf8Strict(ev.qualified_receipt));
   if(ev.type_receipt)type0=JSON.parse(decodeUtf8Strict(ev.type_receipt));
   if(ev.type_entry)entry0=JSON.parse(decodeUtf8Strict(ev.type_entry));
  }catch(e){ok("Original37 preserved receipt JSON "+p.module,false);}
  const admitted=adoption?.source_and_type_admissions?.[j];
  if(admitted)eq("Original37 complete qualification digest "+p.module,textPin(canonical(admitted)+"\n"),p.qualification.whole_row_digest);else ok("Original37 full qualification row "+p.module,false);
  for(const key of ["module","source","object","driver"])eq("Original37 admitted "+key+" "+p.module,admitted?.[key],p[key]);
  eq("Original37 qualified receipt "+p.module,qualified0,b?.results?.find(x=>x.index===p.original_index));
  eq("Original37 qualified source receipt "+p.module,qualified0?.original,source0);
  eq("Original37 qualified full-type receipt "+p.module,qualified0?.imported_type_audit,type0);
  eq("Original37 imported receipt result "+p.module,type0,b?.imported_type_audit_results?.[j]);
  eq("Original37 consumed whole target "+p.module,consumed0?.target,ap.original_targets[j]);
  ok("Original37 one source entry "+p.module,consumed0?.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed0?.reentry_allowed===false&&consumed0?.unknown_outcome_requires_preservation===true&&started0?.module===p.module&&equal(started0?.source,p.source)&&started0?.new_guard_source_compiler_invocations===1&&started0?.dependency_cache_compiler_invocations===0&&started0?.pid>0);
  ok("Original37 whole source/type PASS "+p.module,qualified0?.status==="PASS"&&qualified0?.usable_fresh_object===true&&source0?.schema==="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1"&&source0?.status==="PASS"&&source0?.exit_code===0&&source0?.adoptable_object===true&&source0?.original_invocations===1&&source0?.new_guard_source_compiler_invocations===1&&source0?.dependency_cache_compiler_invocations===0&&source0?.historical_object_reused===false&&type0?.schema==="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1"&&type0?.status==="PASS"&&type0?.exit_code===0&&type0?.public_type_count===p.public_type_count&&type0?.structure_field_count===0&&type0?.accepted_provider_source_invocations===0&&type0?.original_subject_proof_recompilations===0);
  eq("Original37 exact source identity "+p.module,source0?.source,p.source);eq("Original37 exact object identity "+p.module,source0?.candidate_object,p.object);eq("Original37 exact type driver "+p.module,type0?.source,p.driver);
  eq("Original37 source limits "+p.module,source0?.limits,P.limits);eq("Original37 type limits "+p.module,type0?.limits,P.limits);
  ok("Original37 exact type entry "+p.module,entry0?.schema==="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1"&&equal(entry0?.source,p.driver)&&equal(entry0?.command,type0?.command)&&equal(entry0?.limits,P.limits)&&entry0?.automatic_retry_allowed===false);
  eq("Original37 source audit-name scope "+p.module,admitted?.ordered_source_audits,p.ordered_audits);eq("Original37 type audit-name scope "+p.module,admitted?.ordered_type_audits,p.ordered_audits);
  ok("Original37 unchanged qualification and no new credit "+p.module,p.index===59+j&&p.original_index===j&&admitted?.index===p.original_index&&admitted?.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"&&admitted?.public_types===p.public_type_count&&p.public_type_count===ap.original_targets[j]?.public_type_count&&equal(p.ordered_audits,ap.original_targets[j]?.audits)&&p.qualification.new_public_type_credit===0&&p.archive_acquisitions===0);
  eq("Original37 admitted evidence locators "+p.module,admitted?.evidence,p.evidence);eq("Original37 original object member "+p.module,admitted?.object_member,p.original_object_member);
  for(const original of p.original_members)eq("Original37 original member "+original.path,originalMembers.get(original.path),original.pin);
  for(const [label,receipt]of [["source",source0],["type",type0]])for(const name of ["stdout","stderr"]){
   const raw=ev[label+"_"+name];if(raw){const q=bytesPin(raw),want=receipt?.[name];ok("Original37 receipt stream "+p.module+" "+label+" "+name,want&&q.bytes===want.bytes&&q.sha256===want.sha256&&(want.git_blob===undefined||q.git_blob===want.git_blob));}
  }
  for(const [label,receipt]of [["source",source0],["type",type0]])if(ev[label+"_stdout"]&&ev[label+"_stderr"]){const out=ev[label+"_stdout"],err=ev[label+"_stderr"],both=new Uint8Array(out.length+err.length);both.set(out);both.set(err,out.length);eq("Original37 clean ordered "+label+" audits "+p.module,receipt?.printed_axioms,audits(both,p.ordered_audits,"Preserved original37 "+label+" "+p.module));}
  ok("Original37 copied module dependency order "+p.module,!ready.has(p.module)&&p.imports.every(n=>ready.has(n)||P.official_sdk_modules.includes(n)));
  ok("Original37 objects never use omission witnesses "+p.module,!priorWitnesses.has(p.retained_path)&&!expectedPrior.some(x=>x.path===p.retained_path));
  retained.push({path:p.retained_path,pin:p.object,retained:true,fully_emitted:true});
  if(r)restored.push(r);
  if(sharedOK&&object!==null&&source!==null&&driver!==null&&findings.length===prior)ready.add(p.module);
 }
 eq("The original37 object fully retained and emitted",cloudInventory.adopted_guard37_saved_objects,{objects:retained,copy_result:verified.get(ap.result_path),complete:true});
 ok("Exactly77 prior providers after eighteen original37 copies",restored.length===77&&ready.size===77);
 notes.push("The eighteen additional original37 objects, their source and complete type-driver texts, exact original receipts and streams are read in full. They retain70 original full types and57 audits without new proof credit. Original source indices0..17 map to restoration indices59..76. The authenticated archive custody records one historical evidence recovery; the current copy and observer acquire no archive. None of these objects or evidence uses the original38 payload-omission shortcut.");
 }


 const savedRestored=[...restored];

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
   if(complete)ok("Uninvoked has genuine unavailable import "+t.module,blocked.length>0);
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
  const outRoot=(prefix||"")+"/p196-original-guard38-"+O.run_id;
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
   fresh.push({module:t.module,fresh:{object:sr.candidate_object,source:t.source,index:t.index,origin:"ORIGINAL_GUARD38_SOURCE_BUILD"}});
   candidates.push({index:t.index,module:t.module,source:t.source,object:sr.candidate_object,status:"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS",original_run:{run_id:O.run_id,job_id:O.job_id,head:O.activation_commit,attempt:1},public_types:t.driver.public_type_count,ordered_source_audits:t.ordered_audits,ordered_type_audits:t.driver.audits,driver:t.driver.source,evidence:row.evidence,object_member:{path:t.source_object_path,pin:verified.get(t.source_object_path)},scope:"Fresh source plus exact imported public types; original prior provider scopes preserved",source_peer:t.closed_source_peer});
  }
  rows.push(row);
 }
 if(!complete){
  if(failure)ok("Failure record preserves no-retry scope",failure.schema==="P196_ORIGINAL_GUARD_CONTROLLER_FAILURE_V1"&&failure.automatic_retry_allowed===false&&failure.historical_registry_or_ledger_writes===0);
  notes.push("A controller-failure record or incomplete BATCH/cache prevents automatic adoption. Individually verified candidates are preservation-only pending separate Root qualification. Missing markers do not prove a safe replay or an uninvoked outcome.");
  return done("INCOMPLETE_ORIGINAL_EVIDENCE_PRESERVE_ONLY",false);
 }

 ok("Batch exact origin/control identities",batch.schema==="P196_ORIGINAL_GUARD38_COMPLETE_BATCH_V1"&&batch.task===P.task&&equal(batch.selection,P.selection)&&equal(batch.manifest,P.manifest)&&equal(batch.guard23_snapshot,P.guard23_snapshot)&&equal(batch.guard24_consumption_snapshot,P.guard24_consumption_snapshot)&&equal(batch.prior_descriptor,P.prior_descriptor)&&batch.run_id===O.run_id&&batch.head===O.activation_commit&&batch.attempt===1);
 eq("Batch exact entered results",batch.results,entered);eq("Batch exact uninvoked rows",batch.uninvoked,uninvoked);eq("Batch exact imported receipts",batch.imported_type_audit_results,typeResults);eq("Batch exact77 original rows",batch.restored_original_cache,restored);
 const native=restored.filter(r=>r.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS"),external=restored.filter(r=>r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS");
 eq("Batch external original scopes",batch.root361_restored_original_cache,external);
 ok("Complete one-entry accounting",entered.length+uninvoked.length===10&&batch.new_guard_source_compiler_invocations===entered.length&&batch.source_compiler_invocations===entered.length&&batch.imported_type_audit_compiler_invocations===typeResults.length&&typeResults.length===entered.filter(r=>r.original.status==="PASS").length&&batch.prior_fresh_objects_copied===52&&batch.root361_objects_copied===25&&batch.saved_git_objects_copied===77&&batch.root361_saved_objects_copied===25&&batch.first_carrier_objects_copied===0&&batch.new_external_archive_acquisitions===0);
 zero("Batch zero replay/old acquisition",batch,["restored_provider_compiler_invocations","dependency_cache_compiler_invocations","root361_new_full_public_type_audits","prior_passed_type_audit_reexecutions","quarantined_original_objects_copied","quarantined_original_proof_recompilations","quarantined_imported_type_audit_compiler_invocations","old_original_endpoint_requests","old_archive_downloads","historical_registry_or_ledger_writes"]);
 ok("Batch original authority unchanged",batch.global_prior_qualification_scope_unchanged===true&&batch.automatic_retry_allowed===false&&batch.separate_official_object_checker===false);
 ok("Fresh-cache shape/counts",cache.schema==="P196_ORIGINAL_GUARD38_FRESH_CACHE_V1"&&equal(cache.guard23_snapshot,P.guard23_snapshot)&&equal(cache.guard24_consumption_snapshot,P.guard24_consumption_snapshot)&&equal(cache.prior_descriptor,P.prior_descriptor)&&cache.prior_ready_object_count===77&&cache.copied_dependency_count===77&&cache.native_objects_copied===52&&cache.root361_objects_copied===25&&cache.required_prior_object_bytes===47937200&&cache.saved_git_objects_copied===77&&cache.root361_saved_objects_copied===25&&cache.first_carrier_objects_copied===0&&cache.new_external_archive_acquisitions===0&&cache.global_prior_qualification_scope_unchanged===true);
 eq("Cache exact native originals",cache.native_restored_rows,native);eq("Cache exact external originals",cache.root361_restored_rows,external);eq("Cache exact combined original rows",cache.restored_rows,restored);eq("Cache legacy rebuild rows intentionally empty",cache.rows,[]);eq("Cache exact fresh source/type-qualified objects",cache.verified_new_guard_objects,fresh);
 zero("Cache zero replay/old acquisition",cache,["root361_new_full_public_type_audits","dependency_compiler_invocations","restored_provider_compiler_invocations","prior_passed_type_audit_reexecutions","historical_registry_or_ledger_writes","old_original_endpoint_requests","old_archive_downloads","quarantined_original_objects_copied","quarantined_original_proof_recompilations"]);
 eq("Batch exact saved77 originals",batch.saved_git_restored_original_cache,savedRestored);
 eq("Batch has no first-copy original",batch.first_carrier_import_original_cache,[]);
 eq("Cache exact saved77 originals",cache.saved_git_restored_rows,savedRestored);
 eq("Cache has no first-copy original",cache.first_carrier_import_rows,[]);
 for(const [label,record] of [["Batch",batch],["Cache",cache]]){
   eq(label+" exact latest25 consumption",record.guard25_consumption_snapshot,P.guard25_consumption_snapshot);
   eq(label+" exact additive descriptor",record.adopted_guard25_descriptor,P.adopted_guard25.descriptor);
   eq(label+" actual additive copy result",record.adopted_guard25_restore_result,addedResult);
   eq(label+" exact latest26 consumption",record.guard26_consumption_snapshot,P.guard26_consumption_snapshot);
   eq(label+" exact original26 additive descriptor",record.adopted_guard26_descriptor,P.adopted_guard26.descriptor);
   eq(label+" actual original26 additive copy result",record.adopted_guard26_restore_result,addedResult26);
   eq(label+" exact latest27 consumption",record.guard27_consumption_snapshot,P.guard27_consumption_snapshot);
   eq(label+" exact original27 additive descriptor",record.adopted_guard27_descriptor,P.adopted_guard27.descriptor);
   eq(label+" actual original27 additive copy result",record.adopted_guard27_restore_result,addedResult27);
   eq(label+" exact latest28 consumption",record.guard28_consumption_snapshot,P.guard28_consumption_snapshot);
   eq(label+" exact latest29 zero-admission consumption",record.guard29_consumption_snapshot,P.guard29_consumption_snapshot);
   eq(label+" exact latest30 consumption",record.guard30_consumption_snapshot,P.guard30_consumption_snapshot);
   eq(label+" exact original30 additive descriptor",record.adopted_guard30_descriptor,P.adopted_guard30.descriptor);
   eq(label+" actual original30 two-object copy result",record.adopted_guard30_restore_result,addedResult30);
   eq(label+" exact latest31 consumption",record.guard31_consumption_snapshot,P.guard31_consumption_snapshot);
   eq(label+" exact original31 additive descriptor",record.adopted_guard31_descriptor,P.adopted_guard31.descriptor);
   eq(label+" actual original31 Growth copy result",record.adopted_guard31_restore_result,addedResult31);
   eq(label+" exact latest32 consumption",record.guard32_consumption_snapshot,P.guard32_consumption_snapshot);
   eq(label+" exact original33 zero-admission consumption",record.guard33_consumption_snapshot,P.guard33_consumption_snapshot);
   eq(label+" exact latest34 consumption",record.guard34_consumption_snapshot,P.guard34_consumption_snapshot);
   eq(label+" exact original34 additive descriptor",record.adopted_guard34_descriptor,P.adopted_guard34.descriptor);
   eq(label+" actual original34 four-object copy result",record.adopted_guard34_restore_result,addedResult34);
   eq(label+" exact latest36 consumption",record.guard36_consumption_snapshot,P.guard36_consumption_snapshot);
   eq(label+" exact original36 additive descriptor",record.adopted_guard36_descriptor,P.adopted_guard36.descriptor);
   eq(label+" actual original36 one-object copy result",record.adopted_guard36_restore_result,addedResult36);
   eq(label+" exact latest37 consumption",record.guard37_consumption_snapshot,P.guard37_consumption_snapshot);
   eq(label+" exact original37 additive descriptor",record.adopted_guard37_descriptor,P.adopted_guard37.descriptor);
   eq(label+" actual original37 eighteen-object copy result",record.adopted_guard37_restore_result,addedResult37);
   eq(label+" exact original32 additive descriptor",record.adopted_guard32_descriptor,P.adopted_guard32.descriptor);
   eq(label+" actual original32 four-object copy result",record.adopted_guard32_restore_result,addedResult32);
   eq(label+" exact original28 additive descriptor",record.adopted_guard28_descriptor,P.adopted_guard28.descriptor);
   eq(label+" actual original28 additive copy result",record.adopted_guard28_restore_result,addedResult28);
   eq(label+" exact separately admitted affine snapshot",record.saved_affine_snapshot,P.saved_affine_snapshot);
   eq(label+" exact affine descriptor",record.saved_affine_descriptor,P.saved_affine.descriptor);
   eq(label+" actual affine copy result",record.saved_affine_restore_result,affineResult);
   ok(label+" affine copy accounting and zero new credit",record.separately_restored_affine_objects===5&&record.affine_new_mathematical_or_full_type_credit===0);
   ok(label+" has no current acquisition record",record.copy_only_run_normalize_result===undefined&&record.copy_only_run_normalize_counts===undefined);
   eq(label+" unchanged outside-cone qualification",record.outside_required_cone_qualification,P.global_qualification_policy);
 }
 ok("Complete source batch has runtime receipt",rt!==null);
 return done(findings.length?"EVIDENCE_MISMATCH_NO_ADOPTION":"VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES",true);
}
