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
async function observeOriginalGuard23(planRaw,input,readMember){
 const pp={"git_blob":"9ba5e5804142ff77d7d1786736c5d74e68279057","bytes":167189,"sha256":"34ebcb70f519a47966770cd4f11b6be10656742889421cac0679d8c2d7403466"};
 if(!equal(textPin(planRaw),pp))throw Error("Immutable expected plan mismatch");
 const P=JSON.parse(planRaw),checks=[],findings=[],notes=[],rows=[],candidates=[],consumed=[],cat=new Map(),verified=new Map(),js=new Map(),O=input&&input.origin;
 const omissionMode=input&&input.custody_mode==="ORIGINAL_LOG_EXPLICIT_PRIOR_CARRIERS_OMITTED",omissionWitnesses=[];
 function ok(name,pass){const r={name,pass:!!pass};checks.push(r);if(!r.pass)findings.push(r);return r.pass;}
 const eq=(n,a,b)=>ok(n,equal(a,b)),zero=(n,o,ks)=>ok(n,ks.every(k=>o[k]===0)),pin=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const valid=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
 const dig=v=>{const p=textPin(canonical(v));return{sha256:p.sha256,bytes:p.bytes};};
 const safe=p=>typeof p==="string"&&p.length&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&!p.split("/").some(x=>!x||x==="."||x==="..");
 const finite=x=>typeof x==="number"&&Number.isFinite(x)&&x>=0;
 function done(status,complete){return{schema:"P196_GUARD23_RESULT_OBSERVER_REPORT_V1",status,custody_mode:omissionMode?"ORIGINAL_LOG_EXPLICIT_PRIOR_CARRIERS_OMITTED":"COMPLETE_ORIGINAL_BYTES",original_decoded_log_acquired:O?.original_decoded_log_acquired??null,omission_witnesses:omissionWitnesses,expected_plan:pp,origin:O||null,comparisons:checks.length,checks,findings,notes,individual_dispositions:rows,consumed_source_identities:consumed,source_and_type_verified_candidates:candidates,adoptable_new_sources:complete&&findings.length===0?candidates:[],complete_batch_and_cache_verified:complete&&findings.length===0,prior_scope:P.prior_scope,observer_actions:{source_provider_controller_or_audit_execution:0,endpoint_requests:0,ref_changes:0,ledger_writes:0},qualification:"Root supplies authenticated original custody. Expected contract values are not evidence. Candidates require actual complete source/type/object evidence; no broader external scope or orbit/cofinality conclusion."};}
 if(!ok("Bound actual Root custody",input&&input.schema==="P196_GUARD23_ORIGINAL_RESULT_INPUT_V1"&&O&&Number.isSafeInteger(O.run_id)&&O.run_id>0&&Number.isSafeInteger(O.job_id)&&O.job_id>0&&/^[0-9a-f]{40}$/.test(O.activation_commit||"")&&/^[0-9a-f]{40}$/.test(O.stage_commit||"")&&O.attempt===1&&O.original_job_completed===true&&valid(O.root_custody_record)&&valid(O.original_inventory)&&O.root_authenticated_original_custody===true&&O.complete_output_inventory===true&&O.original_run_reexecutions===0&&O.original_endpoint_reacquisitions===0&&(!omissionMode||O.original_decoded_log_acquired===true)))return done("UNBOUND_LIVE_EVIDENCE_NO_ADOPTION",false);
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
   cloudInventory.scope==="PRIOR37_PROVIDER_PAYLOADS_ONLY"&&
   cloudInventory.configured===true&&cloudInventory.complete===true&&
   cloudInventory.artifact_retention===true&&cloudInventory.new_source_type_object_payloads_omitted===0&&
    cloudInventory.new_normalize_object_or_archive_payloads_omitted===0&&
   cloudInventory.source_or_provider_or_type_execution===0);
 eq("Exact emitted catalogue inventory linkage",cloudInventory.catalogue,{path:"prior_object_carriers/CARRIER_CATALOG.json",pin:P.prior_carrier_catalog});
 eq("Exact expected37 prior paths",cloudInventory.expected,expectedPrior);
 eq("Exact actual37 retained paths",cloudInventory.retained_and_omitted,expectedPrior);
 eq("No missing prior path in complete result",cloudInventory.missing,[]);
 ok("Actual prior counts and payload bytes",cloudInventory.expected_count===37&&cloudInventory.omitted_count===37&&cloudInventory.omitted_payload_bytes===19888945);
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
   if(ok("Complete original omission markers",Array.isArray(markers)&&markers.length===37)){
     const markerMap=new Map();
     for(const r of markers){
       const expected=r&&priorWitnesses.get(r.path);
       ok("Exact one original omission marker "+String(r?.path),r&&safe(r.path)&&!markerMap.has(r.path)&&expected&&
         equal(r,{path:r.path,pin:expected,artifact_bytes_retained:true,catalogue:P.prior_carrier_catalog,reason:"EXACT_PRIOR_PROVIDER_DUPLICATE"}));
       if(r&&typeof r.path==="string")markerMap.set(r.path,r);
     }
     eq("All37 marker paths equal inventory",Array.from(markerMap.keys()).sort(),expectedPrior.map(r=>r.path).sort());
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
 const catalogue=await priorCatalogue(),subset=await json("RESTORED_GUARD22_SUBSET.json",null,false);
 eq("Exact37 retained carrier catalogue",catalogue,expectedCatalogue);
 eq("Complete37 copy receipt",subset,{schema:"P196_ORIGINAL_GUARD23_EXACT_SUBSET_COPY_RESULT_V1",descriptor:P.prior_descriptor,catalogue:P.prior_carrier_catalog,rows:restored,original_qualification_scope_unchanged:true,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0});
 ok("Exactly37 prior objects copied",ready.size===37&&restored.length===37);
 notes.push(omissionMode?"The actual final retention inventory and exact37 original omission markers witness only predetermined prior payloads; all37 actual restoration records and the whole catalogue are independently byte-read. Foundation compressed/raw identity and36 raw identities remain unchanged. No new provider byte-read, decompression, or audit credit.":"The exact Foundation compressed bytes preserve the prior qualified compressed-to-raw identity relation. This observer makes no new decompression claim. All36 raw carriers are verified one at a time; external named-audit scope is unchanged.");

 // Exact original RunNormalize carrier is never covered by saved37 omissions.
 const copyRoot=P.new_external_carriers.evidence_root,np=P.new_external_carriers,
       p=np.provider,d=np.descriptor_document,donor=p.compile_artifact,
       copyRows=[],copyReadyBefore=ready.size,copyBefore=findings.length;
 const copyResult=await json(copyRoot+"/COPY_ONLY_RUN_NORMALIZE_RESULT.json",null,false),
       copyRequests=await json(copyRoot+"/REQUEST_COUNTS.json",null,false);
 const copyCounts={new_external_archive_acquisition_attempts:1,artifact_metadata_requests:1,
   artifact_redirect_requests:1,bounded_public_download_attempts:1,new_external_archive_acquisitions:1,
   providers_installed:1,source_compiler_invocations:0,provider_compiler_invocations:0,
   imported_type_audit_invocations:0,official_checker_invocations:0,
   existing_guard_1_through_22_endpoint_rereads:0,new_full_public_type_credit:0};
 const artifactIds=[donor.artifact_id];
 ok("Complete original COPY1 result and accounting",copyResult!==null&&copyRequests!==null);
 if(copyRequests)eq("Exact one-carrier request accounting",copyRequests,{
   schema:"P196_GUARD23_RUN_NORMALIZE_REQUESTS_V1",counts:copyCounts,
   started_artifact_ids:artifactIds,metadata_artifact_ids:artifactIds});
 const actualDescriptor=await json(copyRoot+"/DESCRIPTOR.json",np.descriptor,false);
 if(actualDescriptor)eq("Literal COPY1 descriptor contents",actualDescriptor,d);
 else ok("Retained COPY1 descriptor",false);
 const original=await json(copyRoot+"/ORIGINAL_RECEIPT.json",np.original_receipt,false),
       form=await json(copyRoot+"/ORIGINAL_FORMAT_DERIVATION.json",np.format_derivation,false);
 if(original)eq("Whole original Normalize receipt unchanged",dig(original),np.original_receipt_digest);
 else ok("Retained original Normalize receipt",false);
 if(form)eq("Whole original compile-format derivation unchanged",dig(form),np.format_derivation_digest);
 else ok("Retained original compile-format derivation",false);
 const metadata=await json(copyRoot+"/donors/"+donor.donor_id+".json",null,false);
 ok("Actual exact original artifact metadata",metadata&&metadata.id===donor.artifact_id&&
   metadata.expired===false&&metadata.size_in_bytes===donor.outer_archive.bytes&&
   metadata.digest==="sha256:"+donor.outer_archive.sha256&&metadata.name===donor.artifact_name&&
   metadata.workflow_run?.id===donor.run&&metadata.workflow_run?.head_sha===donor.head);
 const outerName="donor-"+donor.donor_id+".zip",innerName=donor.donor_id+".tar.gz",
       outerPath=copyRoot+"/"+outerName,innerPath=copyRoot+"/"+innerName;
 const outerBytes=await stream(outerPath,donor.outer_archive),
       innerBytes=await bytes(innerPath,donor.inner_archive);
 const outerPin=verified.get(outerPath),innerPin=verified.get(innerPath);
 const sp="sources/"+p.module.replaceAll(".","/")+".lean",
       op="objects/"+p.module.replaceAll(".","/")+".olean";
 const sourceBytes=await bytes(copyRoot+"/"+sp,p.source),
       objectBytes=await bytes(copyRoot+"/"+op,p.object);
 ok("Normalize is a fresh distinct copied destination",!ready.has(p.module));
 ok("Normalize exact prior suppliers are ready",p.imports.every(n=>
   P.official_sdk_modules.includes(n)||ready.has(n)));
 const actualMemberPaths=Array.from(cat.keys()).filter(x=>x.startsWith(copyRoot+"/original_members/"))
   .map(x=>x.slice((copyRoot+"/original_members/").length)).sort();
 eq("Exactly five captured original compile members",actualMemberPaths,np.expected_compile_metadata_paths.slice().sort());
 const memberRoot=copyRoot+"/original_members/";
 const originalSource=await bytes(memberRoot+p.source_member,p.source),
       originalObject=await bytes(memberRoot+p.object_member,p.object);
 const captured=await json(memberRoot+p.compile_receipt_member,null,false);
 ok("Bounded captured compile metadata",captured!==null&&
   cat.get(memberRoot+p.compile_receipt_member)?.bytes<=d.max_compile_metadata_bytes);
 const compileOut=await stream(memberRoot+p.compile_stdout_member,d.stage_streams.compile.stdout),
       compileErr=await stream(memberRoot+p.compile_stderr_member,d.stage_streams.compile.stderr);
 const originalStreams={};
 for(const name of ["compile","official_checker","imported_axiom_audit"]){
   const out=await stream(copyRoot+"/original_streams/"+name+".stdout.txt",d.stage_streams[name].stdout),
         err=await stream(copyRoot+"/original_streams/"+name+".stderr.txt",d.stage_streams[name].stderr);
   originalStreams[name]={stdout:out,stderr:err};
 }
 const auditSource=await bytes(copyRoot+"/ORIGINAL_IMPORTED_AUDIT.lean.txt",np.original_audit_source);
 if(auditSource)eq("Literal original imported audit text",decodeUtf8Strict(auditSource),np.original_audit_source_utf8);
 if(original){
   ok("Original six named audits retain their narrower scope",
     original.schema==="FFBA_ROOT361_ORIGINAL_TARGET_V1"&&
     original.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&
     original.verification_status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&
     original.module===p.module&&equal(pin(original.source),p.source)&&
     equal(pin(original.source_after),p.source)&&equal(pin(original.object),p.object)&&
     equal(original.imports,p.imports)&&original.verification_scope==="PUBLIC_THEOREM_AUDITS"&&
     original.expected_public_theorem_audits===6&&original.expected_imported_axiom_reports===6&&
     equal(original.expected_existing_api_type_checks,[])&&equal(original.imported_api_type_checks?.names,[])&&
     original.imported_api_type_checks?.passed===true&&
     equal(original.runtime_integrity_before,p.original_runtime)&&
     equal(original.runtime_integrity_after,p.original_runtime));
   for(const [name,field] of [["compile","inline_axiom_audit"],["imported_axiom_audit","imported_axiom_audit"]]){
     const raw=originalStreams[name].stdout;
     if(raw){
       const parsed=audits(raw,p.exact_ordered_audit_names,"original Normalize "+name);
       const reports=parsed&&parsed.map(x=>({name:x.declaration,axioms:x.axioms}));
       eq("Exact six original named reports "+name,reports,p.recorded_audit_reports);
       eq("Original named-audit result "+name,original[field],{
         passed:true,reports:p.recorded_audit_reports,expected:p.exact_ordered_audit_names});
     }
   }
   if(originalStreams.official_checker.stdout)ok("Original checker text retained without replay",
     decodeUtf8Strict(originalStreams.official_checker.stdout).includes("replaying "+p.module));
 }
 if(captured&&original){
   ok("Captured compile status is not a new qualification",
     captured.schema===original.schema&&captured.module===p.module&&
     captured.status==="COMPILE_COLLECTED_AWAITING_CHECKS"&&captured.invocations===1&&
     captured.source_commit===p.original_head&&equal(captured.imports,p.imports));
   eq("Captured stages precede checker/imported audit",Object.keys(captured.stages||{}),["compile"]);
   const stage=captured.stages?.compile||{},old=original.stages?.compile||{};
   eq("Captured exact compile stage keys",Object.keys(stage).sort(),Object.keys(old).concat(["stdout","stderr"]).sort());
   for(const [key,value] of Object.entries(old))eq("Original compile-stage field "+key,stage[key],value);
   if(compileOut)eq("Captured original stdout",stage.stdout,decodeUtf8Strict(compileOut));
   if(compileErr)eq("Captured original stderr",stage.stderr,decodeUtf8Strict(compileErr));
   for(const [key,value] of Object.entries(captured))
     if(!["status","stages","exact_source_utf8"].includes(key))
       eq("Captured field retained in final original receipt "+key,value,original[key]);
   ok("Captured literal original source identity",typeof captured.exact_source_utf8==="string"&&
     equal(textPin(captured.exact_source_utf8),p.source));
   const savedCaptured=await json(copyRoot+"/owned-original-pass/"+p.source.git_blob+"-compile-receipt.json",null,false);
   eq("Independently retained captured compile record",savedCaptured,captured);
 }
 const expectedCopyRow={module:p.module,source:p.source,object:p.object,imports:p.imports,
   kind:"ROOT361_ORIGINAL_NAMED_AUDITS",status:"RESTORED_EXACT_ORIGINAL_THREE_STAGE_PASS",
   original_receipt:np.original_receipt,original_verification_scope:p.verification_scope,
   original_ordered_audits:p.recorded_audit_reports,original_runtime:p.original_runtime,
   retained_source_path:sp,retained_object_path:op,
   exact_original_outer_archive:{path:outerName,pin:outerPin},
   exact_original_inner_archive:{path:innerName,pin:innerPin},
   new_external_archive_acquisitions:1,new_full_public_type_credit:0,
   source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,
   official_checker_invocations:0,existing_guard_1_through_22_endpoint_rereads:0,
   historical_registry_or_ledger_writes:0};
 if(copyResult){
   eq("Exact original COPY1 result",copyResult,{
     schema:"P196_GUARD23_RUN_NORMALIZE_COPY_RESULT_V1",status:"COMPLETE_EXACT_COPY_ONLY",
     copies:[expectedCopyRow],counts:copyCounts,source_and_object_bytes_unchanged:true,
     new_object_and_archives_full_cloud_bytes:true});
   if(Array.isArray(copyResult.copies)&&copyResult.copies.length===1)copyRows.push(copyResult.copies[0]);
 }
 ok("Normalize object, source and both archives are independently byte-read",
   sourceBytes!==null&&objectBytes!==null&&originalSource!==null&&originalObject!==null&&
   outerBytes!==null&&innerBytes!==null&&compileOut!==null&&compileErr!==null);
 if(findings.length===copyBefore)ready.add(p.module);
 ok("Exactly one new original object ready",ready.size===copyReadyBefore+1&&copyRows.length===1);
 notes.push("The Normalize object and both pinned archives are independently byte-read, as are the exact five captured compile members and original qualification streams. The reviewed native COPY1 helper supplies the bounded archive-extraction relation; this observer neither extracts archives nor executes the old source/checker/audit. Six original named audits add zero complete-public-type credit.");
 const savedRestored=[...restored];
 const copyResultLocator={path:copyRoot+"/COPY_ONLY_RUN_NORMALIZE_RESULT.json",
   pin:verified.get(copyRoot+"/COPY_ONLY_RUN_NORMALIZE_RESULT.json")};
 eq("Actual final inventory retains and fully emits Normalize plus both archives",cloudInventory.first_carrier_import,{
   configured:true,complete:true,expected_new_objects:1,
   retained_and_fully_emitted:[{module:p.module,path:copyRoot+"/"+op,pin:p.object}],
   retained_archives:[{path:outerPath,pin:outerPin},{path:innerPath,pin:innerPin}],
   object_count:1,object_bytes:488872,result:copyResultLocator,
   scope:"ORIGINAL_RUN_NORMALIZE_OBJECT_AND_ARCHIVES_FULL_CLOUD_BYTES",archive_acquisitions:1});
 restored.push(...copyRows);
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
  const outRoot=(prefix||"")+"/p196-original-guard23-"+O.run_id;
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
   fresh.push({module:t.module,fresh:{object:sr.candidate_object,source:t.source,index:t.index,origin:"ORIGINAL_GUARD23_SOURCE_BUILD"}});
   candidates.push({index:t.index,module:t.module,source:t.source,object:sr.candidate_object,status:"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS",original_run:{run_id:O.run_id,job_id:O.job_id,head:O.activation_commit,attempt:1},public_types:t.driver.public_type_count,ordered_source_audits:t.ordered_audits,ordered_type_audits:t.driver.audits,driver:t.driver.source,evidence:row.evidence,object_member:{path:t.source_object_path,pin:verified.get(t.source_object_path)},scope:"Fresh source plus exact imported public types; original prior provider scopes preserved",source_peer:t.closed_source_peer});
  }
  rows.push(row);
 }
 if(!complete){
  if(failure)ok("Failure record preserves no-retry scope",failure.schema==="P196_ORIGINAL_GUARD_CONTROLLER_FAILURE_V1"&&failure.automatic_retry_allowed===false&&failure.historical_registry_or_ledger_writes===0);
  notes.push("A controller-failure record or incomplete BATCH/cache prevents automatic adoption. Individually verified candidates are preservation-only pending separate Root qualification. Missing markers do not prove a safe replay or an uninvoked outcome.");
  return done("INCOMPLETE_ORIGINAL_EVIDENCE_PRESERVE_ONLY",false);
 }

 ok("Batch exact origin/control identities",batch.schema==="P196_ORIGINAL_GUARD23_COMPLETE_BATCH_V1"&&batch.task===P.task&&equal(batch.selection,P.selection)&&equal(batch.manifest,P.manifest)&&equal(batch.guard22_snapshot,P.guard22_snapshot)&&equal(batch.prior_descriptor,P.prior_descriptor)&&batch.run_id===O.run_id&&batch.head===O.activation_commit&&batch.attempt===1);
 eq("Batch exact entered results",batch.results,entered);eq("Batch exact uninvoked rows",batch.uninvoked,uninvoked);eq("Batch exact imported receipts",batch.imported_type_audit_results,typeResults);eq("Batch exact38 original rows",batch.restored_original_cache,restored);
 const native=restored.filter(r=>r.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS"),external=restored.filter(r=>r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS");
 eq("Batch external original scopes",batch.root361_restored_original_cache,external);
 ok("Complete one-entry accounting",entered.length+uninvoked.length===7&&batch.new_guard_source_compiler_invocations===entered.length&&batch.source_compiler_invocations===entered.length&&batch.imported_type_audit_compiler_invocations===typeResults.length&&typeResults.length===entered.filter(r=>r.original.status==="PASS").length&&batch.prior_fresh_objects_copied===13&&batch.root361_objects_copied===25&&batch.saved_git_objects_copied===37&&batch.root361_saved_objects_copied===24&&batch.first_carrier_objects_copied===1&&batch.new_external_archive_acquisitions===1);
 zero("Batch zero replay/old acquisition",batch,["restored_provider_compiler_invocations","dependency_cache_compiler_invocations","root361_new_full_public_type_audits","prior_passed_type_audit_reexecutions","quarantined_original_objects_copied","quarantined_original_proof_recompilations","quarantined_imported_type_audit_compiler_invocations","old_original_endpoint_requests","old_archive_downloads","historical_registry_or_ledger_writes"]);
 ok("Batch original authority unchanged",batch.global_prior_qualification_scope_unchanged===true&&batch.automatic_retry_allowed===false&&batch.separate_official_object_checker===false);
 ok("Fresh-cache shape/counts",cache.schema==="P196_ORIGINAL_GUARD23_FRESH_CACHE_V1"&&equal(cache.guard22_snapshot,P.guard22_snapshot)&&equal(cache.prior_descriptor,P.prior_descriptor)&&cache.prior_ready_object_count===38&&cache.copied_dependency_count===38&&cache.native_objects_copied===13&&cache.root361_objects_copied===25&&cache.required_prior_object_bytes===29677440&&cache.saved_git_objects_copied===37&&cache.root361_saved_objects_copied===24&&cache.first_carrier_objects_copied===1&&cache.new_external_archive_acquisitions===1&&cache.global_prior_qualification_scope_unchanged===true);
 eq("Cache exact native originals",cache.native_restored_rows,native);eq("Cache exact external originals",cache.root361_restored_rows,external);eq("Cache exact combined original rows",cache.restored_rows,restored);eq("Cache legacy rebuild rows intentionally empty",cache.rows,[]);eq("Cache exact fresh source/type-qualified objects",cache.verified_new_guard_objects,fresh);
 zero("Cache zero replay/old acquisition",cache,["root361_new_full_public_type_audits","dependency_compiler_invocations","restored_provider_compiler_invocations","prior_passed_type_audit_reexecutions","historical_registry_or_ledger_writes","old_original_endpoint_requests","old_archive_downloads","quarantined_original_objects_copied","quarantined_original_proof_recompilations"]);
 eq("Batch exact saved37 originals",batch.saved_git_restored_original_cache,savedRestored);
 eq("Batch exact one first-copy original",batch.first_carrier_import_original_cache,copyRows);
 eq("Cache exact saved37 originals",cache.saved_git_restored_rows,savedRestored);
 eq("Cache exact one first-copy original",cache.first_carrier_import_rows,copyRows);
 for(const [label,record] of [["Batch",batch],["Cache",cache]]){
   eq(label+" exact direct COPY1 result object",record.copy_only_run_normalize_result,copyResult);
   eq(label+" exact first-copy counters",record.copy_only_run_normalize_counts,copyCounts);
   eq(label+" unchanged outside-cone qualification",record.outside_required_cone_qualification,P.global_qualification_policy);
 }
 ok("Complete source batch has runtime receipt",rt!==null);
 return done(findings.length?"EVIDENCE_MISMATCH_NO_ADOPTION":"VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES",true);
}
