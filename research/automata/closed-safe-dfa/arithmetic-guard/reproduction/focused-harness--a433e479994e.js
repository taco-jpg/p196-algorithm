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

async function runAdded36ReaderFixture(fixture){
 const P=fixture.P,restored=JSON.parse(JSON.stringify(fixture.restored)),ready=new Set(restored.map(x=>x.module)),cloudInventory=fixture.cloudInventory,priorWitnesses=new Map(),expectedPrior=[];
 const checks=[],findings=[],notes=[],cat=new Map(Object.entries(fixture.catalog)),verified=new Map(),js=new Map(),limit=67108864;
 function ok(name,pass){const r={name,pass:!!pass};checks.push(r);if(!r.pass)findings.push(r);return r.pass;}
 const eq=(n,a,b)=>ok(n,equal(a,b)),zero=(n,o,ks)=>ok(n,ks.every(k=>o[k]===0)),pin=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 async function readMember(path){if(!Object.prototype.hasOwnProperty.call(fixture.raw,path))throw Error("Synthetic missing "+path);return utf8(fixture.raw[path]);}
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

 return {accepted:findings.length===0&&restored.length===59&&ready.size===59,comparisons:checks.length,findings,restored_count:restored.length,ready_count:ready.size,verified_paths:Array.from(verified.keys()),synthetic_only:true,native_or_actual_observer_invocations:0};
}
