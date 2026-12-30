
function utf8Bytes(s){const out=[];for(const ch of s){let c=ch.codePointAt(0);if(c>=0xD800&&c<=0xDFFF)c=0xFFFD;if(c<128)out.push(c);else if(c<2048)out.push(192|(c>>6),128|(c&63));else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return Uint8Array.from(out);}
function byteLength(s){return utf8Bytes(s).length;}
function padHashBytes(bytes){const n=bytes.length,m=Math.ceil((n+9)/64)*64,b=new Uint8Array(m);b.set(bytes);b[n]=128;const bits=n*8;for(let i=0;i<8;i++)b[m-1-i]=Math.floor(bits/2**(8*i))&255;return b;}
function sha256Bytes(bytes){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],b=padHashBytes(bytes),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));for(let o=0;o<b.length;o+=64){for(let i=0;i<16;i++)w[i]=(b[o+4*i]<<24)|(b[o+4*i+1]<<16)|(b[o+4*i+2]<<8)|b[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(r(x,7)^r(x,18)^(x>>>3))+w[i-7]+(r(y,17)^r(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,j,k]=h;for(let i=0;i<64;i++){const t=(k+(r(f,6)^r(f,11)^r(f,25))+((f&g)^((~f)&j))+K[i]+w[i])>>>0,u=((r(a,2)^r(a,13)^r(a,22))+((a&c)^(a&d)^(c&d)))>>>0;k=j;j=g;g=f;f=(e+t)>>>0;e=d;d=c;c=a;a=(t+u)>>>0;}const v=[a,c,d,e,f,g,j,k];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])>>>0;}return h.map(x=>x.toString(16).padStart(8,"0")).join("");}
function sha1Bytes(bytes){const b=padHashBytes(bytes),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80),rot=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){for(let i=0;i<16;i++)w[i]=(b[o+4*i]<<24)|(b[o+4*i+1]<<16)|(b[o+4*i+2]<<8)|b[o+4*i+3];for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let g,k;if(i<20){g=(c&d)|((~c)&e);k=0x5a827999;}else if(i<40){g=c^d^e;k=0x6ed9eba1;}else if(i<60){g=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{g=c^d^e;k=0xca62c1d6;}const t=(rot(a,5)+g+f+k+w[i])>>>0;f=e;e=d;d=rot(c,30)>>>0;c=a;a=t;}const v=[a,c,d,e,f];for(let i=0;i<5;i++)h[i]=(h[i]+v[i])>>>0;}return h.map(x=>x.toString(16).padStart(8,"0")).join("");}
function sha256Text(s){return sha256Bytes(utf8Bytes(s));}
function gitBlobBytes(b){const head=utf8Bytes("blob "+b.length+"\0"),all=new Uint8Array(head.length+b.length);all.set(head);all.set(b,head.length);return sha1Bytes(all);}

function verifyOriginal57(I) {
 const checks=[],pin=x=>({git_blob:gitBlobBytes(utf8Bytes(x)),bytes:byteLength(x),sha256:sha256Text(x)});
 const canon=x=>JSON.stringify(x&&typeof x==="object"?(Array.isArray(x)?x.map(v=>JSON.parse(canon(v))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(canon(x[k]))]))):x);
 const eq=(a,b)=>canon(a)===canon(b),check=(name,pass)=>checks.push({name,pass:!!pass});
 const clean=f=>({git_blob:f.git_blob,bytes:f.bytes,sha256:f.sha256});
 const pm=new Map(I.publication.published_files.map(f=>[f.path,f])),im=new Map(I.index.files.map(f=>[f.path,f]));
 const rawAt=path=>{const f=pm.get(path);if(!f)throw Error("missing published "+path);const raw=I.raw[f.git_blob];if(typeof raw!=="string")throw Error("missing raw "+path);check(path+":bytes_sha_git",eq(pin(raw),clean(f)));if(path.startsWith("originals/"))check(path+":file_index",im.has(path)&&eq(clean(im.get(path)),clean(f)));return raw;};
 const jsonAt=path=>JSON.parse(rawAt(path));
 const batch=I.batch,subj=I.manifest.subjects,old=I.old_registry,oldIds=new Set(I.old_consumption.consumed_source_ids),available=new Map(old.map(x=>[x.module,x]));
 check("publication bound to original57",I.publication.native_run===52789659888&&I.publication.native_job===163399286679&&I.publication.native_head==="dfa6e8e62805aed946a674aa5802a8ceea09d71a"&&I.publication.artifact_id===18258646845&&I.publication.source_dispositions==="NOT_ASSESSED"&&I.publication.compiler_or_provider_invocations===0);
 check("whole original ZIP pin",I.publication.whole_original_zip.bytes===21965884&&I.publication.whole_original_zip.sha256==="35867165b74c1e310a3e179edaefd4f23217c6861aaa4c81a96a245fba0047cb");
 check("complete file index pin",eq(pin(I.index_raw),I.publication.complete_file_index)&&eq(JSON.parse(I.index_raw),I.index));
 check("original batch raw binding",eq(jsonAt("originals/BATCH_RECEIPT.json"),batch));
 check("exact frozen manifest expectation",eq(I.expected_manifest_pin,{"git_blob":"b5a1e0ee6546014092b6f6bed3afe2ff20b8fef8","bytes":2367137,"sha256":"60cb54371e1cf522cc952cc789f3c542db7b1d2b2221dd653f6a05b631a3182c"}));
 check("original manifest raw binding",eq(jsonAt("originals/RESTORE_MANIFEST.json"),I.manifest)&&eq(pin(rawAt("originals/RESTORE_MANIFEST.json")),I.expected_manifest_pin));
 check("original restore raw binding",eq(jsonAt("originals/RESTORE_RECEIPT.json"),I.restore));
 check("old registry pinned",eq(pin(I.old_registry_raw),{git_blob:"b894b46a7d516ec40633360ee2babe7257d90ca4",bytes:1852057,sha256:"6de318839468a267f0df5d598baa3f3f402e86d2bf461a612b92867410c24079"})&&eq(JSON.parse(I.old_registry_raw),old));
 check("old consumption pinned",eq(pin(I.old_consumption_raw),{git_blob:"d8c6b35c94f6149971215e36a68706c5a4939c66",bytes:89909,sha256:"797786b823a15ef5924a44795c6e7028c2241b5c7ffbdc4a248888fde2d1254a"})&&eq(JSON.parse(I.old_consumption_raw),I.old_consumption));
 const sdkNames=new Set(["Std","Lean"]),sdk=jsonAt("originals/OFFICIAL_SDK_IMPORTS.json");
 check("official SDK frozen runtime",sdk.status==="PINNED_OFFICIAL_RUNTIME_MODULES"&&eq(sdk.runtime_archive,I.manifest.runtime.archive)&&eq(sdk.executable,I.manifest.runtime.executable)&&sdk.compiler_invocations===0&&sdk.kernel_replays===0);
 check("exact official SDK modules",Array.isArray(sdk.modules)&&eq(sdk.modules.map(x=>x.module),["Std","Lean"])&&sdk.modules.every(x=>x.runtime_relative_path==="lib/lean/"+x.module+".olean"&&x.object&&Number.isInteger(x.object.bytes)&&x.object.bytes>0&&/^[0-9a-f]{64}$/.test(x.object.sha256)&&/^[0-9a-f]{40}$/.test(x.object.git_blob)));
 check("selected imports have explicit project or SDK scope",subj.every(s=>s.imports.every(n=>n.startsWith("P196.")||sdkNames.has(n))));
 check("no duplicate or unexpected modules",new Set(subj.map(s=>s.module)).size===82&&new Set(batch.results.map(r=>r.module)).size===batch.results.length&&new Set(batch.blocked.map(r=>r.module)).size===batch.blocked.length&&[...batch.results,...batch.blocked].every(r=>subj.some(s=>s.module===r.module))&&new Set(batch.installed_new_suppliers.map(r=>r.module)).size===batch.installed_new_suppliers.length);

 check("82 frozen subjects",subj.length===82);check("987 unique old providers",old.length===987&&available.size===987);
 check("621 consumed baseline",oldIds.size===621);check("no accepted replays",batch.accepted_provider_invocations===0);
 check("no automatic reentry",batch.automatic_reentry_allowed===false);
 check("batch coverage",batch.results.length+batch.blocked.length===subj.length&&batch.selected_source_count===82);
 const byModule=new Map(batch.results.map(r=>[r.module,r])),blocked=new Map(batch.blocked.map(r=>[r.module,r])),installed=new Map(batch.installed_new_suppliers.map(r=>[r.module,r]));
 const dispositions=[],adoptions=[],consumed=[],uninvoked=[],allowed=new Set(["propext","Classical.choice","Quot.sound"]);
 let auditCount=0;
 for(let i=0;i<subj.length;i++){
  const s=subj[i],prefix="originals/source_"+i+"/",r=byModule.get(s.module),b=blocked.get(s.module);
  const missing=s.imports.filter(x=>!available.has(x)&&!sdkNames.has(x));
  check(i+":fresh unconsumed source",!oldIds.has(s.source.git_blob));check(i+":unique classification",!!r!==!!b);
  if(!r){
   check(i+":explicit uninvoked",b&&b.original_invocations===0&&b.status==="UNINVOKED_MISSING_ACCEPTED_SUPPLIER"&&eq(b.source,s.source));
   check(i+":exact missing suppliers",b&&eq(b.missing_modules,missing)&&missing.length>0);
   check(i+":no invocation files",!I.index.files.some(f=>f.path.startsWith(prefix)&&!f.path.endsWith("/UNINVOKED.json")));
   check(i+":raw uninvoked record",eq(jsonAt(prefix+"UNINVOKED.json"),b));
   check(i+":listed uninvoked",batch.uninvoked.includes(s.source.git_blob));
   uninvoked.push(s.source.git_blob);dispositions.push({index:i,module:s.module,source:s.source,classification:"EXPLICIT_UNINVOKED",raw_status:b.status,missing_modules:b.missing_modules,files:{}});continue;
  }
  check(i+":all imports available",missing.length===0);
  const receipt=jsonAt(prefix+"RECEIPT.json"),entry=jsonAt(prefix+"SOURCE_CONSUMED.json");
  const stdout=rawAt(prefix+"STDOUT.txt"),stderr=rawAt(prefix+"STDERR.txt"),source=rawAt(prefix+"SOURCE.lean.txt");
  check(i+":individual equals batch",eq(receipt,r));check(i+":source identity",eq(pin(source),s.source)&&eq(r.source,s.source));
  check(i+":exact frozen target",eq(entry.target,s));check(i+":entry before invocation",entry.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&entry.reentry_allowed===false&&entry.unknown_outcome_requires_preservation===true);
  check(i+":exact limits",eq(entry.limits,I.manifest.limits)&&eq(r.limits,I.manifest.limits));
  check(i+":single original invocation",r.original_invocations===1&&r.accepted_provider_invocations===0);
  check(i+":complete numeric original outcome",Number.isInteger(r.exit_code)&&["PASS","REJECTED","TIMEOUT"].includes(r.status));
  check(i+":command",entry.command.length===6&&entry.command[0].endsWith("/lean-4.19.0-linux/bin/lean")&&entry.command[1]==="-j"&&entry.command[2]==="1"&&entry.command[3]==="-o"&&entry.command[4].endsWith("/source_"+i+"/"+s.module.split(".").pop()+".olean")&&entry.command[5]===s.relative_source);
  check(i+":raw stdout",byteLength(stdout)===r.stdout.bytes&&sha256Text(stdout)===r.stdout.sha256);
  check(i+":raw stderr",byteLength(stderr)===r.stderr.bytes&&sha256Text(stderr)===r.stderr.sha256);
  consumed.push(s.source.git_blob);
  const files=Object.fromEntries(I.publication.published_files.filter(f=>f.path.startsWith(prefix)).map(f=>[f.path.slice(prefix.length),clean(f)]));
  dispositions.push({index:i,module:s.module,source:s.source,classification:"CONSUMED_COMPLETE",raw_status:r.status,files,receipt:files["RECEIPT.json"]});

  if(r.status==="PASS"){
   check(i+":clean successful compiler",r.exit_code===0&&r.adoptable_object===true&&!/(?:^|\n)[^\n]*\berror:/.test(stdout)&&stderr==="");
   check(i+":no proof escape",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\b/m.test(source));
   const imports=[...source.matchAll(/^import[ \t]+([A-Za-z0-9_.]+)[ \t]*$/gm)].map(x=>x[1]);
   check(i+":exact imports",eq(imports,s.imports));
   const parsed=[];
   for(const m of stdout.matchAll(/^'([^\n]*)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gm)){
    parsed.push({declaration:m[1],axioms:m[2]&&m[2].trim()?m[2].split(",").map(x=>x.trim()):[]});
   }
   check(i+":raw ordered audits",eq(parsed,r.printed_axioms));
   check(i+":exact required audit names",eq(parsed.map(x=>x.declaration),s.audits));
   check(i+":standard axioms only",parsed.every(x=>x.axioms.every(y=>allowed.has(y))));
   check(i+":source audit count",[...source.matchAll(/^#print axioms\s+/gm)].length===s.audits.length);
   auditCount+=parsed.length;
   const supplier=jsonAt(prefix+"INSTALLED_SUPPLIER.json");
   check(i+":installed equals original batch",eq(supplier,installed.get(s.module)));
   check(i+":installed exact source/object",eq(supplier.source,s.source)&&eq(supplier.object,r.candidate_object)&&eq(supplier.audits,parsed)&&supplier.mode==="0444"&&supplier.accepted_provider_invocations===0);
   const op=pm.get(prefix+s.module.split(".").pop()+".olean");
   check(i+":physical exact original object",op&&eq(clean(op),r.candidate_object)&&op.published_git_blob===op.git_blob&&im.has(op.path)&&eq(clean(im.get(op.path)),clean(op)));
   const provider={module:s.module,source:s.source,imports:s.imports,object:r.candidate_object,destination:s.relative_source.replace(/\.lean$/,".olean"),provider:{kind:"direct_authenticated_git_blob",object_blob:r.candidate_object,receipt:files["RECEIPT.json"],receipt_mode:"native",adoptable_object_required:true,original_run:52789659888,original_job:163399286679}};
   check(i+":no old module overwritten",!available.has(s.module));
   available.set(s.module,provider);
   adoptions.push({index:i,module:s.module,source:s.source,object:r.candidate_object,provider,original_receipt:files["RECEIPT.json"],source_consumed:files["SOURCE_CONSUMED.json"],installed_supplier:files["INSTALLED_SUPPLIER.json"],stdout:files["STDOUT.txt"],stderr:files["STDERR.txt"],audits:parsed});
  } else {
   check(i+":non-PASS not installed",(r.status==="REJECTED"||r.status==="TIMEOUT")&&Number.isInteger(r.exit_code)&&r.adoptable_object===false&&!installed.has(s.module)&&!pm.has(prefix+"INSTALLED_SUPPLIER.json"));
   if(r.status==="REJECTED"&&r.exit_code===0)check(i+":zero-exit rejection reason",!("candidate_object" in r)||(typeof r.audit_error==="string"&&r.audit_error.length>0));
  }
 }
 check("exact disposition partition",dispositions.length===82&&adoptions.length<=consumed.length&&consumed.length+uninvoked.length===82&&new Set([...consumed,...uninvoked]).size===82);
 check("exact batch uninvoked order",eq(uninvoked,batch.uninvoked));
 check("exact installed supplier partition",batch.installed_new_suppliers.length===adoptions.length&&eq(batch.installed_new_suppliers.map(r=>r.module),adoptions.map(r=>r.module)));
 check("exact extended registry",available.size===987+adoptions.length);
 const restore=I.restore,oldMap=new Map(old.map(x=>[x.module,x]));
 check("987 restore-only copies",restore.status==="EXACT_ACCEPTED_COPIES"&&restore.accepted_compiler_invocations===0&&restore.accepted_kernel_replays===0&&restore.objects.length===987&&new Set(restore.objects.map(x=>x.module)).size===987);
 for(const x of restore.objects){const r=oldMap.get(x.module);check("restore:"+x.module,!!r&&x.mode==="0444"&&eq(x.source,r.source)&&x.object.bytes===r.object.bytes&&x.object.sha256===r.object.sha256);}
 const findings=checks.filter(x=>!x.pass),verified=findings.length===0;
 const rejected=batch.results.filter(r=>r.status==="REJECTED").length,timedOut=batch.results.filter(r=>r.status==="TIMEOUT").length;
 return {checks,findings,verified,adoption_authorized:verified,counts_are_provisional:!verified,counts:{selected:82,pass:adoptions.length,rejected,timeout:timedOut,uninvoked:uninvoked.length,consumed:consumed.length,unknown:verified?0:null,clean_audits:auditCount,accepted_before:987,accepted_after:verified?available.size:987,new_object_bytes:verified?adoptions.reduce((n,a)=>n+a.object.bytes,0):0},dispositions,adoptions:verified?adoptions:[],proposed_adoptions:adoptions,consumed,uninvoked,registry:verified?[...available.values()]:old};
}


// Original58 evidence-only continuation. No source or controller execution.
function v58Sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function v58Sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function v58TextPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:v58Sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:v58Sha256Binary(b)};}
function v58Equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&v58Equal(a[k],b[k]));}

function v58Sha256Text(raw){return v58Sha256Binary(unescape(encodeURIComponent(raw)));}

async function verifyOriginal58(I) {
 const checks=[],pin=v58TextPin,byteLength=x=>unescape(encodeURIComponent(x)).length,sha256Text=v58Sha256Text;
 const canon=x=>JSON.stringify(x&&typeof x==="object"?(Array.isArray(x)?x.map(v=>JSON.parse(canon(v))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(canon(x[k]))]))):x);
 const eq=v58Equal,check=(name,pass)=>checks.push({name,pass:!!pass});
 const clean=f=>({git_blob:f.git_blob,bytes:f.bytes,sha256:f.sha256});
 const pm=new Map(I.publication.published_files.map(f=>[f.path,f])),im=new Map(I.index.files.map(f=>[f.path,f]));
 const rawAt=async path=>{const f=pm.get(path);if(!f)throw Error("missing published "+path);if(!Number.isSafeInteger(f.bytes)||f.bytes<0||f.bytes>67108864)throw Error("one-file text bound "+path);const raw=await I.readText(f.git_blob,path);if(typeof raw!=="string")throw Error("missing raw "+path);const actual=pin(raw);check(path+":bytes_sha_git",eq(actual,clean(f)));check(path+":published_git_identity",f.published_git_blob===f.git_blob);if(path.startsWith("originals/"))check(path+":file_index",im.has(path)&&eq(clean(im.get(path)),clean(f)));if(!eq(actual,clean(f)))throw Error("original bytes mismatch "+path);return raw;};
 const jsonAt=async path=>JSON.parse(await rawAt(path));
 const batch=I.batch,subj=I.manifest.subjects,old=I.old_registry,oldIds=new Set(I.old_consumption.consumed_source_ids),available=new Map(old.map(x=>[x.module,x]));
 check("publication bound to original58",I.publication.native_run===52810526673&&I.publication.native_job===163470809633&&I.publication.native_head==="19c1bd28a148c2634ac955411ffa39fc975f2010"&&I.publication.artifact_id===18266920541&&I.publication.source_dispositions==="NOT_ASSESSED"&&I.publication.compiler_or_provider_invocations===0);
 check("whole original ZIP pin",I.publication.whole_original_zip.bytes===26487971&&I.publication.whole_original_zip.sha256==="c032cb6951dc41db93c5fd9bdb9a1e202c84d91c4654d4067ec44f82f621421f");
 check("complete file index pin",eq(pin(I.index_raw),I.publication.complete_file_index)&&eq(JSON.parse(I.index_raw),I.index));
 check("original batch raw binding",eq(await jsonAt("originals/BATCH_RECEIPT.json"),batch));
 check("exact frozen manifest expectation",eq(I.expected_manifest_pin,{"git_blob":"01dd7c1c50377f1ac961f7eb69b098ed00d50114","bytes":2491853,"sha256":"75875feb57c8509e1904119f251e24ca244be0b4353a5b9d1ebab98b37b9efdf"}));
 check("original manifest raw binding",eq(await jsonAt("originals/RESTORE_MANIFEST.json"),I.manifest)&&eq(pin(await rawAt("originals/RESTORE_MANIFEST.json")),I.expected_manifest_pin));
 check("original restore raw binding",eq(await jsonAt("originals/RESTORE_RECEIPT.json"),I.restore));
 check("old registry pinned",eq(pin(I.old_registry_raw),{git_blob:"82bc6147e6bd050bb654ea6f1a533cc05a4e9b6f",bytes:1877029,sha256:"01fde87bd7b8957d17d674ea4826d576a1fc45a9679b489503e8b1b21af968ac"})&&eq(JSON.parse(I.old_registry_raw),old));
 check("old consumption pinned",eq(pin(I.old_consumption_raw),{git_blob:"65811fe0c1a158c4dbd13755adb57e8247cdbb94",bytes:93588,sha256:"a60d1c8b89a4e78d5670eac1c3d85e817ddd638198044d8664baf215a143dd24"})&&eq(JSON.parse(I.old_consumption_raw),I.old_consumption));
 check("exact authenticated publication pin",eq(pin(I.publication_raw),{git_blob:"1cdce79b602e2a3ab32395d6f475eaff53127adb",bytes:770142,sha256:"4f1a409bb9187623711eda6d1d4156f043af78b23978b70ff78924e09bca4ae4"})&&eq(JSON.parse(I.publication_raw),I.publication));
 check("frozen selection pin",eq(pin(I.selection_raw),{git_blob:"5f65d5d1d801f42a6b6fffa917e5ed5b7dcd530b",bytes:109036,sha256:"7213140a7901674d804481c965e2281e11590b86b6848db1c6b05b819ce083cb"}));
 const selected=JSON.parse(I.selection_raw).subjects,core=s=>({module:s.module,relative_source:s.relative_source,source:s.source,imports:s.imports,audits:s.audits});
 check("exact73 frozen selection cores",eq(selected.map(core),subj.map(core)));
 check("402 exact required audits",selected.reduce((n,s)=>n+s.audits.length,0)===402);
 const sdkNames=new Set(["Std","Lean"]),sdk=await jsonAt("originals/OFFICIAL_SDK_IMPORTS.json");
 check("official SDK frozen runtime",sdk.status==="PINNED_OFFICIAL_RUNTIME_MODULES"&&eq(sdk.runtime_archive,I.manifest.runtime.archive)&&eq(sdk.executable,I.manifest.runtime.executable)&&sdk.compiler_invocations===0&&sdk.kernel_replays===0);
 check("exact official SDK modules",Array.isArray(sdk.modules)&&eq(sdk.modules.map(x=>x.module),["Std","Lean"])&&sdk.modules.every(x=>x.runtime_relative_path==="lib/lean/"+x.module+".olean"&&x.object&&Number.isInteger(x.object.bytes)&&x.object.bytes>0&&/^[0-9a-f]{64}$/.test(x.object.sha256)&&/^[0-9a-f]{40}$/.test(x.object.git_blob)));
 check("selected imports have explicit project or SDK scope",subj.every(s=>s.imports.every(n=>n.startsWith("P196.")||sdkNames.has(n))));
 check("no duplicate or unexpected modules",new Set(subj.map(s=>s.module)).size===73&&new Set(batch.results.map(r=>r.module)).size===batch.results.length&&new Set(batch.blocked.map(r=>r.module)).size===batch.blocked.length&&[...batch.results,...batch.blocked].every(r=>subj.some(s=>s.module===r.module))&&new Set(batch.installed_new_suppliers.map(r=>r.module)).size===batch.installed_new_suppliers.length);

 check("73 frozen subjects",subj.length===73);check("1006 unique old providers",old.length===1006&&available.size===1006);
 check("655 consumed baseline",oldIds.size===655);check("no accepted replays",batch.accepted_provider_invocations===0);
 check("no automatic reentry",batch.automatic_reentry_allowed===false);
 check("batch coverage",batch.results.length+batch.blocked.length===subj.length&&batch.selected_source_count===73);
 const byModule=new Map(batch.results.map(r=>[r.module,r])),blocked=new Map(batch.blocked.map(r=>[r.module,r])),installed=new Map(batch.installed_new_suppliers.map(r=>[r.module,r]));
 const dispositions=[],adoptions=[],consumed=[],uninvoked=[],allowed=new Set(["propext","Classical.choice","Quot.sound"]);
 let auditCount=0;
 for(let i=0;i<subj.length;i++){
  const s=subj[i],prefix="originals/source_"+i+"/",r=byModule.get(s.module),b=blocked.get(s.module);
  const missing=s.imports.filter(x=>!available.has(x)&&!sdkNames.has(x));
  check(i+":fresh unconsumed source",!oldIds.has(s.source.git_blob));check(i+":unique classification",!!r!==!!b);
  if(!r){
   check(i+":explicit uninvoked",b&&b.original_invocations===0&&b.status==="UNINVOKED_MISSING_ACCEPTED_SUPPLIER"&&eq(b.source,s.source));
   check(i+":exact missing suppliers",b&&eq(b.missing_modules,missing)&&missing.length>0);
   check(i+":no invocation files",!I.index.files.some(f=>f.path.startsWith(prefix)&&!f.path.endsWith("/UNINVOKED.json")));
   check(i+":raw uninvoked record",eq(await jsonAt(prefix+"UNINVOKED.json"),b));
   check(i+":listed uninvoked",batch.uninvoked.includes(s.source.git_blob));
   uninvoked.push(s.source.git_blob);dispositions.push({index:i,module:s.module,source:s.source,classification:"EXPLICIT_UNINVOKED",raw_status:b.status,missing_modules:b.missing_modules,files:{}});continue;
  }
  check(i+":all imports available",missing.length===0);
  const receipt=await jsonAt(prefix+"RECEIPT.json"),entry=await jsonAt(prefix+"SOURCE_CONSUMED.json");
  const stdout=await rawAt(prefix+"STDOUT.txt"),stderr=await rawAt(prefix+"STDERR.txt"),source=await rawAt(prefix+"SOURCE.lean.txt");
  check(i+":individual equals batch",eq(receipt,r));check(i+":source identity",eq(pin(source),s.source)&&eq(r.source,s.source));
  check(i+":exact frozen target",eq(entry.target,s));check(i+":entry before invocation",entry.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&entry.reentry_allowed===false&&entry.unknown_outcome_requires_preservation===true);
  check(i+":exact limits",eq(entry.limits,I.manifest.limits)&&eq(r.limits,I.manifest.limits));
  check(i+":single original invocation",r.original_invocations===1&&r.accepted_provider_invocations===0);
  check(i+":complete numeric original outcome",Number.isInteger(r.exit_code)&&["PASS","REJECTED","TIMEOUT"].includes(r.status));
  check(i+":command",entry.command.length===6&&entry.command[0].endsWith("/lean-4.19.0-linux/bin/lean")&&entry.command[1]==="-j"&&entry.command[2]==="1"&&entry.command[3]==="-o"&&entry.command[4].endsWith("/source_"+i+"/"+s.module.split(".").pop()+".olean")&&entry.command[5]===s.relative_source);
  check(i+":raw stdout",byteLength(stdout)===r.stdout.bytes&&sha256Text(stdout)===r.stdout.sha256);
  check(i+":raw stderr",byteLength(stderr)===r.stderr.bytes&&sha256Text(stderr)===r.stderr.sha256);
  consumed.push(s.source.git_blob);
  const files=Object.fromEntries(I.publication.published_files.filter(f=>f.path.startsWith(prefix)).map(f=>[f.path.slice(prefix.length),clean(f)]));
  dispositions.push({index:i,module:s.module,source:s.source,classification:"CONSUMED_COMPLETE",raw_status:r.status,files,receipt:files["RECEIPT.json"]});

  if(r.status==="PASS"){
   check(i+":clean successful compiler",r.exit_code===0&&r.adoptable_object===true&&!/(?:^|\n)[^\n]*\berror:/.test(stdout)&&stderr==="");
   check(i+":no proof escape",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\b/m.test(source));
   const imports=[...source.matchAll(/^import[ \t]+([A-Za-z0-9_.]+)[ \t]*$/gm)].map(x=>x[1]);
   check(i+":exact imports",eq(imports,s.imports));
   const parsed=[];
   for(const m of stdout.matchAll(/^'([^\n]*)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gm)){
    parsed.push({declaration:m[1],axioms:m[2]&&m[2].trim()?m[2].split(",").map(x=>x.trim()):[]});
   }
   check(i+":raw ordered audits",eq(parsed,r.printed_axioms));
   check(i+":exact required audit names",eq(parsed.map(x=>x.declaration),s.audits));
   check(i+":standard axioms only",parsed.every(x=>x.axioms.every(y=>allowed.has(y))));
   check(i+":source audit count",[...source.matchAll(/^#print axioms\s+/gm)].length===s.audits.length);
   auditCount+=parsed.length;
   const supplier=await jsonAt(prefix+"INSTALLED_SUPPLIER.json");
   check(i+":installed equals original batch",eq(supplier,installed.get(s.module)));
   check(i+":installed exact source/object",eq(supplier.source,s.source)&&eq(supplier.object,r.candidate_object)&&eq(supplier.audits,parsed)&&supplier.mode==="0444"&&supplier.accepted_provider_invocations===0);
   const op=pm.get(prefix+s.module.split(".").pop()+".olean");
   check(i+":physical exact original object",op&&eq(clean(op),r.candidate_object)&&op.published_git_blob===op.git_blob&&im.has(op.path)&&eq(clean(im.get(op.path)),clean(op)));
   const provider={module:s.module,source:s.source,imports:s.imports,object:r.candidate_object,destination:s.relative_source.replace(/\.lean$/,".olean"),provider:{kind:"direct_authenticated_git_blob",object_blob:r.candidate_object,receipt:files["RECEIPT.json"],receipt_mode:"native",adoptable_object_required:true,original_run:52810526673,original_job:163470809633}};
   check(i+":no old module overwritten",!available.has(s.module));
   available.set(s.module,provider);
   adoptions.push({index:i,module:s.module,source:s.source,object:r.candidate_object,provider,original_receipt:files["RECEIPT.json"],source_consumed:files["SOURCE_CONSUMED.json"],installed_supplier:files["INSTALLED_SUPPLIER.json"],stdout:files["STDOUT.txt"],stderr:files["STDERR.txt"],audits:parsed});
  } else {
   check(i+":non-PASS not installed",(r.status==="REJECTED"||r.status==="TIMEOUT")&&Number.isInteger(r.exit_code)&&r.adoptable_object===false&&!installed.has(s.module)&&!pm.has(prefix+"INSTALLED_SUPPLIER.json"));
   if(r.status==="REJECTED"&&r.exit_code===0)check(i+":zero-exit rejection reason",!("candidate_object" in r)||(typeof r.audit_error==="string"&&r.audit_error.length>0));
  }
 }
 check("exact disposition partition",dispositions.length===73&&adoptions.length<=consumed.length&&consumed.length+uninvoked.length===73&&new Set([...consumed,...uninvoked]).size===73);
 check("exact batch uninvoked order",eq(uninvoked,batch.uninvoked));
 check("exact installed supplier partition",batch.installed_new_suppliers.length===adoptions.length&&eq(batch.installed_new_suppliers.map(r=>r.module),adoptions.map(r=>r.module)));
 check("exact extended registry",available.size===1006+adoptions.length);
 const restore=I.restore,oldMap=new Map(old.map(x=>[x.module,x]));
 check("1006 restore-only copies",restore.status==="EXACT_ACCEPTED_COPIES"&&restore.accepted_compiler_invocations===0&&restore.accepted_kernel_replays===0&&restore.objects.length===1006&&new Set(restore.objects.map(x=>x.module)).size===1006);
 for(const x of restore.objects){const r=oldMap.get(x.module);check("restore:"+x.module,!!r&&x.mode==="0444"&&eq(x.source,r.source)&&x.object.bytes===r.object.bytes&&x.object.sha256===r.object.sha256);}
 const extendedIds=[...I.old_consumption.consumed_source_ids,...consumed];
 check("exact disjoint consumed append",new Set(extendedIds).size===655+consumed.length&&eq(extendedIds.slice(0,655),I.old_consumption.consumed_source_ids));
 const findings=checks.filter(x=>!x.pass),verified=findings.length===0;
 const rejected=batch.results.filter(r=>r.status==="REJECTED").length,timedOut=batch.results.filter(r=>r.status==="TIMEOUT").length;
 return {checks,findings,verified,adoption_authorized:false,root_adoption_required:true,counts_are_provisional:!verified,counts:{selected:73,pass:adoptions.length,rejected,timeout:timedOut,uninvoked:uninvoked.length,consumed:consumed.length,unknown:verified?0:null,clean_audits:auditCount,accepted_before:1006,accepted_after:verified?available.size:1006,consumed_before:655,consumed_after:verified?extendedIds.length:655,new_object_bytes:verified?adoptions.reduce((n,a)=>n+a.object.bytes,0):0},dispositions,adoptions:verified?adoptions:[],proposed_adoptions:adoptions,consumed,uninvoked,registry:verified?[...available.values()]:old,consumption_proposal:verified?extendedIds:null};
}

