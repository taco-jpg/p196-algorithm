function utf8ByteLength(raw){return unescape(encodeURIComponent(raw)).length;}
function sha256Text(t){const s=unescape(encodeURIComponent(t)),a=Array.from(s,c=>c.charCodeAt(0)),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const L=n*8;for(let i=7;i>=0;i--)a.push(i>=4?Math.floor(L/2**(8*i))&255:(L>>>(8*i))&255);const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<a.length;o+=64){for(let j=0;j<16;j++)w[j]=(a[o+4*j]<<24)|(a[o+4*j+1]<<16)|(a[o+4*j+2]<<8)|a[o+4*j+3];for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

function sha1Bytes(input){const a=Array.from(input),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const bits=n*8;for(let i=7;i>=0;i--)a.push(Math.floor(bits/2**(8*i))&255);let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;const w=new Uint32Array(80),rol=(x,k)=>(x<<k)|(x>>>(32-k));for(let o=0;o<a.length;o+=64){for(let i=0;i<16;i++)w[i]=(a[o+4*i]<<24)|(a[o+4*i+1]<<16)|(a[o+4*i+2]<<8)|a[o+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let A=h0,B=h1,C=h2,D=h3,E=h4;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|((~B)&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])>>>0;E=D;D=C;C=rol(B,30);B=A;A=t;}h0=(h0+A)>>>0;h1=(h1+B)>>>0;h2=(h2+C)>>>0;h3=(h3+D)>>>0;h4=(h4+E)>>>0;}return[h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");}
function gitBlobText(raw){const body=unescape(encodeURIComponent(raw)),head="blob "+body.length+"\0";return sha1Bytes(Array.from(head+body,c=>c.charCodeAt(0)));}
function textPin(raw){return{git_blob:gitBlobText(raw),bytes:utf8ByteLength(raw),sha256:sha256Text(raw)};}
function pinEqual(a,b){return !!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;}
function canonical(v){if(Array.isArray(v))return v.map(canonical);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])]));return v;}
function equal(a,b){return JSON.stringify(canonical(a))===JSON.stringify(canonical(b));}
async function fetchExact(name,sha){const r=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:sha});const raw=r.structuredContent?.content;if(typeof raw!=="string"){store("r55/"+name+"_failure",r);throw Error("No exact text for "+name);}const pin=textPin(raw);if(pin.git_blob!==sha)throw Error("Git identity "+name);store("r55/"+name+"_raw",raw);store("r55/"+name+"_pin",pin);try{store("r55/"+name+"_data",JSON.parse(raw));}catch{}return pin;}
async function sealExact(name,raw){const pin=textPin(raw);store("r55/"+name+"_raw",raw);store("r55/"+name+"_computed_pin",pin);const c=await tools.mcp__codex_apps__github_create_blob({repository_full_name:"taco-jpg/p196-algorithm",content:raw,encoding:"utf-8"});if((c.structuredContent??c).sha!==pin.git_blob)throw Error("Created identity "+name);store("r55/"+name+"_created_pin",pin);const r=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:pin.git_blob});if(r.structuredContent?.content!==raw)throw Error("Readback "+name);store("r55/"+name+"_pin",pin);store("r55/"+name+"_readback",true);text({artifact:name,...pin});return pin;}


function parsePrintedAxioms(stdout){const rows=[],re=/(?:^|\n)'([^'\r\n]+)' (?:depends on axioms:\s*\[([\s\S]*?)\]|does not depend on any axioms)/g;let m;while((m=re.exec(stdout))!==null)rows.push({declaration:m[1],axioms:m[2]===undefined?[]:m[2].split(",").map(x=>x.trim()).filter(Boolean)});return rows;}
function validateOriginal55({index,publication,manifest,batch,rawBySha,oldRegistry,oldLedger,textPin,pinEqual,equal}){
 const checks=[],errors=[],dispositions=[],passObjects=[],files=new Map(index.files.map(x=>[x.path,x])),published=new Map(publication.published_files.map(x=>[x.path,x])),zipOnly=new Map(publication.zip_only_files.map(x=>[x.path,x]));
 const pin=p=>{const x=files.get(p);if(!x)throw Error("No indexed path "+p);return {git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256};};
 const raw=p=>{const x=rawBySha[pin(p).git_blob];if(typeof x!=="string")throw Error("Missing raw "+p);return x;};
 const obj=p=>JSON.parse(raw(p));
 const check=(label,ok,details)=>{const c={label,pass:!!ok};if(details!==undefined)c.details=details;checks.push(c);if(!ok)errors.push(c);};
 const run=obj("metadata/native_run.json"),job=obj("metadata/native_job.json"),artifact=obj("metadata/original_artifact.json"),auth=obj("originals/AUTHORIZATION.json"),restore=obj("originals/RESTORE_RECEIPT.json");
 check("Original55 exact terminal run",run.id===52752602711&&run.workflow_id===472486473&&run.run_number===55&&run.run_attempt===1&&run.head_sha==="9bb2caba419cec1a441a3d6c8eec1274cf2b497d"&&run.event==="push"&&run.status==="completed"&&run.conclusion==="failure");
 check("Original55 exact terminal job",job.id===163273043091&&job.run_id===run.id&&job.run_attempt===1&&job.head_sha===run.head_sha&&job.status==="completed"&&job.conclusion==="failure");
 check("Original55 recorded step outcomes",job.steps.find(x=>x.number===3)?.conclusion==="success"&&job.steps.find(x=>x.number===4)?.conclusion==="failure"&&job.steps.find(x=>x.number===5)?.conclusion==="success");
 check("Exact artifact identity",artifact.id===18241138909&&artifact.name==="p196-494839-native311-52752602711-1"&&artifact.size_in_bytes===18363777&&artifact.digest==="sha256:6fee786357f5a7803148306c43a599628dfc8f4f84c720b457a3baff193bfd26"&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha);
 check("Exact indexed evidence root",index.root==="research/checkpoints/494839-native55-evidence-52752602711"&&index.root===publication.evidence_root);
 check("FILE_INDEX path uniqueness/count",files.size===index.files.length&&index.files.length===index.file_count&&index.file_count===1290);
 const originals=index.files.filter(x=>x.path.startsWith("originals/"));
 check("Original ZIP members and bytes",originals.length===1282&&originals.length===index.original_file_count&&originals.reduce((n,x)=>n+x.bytes,0)===index.original_uncompressed_bytes&&index.original_uncompressed_bytes===73605656);
 check("Exact publication identity",publication.native_run===run.id&&publication.native_job===job.id&&publication.native_head===run.head_sha&&publication.artifact_id===artifact.id);
 check("Whole exact ZIP",publication.whole_original_zip.bytes===artifact.size_in_bytes&&"sha256:"+publication.whole_original_zip.sha256===artifact.digest&&pinEqual(publication.whole_original_zip,pin("original_artifact.zip")));
 check("Publication is custody only",publication.status==="EXACT_BYTES_PUBLISHED_NO_SOURCE_ADOPTION"&&publication.source_dispositions==="NOT_ASSESSED"&&publication.compiler_or_provider_invocations===0&&publication.git_ref_updates===0&&publication.issue_or_comment_writes===0&&publication.automatic_retry===false&&publication.original_batch_synthesized===false&&publication.all_original_bytes_preserved_in_published_zip===true);
 check("Publication complete FILE_INDEX pin",pinEqual(publication.complete_file_index,published.get("FILE_INDEX.json")));
 check("Publication path counts",published.size===399&&publication.published_file_count===399&&zipOnly.size===892&&publication.zip_only_file_count===892);
 const postPins=new Map();
 for(const p of publication.published_files){
  check("Published exact pin "+p.path,p.published_git_blob===p.git_blob&&(p.path==="FILE_INDEX.json"?pinEqual(p,publication.complete_file_index):files.has(p.path)&&pinEqual(p,files.get(p.path))));
  if(postPins.has(p.git_blob))check("Duplicate blob identical "+p.path,pinEqual(p,postPins.get(p.git_blob)));else postPins.set(p.git_blob,p);
 }
 for(const p of publication.zip_only_files)check("ZIP-only exact indexed pin "+p.path,files.has(p.path)&&pinEqual(p,files.get(p.path))&&!published.has(p.path));
 check("Every indexed path has custody",index.files.every(p=>published.has(p.path)!==zipOnly.has(p.path)));
 check("Confirmed unique immutable posts",postPins.size===publication.confirmed_blob_posts_before_this_manifest&&postPins.size===369);
 check("Fixed publication limits",postPins.size+1<=512&&[...postPins.values()].every(x=>x.bytes<=67108864)&&[...postPins.values()].reduce((n,x)=>n+x.bytes,0)+716675<=268435456);
 for(const [sha,bytes]of Object.entries(rawBySha)){const actual=textPin(bytes),rows=index.files.filter(x=>x.git_blob===sha);check("Fetched exact raw bytes "+sha,actual.git_blob===sha&&rows.length>0&&rows.every(x=>pinEqual(x,actual)));}
 check("Frozen72 sources/441 audits",manifest.subjects.length===72&&manifest.subjects.reduce((n,x)=>n+x.audits.length,0)===441);
 check("Exact prior941 registry",manifest.provider_count===941&&equal(manifest.providers,oldRegistry)&&oldRegistry.length===941);
 check("Exact prior556 ledger",oldLedger.consumed_source_ids.length===556&&new Set(oldLedger.consumed_source_ids).size===556);
 check("Original resource limits",equal(manifest.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200}));
 check("Original authorization targets",auth.head===run.head_sha&&String(auth.run_id)===String(run.id)&&auth.manifest_sha256===pin("originals/RESTORE_MANIFEST.json").sha256&&equal(auth.targets,manifest.subjects.map(x=>x.source.git_blob)));
 check("Original authorization baseline",auth.accepted_provider_count===941&&auth.cumulative_consumed_count===556&&auth.accepted_provider_invocations===0&&auth.current_cumulative_consumption.git_blob==="30e705a69a83b3289560b9bd0e6da457791377f1");
 check("Restore-only original receipt",restore.status==="EXACT_ACCEPTED_COPIES"&&restore.accepted_compiler_invocations===0&&restore.accepted_kernel_replays===0&&restore.objects.length===941);
 for(let i=0;i<oldRegistry.length;i++){const p=oldRegistry[i],r=restore.objects[i];check("Restored old provider "+i,!!r&&r.module===p.module&&pinEqual(r.source,p.source)&&equal(r.object,p.object)&&r.mode==="0444"&&r.provider===p.provider.kind);}

 const resultBySha=new Map(batch.results.map(x=>[x.source.git_blob,x])),blockedBySha=new Map(batch.blocked.map(x=>[x.source.git_blob,x])),installedBySha=new Map(batch.installed_new_suppliers.map(x=>[x.source.git_blob,x]));
 check("Original BATCH policy",batch.selected_source_count===72&&batch.accepted_provider_invocations===0&&batch.automatic_reentry_allowed===false);
 const oldConsumed=new Set(oldLedger.consumed_source_ids),oldModules=new Set(oldRegistry.map(x=>x.module)),oldSources=new Set(oldRegistry.map(x=>x.source.git_blob)),available=new Set(oldModules),allowedAxioms=new Set(["propext","Classical.choice","Quot.sound"]);
 for(let i=0;i<manifest.subjects.length;i++){
  const s=manifest.subjects[i],d="originals/source_"+i+"/",rp=d+"RECEIPT.json",mp=d+"SOURCE_CONSUMED.json",up=d+"UNINVOKED.json";
  check("Not previously consumed/accepted "+i,!oldConsumed.has(s.source.git_blob)&&!oldSources.has(s.source.git_blob)&&!oldModules.has(s.module));
  const missing=s.imports.filter(x=>x.startsWith("P196.")&&!available.has(x));
  if(files.has(rp)){
   const receipt=obj(rp),marker=obj(mp),stdout=raw(d+"STDOUT.txt"),stderr=raw(d+"STDERR.txt");
   check("Entered source import closure "+i,missing.length===0);
   check("Receipt source identity "+i,receipt.module===s.module&&pinEqual(receipt.source,s.source));
   check("Single original invocation and limits "+i,receipt.original_invocations===1&&receipt.accepted_provider_invocations===0&&equal(receipt.limits,manifest.limits));
   check("Exact consumed marker "+i,equal(marker.target,s)&&marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&marker.reentry_allowed===false&&marker.unknown_outcome_requires_preservation===true&&equal(marker.limits,manifest.limits));
   check("Exact original source bytes "+i,pinEqual(pin(d+"SOURCE.lean.txt"),s.source)&&pinEqual(textPin(raw(d+"SOURCE.lean.txt")),s.source));
   const sp=textPin(stdout),ep=textPin(stderr);
   check("Exact original stream bindings "+i,receipt.stdout.bytes===sp.bytes&&receipt.stdout.sha256===sp.sha256&&receipt.stderr.bytes===ep.bytes&&receipt.stderr.sha256===ep.sha256);
   check("Exact BATCH receipt "+i,equal(receipt,resultBySha.get(s.source.git_blob))&&!blockedBySha.has(s.source.git_blob)&&!files.has(up));
   dispositions.push({index:i,module:s.module,source:s.source,classification:"CONSUMED_COMPLETE",status:receipt.status,receipt:pin(rp),consumption:pin(mp),stdout:pin(d+"STDOUT.txt"),stderr:pin(d+"STDERR.txt")});
   if(receipt.status==="PASS"){
    const printed=parsePrintedAxioms(stdout),ip=d+"INSTALLED_SUPPLIER.json",installed=obj(ip),op=d+s.module.split(".").pop()+".olean";
    check("PASS object eligibility "+i,receipt.exit_code===0&&receipt.adoptable_object===true);
    check("PASS exact ordered raw audits "+i,equal(printed.map(x=>x.declaration),s.audits)&&equal(printed,receipt.printed_axioms));
    check("PASS allowed axiom lists "+i,printed.every(x=>x.axioms.every(a=>allowedAxioms.has(a))));
    check("PASS object/index/publication "+i,files.has(op)&&pinEqual(receipt.candidate_object,pin(op))&&pinEqual(published.get(op),receipt.candidate_object)&&published.get(op).published_git_blob===receipt.candidate_object.git_blob);
    check("PASS installed supplier "+i,installed.module===s.module&&pinEqual(installed.source,s.source)&&pinEqual(installed.object,receipt.candidate_object)&&installed.mode==="0444"&&installed.accepted_provider_invocations===0&&equal(installed.audits,printed)&&equal(installed,installedBySha.get(s.source.git_blob)));
    passObjects.push({index:i,module:s.module,source:s.source,imports:s.imports,audits:s.audits,object:receipt.candidate_object,receipt:pin(rp),consumption:pin(mp),installed:pin(ip),stdout:pin(d+"STDOUT.txt"),stderr:pin(d+"STDERR.txt"),printed_axioms:printed,object_path:op});
    available.add(s.module);
   }else check("Rejected is wholly unadoptable "+i,receipt.status==="REJECTED"&&receipt.adoptable_object===false&&!files.has(d+"INSTALLED_SUPPLIER.json")&&!installedBySha.has(s.source.git_blob));
  }else if(files.has(mp)){
   dispositions.push({index:i,module:s.module,source:s.source,classification:"CONSUMED_UNKNOWN",status:null,consumption:pin(mp)});
   check("Complete BATCH has no unknown outcome "+i,false);
  }else if(files.has(up)){
   const u=obj(up);
   check("Explicit UNINVOKED identity "+i,u.module===s.module&&pinEqual(u.source,s.source)&&u.status==="UNINVOKED_MISSING_ACCEPTED_SUPPLIER"&&u.original_invocations===0&&u.missing_modules.length>0);
   check("Exact blocked imports/BATCH "+i,equal(u.missing_modules,missing)&&equal(u,blockedBySha.get(s.source.git_blob))&&batch.uninvoked.includes(s.source.git_blob)&&!resultBySha.has(s.source.git_blob));
   dispositions.push({index:i,module:s.module,source:s.source,classification:"UNENTERED",status:u.status,uninvoked:pin(up),missing_modules:u.missing_modules});
  }else{
   dispositions.push({index:i,module:s.module,source:s.source,classification:"UNCLASSIFIED_NO_ORIGINAL_RECORD",status:null});
   check("Complete original subject accounting "+i,false);
  }
 }
 const counts={selected:72,consumed_complete:dispositions.filter(x=>x.classification==="CONSUMED_COMPLETE").length,consumed_unknown:dispositions.filter(x=>x.classification==="CONSUMED_UNKNOWN").length,pass:passObjects.length,rejected:dispositions.filter(x=>x.status==="REJECTED").length,timeout:dispositions.filter(x=>x.status==="TIMEOUT").length,explicit_uninvoked:dispositions.filter(x=>x.classification==="UNENTERED").length,pass_ordered_audits:passObjects.reduce((n,x)=>n+x.printed_axioms.length,0)};
 check("Complete original partition",counts.consumed_complete===26&&counts.consumed_unknown===0&&counts.pass===18&&counts.rejected===8&&counts.timeout===0&&counts.explicit_uninvoked===46);
 check("Unique complete BATCH result counts",resultBySha.size===26&&batch.results.length===26&&installedBySha.size===18&&batch.installed_new_suppliers.length===18&&blockedBySha.size===46&&batch.blocked.length===46&&new Set(batch.uninvoked).size===46);
 return {checks,errors,counts,dispositions,pass_objects:passObjects,publication_unique_blobs:postPins.size,publication_raw_bytes:[...postPins.values()].reduce((n,x)=>n+x.bytes,0)+716675};
}
