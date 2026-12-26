// Independent data-only validation. No network, filesystem, Lean, checker, archive execution, or ref mutation.

function utf8(s){let n=0;for(const c of s){const x=c.codePointAt(0);n+=x<128?1:x<2048?2:x<65536?3:4;}const a=new Uint8Array(n);let i=0;for(const c of s){const x=c.codePointAt(0);if(x<128)a[i++]=x;else if(x<2048){a[i++]=192|(x>>6);a[i++]=128|(x&63);}else if(x<65536){a[i++]=224|(x>>12);a[i++]=128|((x>>6)&63);a[i++]=128|(x&63);}else{a[i++]=240|(x>>18);a[i++]=128|((x>>12)&63);a[i++]=128|((x>>6)&63);a[i++]=128|(x&63);}}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(s){const a=utf8(s);return{bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}


function validateNative15OriginalPrefix(I) {
  const checks=[];
  function check(name, ok, detail) {
    const c={check:name,passed:!!ok};
    if(!ok&&detail!==undefined)c.detail=detail;
    checks.push(c);return !!ok;
  }
  const stable=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(stable).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";
  const eq=(a,b)=>stable(a)===stable(b);
  const same=(name,a,b)=>check(name,eq(a,b));
  const has=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
  const crcTable=Array.from({length:256},(_,n)=>{let c=n;for(let i=0;i<8;i++)c=c&1?0xedb88320^(c>>>1):c>>>1;return c>>>0;});
  function crc(raw){let c=0xffffffff;for(const b of utf8(raw))c=crcTable[(c^b)&255]^(c>>>8);return ((c^0xffffffff)>>>0).toString(16).padStart(8,"0");}
  function binaryHash(kind,bytes){const head=utf8(kind+" "+bytes.length+"\0"),all=new Uint8Array(head.length+bytes.length);all.set(head);all.set(bytes,head.length);return sha1(all);}
  function gitTree(entries){
    const ordered=entries.map(e=>({name:e.path,key:e.path+(e.type==="tree"?"/":""),mode:e.type==="tree"?"40000":e.mode,sha:e.sha})).sort((a,b)=>a.key<b.key?-1:a.key>b.key?1:0);
    const chunks=ordered.map(e=>{const h=utf8(e.mode+" "+e.name+"\0"),b=new Uint8Array(h.length+20);b.set(h);for(let j=0;j<20;j++)b[h.length+j]=parseInt(e.sha.slice(j*2,j*2+2),16);return b;});
    const body=new Uint8Array(chunks.reduce((n,x)=>n+x.length,0));let off=0;for(const x of chunks){body.set(x,off);off+=x.length;}return binaryHash("tree",body);
  }
  const s=I.scope;
  same("original repository",s.repository,"taco-jpg/p196-algorithm");
  same("original run",s.original_run,51948832002);
  same("original job",s.original_job,160615882341);
  same("attempt",s.attempt,1);
  same("original head",s.original_head,"5f4d64d5b56c921a2e21beba0ed86e087d231f70");
  same("semantic commit",s.semantic_commit,"8389b8bc733380cf35d3370f4a40a9b23a554e86");
  same("semantic subtree",s.semantic_subtree,"aacecb36ed52d00e3fbbd12992e35cc5aec9ed70");
  same("reviewer scope no provider/native/ref/binary reread",[s.fresh_provider_acquisitions,s.native_processes_launched_by_reviewer,s.ref_mutations,s.fresh_binary_object_reads],[0,0,0,0]);
  same("Root owns final admission",s.admission_authority,"Root");
  same("hash helper SHA256 known vector",sha256(utf8("")),"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
  same("hash helper Git blob known vector",pin("").git_blob,"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
  const trees=Object.fromEntries(Object.entries(I.raw_trees).map(([k,v])=>[k,JSON.parse(v)]));
  same("semantic commit returned identity",trees.semantic_commit.sha,s.semantic_commit);
  same("semantic commit primary actual original",trees.semantic_commit.parents.map(x=>x.sha),[s.original_head]);
  same("semantic root attached",trees.semantic_commit.tree.sha,trees.root.sha);
  for(const k of ["root","research","checkpoints","interpretation"]){
    const t=trees[k];check(k+" tree complete",t.truncated===false);
    same(k+" actual Git tree recomputed",gitTree(t.tree),t.sha);
  }
  const edge=(from,path,to)=>same("commit path "+from+"/"+path,trees[from].tree.find(e=>e.path===path)?.sha,trees[to].sha);
  edge("root","research","research");edge("research","checkpoints","checkpoints");edge("checkpoints","serotine91-native15-original-archive-interpretation-20261224","interpretation");edge("interpretation","actual_51948832002_1","payload_recursive");
  const tree=trees.payload_recursive;
  same("actual payload tree identity",tree.sha,s.semantic_subtree);check("payload complete",tree.truncated===false);
  const leaves=tree.tree.filter(e=>e.type==="blob"),byPath=Object.fromEntries(leaves.map(e=>[e.path,e]));
  same("semantic leaves",leaves.length,229);same("distinct paths",Object.keys(byPath).length,229);
  const dirs=["",...tree.tree.filter(e=>e.type==="tree").map(e=>e.path)].sort((a,b)=>b.split("/").length-a.split("/").length);
  for(const d of dirs){
    const pref=d?d+"/":"";
    const children=tree.tree.filter(e=>e.path.startsWith(pref)&&!e.path.slice(pref.length).includes("/")).map(e=>({...e,path:e.path.slice(pref.length)}));
    same("payload subtree recompute "+(d||"."),gitTree(children),d?tree.tree.find(e=>e.path===d).sha:tree.sha);
  }
  const originals=leaves.filter(e=>e.path.startsWith("original/")),texts=originals.filter(e=>!e.path.endsWith(".olean")),objects=originals.filter(e=>e.path.endsWith(".olean"));
  same("original text paths",texts.length,208);same("original objects",objects.length,14);
  const uniqueText=[...new Set(texts.map(e=>e.sha))];
  same("distinct text blobs",uniqueText.length,163);same("raw input blob set",Object.keys(I.raw_original_blobs).sort(),uniqueText.sort());
  const rawPins={};for(const sha of uniqueText){const raw=I.raw_original_blobs[sha];check("raw text string "+sha,typeof raw==="string");rawPins[sha]=pin(raw);same("raw text Git identity "+sha,rawPins[sha].git_blob,sha);}
  const special={projection:["ORIGINAL_RECORD_PROJECTION.json","0b391c0f55baa58a556c493d3f20ddaf321ba602"],blob_readbacks:["BLOB_READBACKS.json","7b3af18b4649773e8c12c381f91da4e2612ec630"],raw_custody_reference:["RAW_CUSTODY_REFERENCE.json","5a6b45ac0e0bd4f162a37bd2c684d8d124dd8dbb"],inventory:["ARCHIVE_INVENTORY.json","cf26b07b0237036568c34063a9601aaec9ab7427"],allowlist_status:["ALLOWLIST_242_STATUS.json","e21d9f9593072addc87290d938de5157badf696c"]};
  const R={};
  for(const [k,[p,b]] of Object.entries(special)){const raw=I.raw_records[k],q=pin(raw);same("record Git identity "+k,q.git_blob,b);same("record attached leaf "+k,byPath[p].sha,b);same("record size "+k,q.bytes,byPath[p].size);R[k]=JSON.parse(raw);}
  const inv=R.inventory,inventory=Object.fromEntries(inv.files.map(e=>[e.path,e]));
  same("archive inventory files",inv.files.length,1330);check("collector recorded complete CRC",inv.complete_crc===true);
  const recorded=Object.fromEntries(R.blob_readbacks.completed_readbacks.map(e=>[e.path,e]));
  same("recorded full readback count",R.blob_readbacks.completed_readbacks.length,228);
  for(const e of leaves){
    if(e.path==="BLOB_READBACKS.json")continue;
    const b=recorded[e.path];check("collector readback present "+e.path,!!b);
    if(!b)continue;same("collector Git leaf "+e.path,b.git_blob_sha1,e.sha);same("collector size leaf "+e.path,b.bytes,e.size);check("collector full readback flag "+e.path,b.full_readback===true);
  }
  for(const e of texts){
    const raw=I.raw_original_blobs[e.sha],p=rawPins[e.sha],a=inventory[e.path.slice(9)],b=recorded[e.path];
    same("text tree bytes "+e.path,p.bytes,e.size);
    check("text inventory present "+e.path,!!a);if(!a)continue;
    same("text original Git "+e.path,a.git_blob_sha1,e.sha);
    same("text original bytes "+e.path,a.bytes,p.bytes);
    same("text independent SHA256 "+e.path,a.sha256,p.sha256);
    same("text independent CRC32 "+e.path,a.crc32,crc(raw));
    same("text readback SHA256 "+e.path,b?.sha256,p.sha256);
  }
  const pathRaw=p=>{const e=byPath[p];if(!e||!has(I.raw_original_blobs,e.sha))throw Error("missing original text "+p);return I.raw_original_blobs[e.sha];};
  const pathJSON=p=>JSON.parse(pathRaw(p));
  const prep="original/r91-q5-whole-parent-fifteen-prepare/packet/",run="original/r91-q5-whole-parent-fifteen-run/",work="/home/runner/work/_temp/r91-q5-whole-parent-fifteen-run/work";
  const ctlRaw=pathRaw(prep+"control.json"),ctl=JSON.parse(ctlRaw),ctlPin=pin(ctlRaw),runCtl=pathJSON(run+"control.json"),input=pathJSON(prep+"provenance/input.json");
  same("prepared control Git",ctlPin.git_blob,"93723032fe34ec90fca8a4c7cb4e0bcdbbb00421");same("prepared control SHA256",ctlPin.sha256,"642a68d9b3d20c2406a5a1bfd597053e9aafdf1308ea6f65b5a46e165ccde627");same("prepared control bytes",ctlPin.bytes,310754);
  same("run control complete semantic identity",runCtl,ctl);same("preflight control complete semantic identity",pathJSON("original/r91-q5-whole-parent-fifteen-preflight/control.json"),ctl);
  same("input module contracts",input.modules,ctl.modules);same("input old dependencies",input.dependencies,ctl.dependencies);same("input runtime",input.runtime,ctl.runtime);
  same("planned module/endpoint/native/old closure scope",input.scope,{new_module_count:15,new_endpoint_count:19,new_native_processes:45,old_module_count:43,old_native_processes:0,project_import_closure_count:58});
  same("input branch",input.expected_branch,"research/serotine91-q5-whole-parent-fifteen-verify-20261224");
  same("control module count",ctl.modules.length,15);same("control full endpoints",ctl.modules.reduce((n,m)=>n+m.endpoints.length,0),19);
  same("control old dependency count",Object.keys(ctl.dependencies).length,43);same("control old native0",[ctl.dependency_compilations,ctl.dependency_replays],[0,0]);
  same("toolchain version",ctl.toolchain,"leanprover/lean4:v4.19.0");same("checker revision",ctl.checker_commit,"e11f65c651edd58d68ba260015d2bfde5102cd7f");
  const fileContracts=Object.entries(ctl.files);same("prepared controlled file count",fileContracts.length,397);
  for(const [p,q] of fileContracts){const a=inventory["r91-q5-whole-parent-fifteen-prepare/packet/"+p];check("controlled original exists "+p,!!a);if(a){same("controlled original bytes "+p,a.bytes,q.bytes);same("controlled original SHA256 "+p,a.sha256,q.sha256);}}


  const extra=I.raw_extra,extraPins={};
  for(const [k,raw] of Object.entries(extra))extraPins[k]=pin(raw);
  const archiveTree=trees.archive_custody_recursive;check("raw archive custody tree complete",archiveTree.truncated===false);same("raw archive custody subtree",archiveTree.sha,"09f3ea6741a03fa62e2983074528df80561ca9a5");
  for(const [k,p] of Object.entries(extraPins)){
    if(k.startsWith("archive/")){const e=archiveTree.tree.find(e=>e.path===k.slice(8));check("archive preserved record exists "+k,!!e);if(e){same("archive preserved record Git "+k,p.git_blob,e.sha);same("archive preserved record bytes "+k,p.bytes,e.size);}}
    else if(k.startsWith("controller/")){const name=k.slice(11),a=inventory["r91-q5-whole-parent-fifteen-prepare/packet/"+name];same("controller original Git "+name,p.git_blob,a.git_blob_sha1);same("controller bytes "+name,p.bytes,ctl.files[name].bytes);same("controller SHA256 "+name,p.sha256,ctl.files[name].sha256);}
  }
  const providerRun=JSON.parse(extra["archive/PROVIDER_RUN.json"]),providerJobs=JSON.parse(extra["archive/PROVIDER_JOBS.json"]),providerArtifacts=JSON.parse(extra["archive/PROVIDER_ARTIFACTS.json"]);
  same("recorded provider run identity",[providerRun.id,providerRun.head_sha,providerRun.run_attempt,providerRun.repository.full_name],[s.original_run,s.original_head,1,s.repository]);
  same("recorded provider terminal run",[providerRun.status,providerRun.conclusion],["completed","failure"]);
  same("recorded one original job",providerJobs.total_count,1);const job=providerJobs.jobs[0];
  same("recorded original job",[job.id,job.run_id,job.run_attempt,job.head_sha,job.status,job.conclusion],[s.original_job,s.original_run,1,s.original_head,"completed","failure"]);
  same("recorded original artifact count",providerArtifacts.total_count,1);const artifact=providerArtifacts.artifacts[0];
  same("recorded artifact identity",[artifact.id,artifact.workflow_run.id,artifact.workflow_run.head_sha],[17912855771,s.original_run,s.original_head]);
  same("recorded artifact ZIP digest",artifact.digest,"sha256:"+inv.outer.sha256);same("recorded ZIP bytes",artifact.size_in_bytes,inv.outer.bytes);
  const acq=JSON.parse(extra["archive/ACQUISITION_ATTEMPT.json"]),transfer=JSON.parse(extra["archive/TRANSFER_RECEIPT.json"]),custody=JSON.parse(extra["archive/RAW_CUSTODY_STATUS.json"]);
  same("collector single original acquisition",[acq.requests_attempted,acq.automatic_retries,acq.job_log_requests],[1,0,0]);
  same("collector single completed transfer",[transfer.original_artifact_requests,transfer.completed_transfers,transfer.job_log_requests],[1,1,0]);
  same("recorded original outer identity transfer",transfer.outer,inv.outer);same("recorded original outer identity custody",custody.actual,inv.outer);
  same("raw custody status",custody.status,"RAW_ORIGINAL_BYTES_PRESERVED_BEFORE_INTERPRETATION");
  same("no collector theorem admission",[custody.new_acceptance,custody.native_acceptance,custody.archive_code_executed],[0,null,false]);
  same("semantic raw custody commit",R.raw_custody_reference.commit,"aa676f87785d0ec942b7a322d0bec89f359e94fa");
  same("semantic raw custody subtree",R.raw_custody_reference.subtree,archiveTree.sha);
  same("raw custody primary",R.raw_custody_reference.sole_parent,s.original_head);
  same("recorded raw custody refs",R.raw_custody_reference.ref_updates,0);
  const driver=extra["controller/whole_parent_fifteen_gate.py"],helper=extra["controller/successor_gate.py"];
  const hs=helper.indexOf("def run_stage("),he=helper.indexOf("\ndef ",hs+1),runStage=helper.slice(hs,he).trimEnd()+"\n";
  const ds=driver.indexOf("            before = h.NATIVE_PROCESSES"),de=driver.indexOf("            result = {",ds),nativeCall=driver.slice(ds,de);
  same("unchanged full run_stage bytes",pin(runStage),{bytes:2118,sha256:"a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2",git_blob:"3c2e6b3470bc02babcb41ac9e3ed7653fb22d9a7"});
  same("unchanged three-call span bytes",pin(nativeCall),{bytes:1015,sha256:"8d6af0750b0ff715a9b51babe27bb7e08f6d2d6941f49318d124b8004b802224",git_blob:"846b4bb0137f4ac7f52d31344bfe15983dceecce"});
  const runtime=pathJSON("original/r91-q5-whole-parent-fifteen-runtime-receipt.json"),runtimeLog=JSON.parse(pathRaw("original/r91-q5-whole-parent-fifteen-runtime.log"));
  same("runtime log exact semantic receipt",runtimeLog,runtime);same("runtime hydrated original accepted bundle",runtime.status,"EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH");
  same("runtime digest binding",[runtime.manifest_sha256,runtime.export_receipt_sha256],[ctl.runtime.manifest_sha256,ctl.runtime.export_receipt_sha256]);
  same("runtime compiler SHA",ctl.runtime.lean_sha256,"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
  same("runtime checker SHA",ctl.runtime.checker_sha256,"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
  same("runtime tool receipt pins",ctl.runtime.tool_receipt_pins,{compiler_sha256:ctl.runtime.lean_sha256,checker_sha256:ctl.runtime.checker_sha256,checker_commit:ctl.checker_commit,runtime_export_receipt_sha256:ctl.runtime.export_receipt_sha256,runtime_manifest_sha256:ctl.runtime.manifest_sha256});
  same("runtime preparation no proof execution",[runtime.native_processes_launched,runtime.runtime_builds,runtime.p196_compilations,runtime.p196_replays,runtime.proof_acceptance_credit],[0,0,0,0,0]);
  same("exact runtime record/file verification totals",[runtime.records_verified,runtime.regular_files_verified],[5145,4672]);
  check("historic runtime catalogue failure not hidden",runtime.source_workflow_catalogue_failure_preserved===true&&runtime.source_workflow_outcomes.outcomes.CATALOG_OUTCOME==="failure");
  const copy=pathJSON(prep+"provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json"),context=pathJSON(prep+"provenance/ACCEPTED_CONTEXT_VALIDATION.json"),sourceValidation=pathJSON(prep+"provenance/SOURCE_VALIDATION.json");
  same("old context receipt exact",copy.contexts,context);same("old semantic43 context",context.semantic_old_count,43);same("old semantic set",context.semantic_old_modules.slice().sort(),Object.keys(ctl.dependencies).sort());
  same("old copied files count",copy.files.length,91);same("old copied modules count",new Set(copy.files.map(x=>x.module)).size,43);
  same("old copy no native/provider replay",[copy.native_processes,copy.dependency_compilations,copy.dependency_replays,copy.provider_proof_archives_downloaded],[0,0,0,0]);
  same("old context no native/provider replay",[context.native_processes,context.dependency_compilations,context.dependency_replays,context.provider_proof_archives_downloaded],[0,0,0,0]);
  same("preserved original context groups count",context.original_context_groups.length,7);
  for(const g of context.original_context_groups){same("old context current native0 "+g.id,g.current_old_native_processes,0);for(const mod of g.selected_current_modules)check("old group selected actual old "+g.id+"/"+mod,has(ctl.dependencies,mod));}
  for(const mod of context.validation_only_source_modules)check("validation-only not a selected old module "+mod,!has(ctl.dependencies,mod));
  for(const f of copy.files){
    const key=f.module+f.suffix,dep=ctl.dependencies[f.module],field=f.suffix===".lean"?"source_sha256":f.suffix===".olean"?"object_sha256":"trace_sha256";
    check("old file has declared dependency "+key,!!dep);same("old dependency copied SHA256 "+key,f.sha256,dep?.[field]);
    const projected=R.projection.copied_old_materials.find(x=>x.module===f.module&&x.suffix===f.suffix);
    check("old material projected "+key,!!projected);if(projected)same("old material locations "+key,projected.locations.length,3);
    for(const loc of ["prepare/packet","preflight","run"]){
      const p="r91-q5-whole-parent-fifteen-"+loc+"/work/"+f.module.replaceAll(".","/")+f.suffix,a=inventory[p],q=projected?.locations.find(x=>x.path===p);
      check("recorded old inventory exists "+loc+"/"+key,!!a);
      if(a){same("recorded old exact bytes "+loc+"/"+key,a.bytes,f.bytes);same("recorded old exact SHA256 "+loc+"/"+key,a.sha256,f.sha256);same("recorded old exact Git "+loc+"/"+key,a.git_blob_sha1,f.git_blob);}
      check("recorded old projection exact "+loc+"/"+key,q?.present===true&&q?.expected_match===true);if(q)same("recorded old projection inventory "+loc+"/"+key,q.actual,a);
    }
  }
  same("source validation scope",[sourceValidation.module_count,sourceValidation.full_endpoint_count,sourceValidation.independent_review_record_count],[15,19,18]);
  same("source validation no native",[sourceValidation.native_processes,sourceValidation.dependency_compilations,sourceValidation.dependency_replays],[0,0,0]);
  for(const pair of [ctl.accepted_imports,ctl.source_authorities]){
    const a=inventory["r91-q5-whole-parent-fifteen-prepare/packet/provenance/"+pair.spec_file];
    check("original specification exists "+pair.spec_file,!!a);if(a){same("original specification bytes "+pair.spec_file,a.bytes,pair.spec.bytes);same("original specification SHA256 "+pair.spec_file,a.sha256,pair.spec.sha256);same("original specification Git "+pair.spec_file,a.git_blob_sha1,pair.spec.git_blob);}
  }
  const preparation=pathJSON("original/r91-q5-whole-parent-fifteen-prepare/preparation.json"),preflight=pathJSON("original/r91-q5-whole-parent-fifteen-preflight/result.json");
  same("preparation original identity",[preparation.source_commit,preparation.workflow_run],[s.original_head,String(s.original_run)]);same("preparation control digest",preparation.control_sha256,ctlPin.sha256);
  same("preparation 43 old91 files",[preparation.copied_old_module_count,preparation.copied_old_file_count],[43,91]);
  same("preparation native0",[preparation.native_processes,preparation.dependency_compilations,preparation.dependency_replays,preparation.provider_proof_archives_downloaded],[0,0,0,0]);
  same("preparation exact ordered modules",preparation.modules,ctl.modules.map(m=>m.module));
  same("preflight no admission",[preflight.status,preflight.native_processes,preflight.accepted_modules.length],["PREPARED_ONLY",0,0]);same("preflight full planned endpoints",preflight.endpoints,ctl.modules.flatMap(m=>m.endpoints));same("preflight ordered modules",preflight.modules,ctl.modules.map(m=>m.module));
  const jobOut=pathJSON("original/r91-q5-whole-parent-fifteen-job-outcomes.json");
  same("job outcomes original identity",[jobOut.source_commit,jobOut.workflow_run,jobOut.workflow_attempt,jobOut.repository],[s.original_head,String(s.original_run),"1",s.repository]);
  same("job actual outcomes",jobOut.outcomes,{PREPARE_OUTCOME:"success",RUNTIME_OUTCOME:"success",NATIVE_OUTCOME:"failure"});
  same("job recorder no acceptance or publisher",[jobOut.canonical_acceptance_claimed,jobOut.publisher_executed,jobOut.native_processes_launched_by_this_recorder],[false,false,0]);


  function cleanLean(src){
    let out="",i=0,block=0,line=false,str=false;
    while(i<src.length){const a=src[i],b=src[i+1];
      if(line){if(a==="\n"){line=false;out+="\n";}else out+=" ";i++;continue;}
      if(block){if(a==="/"&&b==="-"){block++;out+="  ";i+=2;}else if(a==="-"&&b==="/"){block--;out+="  ";i+=2;}else{out+=a==="\n"?"\n":" ";i++;}continue;}
      if(str){if(a==="\\"){out+="  ";i+=2;}else if(a==='"'){str=false;out+=" ";i++;}else{out+=a==="\n"?"\n":" ";i++;}continue;}
      if(a==="-"&&b==="-"){line=true;out+="  ";i+=2;}else if(a==="/"&&b==="-"){block=1;out+="  ";i+=2;}else if(a==='"'){str=true;out+=" ";i++;}else{out+=a;i++;}
    }return out;
  }
  function binderNames(prefix){
    let p=0,names=[];
    while(p<prefix.length){
      while(/\s/.test(prefix[p]||"")&&p<prefix.length)p++;
      if(!["(","{","["].includes(prefix[p]))break;
      const start=p,stack=[prefix[p]],close={"(":")","{":"}","[":"]"};p++;
      while(p<prefix.length&&stack.length){const c=prefix[p];if(["(","{","["].includes(c))stack.push(c);else if(c===close[stack[stack.length-1]])stack.pop();p++;}
      const inner=prefix.slice(start+1,p-1),ix=inner.indexOf(":");if(ix>=0)names.push(...inner.slice(0,ix).trim().split(/\s+/).filter(Boolean));
    }return names;
  }
  function axiomOutput(raw){
    const map={},order=[],re=/'([^']+)'\s+(?:depends on axioms:\s*\[([\s\S]*?)\]|does not depend on any axioms)/g;let m;
    while((m=re.exec(raw))){order.push(m[1]);map[m[1]]=m[2]===undefined?[]:m[2].split(",").map(x=>x.trim()).filter(Boolean);}
    return {map,order,residue:raw.replace(re,"").trim()};
  }
  const moduleRows=[],endpointRows=[],stageRows=[],sourceRows=[],priorResults=[],successAxioms=new Set(["propext","Classical.choice","Quot.sound"]);
  const projection=R.projection,finalResult=pathJSON(run+"result.json"),progress=pathJSON(run+"progress.json");
  same("original final run failed status",finalResult.status,"FAILED");
  same("original accepted prefix length",finalResult.accepted_modules.length,14);
  same("original native attempts total",finalResult.native_processes,43);
  same("original failure module",finalResult.failed_module,ctl.modules[14].module);
  same("original final run identity",[finalResult.source_commit,finalResult.workflow_run],[s.original_head,String(s.original_run)]);
  same("original progress status and completed count",[progress.status,progress.native_processes,progress.accepted_modules.length,progress.next_module],["IN_PROGRESS",42,14,ctl.modules[14].module]);
  same("progress completed prefix exact",progress.accepted_modules,finalResult.accepted_modules);
  same("collector projected prefix exact",projection.reported_prefix,finalResult.accepted_modules);
  same("collector projected original failure",projection.reported_failed_module,ctl.modules[14].module);
  same("projection modules",projection.modules.length,15);
  check("collector projection explicitly not acceptance",projection.reported_prefix_is_not_collector_acceptance===true);
  same("collector projection no execution/admission",[projection.native_processes_launched,projection.old_native_processes_launched,projection.new_acceptance],[0,0,0]);
  same("collector failed data observations",projection.failed_observations,[]);
  const compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean",checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker";
  for(let i=0;i<ctl.modules.length;i++){
    const m=ctl.modules[i],short=m.module.split(".").pop(),base=run+"modules/"+String(i).padStart(2,"0")+"-"+short+"/",localBase="/home/runner/work/_temp/r91-q5-whole-parent-fifteen-run/modules/"+String(i).padStart(2,"0")+"-"+short;
    const sourcePath=run+"work/"+m.module.replaceAll(".","/")+".lean",originalSourcePath=prep+"work/"+m.module.replaceAll(".","/")+".lean",source=pathRaw(sourcePath),sp=pin(source),audit=pathRaw(prep+m.audit_path),ap=pin(audit),modProjection=projection.modules[i];
    same("source current pin "+i,[sp.bytes,sp.sha256],[m.source_bytes,m.source_sha256]);
    same("source original/runtime exact "+i,source,pathRaw(originalSourcePath));
    same("source authority Git "+i,sp.git_blob,m.source_origin.source_blob);
    same("audit original pin "+i,[ap.bytes,ap.sha256,ap.git_blob],[m.audit_bytes,m.audit_sha256,m.source_origin.audit_blob]);
    same("actual imported audit exact "+i,pathRaw(base+"ImportedAudit.lean"),audit);
    same("explicit type example count "+i,m.type_examples.length,m.endpoints.length);
    same("batched complete audit layout "+i,[m.audit_layout,m.audit_query_order],["batched","examples_then_queries"]);
    const expectedAudit=m.audit_header+m.type_examples.join("\n")+"\n"+m.endpoints.map(n=>"#print axioms "+n+"\n").join("");
    same("independent full audit render "+i,audit,expectedAudit);
    same("module-specific control exact "+i,pathJSON(base+"evidence/control.json"),m);
    same("source origin exact original control "+i,ctl.source_origins[m.module],m.source_origin);
    const v=sourceValidation.modules[i];same("source validator ordered module "+i,v.module,m.module);same("source validator literal source "+i,v.source,sp);same("source validator literal audit "+i,v.audit,ap);
    same("source validator packet provenance "+i,v.packet,{bytes:m.source_origin.packet_bytes,sha256:m.source_origin.packet_sha256,git_blob:m.source_origin.packet_blob});
    same("source validator full endpoint count "+i,v.full_endpoint_count,m.endpoints.length);same("source validator reviews "+i,v.review_blobs,m.source_origin.review_blobs);
    same("source public namespace "+i,/^namespace\s+([^\n]+)$/m.exec(source)?.[1].trim(),m.module);
    const clean=cleanLean(source),imports=[...clean.matchAll(/^import\s+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
    same("literal imports "+i,imports,m.imports);
    for(const imp of imports)check("import topological old/prior "+i+"/"+imp,has(ctl.dependencies,imp)||ctl.modules.slice(0,i).some(x=>x.module===imp));
    check("source no holes/custom axioms/unsafe "+i,!/\b(?:sorry|admit|sorryAx|unsafe)\b|^\s*(?:private\s+)?axiom\b/m.test(clean));
    const auditClean=cleanLean(audit);check("audit no holes or unsafe "+i,!/\b(?:sorry|admit|sorryAx|unsafe)\b|^\s*(?:private\s+)?axiom\b/m.test(auditClean));
    const publicNames=[...clean.matchAll(/^theorem\s+([^\s(:]+)/gm)].map(x=>m.module+"."+x[1]);
    same("all public theorem names exact "+i,publicNames,m.endpoints);
    same("all complete audit examples "+i,[...auditClean.matchAll(/^example\b/gm)].length,m.endpoints.length);
    const namespaceStack=[],sourcePrints=[];
    for(const line of clean.split("\n")){
      const ns=/^namespace\s+(\S+)\s*$/.exec(line),end=/^end(?:\s+(\S+))?\s*$/.exec(line),query=/^#print axioms (\S+)\s*$/.exec(line);
      if(ns)namespaceStack.push(ns[1]);
      if(query)sourcePrints.push(query[1].includes(".")?query[1]:namespaceStack.join(".")+"."+query[1]);
      if(end&&namespaceStack.length)namespaceStack.pop();
    }
    same("source axiom queries resolve all exact endpoints "+i,sourcePrints,m.endpoints);
    for(let j=0;j<m.endpoints.length;j++){
      const endpoint=m.endpoints[j],name=endpoint.slice(m.module.length+1),start=source.indexOf("theorem "+name),body=source.indexOf(":= by",start),header=source.slice(start,body),ex=m.type_examples[j],exClean=cleanLean(ex);
      check("public declaration body found "+i+"/"+j,start>=0&&body>start);
      check("type audit exact endpoint application "+i+"/"+j,ex.includes(endpoint));
      const actualParams=binderNames(cleanLean(header).slice(("theorem "+name).length)),auditParams=binderNames(exClean.slice(exClean.indexOf("example")+7));
      same("public parameter order matches full type audit "+i+"/"+j,actualParams,auditParams);
      if(i<14)endpointRows.push({module_index:i,endpoint,source:sp,audit:ap,public_parameter_names:actualParams,public_header:header,full_type_example:ex,full_type_example_pin:pin(ex)});
    }
    same("projection source module index "+i,[modProjection.index,modProjection.module,modProjection.full_endpoint_count],[i,m.module,m.endpoints.length]);
    same("projection no module admission "+i,modProjection.acceptance_claimed,false);
    const depRaw=pathRaw(base+"evidence/dependency-reuse.json"),dep=JSON.parse(depRaw),dp=pin(depRaw);
    same("module old snapshot exact "+i,dep.original_dependencies,ctl.dependencies);
    same("module prior targets exact "+i,dep.accepted_prior_targets,priorResults);
    same("module dependency native0 "+i,[dep.dependency_compilations,dep.dependency_replays],[0,0]);
    const stageKinds=i<14?["compile","replay","audit"]:["compile"],records=[];
    for(const stage of stageKinds){
      const rp=base+"evidence/"+stage+".json",lp=base+"evidence/"+stage+".log",recRaw=pathRaw(rp),log=pathRaw(lp),r=JSON.parse(recRaw),rpin=pin(recRaw),lpin=pin(log),expectedObject=work+"/"+m.module.replaceAll(".","/")+".olean";
      const command=stage==="compile"?[compiler,"-DwarningAsError=true","-j1","-o",expectedObject,work+"/"+m.module.replaceAll(".","/")+".lean"]:stage==="replay"?[checker,"-v",m.module]:[compiler,"-DwarningAsError=true","-j1",localBase+"/ImportedAudit.lean"];
      same("exact original command "+i+"/"+stage,r.command,command);
      same("stage controlled environment "+i+"/"+stage,[r.cwd,r.LEAN_PATH,r.LEAN_NUM_THREADS],[work,work,"1"]);
      same("stage limits "+i+"/"+stage,r.limits,{cpu_seconds:1200,memory_bytes:8589934592,wall_seconds:1200});
      same("stage immutable bindings "+i+"/"+stage,[r.source_sha256,r.audit_source_sha256,r.dependency_reuse_sha256,r.log_sha256],[sp.sha256,ap.sha256,dp.sha256,lpin.sha256]);
      same("stage status "+i+"/"+stage,[r.stage,r.status,r.exit_code],[stage,i<14?"PASS":"FAIL",i<14?0:1]);
      check("bounded original stage duration "+i+"/"+stage,Number.isFinite(r.seconds)&&r.seconds>=0&&r.seconds<=1200);
      check("no stage launch or binding error "+i+"/"+stage,!has(r,"launch_error")&&!has(r,"binding_error"));
      const projected=modProjection.stages.find(x=>x.stage===stage);
      same("projected original receipt exact "+i+"/"+stage,projected?.record,r);same("projected original stage paths "+i+"/"+stage,[projected?.receipt_path,projected?.log_path],[rp.slice(9),lp.slice(9)]);
      same("projected original stage custody "+i+"/"+stage,[projected?.receipt_custody,projected?.log_custody,projected?.acceptance_claimed],["PRESENT_EXACT","PRESENT_EXACT",false]);
      if(i<14){
        const op=modProjection.object,treeObject=byPath["original/"+op.path],recordedObject=recorded["original/"+op.path],originalObject=inventory[op.path];
        same("stage same object digest "+i+"/"+stage,r.object_sha256,op.sha256);same("stage same object bytes "+i+"/"+stage,r.object_bytes,op.bytes);
        if(stage!=="compile")same("stage exact input object "+i+"/"+stage,r.input_object_sha256,op.sha256);
        check("original object tree exists "+i+"/"+stage,!!treeObject);
        if(treeObject){same("object original tree Git "+i+"/"+stage,treeObject.sha,op.git_blob_sha1);same("object original tree bytes "+i+"/"+stage,treeObject.size,op.bytes);}
        same("object original inventory "+i+"/"+stage,originalObject,op);
        same("object recorded full readback SHA "+i+"/"+stage,recordedObject?.sha256,op.sha256);
        same("object recorded full readback Git "+i+"/"+stage,recordedObject?.git_blob_sha1,op.git_blob_sha1);
        check("object recorded full readback true "+i+"/"+stage,recordedObject?.full_readback===true);
        if(stage==="replay")same("exact checker replay log "+i,log,"replaying "+m.module+"\n");
        else{
          const parsed=axiomOutput(log);
          same("axiom log complete endpoint order "+i+"/"+stage,parsed.order,m.endpoints);same("axiom log no other diagnostics "+i+"/"+stage,parsed.residue,"");
          for(const [ep,ax] of Object.entries(parsed.map)){check("axioms allowed "+i+"/"+stage+"/"+ep,ax.every(x=>successAxioms.has(x)));check("axioms unique "+i+"/"+stage+"/"+ep,new Set(ax).size===ax.length);}
          if(stage==="audit")for(const row of endpointRows.filter(x=>x.module_index===i))row.axioms=parsed.map[row.endpoint];
        }
        stageRows.push({module_index:i,module:m.module,stage,receipt_path:rp,receipt:rpin,log_path:lp,log:lpin,record:r});
      }
      records.push(r);
    }
    sourceRows.push({index:i,module:m.module,source:sp,audit:ap,endpoints:m.endpoints,source_packet:m.source_origin.packet_blob,independent_source_reviews:m.source_origin.review_blobs,imports});
    if(i<14){
      const resultPath=base+"result.json",resultRaw=pathRaw(resultPath),result=JSON.parse(resultRaw),resultPin=pin(resultRaw),aggregate=finalResult.accepted_modules[i],obj=modProjection.object;
      same("successful result status "+i,result.status,"STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS");
      same("successful result module "+i,result.module,m.module);
      same("successful result source/audit/object "+i,[result.source_sha256,result.audit_sha256,result.object_sha256,result.object_bytes],[sp.sha256,ap.sha256,obj.sha256,obj.bytes]);
      same("successful result original controls "+i,[result.control_sha256,result.driver_sha256,result.source_commit,result.workflow_run],[ctlPin.sha256,ctl.files["whole_parent_fifteen_gate.py"].sha256,s.original_head,String(s.original_run)]);
      same("successful result exact records "+i,result.records,records);same("successful result exact endpoints "+i,result.endpoints,m.endpoints);
      same("successful result full type contract "+i,result.explicit_type_examples,m.type_examples);
      same("successful result full type count "+i,result.full_type_examples,m.endpoints.length);
      same("successful result native3 old0 "+i,[result.native_processes,result.dependency_compilations,result.dependency_replays],[3,0,0]);
      same("successful result original source packet "+i,result.original_source_packet_blob,m.source_origin.packet_blob);
      same("successful result current source reviews "+i,result.independent_source_review_blobs,m.source_origin.review_blobs);
      same("successful result primary review "+i,result.independent_source_review_blob,m.source_origin.review_blob);
      same("successful result original source owner "+i,result.original_source_commit,m.original_source_commit);
      same("successful result audited axioms "+i,result.axioms,axiomOutput(pathRaw(base+"evidence/audit.log")).map);
      same("compile/audit axiom identity "+i,axiomOutput(pathRaw(base+"evidence/compile.log")).map,result.axioms);
      same("aggregate exact complete result "+i,aggregate,{...result,result_path:"modules/"+String(i).padStart(2,"0")+"-"+short+"/result.json",result_sha256:resultPin.sha256});
      same("projection exact complete result "+i,modProjection.original_reported_result,result);
      same("original target trace absence "+i,modProjection.trace,null);
      priorResults.push({module:m.module,source_sha256:sp.sha256,object_sha256:obj.sha256,result_sha256:resultPin.sha256});
      const moduleRow={index:i,module:m.module,endpoints:m.endpoints,full_endpoint_count:m.endpoints.length,source:sp,audit:ap,object:{bytes:obj.bytes,sha256:obj.sha256,git_blob:obj.git_blob_sha1,crc32:obj.crc32,path:"original/"+obj.path,byte_validation_basis:"Recorded collector complete original-byte readback; independently bound to tree, original inventory, and all three stage receipts. No fresh binary read by reviewer."},trace:null,result:{...resultPin,path:resultPath},dependency_snapshot:{...dp,path:base+"evidence/dependency-reuse.json"},prior_targets:dep.accepted_prior_targets,records:stageRows.filter(x=>x.module_index===i),original_context_count:43,dependency_compilations:0,dependency_replays:0,status:"ORIGINAL_THREE_STAGE_PASS_VALIDATED_ROOT_ADMISSION_PENDING"};
      moduleRows.push(moduleRow);for(const row of endpointRows.filter(x=>x.module_index===i)){row.object=moduleRow.object;row.original_result=resultPin;row.stage_receipts=moduleRow.records.map(x=>({stage:x.stage,receipt:x.receipt,log:x.log}));}
    }
  }


  const allow=R.allowlist_status; same("original export allowlist count",allow.length,242);
  const present=allow.filter(x=>x.status==="PRESENT_EXACT"),absent=allow.filter(x=>x.status==="ABSENT_FROM_ORIGINAL_ARCHIVE");
  same("allowlisted original present count",present.length,222);same("allowlisted absent count",absent.length,20);
  same("exact published original paths",present.map(x=>x.publication_path).sort(),originals.map(x=>x.path).sort());
  for(const e of present){
    const leaf=byPath[e.publication_path],a=inventory[e.path];
    same("allowlist original/publication mapping "+e.index,e.publication_path,"original/"+e.path);
    same("allowlist original Git binding "+e.index,[e.git_blob_sha1,leaf.sha,a.git_blob_sha1],[leaf.sha,leaf.sha,leaf.sha]);
    same("allowlist original bytes binding "+e.index,[e.bytes,leaf.size,a.bytes],[leaf.size,leaf.size,leaf.size]);
    same("allowlist original SHA binding "+e.index,e.sha256,a.sha256);same("allowlist original CRC binding "+e.index,e.crc32,a.crc32);
  }
  for(const e of absent){check("absent not published "+e.path,!has(byPath,"original/"+e.path));check("absent not in original inventory "+e.path,!has(inventory,e.path));}
  const failed=ctl.modules[14],failBase=run+"modules/14-"+failed.module.split(".").pop()+"/",failureReceipt=pathJSON(failBase+"evidence/compile.json"),failureLog=pathRaw(failBase+"evidence/compile.log"),failureResult=pathJSON(failBase+"result.json");
  same("failed original result status",failureResult.status,"FAILED");same("failed original result identity",[failureResult.module,failureResult.source_commit,failureResult.workflow_run],[failed.module,s.original_head,String(s.original_run)]);
  same("failed original result exact projection",failureResult,projection.modules[14].original_reported_result);
  same("failed compile stops before completed append",failureResult.completed_records,[]);
  same("failed result total processes",failureResult.native_processes_total,43);
  same("failed original diagnostic pin",pin(failureLog),{bytes:2627,sha256:"8d5d0c1d4bfce576abcefa15ea97c55d0f53bb2df95efeb40024d2ead3658969",git_blob:"b0b9140b556e5ad699b410581b3d93fdd93d2883"});
  same("failed original exact error positions",[...failureLog.matchAll(/\.lean:(\d+):(\d+): error:/g)].map(x=>[Number(x[1]),Number(x[2])]),[[270,24],[271,24],[272,24]]);
  check("failed original sorryAx explicitly excluded",failureLog.includes("sorryAx"));
  same("failed original object absent",projection.modules[14].object,null);same("failed original trace absent",projection.modules[14].trace,null);
  check("failed compile contains no object identity",!has(failureReceipt,"object_sha256")&&!has(failureReceipt,"object_bytes"));
  for(const stage of ["replay","audit"]){const q=projection.modules[14].stages.find(x=>x.stage===stage);same("failed target subsequent stage absent "+stage,[q.record,q.receipt_custody,q.log_custody],[null,"ABSENT_FROM_ORIGINAL_ARCHIVE","ABSENT_FROM_ORIGINAL_ARCHIVE"]);}
  same("proposed successful modules",moduleRows.length,14);same("proposed successful endpoints",endpointRows.length,18);same("proposed successful stages",stageRows.length,42);
  same("unique proposed endpoint identities",new Set(endpointRows.map(x=>x.endpoint)).size,18);
  check("failed module excluded from proposal",moduleRows.every(x=>x.module!==failed.module)&&endpointRows.every(x=>x.module_index<14));
  same("completed stage multiset",["compile","replay","audit"].map(k=>stageRows.filter(x=>x.stage===k).length),[14,14,14]);
  same("final completed source closure",new Set([...Object.keys(ctl.dependencies),...moduleRows.map(m=>m.module)]).size,57);
  const oldTable=Object.keys(ctl.dependencies).map(module=>({module,descriptor:ctl.dependencies[module],copied_files:copy.files.filter(f=>f.module===module),original_context_groups:context.original_context_groups.filter(g=>g.selected_current_modules.includes(module)).map(g=>g.id),old_native_processes:0}));
  const failedChecks=checks.filter(x=>!x.passed),ok=failedChecks.length===0;
  const qualifications=[
    "This is independent validation of preserved original Native15 data, not a new native run or theorem admission. Root alone can admit the proposed prefix.",
    "All 208 original text paths were independently rehashed from 163 complete immutable Git blob readbacks. The repro bundle contains those exact raw texts, not only derived records.",
    "All 14 object SHA256/CRC/size/Git identities are independently cross-bound to original stage receipts, inventory, actual committed object leaves, and the collector's recorded complete binary readbacks. This reviewer did not reread the binary object bodies.",
    "The original ZIP's complete-byte identity and full CRC are recorded collector facts. This reviewer did not download, reconstruct, reopen, or execute the archive and made no provider-original request.",
    "The 43 old modules and 91 source/object/trace materials retain their prior accepted descriptors and exact recorded prepare/preflight/run identities. No old native compilation or replay was performed.",
    "The original fifteen-target plan had 19 endpoints and 45 planned native stages. Its actual record contains 42 successful stages plus one failed compile: only the first14/full18 are proposed.",
    "The fifteenth target's failed original source, all three omega diagnostics, sorryAx output, absent object/replay/audit, and failed aggregate run status remain explicit. The later repaired source is outside this admission proposal.",
    "Full-type assurance uses the exact original explicit imported examples, byte-identical audit rendering, matching original compiled source, and successful original audit receipts. This data review does not claim a new Lean elaboration.",
    "Every successful target has no recorded .trace file; no trace is synthesized or required to replace its original .olean identity.",
    "The original runtime catalogue failure is retained as history; the exact accepted toolchain/checker/runtime hydration and proof-stage guards remain bound.",
    "Existing independent mathematical source-review references are preserved as source provenance. This report validates their exact source bindings and the new original outcomes rather than repeating all mathematical reviews."
  ];
  return {schema:"p196-native15-original-prefix-admission-proposal-v1",status:ok?"INDEPENDENT_ORIGINAL_PREFIX_DATA_VALIDATION_PASS_ROOT_ADMISSION_PENDING":"INDEPENDENT_ORIGINAL_PREFIX_DATA_VALIDATION_FAIL",reviewer:"direct196_frontier",scope:s,summary:{checks:checks.length,passed:checks.length-failedChecks.length,failed:failedChecks.length,proposed_module_count:moduleRows.length,proposed_full_endpoint_count:endpointRows.length,original_successful_stage_count:stageRows.length,original_attempted_stage_count:43,excluded_failed_module:failed.module,original_text_paths:208,independently_read_distinct_text_blobs:163,recorded_binary_object_count:14,fresh_binary_reads:0,semantic_old_modules:43,old_material_files:91,old_native_processes:0,completed_import_closure:57,new_acceptance:0,provider_original_acquisitions:0,native_processes_launched:0,ref_mutations:0},custody:{semantic_commit:s.semantic_commit,semantic_path:s.semantic_path,semantic_subtree:s.semantic_subtree,raw_archive_commit:R.raw_custody_reference.commit,raw_archive_subtree:R.raw_custody_reference.subtree,raw_outer:inv.outer,prepared_control:ctlPin,projection:pin(I.raw_records.projection),recorded_binary_readbacks:pin(I.raw_records.blob_readbacks),original_head:s.original_head,original_run:s.original_run,original_job:s.original_job,attempt:1},runtime:{declared:ctl.runtime,hydration_receipt:pin(pathRaw("original/r91-q5-whole-parent-fifteen-runtime-receipt.json")),original_compiler_path:compiler,original_checker_path:checker,toolchain:ctl.toolchain,checker_commit:ctl.checker_commit,run_stage_span:pin(runStage),three_call_span:pin(nativeCall),limits:{cpu_seconds:1200,memory_bytes:8589934592,wall_seconds:1200},threads:1},proposal:{status:"PENDING_ROOT_ADMISSION",modules:moduleRows,endpoints:endpointRows,stages:stageRows,original_context:context,old43:oldTable,excluded:{index:14,module:failed.module,source:sourceRows[14].source,audit:sourceRows[14].audit,compile_receipt:{...pin(pathRaw(failBase+"evidence/compile.json")),record:failureReceipt},compile_log:pin(failureLog),result:{...pin(pathRaw(failBase+"result.json")),record:failureResult},missing:["object","trace","replay_receipt","replay_log","audit_receipt","audit_log"],acceptance_credit:0}},source_contracts:sourceRows,qualifications,failed_checks:failedChecks,checks};
}

