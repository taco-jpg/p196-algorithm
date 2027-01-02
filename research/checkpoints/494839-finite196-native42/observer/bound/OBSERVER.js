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

const EXPECTED_PLAN={"git_blob":"b46b0107b7f1b1bc5f7c23512080dda600d17fd0","bytes":1124597,"sha256":"49ce8f7e75c4bb055b0fe759f3564177018911de87aff7387adf33e8e4746332"};
async function observeFinite196Native42(planRaw,input,readMember){
 const checks=[],findings=[],states=[],candidates=[];
 const check=(name,ok,detail)=>{checks.push({name,pass:!!ok});if(!ok)findings.push({check:name,...(detail===undefined?{}:{detail})});return!!ok;};
 const eq=(name,a,b)=>check(name,equal(a,b));
 const ref={};let plan,run,job,result,inventory,memberPins=new Map(),memberBytes=new Map(),docs=new Map(),complete=false,restored=false;
 const safePin=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
 const finish=status=>({schema:"P196_FINITE196_NATIVE42_OBSERVATION_V1",status:findings.length?"INVALID_EVIDENCE":status,comparisons:checks.length,findings,checks,plan:EXPECTED_PLAN,documents:ref,run_id:run?.id,job_id:job?.id,head:run?.head_sha,complete_batch:complete,restored_providers:restored?plan.counts.copied_providers:0,selected_sources:plan?.targets.length||0,source_dispositions:states,admitted_candidates:findings.length?[]:candidates,admitted_source_count:findings.length?0:candidates.length,admitted_full_types:findings.length?0:candidates.reduce((n,r)=>n+r.public_type_count,0),admitted_ordered_audits:findings.length?0:candidates.reduce((n,r)=>n+r.ordered_audits.length,0),all_current_members_read:memberBytes.size===inventory?.files?.length,current_member_count:memberBytes.size,actual_native_or_provider_execution_by_observer:0,old_original_endpoint_requests:0,qualification:"Pure observation candidates only. Root owns admission; incomplete output is never called a complete source partition."});
 try{
   eq("exact immutable observer plan",textPin(planRaw),EXPECTED_PLAN);plan=JSON.parse(planRaw);
   eq("plan schema",plan.schema,"P196_FINITE196_NATIVE42_OBSERVER_PLAN_V1");eq("input schema",input.schema,"P196_FINITE196_NATIVE42_OBSERVER_INPUT_V1");
   if(findings.length)return finish("INVALID_EVIDENCE");
   function document(name){const d=input.documents?.[name];
     if(!check("whole document present "+name,d&&typeof d.raw==="string"&&safePin(d.pin)))throw Error("Missing whole document "+name);
     eq("whole document identity "+name,textPin(d.raw),d.pin);ref[name]=d.pin;return JSON.parse(d.raw);}
   run=document("run");const jobs=document("jobs");result=document("result");inventory=document("inventory");
   const activation=document("activation"),custody=document("custody");
   eq("native run id",run.id,plan.expected_run.id);eq("native head",run.head_sha,plan.expected_run.head);
   eq("native repository",run.repository?.full_name,plan.repository);eq("native branch",run.head_branch,"main");
   eq("native event",run.event,"push");eq("native workflow path",run.path,plan.workflow_path);
   eq("native attempt",run.run_attempt,1);eq("native run number",run.run_number,1);eq("native terminal run",run.status,"completed");
   check("native terminal conclusion",["success","failure","cancelled","timed_out"].includes(run.conclusion));
   check("one exact native job",Array.isArray(jobs.jobs)&&jobs.jobs.length===1);
   if(jobs.total_count!==undefined)eq("reported native job count",jobs.total_count,1);
   job=jobs.jobs?.[0];if(!job)throw Error("Missing sole native job");
   eq("native job run",job.run_id,run.id);if(job.head_sha!==undefined)eq("reported native job head",job.head_sha,run.head_sha);eq("native job name",job.name,plan.expected_run.job_name);
   eq("native terminal job",job.status,"completed");check("native job identifier",Number.isSafeInteger(job.id)&&job.id>0);
   if(job.run_attempt!==undefined)eq("native job attempt",job.run_attempt,1);
   const step=(job.steps||[]).find(s=>s.name===plan.expected_run.source_step);
   check("sole source step",!!step&&(job.steps||[]).filter(s=>s.name===plan.expected_run.source_step).length===1);
   eq("original activation pin",ref.activation,plan.frozen.activation);eq("original activation whole object",activation,plan.original_activation);
   eq("activation stage",activation.stage_commit,plan.expected_run.stage);
   eq("activation controller",activation.controller,plan.frozen.controller);eq("activation manifest",activation.manifest,plan.frozen.manifest);
   eq("activation workflow",activation.workflow,plan.frozen.workflow);eq("activation peer",activation.peer,plan.frozen.control_peer);eq("activation release",activation.release,plan.frozen.release);
   eq("Root custody schema",custody.schema,"P196_ROOT_NATIVE42_ORIGINAL_CUSTODY_V1");eq("Root custody status",custody.status,"COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING");
   eq("exact Root custody immutable pin",ref.custody,plan.current_original_evidence.custody);eq("complete original Root custody record",custody,plan.current_original_evidence.custody_record);
   eq("Root custody origin",custody.origin,{run_id:run.id,job_id:job.id,head:run.head_sha,stage:plan.expected_run.stage,attempt:1,run_number:1});
   for(const name of ["run","jobs","result","inventory"])eq("Root authenticated document "+name,custody[name],ref[name]);
   eq("Root authenticated published activation",custody.activation_published,ref.activation);eq("Root saved activation identity",custody.activation_saved,plan.current_original_evidence.activation_saved);eq("Root activation values equal",custody.activation_values_equal,true);
   check("saved original job-log pin",safePin(custody.original_log));eq("sole original job-log request",custody.original_log_requests,1);check("saved original log-entry pin",safePin(custody.log_entry));
   eq("whole current-member readback pin",custody.member_readback,plan.current_original_evidence.whole_member_readback);eq("current original member count",custody.current_members,inventory.files.length);eq("current original byte count",custody.current_bytes,inventory.total_bytes);
   eq("original physical checkpoint",custody.physical_checkpoint,plan.current_original_evidence.physical_checkpoint);eq("original physical path readback",custody.physical_readback,plan.current_original_evidence.physical_readback);
   eq("original result pin",custody.result,ref.result);eq("original result complete bytes",textPin(input.documents.result.raw),custody.result);eq("original tree custody",custody.raw_tree,result.raw_tree);
   eq("prior provider compiler invocations",custody.prior_provider_compiler_invocations,0);eq("Root current custody findings",custody.findings,[]);

   eq("native result schema",result.schema,"P196_FINITE196_NATIVE42_RESULT_V1");eq("native result run",result.run_id,run.id);
   eq("native result head",result.head,run.head_sha);eq("native result attempt",result.attempt,1);eq("native result run number",result.run_number,1);
   eq("native result controller",result.controller,plan.frozen.controller);eq("native result manifest",result.manifest,plan.frozen.manifest);eq("native result inventory",result.inventory,ref.inventory);
   check("native exit code",result.native_exit_code===0||result.native_exit_code===1);
   eq("native result disposition",result.status,result.native_exit_code===0?"PASS":"NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE");
   eq("native source-step disposition",step?.conclusion,result.native_exit_code===0?"success":"failure");eq("native source-step completed",step?.status,"completed");
   eq("runner ref mutations",result.git_ref_changes,0);eq("old native endpoint requests",result.old_original_endpoint_requests,0);
   eq("inventory schema",inventory.schema,"P196_FINITE196_NATIVE42_ORIGINAL_MEMBER_INVENTORY_V1");eq("inventory status",inventory.status,"ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED");
   eq("inventory native run",inventory.run_id,run.id);eq("inventory native head",inventory.head,run.head_sha);eq("inventory native exit",inventory.native_exit_code,result.native_exit_code);
   eq("inventory raw tree",inventory.raw_tree,result.raw_tree);check("immutable evidence tree",/^[0-9a-f]{40}$/.test(result.raw_tree));
   eq("no recursive prior binaries",inventory.prior_provider_binaries_in_current_artifact,0);eq("prior qualification unchanged",inventory.prior_provider_qualification_unchanged,true);
   check("finite complete member inventory",Array.isArray(inventory.files)&&inventory.files.length>0&&inventory.files.length<=512);
   if(!Array.isArray(inventory.files))throw Error("Missing current inventory");
   eq("inventory member count",inventory.file_count,inventory.files.length);eq("result member count",result.members,inventory.files.length);
   eq("inventory unique count",inventory.unique_blob_count,new Set(inventory.files.map(r=>r.pin?.git_blob)).size);
   eq("inventory byte count",inventory.total_bytes,inventory.files.reduce((n,r)=>n+(r.pin?.bytes||0),0));
   check("bounded current bytes",Number.isSafeInteger(inventory.total_bytes)&&inventory.total_bytes<=512*1024**2);
   for(const row of inventory.files){
     const safe=typeof row.path==="string"&&/^[A-Za-z0-9_.\/-]+$/.test(row.path)&&!row.path.startsWith("/")&&row.path.split("/").every(s=>s&&s!=="."&&s!=="..");
     check("safe unique current member "+row.path,safe&&!memberPins.has(row.path));check("complete member pin "+row.path,safePin(row.pin)&&row.pin.bytes<=128*1024**2);
     if(!safe||!safePin(row.pin))continue;memberPins.set(row.path,row.pin);
     try{const bytes=await readMember(row.path,row.pin);if(!(bytes instanceof Uint8Array))throw Error("Uint8Array required");
       const copy=new Uint8Array(bytes);eq("whole original member "+row.path,bytesPin(copy),row.pin);memberBytes.set(row.path,copy);
     }catch(e){check("read original member "+row.path,false,String(e));}
   }
   eq("all current original files read",memberBytes.size,inventory.files.length);
   if(findings.length)return finish("INVALID_EVIDENCE");
   function json(path,required=false){if(docs.has(path))return docs.get(path);const raw=memberBytes.get(path);
     if(!raw){if(required)check("required record "+path,false);return null;}
     const v=JSON.parse(decodeUtf8Strict(raw));docs.set(path,v);return v;}
   const present=path=>memberBytes.has(path);
   const filePin=(path,pin)=>{check("required bytes "+path,present(path));if(present(path))eq("expected file pin "+path,memberPins.get(path),pin);};
   function stream(path,pin){check("stream metadata "+path,pin&&Number.isSafeInteger(pin.bytes)&&typeof pin.sha256==="string");if(!pin)return;
     check("stream exists "+path,present(path));const actual=memberPins.get(path);if(actual){eq("stream bytes "+path,actual.bytes,pin.bytes);eq("stream SHA256 "+path,actual.sha256,pin.sha256);if(pin.git_blob!==undefined)eq("stream Git blob "+path,actual.git_blob,pin.git_blob);}}
   function audits(path,names){const bytes=memberBytes.get(path);if(!bytes){check("audit stream present "+path,false);return [];}
     const text=decodeUtf8Strict(bytes),rows=[];for(const m of text.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs))rows.push({declaration:m[1],axioms:m[2]===undefined?[]:m[2].split(",").map(s=>s.trim()).filter(Boolean)});
     eq("exact ordered printed audits "+path,rows.map(r=>r.declaration),names);check("only standard axioms "+path,rows.every(r=>r.axioms.every(a=>plan.allowed_axioms.includes(a)))&&!text.includes("sorryAx"));return rows;}

   const batch=json("BATCH_RECEIPT.json"),failure=json("CONTROLLER_FAILURE.json");complete=!!batch;
   const entered=plan.targets.filter(t=>present("source_"+t.index+"/SOURCE_CONSUMED.json"));
   const hasEntry=entered.length>0;
   if(present("ACTIVATE.json"))eq("reencoded native activation semantics",json("ACTIVATE.json"),activation);
   if(present("ACTIVATION_CUSTODY.json"))eq("original activation pin through native custody",json("ACTIVATION_CUSTODY.json"),{
     activation:plan.frozen.activation,head:run.head_sha,run_id:run.id,attempt:1,run_number:1,stage_commit:plan.expected_run.stage,
     controller:plan.frozen.controller,workflow:plan.frozen.workflow,manifest:plan.frozen.manifest,release:plan.frozen.release,peer:plan.frozen.control_peer,activation_only_added_file:true});
   if(present("MANIFEST.json"))filePin("MANIFEST.json",plan.frozen.manifest);
   if(present("INPUTS_VERIFIED.json"))eq("complete frozen selected-source input verification",json("INPUTS_VERIFIED.json"),plan.expected_inputs_verified);
   if(present("RESTORED_QUALIFIED.json")){eq("exact frozen flat-provider restoration and unchanged scope",json("RESTORED_QUALIFIED.json"),plan.expected_restore);restored=true;}
   if(present("RUNTIME.json"))eq("same official4.19 runtime",json("RUNTIME.json"),plan.expected_runtime);
   if(present("EVIDENCE_WRITE_PREFLIGHT.json"))eq("write preflight exact zero-source record",json("EVIDENCE_WRITE_PREFLIGHT.json"),textPin(JSON.stringify({schema:"P196_FINITE196_NATIVE42_WRITE_PREFLIGHT_V1",run_id:run.id,source_invocations:0},null,2)+"\n"));
   if(hasEntry||batch)for(const path of ["ACTIVATE.json","ACTIVATION_CUSTODY.json","MANIFEST.json","INPUTS_VERIFIED.json","RESTORED_QUALIFIED.json","RUNTIME.json","EVIDENCE_WRITE_PREFLIGHT.json"])check("pre-source prerequisite "+path,present(path));
   if(!batch){check("incomplete output retains controller failure",!!failure);eq("incomplete output cannot claim success",result.native_exit_code,1);}
   if(failure){eq("failure prohibits automatic retry",failure.automatic_retry_allowed,false);
     eq("failure exact consumed markers",failure.consumed_markers,entered.map(t=>"source_"+t.index+"/SOURCE_CONSUMED.json").sort());
     check("failure retains diagnostics",typeof failure.error_type==="string"&&typeof failure.message==="string"&&typeof failure.traceback==="string");}
   const ready=new Set(restored?plan.expected_restore.providers.map(p=>p.module):[]);
   let nativeTemp=null;const sourceResults=[],typeResults=[],uninvoked=[],sourceReports=[];
   function fields(label,obj,expected){for(const[k,v]of Object.entries(expected))eq(label+" "+k,obj?.[k],v);}
   function command(label,cmd,relativeOutput,relativeSource){
     check(label+" six command words",Array.isArray(cmd)&&cmd.length===6);if(!Array.isArray(cmd)||cmd.length!==6)return;
     const suffix="/native311-runtime-"+run.id+"/lean-4.19.0-linux/bin/lean";
     check(label+" same exact runtime path",typeof cmd[0]==="string"&&cmd[0].endsWith(suffix));if(typeof cmd[0]!=="string"||!cmd[0].endsWith(suffix))return;
     const temp=cmd[0].slice(0,-suffix.length);check(label+" absolute runner temp",temp.startsWith("/")&&!temp.split("/").some(s=>s===".."));
     if(nativeTemp===null)nativeTemp=temp;else eq(label+" shared runner temp",temp,nativeTemp);
     eq(label+" exact invocation",cmd,[cmd[0],"-j","1","-o",temp+"/p196-finite196-native42-"+run.id+"/"+relativeOutput,relativeSource]);
   }
   for(const path of memberPins.keys()){
     const match=/^source_(\d+)(_public_types)?\/(.+)$/.exec(path);if(!match)continue;
     const index=Number(match[1]),t=plan.targets[index];check("known selected evidence directory "+path,!!t&&String(index)===match[1]);if(!t)continue;
     const allowed=match[2]?["AUDIT.lean.txt","AUDIT_ENTRY.json","STDOUT.txt","STDERR.txt","RECEIPT.json","Audit.olean"]:["SOURCE.lean.txt","SOURCE_CONSUMED.json","PROCESS_STARTED.json","STDOUT.txt","STDERR.txt","RECEIPT.json","QUALIFIED_RECEIPT.json",t.module.split(".").at(-1)+".olean","UNINVOKED.json"];
     check("known current evidence member "+path,allowed.includes(match[3]));
   }
   for(const t of plan.targets){
     const folder="source_"+t.index,tf=folder+"_public_types",obj=folder+"/"+t.module.split(".").at(-1)+".olean";
     const consumed=json(folder+"/SOURCE_CONSUMED.json"),started=json(folder+"/PROCESS_STARTED.json"),receipt=json(folder+"/RECEIPT.json"),qualified=json(folder+"/QUALIFIED_RECEIPT.json"),u=json(folder+"/UNINVOKED.json");
     const entry=json(tf+"/AUDIT_ENTRY.json"),tr=json(tf+"/RECEIPT.json"),typeFiles=[...memberPins.keys()].filter(p=>p.startsWith(tf+"/"));
     const blocked=t.imports.filter(m=>!["Std","Lean","Lean.Elab.Tactic.Omega"].includes(m)&&!ready.has(m));
     if(present(folder+"/SOURCE.lean.txt"))filePin(folder+"/SOURCE.lean.txt",t.source);
     if(u){
       fields("uninvoked "+t.index,u,{module:t.module,source:t.source,status:"EXPLICIT_UNINVOKED",compiler_invocations:0});
       check("uninvoked excludes any source/type entry "+t.index,!consumed&&!started&&!receipt&&!qualified&&typeFiles.length===0&&!present(obj));
       if(u.blocked_imports!==undefined){eq("exact blocked parents "+t.index,u.blocked_imports,blocked);check("nonempty blocked parent set "+t.index,blocked.length>0);eq("uninvoked index "+t.index,u.index,t.index);}
       else check("controller-stop uninvoked reason "+t.index,!batch&&!!failure&&u.reason==="Controller stopped before this source entry");
       uninvoked.push(u);states.push({index:t.index,module:t.module,source:t.source,status:"EXPLICIT_UNINVOKED",consumed:false});continue;
     }
     if(!consumed){
       check("no unexplained process/type record "+t.index,!started&&!receipt&&!qualified&&typeFiles.length===0&&!present(obj));
       check("no missing completed disposition "+t.index,!batch);
       check("post-intake untouched identity explicitly recorded "+t.index,!present("INPUTS_VERIFIED.json"));
       states.push({index:t.index,module:t.module,source:t.source,status:"NO_SOURCE_ENTRY_PRE_ENTRY_FAILURE",consumed:false});continue;
     }
     eq("all actual prerequisites available "+t.index,blocked,[]);
     fields("source consumption "+t.index,consumed,{status:"CONSUMED_BEFORE_PROCESS_ENTRY",target:t,limits:plan.limits,role:"new_guard_source",historical_object_reused:false,reentry_allowed:false,unknown_outcome_requires_preservation:true});
     command("source command "+t.index,consumed.command,obj,t.relative_source);filePin(folder+"/SOURCE.lean.txt",t.source);
     if(started){fields("source process "+t.index,started,{role:"new_guard_source",module:t.module,source:t.source,dependency_cache_compiler_invocations:0,new_guard_source_compiler_invocations:1});check("actual process pid "+t.index,Number.isSafeInteger(started.pid)&&started.pid>0);}
     if(!receipt){
       check("incomplete source requires partial batch "+t.index,!batch&&!!failure&&!qualified&&typeFiles.length===0);
       states.push({index:t.index,module:t.module,source:t.source,status:started?"UNKNOWN_AFTER_SOURCE_PROCESS_ENTRY":"UNKNOWN_AFTER_SOURCE_CONSUMPTION",consumed:true,process_started:!!started});continue;
     }
     check("completed source has process-start record "+t.index,!!started);
     fields("source receipt "+t.index,receipt,{schema:"P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1",module:t.module,source:t.source,limits:plan.limits,role:"new_guard_source",original_invocations:1,dependency_cache_compiler_invocations:0,new_guard_source_compiler_invocations:1,historical_object_reused:false,historical_registry_or_ledger_writes:0});
     check("source terminal state "+t.index,["PASS","REJECTED","TIMEOUT"].includes(receipt.status));
     check("source exit/elapsed "+t.index,Number.isInteger(receipt.exit_code)&&Number.isFinite(receipt.elapsed_seconds)&&receipt.elapsed_seconds>=0);
     stream(folder+"/STDOUT.txt",receipt.stdout);stream(folder+"/STDERR.txt",receipt.stderr);
     if(receipt.candidate_object)filePin(obj,receipt.candidate_object);else check("no unrecorded completed source object "+t.index,!present(obj));
     if(receipt.status!=="PASS"){
       eq("rejected source object inadmissible "+t.index,receipt.adoptable_object,false);
       check("rejected source has no type entry "+t.index,typeFiles.length===0);
       if(qualified)eq("exact rejected qualified record "+t.index,qualified,{index:t.index,module:t.module,source:t.source,original:receipt,status:receipt.status,usable_fresh_object:false,historical_object_reused:false,historical_registry_or_ledger_writes:0});
       else check("missing rejected qualification only in partial output "+t.index,!batch&&!!failure);
       if(qualified)sourceResults.push(qualified);
       states.push({index:t.index,module:t.module,source:t.source,status:"SOURCE_"+receipt.status,consumed:true,admitted:false});continue;
     }

     fields("source PASS gate "+t.index,receipt,{exit_code:0,adoptable_object:true});
     check("source PASS has positive exact object "+t.index,safePin(receipt.candidate_object)&&receipt.candidate_object.bytes>0);
     const sa=audits(folder+"/STDOUT.txt",t.audits);eq("source printed-audit record "+t.index,receipt.printed_axioms,sa);
     if(present(tf+"/AUDIT.lean.txt"))filePin(tf+"/AUDIT.lean.txt",t.public_type_audit.source);
     if(entry){
       fields("full-type entry "+t.index,entry,{schema:"P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1",source:t.public_type_audit.source,limits:plan.limits,original_subject_proof_recompilations:0,accepted_provider_source_invocations:0,separate_official_object_checker:false,automatic_retry_allowed:false});
       command("type command "+t.index,entry.command,tf+"/Audit.olean",t.public_type_audit.relative_source);
       filePin(tf+"/AUDIT.lean.txt",t.public_type_audit.source);
     }
     if(!tr){
       check("incomplete full-type evidence only in partial output "+t.index,!batch&&!!failure&&!qualified);
       states.push({index:t.index,module:t.module,source:t.source,status:"SOURCE_PASS_TYPE_INCOMPLETE",consumed:true,type_entry:!!entry,held_object:receipt.candidate_object});continue;
     }
     check("type receipt has original entry "+t.index,!!entry);
     fields("full-type receipt "+t.index,tr,{schema:"P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1",source:t.public_type_audit.source,limits:plan.limits,public_type_count:t.public_type_audit.public_type_count,structure_field_count:t.public_type_audit.structure_field_count,original_subject_proof_recompilations:0,accepted_provider_source_invocations:0,separate_official_object_checker:false});
     eq("same original type command "+t.index,tr.command,entry?.command);
     command("type receipt command "+t.index,tr.command,tf+"/Audit.olean",t.public_type_audit.relative_source);
     check("type terminal state "+t.index,["PASS","REJECTED","TIMEOUT"].includes(tr.status));
     check("type exit/elapsed "+t.index,Number.isInteger(tr.exit_code)&&Number.isFinite(tr.elapsed_seconds)&&tr.elapsed_seconds>=0);
     stream(tf+"/STDOUT.txt",tr.stdout);stream(tf+"/STDERR.txt",tr.stderr);
     const typePass=tr.status==="PASS";
     if(typePass){
       eq("type PASS exit zero "+t.index,tr.exit_code,0);
       check("actual full-type object bytes "+t.index,present(tf+"/Audit.olean")&&(memberPins.get(tf+"/Audit.olean")?.bytes||0)>0);
       const ta=audits(tf+"/STDOUT.txt",t.audits);eq("type printed-audit record "+t.index,tr.printed_axioms,ta);eq("same source/imported original axioms "+t.index,sa,ta);
     }
     const expectedQualified={index:t.index,module:t.module,source:t.source,original:receipt,status:typePass?"PASS":"IMPORT_TYPE_AUDIT_REJECTED",usable_fresh_object:typePass,historical_object_reused:false,historical_registry_or_ledger_writes:0,imported_type_audit:tr};
     if(qualified)eq("exact full source/type qualification "+t.index,qualified,expectedQualified);
     else check("missing final qualification only in partial output "+t.index,!batch&&!!failure);
     typeResults.push(tr);if(qualified)sourceResults.push(qualified);
     if(typePass&&qualified){
       ready.add(t.module);
       candidates.push({index:t.index,module:t.module,source:t.source,object:receipt.candidate_object,driver:t.public_type_audit.source,public_type_count:t.public_type_audit.public_type_count,ordered_audits:t.audits,printed_axioms:sa,source_receipt:memberPins.get(folder+"/RECEIPT.json"),qualified_receipt:memberPins.get(folder+"/QUALIFIED_RECEIPT.json"),type_receipt:memberPins.get(tf+"/RECEIPT.json"),object_member:{path:obj,pin:memberPins.get(obj)},type_object_member:{path:tf+"/Audit.olean",pin:memberPins.get(tf+"/Audit.olean")},qualification:"Actual fresh source PASS plus full imported-type PASS; copied provider scopes unchanged."});
       states.push({index:t.index,module:t.module,source:t.source,status:"SOURCE_AND_TYPE_PASS_CANDIDATE",consumed:true});
     }else states.push({index:t.index,module:t.module,source:t.source,status:typePass?"SOURCE_AND_TYPE_PASS_QUALIFICATION_INCOMPLETE":"SOURCE_PASS_TYPE_"+tr.status,consumed:true,held_object:receipt.candidate_object,admitted:false});
   }
   eq("all frozen selected identities disposed without inference of completion",states.length,plan.counts.new_sources);
   if(batch){
     fields("complete original batch",batch,{schema:"P196_FINITE196_NATIVE42_BATCH_RECEIPT_V1",manifest:plan.frozen.manifest,run_id:run.id,head:run.head_sha,results:sourceResults,uninvoked,type_results:typeResults,source_compiler_invocations:entered.length,imported_type_compiler_invocations:typeResults.length,prior_provider_compiler_invocations:0,prior_type_reexecutions:0,old_original_endpoint_requests:0,automatic_retry_allowed:false});
     eq("complete actual partition cardinality",sourceResults.length+uninvoked.length,plan.counts.new_sources);
     eq("one source result per consumed original",sourceResults.length,entered.length);
     eq("one full-type result per original source PASS",typeResults.length,sourceResults.filter(r=>r.original.status==="PASS").length);
     eq("complete native return gate",result.native_exit_code,sourceResults.length===plan.counts.new_sources&&sourceResults.every(r=>r.usable_fresh_object)?0:1);
     check("completed batch has no controller exception",!failure);
   }
   if(candidates.length===plan.counts.new_sources){eq("all frozen complete public types",candidates.reduce((n,r)=>n+r.public_type_count,0),plan.counts.public_types);eq("all frozen original audit scopes",candidates.reduce((n,r)=>n+r.ordered_audits.length,0),plan.counts.ordered_audits);}
   return finish(batch?"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES":entered.length?"VERIFIED_INCOMPLETE_NATIVE_OUTPUT":"VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY");
 }catch(error){check("observer structural validation",false,String(error));return finish("INVALID_EVIDENCE");}
}
