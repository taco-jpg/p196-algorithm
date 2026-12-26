
function utf8(s) {
 const out=[];
 for (const ch of s) {
  const c=ch.codePointAt(0);
  if(c<128)out.push(c);
  else if(c<2048)out.push(192|(c>>6),128|(c&63));
  else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));
  else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));
 }
 return out;
}
function padded(bytes) {
 const a=bytes.slice(),bits=bytes.length*8;
 a.push(128);while(a.length%64!==56)a.push(0);
 const hi=Math.floor(bits/4294967296),lo=bits>>>0;
 for(const x of [hi,lo])for(let sh=24;sh>=0;sh-=8)a.push((x>>>sh)&255);
 return a;
}
function sha256bytes(bytes) {
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=padded(bytes),w=new Int32Array(64);
 const rr=(v,n)=>(v>>>n)|(v<<(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))|0;}
  let [A,B,C,D,E,F,G,H]=h;
  for(let i=0;i<64;i++){const t1=(H+(rr(E,6)^rr(E,11)^rr(E,25))+((E&F)^(~E&G))+K[i]+w[i])|0,t2=((rr(A,2)^rr(A,13)^rr(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}
  [A,B,C,D,E,F,G,H].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function sha1bytes(bytes){
 const a=padded(bytes),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Int32Array(80);
 const rl=(v,n)=>(v<<n)|(v>>>(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<80;i++)w[i]=rl(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let[A,B,C,D,E]=h;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rl(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rl(B,30);B=A;A=t;}
  [A,B,C,D,E].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function fingerprint(s){const b=utf8(s);return{bytes:b.length,sha256:sha256bytes(b),git_blob_sha1:sha1bytes(utf8("blob "+b.length+"\0").concat(b)),mode:"100644"};}

function treeIdentity(files){
 const root={children:{}};
 for(const r of files){let n=root;const p=r.path.split("/");for(let i=0;i<p.length;i++){const k=p[i];if(!k||k==="."||k==="..")throw new Error("Unsafe tree path");if(i===p.length-1){if(n.children[k])throw new Error("Duplicate tree leaf");n.children[k]={sha:r.git_blob_sha1,mode:r.mode||"100644"};}else{if(!n.children[k])n.children[k]={children:{}};if(!n.children[k].children)throw new Error("Tree path collision");n=n.children[k];}}}
 const walk=n=>{const data=[];for(const k of Object.keys(n.children).sort((a,b)=>{const x=a+(n.children[a].children?"/":""),y=b+(n.children[b].children?"/":"");return x<y?-1:x>y?1:0;})){const x=n.children[k],sha=x.children?walk(x):x.sha,mode=x.children?"40000":x.mode;data.push(...utf8(mode+" "+k+"\0"));for(let i=0;i<40;i+=2)data.push(parseInt(sha.slice(i,i+2),16));}return sha1bytes([...utf8("tree "+data.length+"\0"),...data]);};return walk(root);
}

function reviewEleventhR2Collector(b,tree,bindings) {
 const checks=[],ck=(label,ok)=>checks.push({label,passed:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=p=>JSON.parse(b[p]);
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const rows=tree.tree.filter(x=>x.type==="blob"),ids=Object.fromEntries(bindings.map(x=>[x.path,x])),cfg=J("INPUTS.json"),d=J("SOURCE_AND_WORKFLOW_DELTA.json"),target=J("TARGET_BINDINGS.json");
 ck("complete90 actual packet",!tree.truncated&&rows.length===90&&Object.keys(b).length===90&&bindings.length===90);
 for(const r of rows){const id=ids[r.path];ck("whole-body current binding:"+r.path,typeof b[r.path]==="string"&&id?.git_blob_sha1===r.sha&&id?.bytes===r.size&&r.mode===id?.mode&&r.mode==="100644");}
 ck("complete packet tree reproduction",treeIdentity(bindings)===tree.sha&&tree.sha==="262a94fa506469c22cac645d8202cdb99364dd30");
 ck("full byte count",bindings.reduce((n,x)=>n+x.bytes,0)===11514211);
 const immutablePaths=rows.map(x=>x.path).filter(x=>!["INPUTS.json","INDEPENDENT_CONTROL_REVIEW.json"].includes(x)).sort();
 ck("exact88 immutable keys",Object.keys(cfg.immutable_files).length===88&&eq(Object.keys(cfg.immutable_files).sort(),immutablePaths));
 for(const [path,sha] of Object.entries(cfg.immutable_files))ck("immutable current hash:"+path,ids[path]?.sha256===sha);
 const manifest=J("SOURCE_MANIFEST.json");
 ck("manifest87 complete keys",manifest.rows.length===87&&eq(manifest.rows.map(x=>x.path).sort(),rows.map(x=>x.path).filter(x=>!manifest.exclusions.includes(x)).sort()));
 for(const r of manifest.rows)ck("manifest identity:"+r.path,ids[r.path]?.sha256===r.sha256&&ids[r.path]?.git_blob_sha1===r.git_blob_sha1&&ids[r.path]?.bytes===r.bytes);
 const apply=(name,groups,oldPath,newPath,count)=>{
   ck(name+" group count",groups.length===count);let f=b[oldPath],inv=b[newPath];
   for(const [i,g] of groups.entries()){ck(name+" forward count:"+i,f.split(g.before).length-1===g.occurrences);f=f.split(g.before).join(g.after);}
   for(const [i,g] of [...groups].reverse().entries()){ck(name+" inverse count:"+i,inv.split(g.after).length-1===g.occurrences);inv=inv.split(g.after).join(g.before);}
   ck(name+" full forward",f===b[newPath]);ck(name+" full inverse",inv===b[oldPath]);
 };
 apply("source",d.source_groups,"prior/r1_design/collect_original.py","collect_original.py",40);
 apply("workflow",d.workflow_groups,"prior/r1_design/WORKFLOW.yml","WORKFLOW.yml",2);
 ck("exact current code",ids["collect_original.py"].sha256==="8a3bcbfdc1f0c9fbba5c9c9c8c244bf863701fef14562fbe5040806431076e6e"&&ids["collect_original.py"].bytes===61128);
 ck("exact current workflow",ids["WORKFLOW.yml"].sha256==="486095bdb4746063424fe3e125373cdcc477ed5770b5ef3af22a7cc41f40fbc0"&&ids["WORKFLOW.yml"].bytes===5899);
 const old=J("prior/r1_design/INPUTS.json"),review=J("prior/R1_INDEPENDENT_CONTROL_REVIEW.json");
 const priorRows=bindings.filter(x=>x.path.startsWith("prior/r1_design/")).map(x=>({...x,path:x.path.slice("prior/r1_design/".length)}));
 ck("whole original42 source packet",priorRows.length===42&&treeIdentity(priorRows)===review.candidate.packet_tree&&review.candidate.commit==="1004ac542d4b5bfc2c0262ced484e3110cf5ac21");
 ck("genuine prior code review",review.status==="PASS_ELEVENTH43_R1_ORIGINAL_DATA_COLLECTOR_INACTIVE"&&review.source.sha256===ids["prior/r1_design/collect_original.py"].sha256&&review.workflow.sha256===ids["prior/r1_design/WORKFLOW.yml"].sha256);
 for(const [p,h] of Object.entries(review.approved_immutable_input_sha256))ck("genuine preserved R1 immutable:"+p,ids["prior/r1_design/"+p]?.sha256===h);
 const projection=Object.fromEntries(Object.entries(cfg).filter(([k])=>!["enabled","review"].includes(k))),projectionHash=fingerprint(JSON.stringify(canonical(projection))).sha256;
 ck("current whole input projection",projectionHash==="eece918084d170402db9a5bc16565e2381bab3153f8aa0cdd3a085b9691b4784");
 ck("disabled and pending genuine review",cfg.enabled===false&&J("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_GENUINE_INDEPENDENT_REVIEW");
 ck("two-field exact review descriptor",eq(Object.keys(cfg.review).sort(),["file","sha256"])&&cfg.review.sha256===ids["INDEPENDENT_CONTROL_REVIEW.json"].sha256);
 ck("one artifact and no native/log/helper calls",eq(cfg.acquisition,{artifact_endpoint_invocations:1,automatic_retries:0,job_log_requests:0,proof_execution:0,archived_code_execution:false}));
 ck("unchanged bounds",eq(cfg.bounds,old.bounds));
 ck("spent old originals",cfg.prior_originals.length===2&&cfg.prior_originals.every(x=>x.forbidden===true&&x.artifact_requests_already_spent===1&&x.joblog_requests_already_spent===1));
 ck("current original exact",cfg.original.run_id===51916256586&&cfg.original.job_id===160512746735&&cfg.original.artifact_id===17899850844&&cfg.original.head==="c0eb07ac3de13e0832eaa9f5e7927c053346be78"&&cfg.original.attempt===1);
 ck("unacquired artifact and spent saved log",eq(cfg.root_counters,{new_artifact_requests_before_collector:0,new_joblog_requests_before_collector:1,new_joblog_requests_by_collector:0}));
 for(const spec of Object.values(cfg.original.terminal_metadata_files))ck("whole saved metadata:"+spec.file,ids[spec.file]?.bytes===spec.bytes&&ids[spec.file]?.sha256===spec.sha256&&ids[spec.file]?.git_blob_sha1===spec.git_blob_sha1);
 ck("whole saved log identity",ids["authority/ROOT_ORIGINAL_JOB_LOG.txt"].sha256===cfg.original.root_joblog.sha256&&ids["authority/ROOT_ORIGINAL_JOB_LOG.txt"].bytes===4386553&&cfg.original.root_joblog.collector_requests===0);
 const runMeta=J("authority/ROOT_ACTUAL_RUN.json"),jobs=J("authority/ROOT_ACTUAL_JOBS.json"),art=J("authority/ROOT_ARTIFACT_METADATA.json");
 ck("original terminal run",runMeta.id===51916256586&&runMeta.head_sha===cfg.original.head&&runMeta.status==="completed"&&runMeta.conclusion==="success"&&runMeta.run_attempt===1);
 ck("exact current jobs wrapper",eq(Object.keys(jobs).sort(),["jobs","total_count"])&&jobs.total_count===1&&jobs.jobs.length===1);
 const job=jobs.jobs[0];ck("original successful exact job",job.id===160512746735&&job.run_id===51916256586&&job.conclusion==="success"&&job.steps.length===9&&job.steps.every(s=>s.status==="completed"&&s.conclusion==="success"));
 const artifact=art.artifacts?.[0]||art;ck("exact current artifact metadata",artifact.id===17899850844&&artifact.size_in_bytes===cfg.original.outer.bytes&&artifact.digest==="sha256:"+cfg.original.outer.sha256);
 const pt=J("authority/TARGET_ACTUAL_PACKET_TREE.json"),boot=target.bootstrap_files,bm=Object.fromEntries(boot.map(x=>[x.path,x]));
 ck("exact original1330 packet",pt.truncated===false&&pt.tree.filter(x=>x.type==="blob").length===1330&&boot.length===1330&&new Set(boot.map(x=>x.path)).size===1330&&treeIdentity(boot)===target.packet_tree&&pt.sha===target.packet_tree);
 for(const row of pt.tree.filter(x=>x.type==="blob")){const x=bm[row.path];ck("actual original bootstrap:"+row.path,x?.git_blob_sha1===row.sha&&x?.bytes===row.size&&x?.mode===row.mode);}
 const exportData=J("authority/PROJECTED_EXPORT.json"),members=Array.isArray(exportData.members)?exportData.members:Object.entries(exportData.members).map(([path,row])=>({path,...row})),em=Object.fromEntries(members.map(x=>[x.path,x]));
 ck("original successful export1420",members.length===1420&&exportData.job_status==="success"&&exportData.allowed_new_objects.length===1);
 let exported=0;
 for(const row of boot){
   const path=target.bootstrap_prefix+row.path,omitted=target.expected_omissions.some(x=>x.packet_path===row.path);
   if(omitted){ck("sole historical omitted object",!em[path]&&target.expected_omissions.length===1);continue;}
   const x=em[path];exported++;
   ck("complete original export binding:"+row.path,!!x&&x.bytes===row.bytes&&x.sha256===row.sha256);
 }
 ck("exact1329 exported original bootstrap",exported===1329);
 const pins=J("authority/TARGET_ACTUAL_PINS.json"),cr=J("authority/TARGET_CONTROL_REVIEW.json");
 ck("original native pins1329",Object.keys(pins.files).length===1329&&Object.keys(cr.approved_immutable_input_sha256).length===1328);
 for(const [path,hash] of Object.entries(pins.files))ck("original native full pin:"+path,bm[path]?.sha256===hash);
 ck("genuine original current native review",cr.status==="PASS_EIGHT17_ELEVENTH43_SOURCE_CONTROL_REVIEW_INACTIVE"&&eq(cr.approved_immutable_input_sha256,Object.fromEntries(Object.entries(pins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 ck("native exact scope and limits",eq(pins.new_scope,target.scope)&&eq(pins.limits,target.limits)&&eq(target.scope,{accepted_inputs:43,new_modules:1,new_endpoints:1,native_stages:3}));
 const native=J("authority/PROJECTED_RUN.json"),expected=target.expected_success;
 ck("saved native three-stage success",native.status==="passed"&&native.native_processes_started===3&&native.native_launch_attempts===3&&native.stages.length===3&&native.targets.length===1);
 ck("actual stage order",eq(native.stages.map(x=>x.stage),["compile","official_replay","imported_audit"]));
 ck("no old proof reruns",native.old_source_compilations===0&&native.old_replays===0&&native.canonical_key_updates===0&&native.canonical_activation===false);
 ck("same object actual target",eq(native.targets,[expected.target_record])&&native.targets[0].object_sha256===expected.object.sha256);
 for(const [i,stage] of native.stages.entries()){
   ck("complete exact successful stage:"+i,eq(Object.fromEntries(Object.entries(stage).filter(([k])=>k!=="postcheck")),expected.stages[i])&&stage.returncode===0&&stage.status==="passed");
   const guard=stage.postcheck;
   ck("same original object after stage:"+i,eq(guard.new_object_hashes,{[target.target.module.replaceAll(".","/")+".olean"]:expected.object.sha256}));
   ck("accepted43 and runtime5151 after stage:"+i,guard.status==="passed"&&guard.accepted_import_count===43&&guard.actual_link_count===43&&guard.failures.length===0&&guard.mode_failures.length===0&&guard.runtime.status==="passed"&&guard.runtime.actual_entries===5151&&guard.runtime.missing.length===0&&guard.runtime.extra.length===0&&guard.runtime.changed.length===0&&guard.runtime.expected_records_sha256===guard.runtime.actual_records_sha256&&guard.runtime.declared_records===5145&&guard.runtime.declared_regular_files===4672);
 }
 ck("latest full postcheck exact",eq(native.latest_postcheck,native.stages[2].postcheck));
 const accepted=J("authority/TARGET_ACCEPTED_IMPORTS.json");
 ck("43 accepted original records",accepted.imports.length===43&&native.accepted_import_count===43);
 for(const row of accepted.imports){const p=row.module.replaceAll(".","/")+".olean";ck("original accepted object snapshot:"+row.module,native.accepted_import_snapshot[p]===row.object.sha256&&native.accepted_import_links[p].object_sha256===row.object.sha256);}
 const ep=target.endpoints,source=b["authority/TARGET_SOURCE.lean.txt"],audit=b["authority/TARGET_AUDIT.lean.txt"];
 ck("full17_14 literal source and audit",ep.original_binders===17&&ep.original_premises===14&&source.includes(ep.full_declaration+" := by")&&audit.includes(ep.audit_literal_type));
 ck("literal source/audit type hashes",fingerprint(ep.literal_type).sha256===ep.literal_type_sha256&&fingerprint(ep.audit_literal_type).sha256===ep.audit_literal_type_sha256);
 ck("exact33 literal alternatives",[...audit.matchAll(/^\s+\(\d+, \d+, \d+, \d+\),?$/gm)].length===33);
 ck("no escapes in source",!/\b(sorry|admit|axiom|native_decide)\b/.test(source));
 ck("present zero-byte replay",b["authority/PROJECTED_REPLAY.log"]==="");
 const ax="'"+ep.endpoint+"' depends on axioms: [propext, Classical.choice, Quot.sound]";
 for(const p of ["authority/PROJECTED_COMPILE.log","authority/PROJECTED_AUDIT.log"])ck("whole successful axiom output:"+p,b[p].replace(/\s+/g," ").trim()===ax);
 ck("bounded native and preserved source hashes",ids["authority/TARGET_SOURCE.lean.txt"].sha256===target.target.source_sha256&&ids["authority/TARGET_AUDIT.lean.txt"].sha256===target.target.audit_sha256);
 return{schema:1,status:checks.every(x=>x.passed)?"PASS":"FAIL",checks:checks.length,results:checks,failures:checks.filter(x=>!x.passed),projection_sha256:projectionHash,
 qualification:"Independent DATA-only complete current body, exact inverse and original authority/evidence checks. Original archive is still unacquired; no collector, Python AST, project helper, Lean, official checker, model, original endpoint or ref action."};
}
