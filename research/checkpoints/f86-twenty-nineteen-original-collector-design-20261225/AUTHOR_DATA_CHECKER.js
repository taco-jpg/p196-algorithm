"use strict";
// Pure DATA checker. Supply complete immutable UTF8 packet bodies as an object.
// This file performs no network, filesystem, subprocess, Lean, model, or original-provider operation.

function utf8(s){const a=[];for(const c of s){const x=c.codePointAt(0);if(x<128)a.push(x);else if(x<2048)a.push(192|(x>>6),128|(x&63));else if(x<65536)a.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else a.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return a;}
function pad(b){const a=Array.from(b),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);return a;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=Array(80);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h[0]=(h[0]+A)|0;h[1]=(h[1]+B)|0;h[2]=(h[2]+C)|0;h[3]=(h[3]+D)|0;h[4]=(h[4]+E)|0;}return hex(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=pad(b),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const S1=R(E,6)^R(E,11)^R(E,25),ch=(E&F)^(~E&G),t1=(H+S1+ch+K[i]+w[i])|0,S0=R(A,2)^R(A,13)^R(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return hex(h);}
function pins(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob_sha1:sha1(utf8("blob "+b.length+"\0").concat(b))};}

function canon(v){if(Array.isArray(v))return "["+v.map(canon).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";return JSON.stringify(v);}
function crc32(bytes){let c=0xffffffff;for(const b of bytes){c^=b;for(let i=0;i<8;i++)c=(c>>>1)^((c&1)?0xedb88320:0);}return((c^0xffffffff)>>>0).toString(16).padStart(8,"0");}
function from64(s){if(s.length%4||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("noncanonical base64");const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];for(let i=0;i<s.length;i+=4){const n=(chars.indexOf(s[i])<<18)|(chars.indexOf(s[i+1])<<12)|((s[i+2]==="="?0:chars.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:chars.indexOf(s[i+3]));a.push((n>>>16)&255);if(s[i+2]!=="=")a.push((n>>>8)&255);if(s[i+3]!=="=")a.push(n&255);}if(to64(a)!==s)throw Error("noncanonical base64 bits");return a;}
function to64(a){const c="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let s="";for(let i=0;i<a.length;i+=3){const n=(a[i]<<16)|((a[i+1]??0)<<8)|(a[i+2]??0);s+=c[n>>>18]+c[(n>>>12)&63]+(i+1<a.length?c[(n>>>6)&63]:"=")+(i+2<a.length?c[n&63]:"=");}return s;}
function bytePin(a){return{bytes:a.length,sha256:sha256(a),git_blob_sha1:sha1(utf8("blob "+a.length+"\0").concat(a)),crc32:crc32(a)};}

function gitTreeHash(entries) {
 const sorted=[...entries].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const data=[];for(const e of sorted){data.push(...utf8(e.mode.replace(/^0(?=40000$)/,"")+" "+e.path+"\0"));for(let i=0;i<40;i+=2)data.push(parseInt(e.sha.slice(i,i+2),16));}
 return sha1([...utf8("tree "+data.length+"\0"),...data]);
}
function treeFromFiles(rows) {
 const node={};for(const r of rows){let p=node;const segs=r.path.split("/");for(const s of segs.slice(0,-1))p=p[s]??(p[s]={});p[segs.at(-1)]={_blob:r};}
 const trees={};function build(n,prefix){const entries=Object.entries(n).map(([path,x])=>x._blob?{path,mode:x._blob.mode,type:"blob",sha:x._blob.git_blob_sha1,size:x._blob.bytes}:{path,mode:"040000",type:"tree",sha:build(x,prefix?prefix+"/"+path:path)});const sha=gitTreeHash(entries);trees[prefix]={sha,tree:entries};return sha;}
 return {sha:build(node,""),trees};
}
function decodeCanonicalBase64(text){
 const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 if(text.length%4!==0)throw Error("Base64 length");
 const raw=[];
 for(let i=0;i<text.length;i+=4){
  const a=alpha.indexOf(text[i]),b=alpha.indexOf(text[i+1]),c=alpha.indexOf(text[i+2]),d=alpha.indexOf(text[i+3]);
  if(a<0||b<0)throw Error("Base64 leading alphabet");
  if(text[i+2]==="="){
   if(i+4!==text.length||text[i+3]!=="="||(b&15)!==0)throw Error("Base64 one-byte padding");
   raw.push((a<<2)|(b>>>4));
  }else if(text[i+3]==="="){
   if(i+4!==text.length||c<0||(c&3)!==0)throw Error("Base64 two-byte padding");
   raw.push((a<<2)|(b>>>4),((b&15)<<4)|(c>>>2));
  }else{
   if(c<0||d<0)throw Error("Base64 alphabet");
   raw.push((a<<2)|(b>>>4),((b&15)<<4)|(c>>>2),((c&3)<<6)|d);
  }
 }
 return raw;
}


function auditPacket(F) {
 const checks=[];
 function ck(label,value){checks.push({check:label,passed:!!value});}
 function j(p){if(typeof F[p]!=="string")throw new Error("Missing complete DATA body "+p);return JSON.parse(F[p]);}
 const digestCache={}; function h(p){return digestCache[p]??(digestCache[p]=pins(F[p]));}
 function same(a,b){return canon(a)===canon(b);}
 function occurrences(s,t){return s.split(t).length-1;}
 function exactly(p,b){ck("Complete body identity: "+p,same(h(p),b));}
 ck("SHA256 known empty vector",sha256([])==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
 ck("SHA1 known empty vector",sha1([])==="da39a3ee5e6b4b0d3255bfef95601890afd80709");
 const cfg=j("INPUTS.json"), target=j("TARGET_BINDINGS.json"), prior=j("prior/tenth_r3/INPUTS.json");
 const priorReview=j("prior/tenth_r3/GENUINE_ROOT_REVIEW.json"), pending=j("INDEPENDENT_CONTROL_REVIEW.json");
 const source=F["collect_original.py"], workflow=F["WORKFLOW.yml"];
 ck("Current collector is disabled",cfg.enabled===false);
 ck("Current independent approval remains pending",pending.status==="PENDING_INDEPENDENT_DATA_COLLECTOR_REVIEW"&&pending.data_only_intake_approved===false&&pending.native_proof_execution_approved===false&&pending.candidate===null);
 ck("Exact two-field current review descriptor",same(Object.keys(cfg.review).sort(),["file","sha256"])&&cfg.review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&cfg.review.sha256===h(cfg.review.file).sha256);
 ck("Exact current collector schema",cfg.schema==="p196-twenty-nineteen-original-data-collector-v1");
 ck("Exact current collector route",cfg.proposed_branch==="research/f86-twenty-nineteen-original-data-20261225"&&cfg.workflow===".github/workflows/research-f86-twenty-nineteen-original-data-20261225.yml"&&cfg.packet_root==="research/checkpoints/f86-twenty-nineteen-original-collector-design-20261225");
 ck("No active workflow in authored packet",Object.keys(F).every(p=>!p.startsWith(".github/")));
 ck("Safe current packet file paths",Object.keys(F).every(p=>!p.startsWith("/")&&!p.includes("\\")&&!p.includes(":")&&p.split("/").every(x=>x!==""&&x!=="."&&x!==".."&&x.toUpperCase()!=="TRANSFER_PRIVATE.JSON")));
 exactly("prior/tenth_r3/collect_original.py",{bytes:61491,sha256:"52d2eb4da55ef228b8b0fd07305efa1fc0d1c23602464bcee770329c19d8e018",git_blob_sha1:"93a29e30af4af16a51be43d99af9c3ffd21bd98c"});
 exactly("prior/tenth_r3/WORKFLOW.yml",{bytes:5863,sha256:"6e24732a58b523dcc0a3ee931092a97335aabe5f1f6c3cdaed6529ea0bc677ac",git_blob_sha1:"c5a10d761e84d8bc9d822f968e3e8875ad9892ef"});
 exactly("prior/tenth_r3/INPUTS.json",{bytes:26786,sha256:"6cc641b71d6193bd4d0a774ef987630298f33b47ddcb99d691f14d0590dd5c7c",git_blob_sha1:"703278c7cb6ad97460ff2d7ec100ff6b1d221c26"});
 exactly("prior/tenth_r3/GENUINE_ROOT_REVIEW.json",{bytes:33353,sha256:"5cf7be9c3076aed4ec5b820de98a3a921445393ab278549e64e2d1897c8f97a2",git_blob_sha1:"402221f68a855ae14289554f261776543fcbcfd1"});
 ck("Genuine prior approval is for exact Tenth baseline",priorReview.schema===1&&priorReview.status==="PASS_TENTH44_R3_ORIGINAL_DATA_COLLECTOR_INACTIVE"&&priorReview.candidate.commit==="08a78094bc8e1be27201575e6dea2bc501c09409"&&priorReview.data_only_intake_approved===true&&priorReview.native_proof_execution_approved===false&&priorReview.approved_code_sha256["collect_original.py"]===h("prior/tenth_r3/collect_original.py").sha256&&Object.keys(priorReview.approved_immutable_input_sha256).length===165);
 for(const [file,oldFile,currentFile,count] of [["COLLECTOR_DELTA.json","prior/tenth_r3/collect_original.py","collect_original.py",30],["WORKFLOW_DELTA.json","prior/tenth_r3/WORKFLOW.yml","WORKFLOW.yml",5]]){
  const d=j(file);let v=F[oldFile];ck("Exact delta group count: "+file,d.groups.length===count);
  for(let i=0;i<d.groups.length;i++){const g=d.groups[i];ck("Forward occurrences "+file+" "+i,occurrences(v,g.before)===g.occurrences);v=v.split(g.before).join(g.after);}
  ck("Full forward source bytes: "+file,v===F[currentFile]);let back=v;
  for(const g of [...d.groups].reverse()){ck("Inverse occurrences "+file+" "+g.label,occurrences(back,g.after)===g.occurrences);back=back.split(g.after).join(g.before);}
  ck("Full inverse source bytes: "+file,back===F[oldFile]);
  ck("Delta exact baseline identity: "+file,["bytes","sha256","git_blob_sha1"].every(k=>d.baseline[k]===h(oldFile)[k]));
  ck("Delta exact current identity: "+file,["bytes","sha256","git_blob_sha1"].every(k=>(d.current??d.candidate)[k]===h(currentFile)[k]));
 }
 const configDelta=j("CONFIG_DELTA.json");ck("Nine explicit non-file configuration groups",configDelta.groups.length===9&&configDelta.non_file_groups===9);
 const forward=JSON.parse(JSON.stringify(prior));for(const g of configDelta.groups){ck("Config old value: "+g.key,same(forward[g.key],g.before));forward[g.key]=g.after;}
 forward.immutable_files=cfg.immutable_files;forward.review=configDelta.review_descriptor_transition.after;
 ck("Exact complete current config reconstruction",JSON.stringify(forward,null,2)+"\n"===F["INPUTS.json"]);
 const inverse=JSON.parse(JSON.stringify(cfg));for(const g of configDelta.groups)inverse[g.key]=g.before;
 inverse.immutable_files=configDelta.immutable_map_transition.before_complete;inverse.review=configDelta.review_descriptor_transition.before;
 ck("Exact complete old config byte inverse",JSON.stringify(inverse,null,2)+"\n"===F["prior/tenth_r3/INPUTS.json"]);
 const expectedMap=Object.fromEntries(Object.keys(F).filter(p=>!["INPUTS.json","INDEPENDENT_CONTROL_REVIEW.json"].includes(p)).sort().map(p=>[p,h(p).sha256]));
 ck("Complete exact current immutable map",same(cfg.immutable_files,expectedMap));
 for(const [p,hash] of Object.entries(cfg.immutable_files))ck("Current immutable SHA256: "+p,typeof F[p]==="string"&&h(p).sha256===hash);
 const manifest=j("SOURCE_MANIFEST.json");
 const exclusions=["SOURCE_MANIFEST.json","INPUTS.json","INDEPENDENT_CONTROL_REVIEW.json","AUTHOR_DATA_CHECKS.json"];
 ck("Explicit exact manifest self-reference exclusions",same(manifest.excluded_paths,exclusions));
 const mapped=Object.fromEntries(manifest.files.map(x=>[x.path,x]));
 ck("Manifest exact path census",same(Object.keys(mapped).sort(),Object.keys(F).filter(p=>!exclusions.includes(p)).sort())&&manifest.files.length===Object.keys(mapped).length);
 for(const [p,row] of Object.entries(mapped))ck("Manifest body/mode/blob binding: "+p,row.mode==="100644"&&row.bytes===h(p).bytes&&row.sha256===h(p).sha256&&row.git_blob_sha1===h(p).git_blob_sha1);
 ck("Unchanged fixed DATA expansion bounds",same(cfg.bounds,prior.bounds));
 ck("Exactly one artifact and zero joblog/provider retries",same(cfg.acquisition,{artifact_endpoint_invocations:1,automatic_retries:0,job_log_requests:0,proof_execution:0,archived_code_execution:false})&&same(cfg.root_counters,{new_artifact_requests_before_collector:0,new_joblog_requests_before_collector:1,new_joblog_requests_by_collector:0}));
 const o=cfg.original;
 ck("Exact current original provider identities",o.run_id===51935118968&&o.job_id===160572790273&&o.attempt===1&&o.artifact_id===17906872728&&o.workflow_id===469044720&&o.head==="2313fcbe9a689b58ee7580116a5dfa9b03e7fe97"&&o.branch==="research/f86-eight17-twenty-nineteen-native-20261225"&&o.artifact_name==="f86-eight17-twenty-nineteen-51935118968-1");
 ck("Exact original archive bindings",same(o.outer,{bytes:19658107,sha256:"2f3167a51b245c715d18ec7a530a5e14e2d43ac03d4f3d03e7ee916680fb70dc"})&&same(o.inner_expected,{bytes:20084199,sha256:"48c74560a35e39d1cb37f55214a3eb414a490854054826e9126315ed05475a62"}));
 for(const [key,spec] of Object.entries(o.terminal_metadata_files))ck("Complete saved terminal metadata: "+key,spec.bytes===h(spec.file).bytes&&spec.sha256===h(spec.file).sha256&&spec.git_blob_sha1===h(spec.file).git_blob_sha1&&spec.mode==="100644");
 const providerRun=j("authority/ROOT_ACTUAL_RUN.json"),jobWrap=j("authority/ROOT_ACTUAL_JOBS.json"),artifactWrap=j("authority/ROOT_ARTIFACT_METADATA.json");
 ck("Root exact singular metadata wrappers",same(Object.keys(jobWrap),["jobs"])&&jobWrap.jobs.length===1&&same(Object.keys(artifactWrap),["artifacts"])&&artifactWrap.artifacts.length===1);
 const job=jobWrap.jobs[0],artifact=artifactWrap.artifacts[0];
 ck("Saved provider run terminal identity",providerRun.id===o.run_id&&providerRun.run_attempt===1&&providerRun.head_sha===o.head&&providerRun.head_branch===o.branch&&providerRun.event==="push"&&providerRun.status==="completed"&&providerRun.conclusion==="success"&&providerRun.workflow_id===o.workflow_id);
 ck("Saved job exact returned schema",same(Object.keys(job).sort(),["id","name","status","conclusion","run_id","logs_url","steps"].sort())&&job.id===o.job_id&&job.run_id===o.run_id&&job.logs_url===null&&job.name==="verify"&&job.status==="completed"&&job.conclusion==="success");
 ck("All nine saved job steps succeeded",job.steps.length===9&&new Set(job.steps.map(x=>x.number)).size===9&&job.steps.every(x=>same(Object.keys(x).sort(),["name","status","conclusion","number"].sort())&&x.status==="completed"&&x.conclusion==="success"));
 ck("Exact two-target native step name",job.steps.filter(x=>x.name==="Verify Twenty then Nineteen: two new modules and two complete endpoints").length===1);
 ck("Exact saved artifact metadata",artifact.id===o.artifact_id&&artifact.name===o.artifact_name&&artifact.size_in_bytes===o.outer.bytes&&artifact.digest==="sha256:"+o.outer.sha256&&artifact.expired===false&&artifact.workflow_run.id===o.run_id&&artifact.workflow_run.head_sha===o.head);
 ck("Complete original spent log identity",h("authority/ROOT_ORIGINAL_JOB_LOG.txt").bytes===3991777&&h("authority/ROOT_ORIGINAL_JOB_LOG.txt").sha256==="fcd024b39db8b1adc0d1d212a650d7371f36d9c99dc5305f9a62a06b93624d9b"&&h("authority/ROOT_ORIGINAL_JOB_LOG.txt").git_blob_sha1==="d26376ae328670724ddf2e10aad4277856b536e1"&&o.root_joblog.requests_already_spent===1&&o.root_joblog.collector_requests===0);
 ck("Current target whole binding",cfg.target_bindings.file==="TARGET_BINDINGS.json"&&cfg.target_bindings.sha256===h("TARGET_BINDINGS.json").sha256);
 const run=j("authority/PROJECTED_RUN.json"),exp=j("authority/PROJECTED_EXPORT.json"),nativePins=j("authority/original_native/gate_pins.json"),nativeReview=j("authority/original_native/INDEPENDENT_CONTROL_REVIEW.json");
 ck("Exact scope44/2/2/6",same(target.scope,{accepted_inputs:44,new_modules:2,new_endpoints:2,native_stages:6})&&same(nativePins.new_scope,target.scope)&&same(run.scope,target.scope));
 ck("Exact current native schema",target.native_schema==="p196-r64-eight17-twenty-nineteen-native-v1-receipt"&&run.schema===target.native_schema&&target.export_schema==="p196-r64-eight17-twenty-nineteen-evidence-export-v1");
 ck("Original all six successful stages with no new admission",run.status==="passed"&&run.native_processes_started===6&&run.native_launch_attempts===6&&run.stages.length===6&&run.targets.length===2&&target.original_object_admission===null);
 ck("Original old-proof and key operations zero",run.old_source_compilations===0&&run.old_replays===0&&run.canonical_key_updates===0&&run.version_probes===0&&run.canonical_activation===false);
 ck("Exact original enabled native pins",nativePins.enabled===true&&h("authority/original_native/gate_pins.json").sha256===target.pins_sha256&&run.pins_sha256===target.pins_sha256);
 ck("Same limits and exact selected sources",same(nativePins.limits,target.limits)&&same(nativePins.targets,target.targets));
 ck("Complete original1448 packet tree",target.bootstrap_files.length===1448&&treeFromFiles(target.bootstrap_files).sha===target.packet_tree&&target.packet_tree==="9e6a8b8c78f0ea5375a0b5dedea347c0cbe22dcc");
 const rows=Object.fromEntries(target.bootstrap_files.map(x=>[x.path,x]));
 ck("No duplicate current bootstrap paths",Object.keys(rows).length===1448);
 const omission=target.expected_omissions[0],omitted=target.bootstrap_prefix+omission.packet_path;
 ck("One exact historical object omission",target.expected_omissions.length===1&&omission.export_path===omitted&&same(exp.omitted_regular_files,[{path:omitted,reason:"not_the_new_object"}]));
 ck("Omitted original object identity",rows[omission.packet_path].bytes===2429256&&rows[omission.packet_path].sha256==="a5ed353db17d07ffad963a758d4b343a448dd956afc371e21b8b977862a54b40"&&rows[omission.packet_path].git_blob_sha1==="4c103ab9088dd7412b5d0a35a235ff8898f3f008"&&rows[omission.packet_path].mode==="100644"&&omission.original_provider.original_mode===420);
 const exported=Object.keys(exp.members).filter(p=>p.startsWith(target.bootstrap_prefix));
 ck("Exact1548-member export and1447 exported bootstrap census",Object.keys(exp.members).length===1548&&exported.length===1447&&target.expected_inner_members===1549&&target.expected_manifest_members===1548&&target.expected_bootstrap_files===1448&&target.expected_exported_bootstrap_files===1447);
 for(const row of target.bootstrap_files){const p=target.bootstrap_prefix+row.path;ck("Original bootstrap source of size/SHA: "+row.path,p===omitted?!(p in exp.members):exp.members[p]?.bytes===row.bytes&&exp.members[p]?.sha256===row.sha256);ck("Original current mode/blob binding: "+row.path,row.mode==="100644"&&/^[a-f0-9]{40}$/.test(row.git_blob_sha1)&&/^[a-f0-9]{64}$/.test(row.sha256));}
 ck("Exact1447 original pins census",Object.keys(nativePins.files).length===1447);
 for(const [p,sha]of Object.entries(nativePins.files))ck("Original operative pin: "+p,rows[p]?.sha256===sha);
 const approved=Object.fromEntries(Object.entries(nativePins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"));
 ck("Exact genuine original1446 approvals",same(nativeReview.approved_immutable_input_sha256,approved)&&Object.keys(approved).length===1446&&same(nativeReview.approved_scope,target.scope)&&same(nativeReview.approved_limits,target.limits)&&nativeReview.status===target.control_review.status);
 ck("Exact original review descriptor",same(nativePins.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:h("authority/original_native/INDEPENDENT_CONTROL_REVIEW.json").sha256})&&target.control_review.sha256===h("authority/original_native/INDEPENDENT_CONTROL_REVIEW.json").sha256);
 for(const [p,sha]of Object.entries(nativeReview.approved_code_sha256))ck("Genuine original reviewed code body: "+p,h("authority/original_native/"+p).sha256===sha);
 const imported=j("authority/original_native/accepted_imports.json"),accepted=imported.imports;
 ck("Exactly44 original accepted module records",accepted.length===44&&new Set(accepted.map(x=>x.module)).size===44);
 for(const row of accepted){const rel=row.module.replaceAll(".","/");ck("Original object/link identity: "+row.module,run.accepted_import_snapshot[rel+".olean"]===row.object.sha256&&run.accepted_import_links[rel+".olean"].object_sha256===row.object.sha256);ck("Original restored source export identity: "+row.module,exp.members[target.native_prefix+"evidence/imports/"+rel+".lean"]?.sha256===row.source.sha256&&exp.members[target.native_prefix+"evidence/imports/"+rel+".lean"]?.bytes===row.source.bytes);}
 ck("All historical accepted cohorts unchanged",same([run.original35_count,run.accepted91_count,run.accepted_prior_ten_count,run.accepted_boundary_count,run.accepted_eight_count,run.accepted_eight17_count,run.accepted_eleventh33_count],[35,3,2,1,1,1,1])&&run.original_compiler_binary_sha256===null&&run.original_full_std_inventory===null&&run.original_unknown_runtime_fields_preserved===true&&same(run.original_acceptance_authority,imported.authority));
 const runtime=j("authority/original_native/runtime_manifest.json"),runtimeRows=runtime.files,counts={};for(const x of runtimeRows)counts[x.type]=(counts[x.type]??0)+1;
 ck("Exact historical runtime5145 rows",runtimeRows.length===5145&&same(counts,{file:4672,directory:461,symlink:12})&&new Set(runtimeRows.map(x=>x.path)).size===5145&&runtimeRows.filter(x=>x.type==="symlink").every(x=>!("mode" in x)));
 const runtimeMap=Object.fromEntries(runtimeRows.map(x=>[x.path,x])),runtimeHash=sha256(utf8(canon(runtimeMap)));
 ck("Exact runtime manifest and native metadata",h("authority/original_native/runtime_manifest.json").sha256===target.runtime.inventory.sha256&&same(run.runtime,target.runtime));
 const runtimeGuards=[run.runtime_inventory_before_native,...run.stages.map(x=>x.postcheck.runtime)];
 for(let i=0;i<runtimeGuards.length;i++){const g=runtimeGuards[i];ck("Original complete5151 runtime guard "+i,g.status==="passed"&&g.manifest_sha256===target.runtime.inventory.sha256&&g.declared_records===5145&&g.actual_entries===5151&&g.declared_regular_files===4672&&g.expected_records_sha256===runtimeHash&&g.actual_records_sha256===runtimeHash&&Object.keys(g.hydrator_parent_directories).length===6&&same(g.missing,[])&&same(g.extra,[])&&same(g.changed,[]));}
 const graph=Object.fromEntries([...accepted.map(x=>[x.module,x.imports]),...target.targets.map(x=>[x.module,x.source_imports])]);
 ck("Exact44 accepted plus two sequential source graph",same(graph,run.source_graph)&&same(graph,target.expected_success.source_graph));
 ck("Nineteen imports the exact newly compiled Twenty",same(target.targets[1].source_imports,[target.targets[0].module])&&target.targets[0].source_imports.length===1&&accepted.some(x=>x.module===target.targets[0].source_imports[0]));
 const success=target.expected_success,axioms=["propext","Classical.choice","Quot.sound"];
 ck("Exact original source roots and stage authority",same(success.target_records,run.targets)&&same(success.project_lean_roots,run.project_lean_roots)&&success.lean_path===run.lean_path&&same(success.allowed_axioms,axioms));
 let cumulative={};
 for(let k=0;k<2;k++){
  const t=target.targets[k],ep=target.endpoints[k],short=t.module.split(".").at(-1),rel=t.module.replaceAll(".","/"),src="authority/sources/"+short+".lean.txt",aud="authority/audits/"+short+".lean.txt",obj=success.objects[k];
  ck("Complete source/audit identity "+k,h(src).bytes===t.source_bytes&&h(src).sha256===t.source_sha256&&h(aud).bytes===t.audit_bytes&&h(aud).sha256===t.audit_sha256);
  ck("Complete original17/14/five literal types "+k,ep.module===t.module&&ep.original_binders===17&&ep.original_premises===14&&ep.conclusion_implications===5&&ep.literal_support.length===(k===0?20:19)&&F[src].includes(ep.full_declaration+" := by")&&F[aud].includes(ep.audit_literal_type)&&sha256(utf8(ep.literal_type))===ep.literal_type_sha256&&sha256(utf8(ep.audit_literal_type))===ep.audit_literal_type_sha256);
  ck("Exact original successful target "+k,same(run.targets[k],{module:t.module,status:"passed",source_sha256:t.source_sha256,audit_sha256:t.audit_sha256,object_sha256:obj.sha256,trace_sha256:null,canonical_replay_key:null,endpoint_axioms:{[ep.endpoint]:axioms}}));
  for(let n=0;n<3;n++){
   const index=3*k+n,s=run.stages[index],stage=["compile","official_replay","imported_audit"][n],record=Object.fromEntries(Object.entries(s).filter(([key])=>key!=="postcheck"));
   ck("Exact original stage metadata "+index,s.module===t.module&&s.stage===stage&&s.status==="passed"&&s.returncode===0&&s.seconds>0&&s.seconds<=1200&&same(record,success.stages[index])&&same(success.stage_order[index],{module:t.module,stage}));
   const flags=["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"];
   const cmd=stage==="compile"?[success.compiler_path,...flags,"-o",success.lean_path+"/"+rel+".olean",rel+".lean"]:stage==="official_replay"?[success.checker_path,t.module]:[success.compiler_path,...flags,"Audits/"+short+".lean"];
   ck("Exact original command/cwd "+index,same(cmd,s.command)&&s.cwd===success.source_cwd);
   if(stage==="compile")cumulative[rel+".olean"]=obj.sha256;
   const g=s.postcheck;
   ck("Complete cumulative object/input guard "+index,g.status==="passed"&&g.accepted_import_count===44&&g.actual_link_count===44&&same(g.failures,[])&&same(g.mode_failures,[])&&same(g.restored_objects,{status:"passed",count:44})&&same(g.new_object_hashes,cumulative));
   const logPath="authority/projected_logs/"+target.native_prefix+"evidence/"+short+"."+stage+".log",log=F[logPath],spec=success.logs[k].records[stage];
   ck("Exact original stage log including empty replay "+index,typeof log==="string"&&h(logPath).bytes===spec.bytes&&h(logPath).sha256===spec.sha256&&h(logPath).git_blob_sha1===spec.git_blob_sha1&&crc32(utf8(log))===spec.crc32&&s.log_sha256===spec.sha256);
   const prefix="'"+ep.endpoint+"' depends on axioms:";
   ck("Strict single endpoint axiom report "+index,stage==="official_replay"?log==="":log.startsWith(prefix)&&/^\s*\[propext,\s*Classical\.choice,\s*Quot\.sound\]\s*$/.test(log.slice(prefix.length)));
  }
 }
 ck("Final complete cumulative preservation",same(run.latest_postcheck,run.stages[5].postcheck)&&Object.keys(cumulative).length===2&&same(exp.allowed_new_objects,[...success.objects.map(x=>x.path)].sort()));
 const frames=[];for(const line of F["authority/ROOT_ORIGINAL_JOB_LOG.txt"].split("\n")){const m=/^\ufeff?\d{4}-\d{2}-\d{2}T[0-9:.]+Z P196_EVIDENCE_JSON (\{.*\})$/.exec(line);if(m)frames.push(JSON.parse(m[1]));}
 const announced=frames.filter(x=>x.kind==="file"),chunks=frames.filter(x=>x.kind==="chunk"),done=frames.filter(x=>x.kind==="complete");
 ck("Exact original147 console frames",frames.length===147&&announced.length===15&&chunks.length===131&&done.length===1&&frames.at(-1)===done[0]);
 const bodies={};for(const row of announced){let bytes=[],offset=0;const parts=chunks.filter(x=>x.path===row.path).sort((a,b)=>a.index-b.index);ck("Original console chunk count "+row.path,parts.length===row.chunks);for(let i=0;i<parts.length;i++){const p=parts[i],data=decodeCanonicalBase64(p.base64),pin=bytePin(data);ck("Original console exact chunk "+row.path+" "+i,p.index===i&&p.offset===offset&&data.length===Math.min(24576,row.bytes-offset)&&pin.bytes===p.bytes&&pin.sha256===p.sha256);for(const b of data)bytes.push(b);offset+=data.length;}const pin=bytePin(bytes);ck("Original complete console member "+row.path,pin.bytes===row.bytes&&pin.sha256===row.sha256&&pin.crc32===row.crc32&&row.original_zip_mode===420);bodies[row.path]=bytes;}
 ck("Complete exact15 projected paths",Object.keys(bodies).length===15&&same(Object.keys(bodies).sort(),Object.keys(target.projection.members).sort())&&same(done[0].expected_paths.slice().sort(),Object.keys(bodies).sort())&&done[0].transport_complete===true&&done[0].all_expected_members_present===true&&done[0].recorded_job_status==="success"&&same(done[0].missing_files,[])&&same(done[0].original_inner_archive,o.inner_expected));
 for(const [p,pin]of Object.entries(target.projection.members)){const actual=bytePin(bodies[p]);ck("Current complete original projection authority "+p,actual.bytes===pin.bytes&&actual.sha256===pin.sha256&&actual.git_blob_sha1===pin.git_blob_sha1&&actual.crc32===pin.crc32);}
 ck("Original console complete flags claim no acceptance or new execution",done[0].native_acceptance_claimed===false&&done[0].projected_partial_objects_are_not_accepted===true&&["native_proof_processes","extractor_network_requests","hosted_same_artifact_downloads","original_provider_acquisition_requests"].every(k=>done[0][k]===0));
 const parentTrees=j("PARENT_TREES.json");
 for(const [name,v]of Object.entries(parentTrees))ck("Exact original parent tree "+name,v.truncated===false&&gitTreeHash(v.tree)===v.sha);
 ck("Exact native publication parent hierarchy",cfg.publication.parent_commit===o.head&&cfg.publication.parent_tree===parentTrees.root.sha&&parentTrees.root.tree.find(x=>x.path==="research").sha===parentTrees.research.sha&&parentTrees.research.tree.find(x=>x.path==="checkpoints").sha===parentTrees.checkpoints.sha&&parentTrees.checkpoints.tree.every(x=>x.path!=="f86-twenty-nineteen-original-archive-custody-20261225"));
 ck("Detached-only publication contract",cfg.publication.git_object_writes_only===true&&cfg.publication.ref_updates===0&&cfg.publication.full_blob_readbacks===true&&cfg.publication.raw_archive_chunks===true&&cfg.publication.output_root==="research/checkpoints/f86-twenty-nineteen-original-archive-custody-20261225/actual_51935118968_1");
 ck("Collector has no native/archive process launch imports",!/^import (?:subprocess|socket|shutil|pickle|marshal)\b/m.test(source)&&!/(?<!\.)\b(?:eval|exec|compile|__import__)\s*\(/.test(source)&&!/\b(?:subprocess|os\.system|os\.popen)\b/.test(source.replace(/^"""[\s\S]*?"""/m,"")));
 ck("Collector exact one artifact invocation",occurrences(source,"client.download_original_once(cfg, out)")===1&&source.includes('NETWORK["original_artifact_requests"] == 0')&&source.includes('with latch.open("xb")')&&source.includes('os.fsync(stream.fileno())'));
 ck("Strict endpoint allowlist excludes logs and refs",source.includes('path in ("/git/blobs", "/git/trees", "/git/commits")')&&!source.includes('"/git/refs')&&!source.includes('"/logs"')&&source.includes('"job_log_requests": 0'));
 ck("Future workflow preflight precedes one transfer",workflow.indexOf("Authenticate the genuine inactive DATA review")<workflow.indexOf('python3 -I -B "$P196_DATA_PACKET/collect_original.py"')&&workflow.includes("fetch-depth: 2")&&workflow.includes("persist-credentials: false")&&workflow.includes("timeout-minutes: 20")&&workflow.includes("actions: read")&&workflow.includes("contents: write"));
 ck("Future activation exact three-file delta guard",workflow.includes('delta == expected')&&workflow.includes('review["candidate"]["commit"]')&&workflow.includes('Path(cfg["workflow"]).read_bytes() == (packet/"WORKFLOW.yml").read_bytes()'));
 ck("Future AST is a guard, not a claimed author execution",workflow.includes('ast.parse')&&j("AUTHORING_HISTORY.json").execution.Python_AST===false);
 const req=j("CONTROL_REVIEW_REQUIREMENTS.json");
 ck("Current required review schema and code identity",req.required_review_status==="PASS_TWENTY_NINETEEN44_ORIGINAL_DATA_COLLECTOR_INACTIVE"&&req.required_fields.approved_code_sha256["collect_original.py"]===h("collect_original.py").sha256&&req.workflow_sha256===h("WORKFLOW.yml").sha256&&source.includes(req.required_review_status)&&workflow.includes(req.required_review_status));
 return {schema:1,status:checks.every(x=>x.passed)?"PASS_AUTHOR_DATA_CHECKS_ONLY":"FAIL_AUTHOR_DATA_CHECKS",check_count:checks.length,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed),checks,execution:{kind:"Pure JavaScript DATA checks over supplied complete immutable UTF8 bodies",Python_AST:false,collector:false,Lean:false,checker:false,controller:false,project_helper:false,model:false,original_provider_requests:0,refs:0},qualification:"Author verification is not independent approval, archive custody, or native acceptance. Saved console bytes are decoded; no original ZIP is fetched or inflated and no historical physical root is freshly rehashed."};
}
