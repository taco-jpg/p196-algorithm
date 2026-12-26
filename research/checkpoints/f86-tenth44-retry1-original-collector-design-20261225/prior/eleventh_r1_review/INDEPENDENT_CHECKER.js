// Independent static DATA checker for exact collector1004; no Python/project/native execution.

function utf8(s){const a=[];for(const c of s){const x=c.codePointAt(0);if(x<128)a.push(x);else if(x<2048)a.push(192|(x>>6),128|(x&63));else if(x<65536)a.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else a.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return a;}
function pad(b){const a=Array.from(b),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);return a;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=Array(80);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h[0]=(h[0]+A)|0;h[1]=(h[1]+B)|0;h[2]=(h[2]+C)|0;h[3]=(h[3]+D)|0;h[4]=(h[4]+E)|0;}return hex(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=pad(b),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const S1=R(E,6)^R(E,11)^R(E,25),ch=(E&F)^(~E&G),t1=(H+S1+ch+K[i]+w[i])|0,S0=R(A,2)^R(A,13)^R(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return hex(h);}
function pins(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob_sha1:sha1(utf8("blob "+b.length+"\0").concat(b))};}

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
function canon(v){if(Array.isArray(v))return "["+v.map(canon).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";return JSON.stringify(v);}
function crc32(bytes){let c=0xffffffff;for(const b of bytes){c^=b;for(let i=0;i<8;i++)c=(c>>>1)^((c&1)?0xedb88320:0);}return((c^0xffffffff)>>>0).toString(16).padStart(8,"0");}
function from64(s){if(s.length%4||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("noncanonical base64");const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];for(let i=0;i<s.length;i+=4){const n=(chars.indexOf(s[i])<<18)|(chars.indexOf(s[i+1])<<12)|((s[i+2]==="="?0:chars.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:chars.indexOf(s[i+3]));a.push((n>>>16)&255);if(s[i+2]!=="=")a.push((n>>>8)&255);if(s[i+3]!=="=")a.push(n&255);}if(to64(a)!==s)throw Error("noncanonical base64 bits");return a;}
function to64(a){const c="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let s="";for(let i=0;i<a.length;i+=3){const n=(a[i]<<16)|((a[i+1]??0)<<8)|(a[i+2]??0);s+=c[n>>>18]+c[(n>>>12)&63]+(i+1<a.length?c[(n>>>6)&63]:"=")+(i+2<a.length?c[n&63]:"=");}return s;}
function bytePin(a){return{bytes:a.length,sha256:sha256(a),git_blob_sha1:sha1(utf8("blob "+a.length+"\0").concat(a)),crc32:crc32(a)};}
function runIndependentCollectorReview(input){
 const checks=[],check=(name,ok,detail)=>{checks.push({check:name,passed:!!ok,...(detail===undefined?{}:{detail})});};
 const B=input.bodies,J=p=>JSON.parse(B[p]),eq=(a,b)=>canon(a)===canon(b),paths=Object.keys(B).sort();
 const cfg=J("INPUTS.json"),target=J("TARGET_BINDINGS.json"),manifest=J("SOURCE_MANIFEST.json"),capture=J("authority/ORIGINAL_FAILURE_CAPTURE.json"),native=J("authority/PROJECTED_RUN.json"),exported=J("authority/PROJECTED_EXPORT.json"),accepted=J("authority/TARGET_ACCEPTED_IMPORTS.json"),pinsNative=J("authority/TARGET_ACTUAL_PINS.json"),oldReview=J("authority/TARGET_CONTROL_REVIEW.json"),targetTree=J("authority/TARGET_ACTUAL_PACKET_TREE.json");
 const C="1004ac542d4b5bfc2c0262ced484e3110cf5ac21",P="5b3c2f7424cdb89b29cdf75cf77c613dcaf244b2",root="research/checkpoints/f86-eleventh43-retry1-original-collector-design-20261225",head="d45d080445969b24ee98dd98093ce29f8d23133b";
 check("hash known SHA256 empty",sha256([])==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
 check("hash known SHA256 abc",pins("abc").sha256==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
 check("hash known Git empty blob",pins("").git_blob_sha1==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
 check("CRC32 known 123456789",crc32(utf8("123456789"))==="cbf43926");
 check("base64 known vector",eq(from64("YWJj"),utf8("abc"))&&to64(utf8("hello"))==="aGVsbG8=");
 check("exact candidate commit",input.candidate.sha===C&&input.candidate.commit.tree.sha==="17a1effafefb13c0625852c1e3517f78820f5192"&&eq(input.candidate.parents.map(x=>x.sha),[P]));
 check("exact42 additions",input.candidate.files.length===42&&input.candidate.files.every(x=>x.status==="added"&&x.filename.startsWith(root+"/"))&&eq(paths,input.candidate.files.map(x=>x.filename.slice(root.length+1)).sort()));
 check("native original actual immutable commit",input.native_commit.sha===head&&input.native_commit.commit.tree.sha===target.tree);
 check("actual candidate packet entry",input.candidate_entry.sha==="b6996e5950adb7c115fb66bf85d707fa27366443");
 const currentRows=paths.map(path=>({path,...pins(B[path]),mode:"100644"}));
 for(const row of currentRows){
  const c=input.candidate.files.find(x=>x.filename===root+"/"+row.path),r=input.read_rows.find(x=>x.path===row.path);
  check("whole current body and actual Git identity: "+row.path,c&&c.sha===row.git_blob_sha1&&r&&r.full_read===true&&r.pass===true&&r.bytes===row.bytes&&r.sha256===row.sha256&&r.git_blob_sha1===row.git_blob_sha1&&r.mode==="100644");
  check("safe current relative path: "+row.path,!row.path.startsWith("/")&&!row.path.includes("\\")&&!row.path.includes(":")&&!row.path.split("/").some(x=>!x||x==="."||x===".."||x.toUpperCase()==="TRANSFER_PRIVATE.JSON"));
 }
 const currentTree=treeFromFiles(currentRows);
 check("all current mode/body rows recover actual packet tree",currentTree.sha===input.candidate_entry.sha);
 check("complete42 bodies/total3375558 bytes",currentRows.length===42&&currentRows.reduce((n,r)=>n+r.bytes,0)===3375558);
 check("disabled genuine pending review",cfg.enabled===false&&J("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_GENUINE_INDEPENDENT_DATA_COLLECTOR_REVIEW");
 check("exact descriptor two fields",eq(Object.keys(cfg.review).sort(),["file","sha256"])&&cfg.review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&cfg.review.sha256===pins(B[cfg.review.file]).sha256);
 check("forty immutable rows exclude only INPUTS/review",eq(Object.keys(cfg.immutable_files).sort(),paths.filter(p=>p!=="INPUTS.json"&&p!=="INDEPENDENT_CONTROL_REVIEW.json"))&&Object.keys(cfg.immutable_files).length===40);
 for(const [p,s]of Object.entries(cfg.immutable_files))check("current immutable SHA: "+p,pins(B[p]).sha256===s);
 check("manifest39 exact exclusion",eq(manifest.rows.map(x=>x.path).sort(),paths.filter(p=>!manifest.exclusions.includes(p)))&&eq(manifest.exclusions.sort(),["INDEPENDENT_CONTROL_REVIEW.json","INPUTS.json","SOURCE_MANIFEST.json"])&&manifest.rows.length===39);
 for(const r of manifest.rows)check("source manifest full row: "+r.path,eq({path:r.path,...pins(B[r.path]),mode:"100644"},r));
 check("target descriptor body",cfg.target_bindings.file==="TARGET_BINDINGS.json"&&cfg.target_bindings.sha256===pins(B["TARGET_BINDINGS.json"]).sha256);
 const orig=cfg.original;
 check("exact one new original and old spent boundary",orig.run_id===51908317653&&orig.job_id===160487508690&&orig.artifact_id===17896516725&&orig.attempt===1&&orig.head===head&&cfg.prior_originals.length===1&&cfg.prior_originals[0].run_id===51902583816&&cfg.prior_originals[0].forbidden===true);
 check("one artifact zero retry zero joblog zero proof",eq(cfg.acquisition,{artifact_endpoint_invocations:1,automatic_retries:0,job_log_requests:0,proof_execution:0,archived_code_execution:false})&&eq(cfg.root_counters,{new_artifact_requests_before_collector:0,new_joblog_requests_before_collector:1,new_joblog_requests_by_collector:0}));
 check("native target original head/scope",target.head===head&&target.tree===input.native_commit.commit.tree.sha&&eq(target.scope,{accepted_inputs:43,new_modules:1,new_endpoints:1,native_stages:3}));
 check("unchanged exact original process limits",eq(target.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
 const parentTrees=J("PARENT_TREES.json");
 for(const label of ["root","research","checkpoints"]){
  const t=parentTrees[label];check("complete parent tree hash: "+label,t.truncated===false&&gitTreeHash(t.tree)===t.sha);
 }
 check("parent hierarchy exact",parentTrees.root.sha===target.tree&&parentTrees.root.tree.find(r=>r.path==="research").sha===parentTrees.research.sha&&parentTrees.research.tree.find(r=>r.path==="checkpoints").sha===parentTrees.checkpoints.sha);
 check("new output directory absent from original",parentTrees.checkpoints.tree.every(r=>r.path!=="f86-eleventh43-retry1-original-archive-custody-20261225"));
 check("detached publication exact boundary",cfg.publication.parent_commit===head&&cfg.publication.parent_tree===target.tree&&cfg.publication.output_root==="research/checkpoints/f86-eleventh43-retry1-original-archive-custody-20261225/actual_51908317653_1"&&cfg.publication.ref_updates===0&&cfg.publication.git_object_writes_only===true&&cfg.publication.full_blob_readbacks===true&&cfg.publication.raw_archive_chunks===true);
 const actualRows=targetTree.tree.filter(r=>r.type==="blob");
 check("complete actual1264 input target tree",targetTree.truncated===false&&targetTree.sha===target.packet_tree&&actualRows.length===1264&&input.native_entry.sha===target.packet_tree);
 check("target rows exactly1264 unique",target.bootstrap_files.length===1264&&new Set(target.bootstrap_files.map(r=>r.path)).size===1264);
 for(const r of target.bootstrap_files){
  const a=actualRows.find(x=>x.path===r.path);
  check("target original mode/blob/size row: "+r.path,!!a&&a.mode===r.mode&&a.sha===r.git_blob_sha1&&a.size===r.bytes&&/^[0-9a-f]{64}$/.test(r.sha256));
 }
 const targetCalc=treeFromFiles(target.bootstrap_files);
 check("all target rows recover authenticated original subtree",targetCalc.sha===target.packet_tree);
 check("all inherited target directory rows authenticated",targetTree.tree.filter(r=>r.type==="tree").every(r=>targetCalc.trees[r.path]?.sha===r.sha));
 check("root capture commit exact",input.capture_commit.sha===P);
 for(const [copy,original]of [["authority/ROOT_ACTUAL_RUN.json","ACTUAL_RUN.json"],["authority/ROOT_ACTUAL_JOBS.json","ACTUAL_JOBS.json"],["authority/ROOT_ARTIFACT_METADATA.json","ARTIFACT_METADATA.json"],["authority/ORIGINAL_FAILURE_CAPTURE.json","ORIGINAL_FAILURE_CAPTURE.json"],["authority/PROJECTED_EXPORT.json","original_projected/"+target.export_member],["authority/PROJECTED_RUN.json","original_projected/"+target.native_prefix+"evidence/run.json"],["authority/PROJECTED_COMPILE.log","original_projected/"+target.native_prefix+"evidence/OuterElevenTenEightSeventeenEleventhSupport.compile.log"],["authority/TARGET_SOURCE.lean.txt","original_projected/"+target.native_prefix+"lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenEleventhSupport.lean"],["authority/TARGET_AUDIT.lean.txt","original_projected/"+target.native_prefix+"lean/Audits/OuterElevenTenEightSeventeenEleventhSupport.lean"]]){
  const a=input.capture_commit.files.find(r=>r.filename==="research/checkpoints/f86-eight17-eleventh-retry1-original-51908317653-20261225/"+original);
  check("exact original capture blob reuse: "+copy,!!a&&a.sha===pins(B[copy]).git_blob_sha1);
 }
 const metadata={run:J("authority/ROOT_ACTUAL_RUN.json"),job:J("authority/ROOT_ACTUAL_JOBS.json").jobs[0],artifact:J("authority/ROOT_ARTIFACT_METADATA.json").artifacts[0]};
 check("saved metadata wrappers singular",eq(Object.keys(J("authority/ROOT_ACTUAL_JOBS.json")),["jobs"])&&J("authority/ROOT_ACTUAL_JOBS.json").jobs.length===1&&eq(Object.keys(J("authority/ROOT_ARTIFACT_METADATA.json")),["artifacts"])&&J("authority/ROOT_ARTIFACT_METADATA.json").artifacts.length===1);
 for(const [k,s]of Object.entries(orig.terminal_metadata_files))check("complete saved metadata pin: "+k,eq(pins(B[s.file]),{bytes:s.bytes,sha256:s.sha256,git_blob_sha1:s.git_blob_sha1}));
 const r=metadata.run,j=metadata.job,a=metadata.artifact;
 check("saved terminal run matches future GET guard",r.id===orig.run_id&&r.run_attempt===1&&r.head_sha===head&&r.head_branch===orig.branch&&r.event==="push"&&r.status==="completed"&&r.conclusion==="failure"&&r.workflow_id===orig.workflow_id);
 check("saved terminal job matches future GET guard",j.id===orig.job_id&&j.run_id===orig.run_id&&j.name==="verify"&&j.status==="completed"&&j.conclusion==="failure"&&new Set(j.steps.map(x=>x.number)).size===j.steps.length);
 for(const [name,result]of Object.entries({"Preserve and verify exact forty-three-input bootstrap":"success","Restore the exact previously exported runtime":"success","Verify exactly one new Eight17 Eleventh module and one complete endpoint":"failure","Preserve every actual input and diagnostic":"success"})){
 const rows=j.steps.filter(x=>x.name===name);check("exact observed stage: "+name,rows.length===1&&rows[0].status==="completed"&&rows[0].conclusion===result);
 }
 check("saved artifact metadata matches future GET guard",a.id===orig.artifact_id&&a.name===orig.artifact_name&&a.size_in_bytes===orig.outer.bytes&&a.digest==="sha256:"+orig.outer.sha256&&a.expired===false&&a.workflow_run.id===orig.run_id&&a.workflow_run.head_sha===head);
 check("unchanged original control/pins runtime/scope",pinsNative.enabled===true&&pinsNative.runtime.inventory.sha256===target.runtime.inventory.sha256&&eq(pinsNative.new_scope,target.scope)&&eq(pinsNative.limits,target.limits)&&pins(B["authority/TARGET_ACTUAL_PINS.json"]).sha256===target.pins_sha256);
 const knownNativeFiles={"authority/TARGET_ACTUAL_PINS.json":"gate_pins.json","authority/TARGET_CONTROL_REVIEW.json":"INDEPENDENT_CONTROL_REVIEW.json","authority/TARGET_ACTUAL_CONTROLLER.py.txt":"run_gate.py","authority/TARGET_ACTUAL_WORKFLOW.yml":"WORKFLOW.yml","authority/TARGET_HELPER_TEXT.py.txt":"fetch_text.py","authority/TARGET_SOURCE.lean.txt":target.target.source_file,"authority/TARGET_AUDIT.lean.txt":target.target.audit_file,"authority/TARGET_ACCEPTED_IMPORTS.json":"accepted_imports.json"};
 const nativeCopyBindings=[];
 for(const [copy,p]of Object.entries(knownNativeFiles)){
  let row=target.bootstrap_files.find(r=>r.path===p);
  if(copy==="authority/TARGET_HELPER_TEXT.py.txt"&&!row){row=target.bootstrap_files.find(r=>r.sha256===pins(B[copy]).sha256);}
  check("complete target authority-copy immutable binding: "+copy,!!row&&row.sha256===pins(B[copy]).sha256&&row.bytes===pins(B[copy]).bytes&&row.git_blob_sha1===pins(B[copy]).git_blob_sha1);
  nativeCopyBindings.push({copy,original_path:row?.path??p,...pins(B[copy])});
 }
 const oldMap=Object.fromEntries(Object.entries(pinsNative.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json"));
 check("genuine old control approval1262 exact",oldReview.status===target.control_review.status&&Object.keys(oldMap).length===1262&&eq(oldMap,oldReview.approved_immutable_input_sha256)&&eq(oldReview.approved_scope,target.scope)&&eq(oldReview.approved_limits,target.limits)&&pins(B["authority/TARGET_CONTROL_REVIEW.json"]).sha256===target.control_review.sha256&&eq(pinsNative.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:target.control_review.sha256}));
 for(const[p,s]of Object.entries(pinsNative.files)){const t=target.bootstrap_files.find(x=>x.path===p);check("all original operative input map row: "+p,!!t&&t.sha256===s);}
 for(const[p,s]of Object.entries(oldReview.approved_code_sha256)){const t=target.bootstrap_files.find(x=>x.path===p);check("all original genuinely reviewed code binding: "+p,!!t&&t.sha256===s);}
 check("full source/audit original identity",pins(B["authority/TARGET_SOURCE.lean.txt"]).sha256===target.target.source_sha256&&pins(B["authority/TARGET_SOURCE.lean.txt"]).bytes===target.target.source_bytes&&pins(B["authority/TARGET_AUDIT.lean.txt"]).sha256===target.target.audit_sha256&&pins(B["authority/TARGET_AUDIT.lean.txt"]).bytes===target.target.audit_bytes);
 const ep=target.endpoints;
 check("full source declaration and audit literal",B["authority/TARGET_SOURCE.lean.txt"].includes(ep.full_declaration+" := by")&&B["authority/TARGET_AUDIT.lean.txt"].includes(ep.audit_literal_type)&&pins(ep.literal_type).sha256===ep.literal_type_sha256&&pins(ep.audit_literal_type).sha256===ep.audit_literal_type_sha256);
 check("exact original17/14 and33 support alternatives",ep.original_binders===17&&ep.original_premises===14&&ep.literal_support.length===33&&new Set(ep.literal_support.map(canon)).size===33&&ep.public_telescope.trim().startsWith("(t : Nat)")&&ep.literal_type.includes(ep.public_telescope));
 const exportMembers=exported.members;
 check("complete export1351 and whole inner1352 distinction",Object.keys(exportMembers).length===1351&&exported.schema===target.export_schema&&exported.job_status==="failure"&&exported.old_import_roots_exported===false&&exported.provider_cache_exported===false&&exported.runtime_binary_archive_exported===false);
 const om=target.expected_omissions;
 check("only exact historical object omission",om.length===1&&eq(exported.omitted_regular_files,[{path:om[0].export_path,reason:"not_the_new_object"}])&&!Object.hasOwn(exportMembers,om[0].export_path));
 const omit=om[0],omrow=target.bootstrap_files.find(x=>x.path===omit.packet_path),p=omit.original_provider;
 check("omitted provider literal equality",omrow.git_blob_sha1===p.git_blob&&omrow.sha256===p.sha256&&omrow.bytes===p.bytes&&parseInt(omrow.mode.slice(-3),8)===p.original_mode&&eq(accepted.imports.at(-1).object,p));
 const exportedBootstrap=Object.keys(exportMembers).filter(p=>p.startsWith(target.bootstrap_prefix)).map(p=>p.slice(target.bootstrap_prefix.length));
 check("all1263 exported bootstrap names exact",eq(exportedBootstrap.sort(),target.bootstrap_files.map(x=>x.path).filter(x=>x!==omit.packet_path).sort()));
 for(const row of target.bootstrap_files.filter(x=>x.path!==omit.packet_path)){const e=exportMembers[target.bootstrap_prefix+row.path];check("saved export to original target exact byte/SHA: "+row.path,e&&e.bytes===row.bytes&&e.sha256===row.sha256);}
 check("43 accepted records/unique identities",accepted.imports.length===43&&new Set(accepted.imports.map(x=>x.module)).size===43&&Object.keys(native.accepted_import_snapshot).length===43&&Object.keys(native.accepted_import_links).length===43);
 for(const row of accepted.imports){
  const rel=row.module.replaceAll(".","/"),exp=exportMembers[target.native_prefix+"evidence/imports/"+rel+".lean"];
  check("original43 source export: "+row.module,!!exp&&exp.bytes===row.source.bytes&&exp.sha256===row.source.sha256);
  check("original43 object/link receipt: "+row.module,native.accepted_import_snapshot[rel+".olean"]===row.object.sha256&&native.accepted_import_links[rel+".olean"].object_sha256===row.object.sha256);
 }
 check("all native outcome/counters correctly failed",native.status==="failed"&&native.source_commit===head&&native.pins_sha256===target.pins_sha256&&eq(native.scope,target.scope)&&native.targets.length===0&&native.native_processes_started===1&&native.native_launch_attempts===1&&native.stages.length===1&&native.old_source_compilations===0&&native.old_replays===0&&native.canonical_key_updates===0&&native.version_probes===0&&native.canonical_activation===false);
 const st=native.stages[0];
 check("actual failed compile only",st.module===target.target.module&&st.stage==="compile"&&st.returncode===1&&st.status==="failed"&&st.seconds===27.236916927999914&&pins(B["authority/PROJECTED_COMPILE.log"]).sha256===st.log_sha256&&B["authority/PROJECTED_COMPILE.log"].includes("sorryAx"));
 check("no accepted new object or later stage",!Object.keys(exportMembers).some(p=>p===target.native_prefix+"objects/"+target.target.module.replaceAll(".","/")+".olean"||p===target.native_prefix+"evidence/"+target.target.module.split(".").at(-1)+".official_replay.log"||p===target.native_prefix+"evidence/"+target.target.module.split(".").at(-1)+".imported_audit.log"));
 check("all old cohort/runtime unknown fields preserved",eq([native.original35_count,native.accepted91_count,native.accepted_prior_ten_count,native.accepted_boundary_count,native.accepted_eight_count,native.accepted_eight17_count],[35,3,2,1,1,1])&&native.original_compiler_binary_sha256===null&&native.original_full_std_inventory===null&&native.original_unknown_runtime_fields_preserved===true&&eq(native.original_acceptance_authority,accepted.authority)&&eq(native.runtime,target.runtime));
 const guardRows=[native.runtime_inventory_before_native,st.postcheck.runtime,native.failure_runtime_postcheck];
 for(let i=0;i<guardRows.length;i++){const g=guardRows[i];check("authentic complete5151 runtime guard "+i,g.status==="passed"&&g.manifest_sha256===target.runtime.inventory.sha256&&g.declared_records===5145&&g.actual_entries===5151&&g.declared_regular_files===4672&&Object.keys(g.hydrator_parent_directories).length===6&&g.expected_records_sha256===g.actual_records_sha256&&g.expected_records_sha256==="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"&&eq(g.missing,[])&&eq(g.extra,[])&&eq(g.changed,[]));}
 check("stage source/object/mode guard passed",st.postcheck.status==="passed"&&st.postcheck.accepted_import_count===43&&st.postcheck.actual_link_count===43&&eq(st.postcheck.new_object_hashes,{})&&eq(st.postcheck.failures,[])&&eq(st.postcheck.mode_failures,[])&&eq(st.postcheck.restored_objects,{status:"passed",count:43})&&eq(native.latest_postcheck,st.postcheck));
 check("failure source/object/mode guard passed",native.failure_postcheck.status==="passed"&&native.failure_postcheck.accepted_import_count===43&&native.failure_postcheck.actual_link_count===43&&eq(native.failure_postcheck.new_object_hashes,{})&&eq(native.failure_postcheck.failures,[])&&eq(native.failure_import_modes,{status:"passed"}));
 const delta=J("SOURCE_AND_WORKFLOW_DELTA.json");
 for(const key of ["source","workflow"]){const d=delta[key];check("explicit full-body replacement and inverse: "+key,eq(pins(B[d.base_file]),{bytes:d.base.bytes,sha256:d.base.sha256,git_blob_sha1:d.base.git_blob_sha1})&&eq(pins(B[d.current_file]),{bytes:d.current.bytes,sha256:d.current.sha256,git_blob_sha1:d.current.git_blob_sha1})&&d.inverse.includes("Restore")&&d.forward.includes("omplete"));}
 const projection=Object.fromEntries(Object.entries(cfg).filter(([k])=>k!=="enabled"&&k!=="review"));
 return {checks,all_pass:checks.every(c=>c.passed),failed:checks.filter(c=>!c.passed),current_rows:currentRows,current_tree:currentTree,approved_input_projection_sha256:pins(canon(projection)).sha256,approved_immutable_input_sha256:cfg.immutable_files,approved_original:orig,approved_code_sha256:{"collect_original.py":pins(B["collect_original.py"]).sha256},native_copy_bindings:nativeCopyBindings,scope_qualification:"Static DATA review only; no collector/Python AST/Lean/helper/provider/ref/model execution; no actual archive or old-root rehash in this review."};
}

function runIndependentProjectionAndCodeReview(input){
 const B=input.bodies,cfg=JSON.parse(B["INPUTS.json"]),target=JSON.parse(B["TARGET_BINDINGS.json"]),checks=[],check=(name,ok,detail)=>checks.push({check:name,passed:!!ok,...(detail===undefined?{}:{detail})}),eq=(a,b)=>canon(a)===canon(b),code=B["collect_original.py"],workflow=B["WORKFLOW.yml"];
 const log=B["authority/ROOT_ORIGINAL_JOB_LOG.txt"],frames=log.split("\n").map(l=>l.match(/^\ufeff?\d{4}-\d{2}-\d{2}T[0-9:.]+Z P196_EVIDENCE_JSON (\{.*\})$/)).filter(Boolean).map(x=>JSON.parse(x[1]));
 const announced=frames.filter(x=>x.kind==="file"),chunks=frames.filter(x=>x.kind==="chunk"),done=frames.filter(x=>x.kind==="complete");
 check("whole root-saved spent joblog exact",pins(log).bytes===cfg.original.root_joblog.bytes&&pins(log).sha256===cfg.original.root_joblog.sha256);
 check("27 actual frames,6 members,20 chunks,1 terminal",frames.length===27&&announced.length===6&&chunks.length===20&&done.length===1&&frames.at(-1)===done[0]);
 check("projection excludes echoed commands",log.split("\n").filter(x=>x.includes("P196_EVIDENCE_JSON")).length===31&&frames.length===27);
 check("all6 unique announced paths",new Set(announced.map(x=>x.path)).size===6&&chunks.every(c=>announced.some(a=>a.path===c.path)));
 const map={
 [target.export_member]:"authority/PROJECTED_EXPORT.json",
 [target.native_prefix+"evidence/run.json"]:"authority/PROJECTED_RUN.json",
 [target.native_prefix+"evidence/OuterElevenTenEightSeventeenEleventhSupport.compile.log"]:"authority/PROJECTED_COMPILE.log",
 [target.native_prefix+"lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenEleventhSupport.lean"]:"authority/TARGET_SOURCE.lean.txt",
 [target.native_prefix+"lean/Audits/OuterElevenTenEightSeventeenEleventhSupport.lean"]:"authority/TARGET_AUDIT.lean.txt"};
 const projectionRows=[];
 for(const a of announced){
  const parts=chunks.filter(c=>c.path===a.path).sort((x,y)=>x.index-y.index),bytes=[];let offset=0;
  check("saved projection exact chunk count: "+a.path,parts.length===a.chunks);
  for(let i=0;i<parts.length;i++){
   const p=parts[i],raw=from64(p.base64),pin=bytePin(raw);
   check("canonical original chunk/index/offset/hash: "+a.path+":"+i,p.index===i&&p.offset===offset&&pin.bytes===p.bytes&&pin.sha256===p.sha256&&raw.length===Math.min(24576,a.bytes-offset)&&to64(raw)===p.base64);
   bytes.push(...raw);offset+=raw.length;
  }
  const pin=bytePin(bytes);
  check("whole original projected bytes/SHA/CRC: "+a.path,pin.bytes===a.bytes&&pin.sha256===a.sha256&&pin.crc32===a.crc32&&a.original_zip_mode===420);
  if(map[a.path])check("independent projection equals complete authority body: "+a.path,eq(bytes,utf8(B[map[a.path]])));
  else check("exact154byte bootstrap success diagnostic",a.path==="r64-eight17-eleventh-bootstrap.log"&&pin.bytes===154&&pin.sha256==="af73dbf183fc5d465960f1b0f5ccb49721254a3b7ce0859ffbf5721a3d3729f5");
  projectionRows.push({path:a.path,...pin,original_zip_mode:a.original_zip_mode,chunks:a.chunks});
 }
 const completed=done[0],label=target.target.module.split(".").at(-1),missing=[target.native_prefix+"evidence/"+label+".imported_audit.log",target.native_prefix+"evidence/"+label+".official_replay.log",target.native_prefix+"objects/"+target.target.module.replaceAll(".","/")+".olean"];
 check("exact completed original projection declarations",eq(completed.files,announced.map(({kind,...r})=>r))&&eq([...completed.expected_paths].sort(),[...announced.map(x=>x.path),...missing].sort())&&eq(completed.missing_files.map(x=>x.path).sort(),missing.sort()));
 check("completed projection stays failed and nonaccepting",completed.transport_complete===true&&completed.all_expected_members_present===false&&completed.recorded_job_status==="failure"&&eq(completed.original_inner_archive,cfg.original.inner_expected)&&completed.native_acceptance_claimed===false&&completed.projected_partial_objects_are_not_accepted===true&&["native_proof_processes","extractor_network_requests","hosted_same_artifact_downloads","original_provider_acquisition_requests"].every(k=>completed[k]===0));
 const functionalSpans=[
 ["check","def check(","def digest("],["digest","def digest(","def identity("],["JSON and paths","def unique_pairs(","def git_tree_sha("],
 ["Git tree hashing","def git_tree_sha(","class NoRedirect"],["Network and once latch","class NoRedirect","def preflight("],
 ["Inactive review preflight","def preflight(","def validate_provider_metadata("],["Fresh and saved metadata","def validate_provider_metadata(","def archive_inventory("],
 ["ZIP bounds and CRC","def archive_inventory(","def runtime_guard("],["Runtime receipts","def runtime_guard(","def projection_from_saved_root_log("],
 ["Saved original projection","def projection_from_saved_root_log(","def verify_failed_native_record("],["Failed native evidence","def verify_failed_native_record(","def verify_archive("],
 ["Whole archive custody","def verify_archive(","class DetachedPublisher"],["Detached Git publisher","class DetachedPublisher","def publish_custody("],
 ["Lossless chunk publication","def publish_custody(","def main("],["Main failure preservation","def main(","\nif __name__ =="]
 ];
 const spans=[];
 for(const[name,start,end]of functionalSpans){const i=code.indexOf(start),j=code.indexOf(end,i+start.length);check("complete read static code span: "+name,i>=0&&j>i);spans.push({name,start_line:code.slice(0,i).split("\n").length,end_line:code.slice(0,j).split("\n").length,...pins(code.slice(i,j))});}
 const requiredSnippets={
 "artifact attempt latch exclusive before endpoint":'with latch.open("xb") as stream:',
 "attempt latch flushed and fsynced":'os.fsync(stream.fileno())',
 "strict original counter before opening":'NETWORK["original_artifact_requests"] = 1',
 "one original path":'url = API + "/actions/artifacts/" + str(ORIGINAL_ARTIFACT) + "/zip"',
 "automatic redirect handler disabled":'self.opener = urllib.request.build_opener(NoRedirect())',
 "signed credentials stripped":'headers = {"User-Agent": "p196-eleventh43-data-custody", "Accept-Encoding": "identity"}',
 "strict redirected storage protocols":'parsed.scheme == "https" and parsed.username is None',
 "three redirect bound":'bool(location) and hop < 3',
 "bounded streamed outer":'block = response.read(min(1048576, limit - total + 1))',
 "partial outer file exclusive":'with response, destination.open("xb") as stream:',
 "complete outer byte requirement":'check("complete original transfer length", total == limit)',
 "exact inner equality before parsing":'identity("whole original inner archive", inner_raw, cfg["original"]["inner_expected"])',
 "reject duplicate JSON keys":'if key in result:',
 "reject traversal and private paths":'p.upper() != "TRANSFER_PRIVATE.JSON"',
 "ZIP encrypted member rejection":'not (info.flag_bits & 1)',
 "no special or symlink ZIP members":'stat.S_IFMT(mode) in (0, stat.S_IFREG)',
 "bounded ZIP expansion":'expanded <= bounds["expanded_bytes"]',
 "stored or deflated only":'info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)',
 "complete ZIP CRC":'binascii.crc32(data) & 0xffffffff',
 "full1352member inventory":'len(entries) == 1352',
 "full1351manifest inventory":'len(export["members"]) == 1351',
 "bootstrap complete1263 exported":'len(actual_bootstrap) == 1263',
 "old omitted object never reacquired":'"omitted_objects_reacquired": 0',
 "native failed status exact":'run["status"] == "failed" and run["targets"] == []',
 "old-root physical-rehash limitation explicit":'"old_physical_roots_rehashed": False',
 "failed sorryAx retained":'b"sorryAx" in compile_raw',
 "detached writes allowlist":'path in ("/git/blobs", "/git/trees", "/git/commits")',
 "full blob readback":'readback == data',
 "exact original Git parent":'"tree": tree_sha, "parents": [ORIGINAL_HEAD]',
 "new subtree full readback":'tree["sha"] == output_tree and tree["truncated"] is False',
 "new subtree no extra/changed bindings":'actual == expected',
 "raw archive fixed chunk carrier":'publisher.add_chunks("raw_outer", outer, cfg["bounds"]["chunk_bytes"])',
 "failure fallback never reruns transfer":'not publication_attempted and NETWORK["original_artifact_requests"] == 1',
 "partial-transfer qualification":'report["partial_transfer_only"] = True',
 "publication one-attempt latch":'publication_attempted = True',
 "finally local complete diagnostics":'(out / "FINAL_DATA_RESULT.json").write_bytes(json_bytes(report))',
 "no native acceptance even on failure":'report["native_acceptance"] = None'
 };
 for(const[name,s]of Object.entries(requiredSnippets))check("reviewed exact control feature: "+name,code.includes(s));
 check("attempt/counter set before initial HTTP operation",code.indexOf('with latch.open("xb")')<code.indexOf('NETWORK["original_artifact_requests"] = 1')&&code.indexOf('NETWORK["original_artifact_requests"] = 1')<code.indexOf('url = API + "/actions/artifacts/"'));
 const imports=code.split("\n").filter(x=>/^(?:from|import) /.test(x));
 const allowed=["import base64","import binascii","import hashlib","import io","import json","import os","from pathlib import Path, PurePosixPath","import re","import stat","import sys","import urllib.error","import urllib.parse","import urllib.request","import zipfile"];
 check("complete exact standard-library import list",eq(imports,allowed));
 check("no native or dynamic code execution calls in collector",!/(?:^|[^\w.])(?:eval|exec|compile|__import__)\s*\(/m.test(code)&&!/\b(?:subprocess|os\.(?:system|popen|spawnl|spawnv|execv|fork|execve))\s*[.(]/.test(code));
 check("no joblog/archive command/helper invocation",!/\.(?:extract|extractall|run|Popen|check_call|check_output)\s*\(/.test(code));
 check("single transfer call-site",code.split("client.download_original_once(cfg, out)").length===2);
 check("zero direct ref endpoint path",!/[\"']\/(?:git\/)?refs(?:\/|[\"'])/.test(code));
 check("no shell/network original loop other than redirects",!/\b(?:while|for)\b[^\n]*(?:retry|attempts)/.test(code));
 check("all reviewed functions read",spans.length===15&&code.split("\n").length===946);
 check("20-minute DATA timeout exact",workflow.includes("timeout-minutes: 20"));
 check("single literal push route",workflow.includes("branches: [research/f86-eleventh43-retry1-original-data-20261225]")&&!workflow.includes("workflow_dispatch")&&!workflow.includes("workflow_run:")&&!workflow.includes("pull_request:")&&!workflow.includes("schedule:"));
 check("exact first-attempt/repository workflow guard",workflow.includes("github.repository == 'taco-jpg/p196-algorithm' && github.event_name == 'push' && github.run_attempt == 1"));
 check("DATA token scope and no persisted checkout credentials",workflow.includes("contents: write")&&workflow.includes("actions: read")&&workflow.includes("persist-credentials: false"));
 check("mandatory bootstrap before actual transfer step",workflow.indexOf("Authenticate the genuine inactive DATA review")<workflow.indexOf("Acquire only the new original artifact once"));
 check("runtime bootstrap exact finalization changes only",workflow.includes('expected={str(packet/"INPUTS.json"):"M",str(packet/"INDEPENDENT_CONTROL_REVIEW.json"):"M",cfg["workflow"]:"A"}')&&workflow.includes("delta == expected"));
 check("runtime bootstrap genuine sole-parent candidate",workflow.includes('parents[1:] == [review["candidate"]["commit"]]'));
 check("runtime bootstrap code AST gate exists but unexecuted here",workflow.includes('syntax=ast.parse((packet/"collect_original.py").read_text(),filename="collect_original.py")')&&workflow.includes('{"eval","exec","compile","__import__"}'));
 check("workflow logs preserve nonzero exit",workflow.includes('P196_DATA_STATUS=$?')&&workflow.includes('exit "$P196_DATA_STATUS"'));
 check("wrapper upload remains always even on partial failure",workflow.includes("if: always()")&&workflow.includes("uses: actions/upload-artifact@v4")&&workflow.includes("retention-days: 30"));
 return{checks,all_pass:checks.every(c=>c.passed),failed:checks.filter(c=>!c.passed),projection_rows:projectionRows,completion:completed,code_spans:spans,qualification:"DATA-only independent JS checks on already-fetched strings. The Python collector, its AST gate, original artifact and finite proofs were not executed."};
}

function reviewAll(input){
 const base=runIndependentCollectorReview(input),extra=runIndependentProjectionAndCodeReview(input);
 const checks=base.checks.concat(extra.checks),B=input.bodies,cfg=JSON.parse(B["INPUTS.json"]),log=pins(B["authority/ROOT_ORIGINAL_JOB_LOG.txt"]);
 const job=input.joblog_commit,entry=job.files.find(f=>f.filename==="research/checkpoints/f86-eight17-eleventh-retry1-original-51908317653-20261225/ORIGINAL_JOB_LOG.txt");
 checks.push({check:"root-saved original joblog actual capture Git identity",passed:job.sha==="22b4377d5307015ed679bd6aa01e6b6c8e3e3c52"&&entry.sha===log.git_blob_sha1,detail:{path:entry.filename,actual:log}});
 const exp=JSON.parse(B["authority/PROJECTED_EXPORT.json"]),members=Object.values(exp.members),expanded=members.reduce((s,r)=>s+r.bytes,0)+pins(B["authority/PROJECTED_EXPORT.json"]).bytes;
 checks.push({check:"known export declared expansion fits fixed256MiB bound",passed:expanded<=268435456,detail:{expanded_bytes:expanded}});
 checks.push({check:"known original members each fit32MiB cap",passed:members.every(r=>r.bytes<=33554432),detail:{max_member_bytes:Math.max(...members.map(r=>r.bytes))}});
 return{...base,checks,check_count:checks.length,all_pass:checks.every(c=>c.passed),failed:checks.filter(c=>!c.passed),projection:extra.projection_rows,completion:extra.completion,code_spans:extra.code_spans};
}
// DATA-only entry point: call reviewAll(input) with exact fetched packet bodies and recorded immutable Git responses.
// This file does not read disk, use network, execute the Python collector, acquire an original artifact or evaluate a Lean/model predicate.
