
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}


function reproduceRowsPreparation(files) {
  const sourceFile=path=>{
    const row=files[path];
    if(!row||typeof row.content!=="string")throw Error("Missing payload "+path);
    const bytes=utf8(row.content);
    if(bytes.length!==row.bytes||sha256(bytes)!==row.sha256)throw Error("Payload differs "+path);
    return row.content;
  };
  const descriptor=path=>{const b=utf8(sourceFile(path));return {bytes:b.length,sha256:sha256(b)};};
  const spec=JSON.parse(sourceFile("input.json")),origin=JSON.parse(sourceFile("FOUNDATION_ORIGIN.json"));
  const selected={};
  const mapped=(path,inputPath)=>{selected[path]=descriptor(inputPath);};
  for(const name of ["q5_nine_rows_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"])mapped(name,name);
  for(const row of spec.modules){
    const short=row.module.split(".").pop();
    mapped("work/"+row.module.replaceAll(".","/")+".lean","sources/"+short+".lean.txt");
    mapped(row.audit_path,row.audit_path);
    for(const name of ["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"]){
      const relative="targets/"+short+"/"+name;
      mapped("provenance/"+relative,relative);
    }
  }
  const copied=[];
  for(const suffix of [".lean",".olean",".trace"]){
    const p=origin.material[suffix];
    selected["work/P196/Foundations/LychrelDigitSums"+suffix]={bytes:p.bytes,sha256:p.sha256};
    copied.push({suffix,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
  }
  for(const name of ["input.json","FOUNDATION_ORIGIN.json"])mapped("provenance/"+name,name);
  const receipt={
    status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",
    carrier:origin.carrier,files:copied,native_processes:0,dependency_compilations:0,
    dependency_replays:0,provider_proof_archives_downloaded:0
  };
  const receiptRaw=JSON.stringify(receipt,null,2)+"\n";
  selected["provenance/FOUNDATION_COPY_RECEIPT.json"]={bytes:utf8(receiptRaw).length,sha256:sha256(utf8(receiptRaw))};
  const sortedFiles=Object.fromEntries(Object.keys(selected).sort().map(k=>[k,selected[k]]));
  const control={
    schema:"p196-r91-q5-nine-rows-control-v1",status:spec.status,modules:spec.modules,
    dependencies:spec.dependencies,toolchain:spec.toolchain,checker_commit:spec.checker_commit,
    runtime:spec.runtime,source_origins:spec.source_origins,dependency_compilations:0,
    dependency_replays:0,files:sortedFiles
  };
  return {control,control_raw:JSON.stringify(control,null,2)+"\n",receipt,receipt_raw:receiptRaw,files:sortedFiles,
    original_foundation_bodies_reacquired:false,generated_python_executed:false,native_processes:0};
}


function payloadGitTree(files) {
  const root={dirs:{},files:{}};
  for(const [path,row] of Object.entries(files)){
    if(path.startsWith("/")||path.includes("\\")||path.split("/").some(x=>!x||x==="."||x===".."))throw Error("Unsafe tree path");
    const p=path.split("/"),name=p.pop();let node=root;
    for(const d of p){if(node.files[d])throw Error("Tree collision");node=node.dirs[d]??=( {dirs:{},files:{}} );}
    if(node.dirs[name]||node.files[name])throw Error("Tree collision");
    node.files[name]=row;
  }
  const records=[];
  function visit(node,path){
    const children=[];
    for(const [name,child] of Object.entries(node.dirs))children.push({name,mode:"40000",type:"tree",sha:visit(child,path?path+"/"+name:name)});
    for(const [name,row] of Object.entries(node.files))children.push({name,mode:"100644",type:"blob",sha:row.git_blob,bytes:row.bytes});
    children.sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
    const content=[];
    for(const e of children){content.push(...utf8(e.mode+" "+e.name+"\0"));for(let i=0;i<40;i+=2)content.push(parseInt(e.sha.slice(i,i+2),16));}
    const raw=[...utf8("tree "+content.length+"\0"),...content];
    const sha=sha1(raw);records.push({path,sha,entries:children});return sha;
  }
  return {root:visit(root,""),file_count:Object.keys(files).length,tree_count:records.length,trees:records};
}


function buildScalarR3(inputs, binding, programText) {
  const json=x=>JSON.stringify(x,null,2)+"\n";
  const clone=x=>JSON.parse(JSON.stringify(x));
  const pin=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
  const same=(a,b)=>canon(a)===canon(b);
  const checks=[],changes=[],changed=new Set();
  const req=(ok,name)=>{if(!ok)throw Error(name);checks.push(name);};
  req(typeof inputs.reviewRaw==="string"&&inputs.reviewRaw.length>0,"actual independent R3 source review supplied");
  req(binding&&binding.review_pin&&binding.review_pin.git_blob,"actual independent review descriptor supplied");
  const old=JSON.parse(inputs.baselineRaw),sp=JSON.parse(inputs.sourcePacketRaw),review=JSON.parse(inputs.reviewRaw);
  const failure=JSON.parse(inputs.failureR2Raw);
  req(pin(inputs.baselineRaw).git_blob==="6028aeff66437f163324684f362d57094fe3c7ca","exact independently reviewed R2 controller");
  req(pin(inputs.sourcePacketRaw).git_blob==="50ffab3ed334e098336e62631a892f5d29823a81","exact complete R3 source packet");
  req(pin(inputs.failureR2Raw).git_blob==="4257044c1f08d026ff0a929d3107fbcab1319a91","complete original R2 OOM custody");
  req(pin(inputs.preparationFailureRaw).git_blob==="6cc051b8e6c98354c26908cb9f0967341c099d98","distinct original R2 preparation failure log");
  req(pin(inputs.baselineReviewRaw).git_blob==="94616fac646c9a7c0875bd71319c037176c2856a","exact independent R2 controller review retained");
  req(same(pin(inputs.reviewRaw),binding.review_pin),"actual current independent review full bytes");
  const files=clone(old.files);
  function put(path,content) {
    req(typeof content==="string","literal file text supplied: "+path);
    const previous=old.files[path];
    if(previous&&previous.content!==content) {
      const history="history/r2-controller/"+path;
      req(!files[history]||same(files[history],previous),"no incompatible baseline history: "+path);
      files[history]=clone(previous);changed.add(path);
    }
    files[path]={content,...pin(content)};
  }
  function replace(path,from,to,count) {
    const text=files[path].content;
    req(from!==to&&text.split(from).length-1===count,"exact delta multiplicity: "+path+" / "+from.slice(0,70));
    changes.push({path,from,to,count});put(path,text.split(from).join(to));
  }
  const directory="research/checkpoints/serotine91-q5-nine-rows-r3-verification-20261224";
  const branch="research/serotine91-q5-nine-rows-r3-verify-20261224";
  const workflowPath=".github/workflows/serotine91-q5-nine-rows-r3.yml";
  const scalar="P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar";
  const short="ElevenFiveFourFiveNextScalar",prefix="targets/"+short+"/";
  const source=sp.files[short+".r3.lean.txt"].content;
  const audit=sp.files["ImportedAudit.lean.txt"].content;
  req(pin(source).bytes===12953&&pin(source).sha256==="20f8f201e71851fa03d935f05afa411f032e31c67c00698ffe5ce9fd48eae60d","exact frozen R3 source");
  req(audit===old.files["audits/"+short+".lean.txt"].content,"entire scalar full1 audit unchanged");
  req(review.status===binding.status&&review[binding.check_count_key]===binding.check_count&&review[binding.math_count_key]===binding.math_count,"actual independent source review status and counts");
  for(const kind of ["source","audit"]) {
    const p=pin(kind==="source"?source:audit);
    req(["bytes","sha256","git_blob"].every(k=>review[kind][k]===p[k]),"independently reviewed "+kind+" full identity");
  }
  req(review[binding.audit_field]===audit,"literal full imported audit in independent review");
  const originalReview=JSON.parse(old.files["history/scalar_original_source_review.json"].content);
  req(binding.public_type_prefix+review[binding.public_type_field]===originalReview.reviewed_public_type,"exact entire public type matches original source review");
  req(sp.source_repair.public_statement_unchanged===true&&sp.source_repair.public_proof_unchanged===true&&sp.source_repair.nine_rows_unchanged===true&&sp.source_repair.full_audit_unchanged===true,"source repair preserves complete public theorem and NineRows");
  req(sp.source_repair.claimed_oom_declaration===null&&sp.source_repair.performance_verified===false,"no inferred OOM location or verified performance claim");
  req(sp.execution.new_native_executions===0&&sp.execution.old_native_executions===0,"source packet honestly unexecuted");
  req(source.includes("set_option maxHeartbeats 4000000\n"),"same four-million source heartbeat limit");
  const metadata=JSON.parse(sp.files["ENDPOINTS.json"].content);
  req(metadata.module===scalar&&metadata.endpoints.length===1&&metadata.endpoints[0].name===scalar+".following_nine_rows","current source metadata full1 endpoint identity");
  req(same(metadata.source,pin(source))&&same(metadata.audit,pin(audit)),"current source metadata source/audit identities");
  req(metadata.public_type_changed===false&&metadata.public_proof_changed===false&&metadata.full_literal_audit_changed===false,"current source metadata unchanged public API");
  put("sources/"+short+".lean.txt",source);
  put(prefix+"SOURCE_PACKET.json",inputs.sourcePacketRaw);
  put(prefix+"support_source_review.json",inputs.reviewRaw);
  put(prefix+"SOURCE_ENDPOINT_METADATA.json",sp.files["ENDPOINTS.json"].content);
  put("history/failures/R2_COMPLETE_FAILURE_CUSTODY.json",inputs.failureR2Raw);
  put("history/failures/R2_PREPARATION_METADATA_FAILURE.log",inputs.preparationFailureRaw);
  put("history/r2-controller/INDEPENDENT_CONTROLLER_REVIEW.json",inputs.baselineReviewRaw);
  replace("prepare_rows.py",old.directory,directory,1);
  replace("prepare_rows.py",old.branch,branch,1);
  replace("prepare_rows.py","76f1b627dcd1dd7c062f19d9c4dd0386f09df5f4",pin(inputs.sourcePacketRaw).git_blob,1);
  replace("prepare_rows.py","33aed5a6765dc7ad013cbf913ca5e1d1f414cbe0",pin(inputs.reviewRaw).git_blob,1);
  replace("prepare_rows.py","source_name=short+('.r2.lean.txt' if index == 0 else '.lean.txt')","source_name=short+('.r3.lean.txt' if index == 0 else '.lean.txt')",1);
  const oldReviewGuard="                require(review['status']=='PASS_EXACT_TWO_PROOF_EDITS_PUBLIC_FULL1_UNCHANGED_NATIVE_PENDING' and review['check_count']==97 and review['mathematical_finding_count']==13 and review['full_imported_audit']==audit.decode(),'Exact repaired scalar R2 review scope differs')";
  req(typeof binding.python_review_guard==="string"&&binding.python_review_guard.startsWith("                require("),"actual independent review guard supplied");
  replace("prepare_rows.py",oldReviewGuard,binding.python_review_guard,1);
  const oldPublicTypeGuard='prior[\'reviewed_public_type\']==("theorem following_nine_rows\\n"+review["reviewed_public_type"])';
  const newPublicTypeGuard="prior['reviewed_public_type']==("+JSON.stringify(binding.public_type_prefix)+"+review["+JSON.stringify(binding.public_type_field)+"])";
  if(newPublicTypeGuard!==oldPublicTypeGuard)replace("prepare_rows.py",oldPublicTypeGuard,newPublicTypeGuard,1);
  replace(old.driver,old.branch,branch,1);
  replace(old.driver,"76f1b627dcd1dd7c062f19d9c4dd0386f09df5f4",pin(inputs.sourcePacketRaw).git_blob,1);
  replace(old.driver,"33aed5a6765dc7ad013cbf913ca5e1d1f414cbe0",pin(inputs.reviewRaw).git_blob,1);
  replace("export_console_evidence.py","r91-q5-nine-rows-r2-","r91-q5-nine-rows-r3-",46);
  replace("export_console_evidence.py","P196_R91_Q5_NINE_ROWS_R2_BYTES_V1","P196_R91_Q5_NINE_ROWS_R3_BYTES_V1",1);
  replace("save_job_outcomes.py","p196-q5-nine-rows-r2-original-job-outcomes-v1","p196-q5-nine-rows-r3-original-job-outcomes-v1",1);
  replace("workflow.template.yml",old.directory,directory,5);
  replace("workflow.template.yml",old.branch,branch,1);
  replace("workflow.template.yml",old.workflow_path,workflowPath,1);
  replace("workflow.template.yml","r91-q5-nine-rows-r2-","r91-q5-nine-rows-r3-",25);
  replace("workflow.template.yml","group: serotine91-q5-nine-rows-r2","group: serotine91-q5-nine-rows-r3",1);
  replace("workflow.template.yml","name: serotine91-q5-nine-rows-r2-"+"$"+"{{","name: serotine91-q5-nine-rows-r3-"+"$"+"{{",1);
  replace("workflow.template.yml","name: Serotine91 Q5 Nine Row Scalar R2 and Physical","name: Serotine91 Q5 Nine Row Scalar R3 and Physical",1);

  const oldInput=JSON.parse(old.files["input.json"].content),input=clone(oldInput);
  const origin={...input.source_origins[scalar],
    kind:"EXACT_R3_SOURCE_PACKET_WITH_INDEPENDENT_PRIVATE_PROOF_AND_FULL1_REVIEW",
    packet_blob:pin(inputs.sourcePacketRaw).git_blob,packet_bytes:pin(inputs.sourcePacketRaw).bytes,
    packet_sha256:pin(inputs.sourcePacketRaw).sha256,review_blob:pin(inputs.reviewRaw).git_blob,
    review_bytes:pin(inputs.reviewRaw).bytes,review_sha256:pin(inputs.reviewRaw).sha256,
    source_blob:pin(source).git_blob,audit_blob:pin(audit).git_blob,source_owner_commit:null};
  input.expected_branch=branch;input.modules[0].source_bytes=pin(source).bytes;
  input.modules[0].source_sha256=pin(source).sha256;input.modules[0].source_origin=clone(origin);
  input.source_origins[scalar]=clone(origin);
  req(same(input.modules[1],oldInput.modules[1]),"entire physical row unchanged");
  for(const key of ["module","imports","endpoints","audit_print_names","type_examples","audit_header","audit_layout","audit_bytes","audit_sha256","audit_path","original_source_commit"])
    req(same(input.modules[0][key],oldInput.modules[0][key]),"unchanged scalar operational metadata: "+key);
  for(const key of ["dependencies","toolchain","checker_commit","runtime","scope","schema","status"])
    req(same(input[key],oldInput[key]),"unchanged complete input section: "+key);
  req(same(input.modules.map(x=>x.imports),[["P196.Foundations.LychrelDigitSums"],[scalar]]),"same Foundation to scalar to physical import graph");
  req(input.modules[0].type_examples[0].startsWith("example\n"+metadata.endpoints[0].expanded_type+" := by\n"),"source expanded endpoint is exact operational full1 audit example");
  put("input.json",json(input));
  const baselineModel=reproduceRowsPreparation(old.files);
  req(baselineModel.control_raw===old.files["PREPARED_CONTROL_REPRODUCED.json"].content,"data-only preparation model reproduces exact reviewed R2 control");
  const originalControl=failure.original["r91-q5-nine-rows-r2-prepare/packet/control.json"].content;
  const originalReceipt=failure.original["r91-q5-nine-rows-r2-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json"].content;
  req(baselineModel.control_raw===originalControl,"model matches genuine R2 failed-run prepared control byte-for-byte");
  req(baselineModel.receipt_raw===originalReceipt,"model matches genuine original Foundation copy receipt byte-for-byte");
  req(old.files["input.json"].content===failure.original["r91-q5-nine-rows-r2-prepare/packet/provenance/input.json"].content,"reviewed baseline input equals actual R2 original input");
  req(failure.binding.candidate==="f2a80c2028ac6ea1f9fd0f2d96353f3f6e2a2d37"&&failure.binding.run===51909382398&&failure.binding.job===160490909367,"genuine R2 original commit/run/job bound");
  req(failure.binding.compile.seconds===240.56886520400002&&failure.binding.compile.exit_code===1&&failure.binding.compile.status==="FAIL","original R2 compile status and duration preserved");
  const actualLog=failure.original["r91-q5-nine-rows-r2-run/modules/00-ElevenFiveFourFiveNextScalar/evidence/compile.log"].content;
  req(actualLog==="INTERNAL PANIC: out of memory\n","exact unlocalized original R2 OOM log");
  const originalResult=JSON.parse(failure.original["r91-q5-nine-rows-r2-run/result.json"].content);
  req(same(originalResult.accepted_modules,[])&&originalResult.native_processes===1,"actual R2 one new native stage and empty accepted prefix");
  req(failure.original_absent_members["r91-q5-nine-rows-r2-run/work/P196/Direct196Nongrowth/ElevenFiveFourFiveNextScalar.olean"].status==="ABSENT","R2 original object absence preserved");
  req(failure.original_absent_members["r91-q5-nine-rows-r2-run/modules/00-ElevenFiveFourFiveNextScalar/evidence/replay.json"].status==="ABSENT","R2 original replay absence preserved");
  req(failure.original_absent_members["r91-q5-nine-rows-r2-run/modules/00-ElevenFiveFourFiveNextScalar/evidence/audit.json"].status==="ABSENT","R2 original audit absence preserved");
  req(failure.original_log_acquisitions===1&&failure.original_archive_acquisitions===0,"original provider acquisition accounting unchanged");
  req(Object.keys(failure.original).length===27&&Object.keys(failure.original_absent_members).length===19,"all original exact and absent member counts retained");
  for(const [path,r]of Object.entries(failure.original))
    req(["bytes","sha256","git_blob"].every(k=>pin(r.content)[k]===r[k]),"preserved R2 original member pin: "+path);
  req(pin(old.files["history/failures/R0_COMPLETE_FAILURE_CUSTODY.json"].content).git_blob==="69e70438e6ae196f1e1567c641f43e8366455eff","separate complete original R0 timeout custody unchanged");
  req(pin(old.files["history/failures/R1_COMPLETE_FAILURE_CUSTODY.json"].content).git_blob==="f09389d7db03a154c953311551a8aa988050839a","separate complete original R1 OOM custody unchanged");
  const prepared=reproduceRowsPreparation(files),controlPin=pin(prepared.control_raw);
  req(same(prepared.control.dependencies,baselineModel.control.dependencies),"same complete copied Foundation identity");
  req(same(Object.keys(prepared.files),Object.keys(baselineModel.files)),"same complete prepared member paths");
  req(prepared.receipt_raw===baselineModel.receipt_raw,"new preparation has byte-identical Foundation copy receipt");
  req(!prepared.control_raw.includes("PENDING")&&!prepared.control_raw.includes("__"),"current control has no unresolved source/review pin");
  put("PREPARED_CONTROL_REPRODUCED.json",prepared.control_raw);
  put("PREPARATION_FILE_MAP.json",json({
    status:"DATA_ONLY_MODEL_MATCHED_ACTUAL_R2_AND_RECONSTRUCTED_R3",files:prepared.files,
    baseline_actual_control:pin(originalControl),baseline_actual_foundation_copy_receipt:pin(originalReceipt),
    original_foundation_bytes_reacquired:false,generated_preparer_executed:false,
    generated_driver_executed:false,provider_requests:0,native_processes:0}));
  const protectedFiles=["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json",
    "ENDPOINT_PRINT_BINDING.json","sources/ElevenFiveFourFiveNextPhysical.lean.txt",
    "audits/ElevenFiveFourFiveNextPhysical.lean.txt","audits/ElevenFiveFourFiveNextScalar.lean.txt",
    "targets/ElevenFiveFourFiveNextScalar/ENDPOINTS.json","targets/ElevenFiveFourFiveNextPhysical/ENDPOINTS.json",
    "targets/ElevenFiveFourFiveNextPhysical/SOURCE_PACKET.json","targets/ElevenFiveFourFiveNextPhysical/support_source_review.json"];
  for(const path of protectedFiles)req(files[path].content===old.files[path].content,"unchanged protected payload: "+path);
  const executablePaths=["prepare_rows.py",old.driver,"export_console_evidence.py","save_job_outcomes.py","workflow.template.yml"];
  for(const path of executablePaths) {
    let forward=old.files[path].content;
    for(const c of changes.filter(x=>x.path===path)) {
      req(forward.split(c.from).length-1===c.count,"exact forward recipe count: "+path);
      forward=forward.split(c.from).join(c.to);
    }
    req(forward===files[path].content,"complete forward executable reconstruction: "+path);
    let inverse=files[path].content;
    for(const c of changes.filter(x=>x.path===path).reverse()) {
      req(inverse.split(c.to).length-1===c.count,"exact inverse recipe count: "+path);
      inverse=inverse.split(c.to).join(c.from);
    }
    req(inverse===old.files[path].content,"complete reverse executable reconstruction: "+path);
  }
  const main=s=>s.slice(s.indexOf("\ndef main():"));
  const prepHelpers=s=>s.slice(s.indexOf("\ndef require("),s.indexOf("\ndef main():"));
  req(main(files[old.driver].content)===main(old.files[old.driver].content),"whole driver execution and all stage guards unchanged");
  req(prepHelpers(files["prepare_rows.py"].content)===prepHelpers(old.files["prepare_rows.py"].content),"entire preparer path/Git-copy/validation helpers unchanged");
  const exporterFunctions=s=>s.slice(s.indexOf("\ndef sha256("));
  req(exporterFunctions(files["export_console_evidence.py"].content)===exporterFunctions(old.files["export_console_evidence.py"].content),"entire exporter framing/budget/allowlist implementation unchanged");
  const functionSpans=s=>{
    const starts=[...s.matchAll(/^def [A-Za-z_][A-Za-z0-9_]*\(/gm)].map(m=>m.index);
    return starts.map((at,i)=>({name:s.slice(at).match(/^def ([A-Za-z_][A-Za-z0-9_]*)\(/)[1],text:s.slice(at,starts[i+1]??s.length)}));
  };
  const unchangedFunctions=[];
  for(const path of ["prepare_rows.py",old.driver,"export_console_evidence.py"]) {
    const a=functionSpans(old.files[path].content),b=functionSpans(files[path].content);
    req(same(a.map(x=>x.name),b.map(x=>x.name)),"exact Python function membership: "+path);
    for(let i=0;i<a.length;i++)if(path!=="prepare_rows.py"||a[i].name!=="main") {
      req(a[i].text===b[i].text,"inherited Python function byte-exact: "+path+"::"+a[i].name);
      unchangedFunctions.push({path,name:a[i].name,...pin(a[i].text)});
    }
  }
  req(files["successor_gate.py"].bytes===29007&&files["successor_gate.py"].sha256==="a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6","whole accepted native helper identity");
  req(files["consumer_runtime_hydrate.py"].bytes===10813&&files["consumer_runtime_hydrate.py"].sha256==="801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867","whole accepted runtime hydrator identity");
  for(const row of input.modules) {
    const expected=row.audit_header+row.type_examples.join("\n")+"\n"+row.audit_print_names.map(n=>"#print axioms "+n+"\n").join("");
    req(expected===files[row.audit_path].content,"full literal imported audit rendering: "+row.module);
    req(row.type_examples.length===1&&row.endpoints.length===1,"exact module full1 scope: "+row.module);
  }

  put("R3_REPAIR.json",json({
    schema:"p196-q5-nine-rows-r3-repair-binding-v1",status:"INDEPENDENT_SOURCE_REVIEW_BOUND_NATIVE_PENDING",
    original_r2_controller:pin(inputs.baselineRaw),source_packet:pin(inputs.sourcePacketRaw),independent_source_review:pin(inputs.reviewRaw),
    failure_r0:{run:51898797312,job:160457141190,seconds:417.927899204,custody:pin(old.files["history/failures/R0_COMPLETE_FAILURE_CUSTODY.json"].content),
      kind:"DETERMINISTIC_FOUR_MILLION_HEARTBEAT_TIMEOUT",accepted_prefix:[],physical_started:false},
    failure_r1:{run:51903096082,job:160470932308,seconds:359.35025857,custody:pin(old.files["history/failures/R1_COMPLETE_FAILURE_CUSTODY.json"].content),
      kind:"LITERAL_OOM_WITHOUT_DECLARATION_LOCATION",accepted_prefix:[],physical_started:false},
    failure_r2_preparation:{run:51907304399,job:160484268997,raw_log:pin(inputs.preparationFailureRaw),
      kind:"ROOT_METADATA_PLACEMENT_OUTSIDE_STRICT_PAYLOAD_CORRECTED_SEPARATELY",new_native_processes:0,original_source_unchanged:true},
    failure_r2_native:{candidate:failure.binding.candidate,run:51909382398,job:160490909367,seconds:failure.binding.compile.seconds,
      custody:pin(inputs.failureR2Raw),raw_error:actualLog,kind:"LITERAL_OOM_WITHOUT_DECLARATION_LOCATION",accepted_prefix:[],physical_started:false,
      original_new_native_processes:1,prepared_snapshot_new_native_processes:0,original_log_acquisitions:1,original_archive_acquisitions:0},
    source_packet_author_time_review_status_is_historical:true,current_independent_review_bound:true,
    original_public_type:originalReview.reviewed_public_type,new_native_processes_planned:6,old_native_processes:0,
    source_r3_native_executions:0,source_performance_verified:false,source_oom_location_claimed:null}));
  put("CONTROLLER_DERIVATION.json",json({
    schema:"p196-q5-nine-rows-r3-exact-controller-delta-v1",baseline:pin(inputs.baselineRaw),
    source:pin(inputs.sourcePacketRaw),review:pin(inputs.reviewRaw),changes,scope:clone(old.scope),
    protected_files:protectedFiles.map(path=>({path,...pin(files[path].content)})),unchanged_functions:unchangedFunctions,
    unchanged_driver_main:true,unchanged_preparer_helpers:true,unchanged_exporter_functions:true,
    preparation_model_matches_actual_r2:true,original_failure_packets:[
      pin(old.files["history/failures/R0_COMPLETE_FAILURE_CUSTODY.json"].content),
      pin(old.files["history/failures/R1_COMPLETE_FAILURE_CUSTODY.json"].content),pin(inputs.failureR2Raw)],
    original_preparation_failure_log:pin(inputs.preparationFailureRaw),
    python_execution:false,new_native_executions:0,old_native_executions:0,
    limitation:"Only pure JavaScript data/source/hash reconstruction ran. Hosted Python preparation and preflight remain mandatory."}));
  put("R3_SOURCE_REVIEW_BINDING.json",json(binding));
  put("README.md","# Q5 nine-row scalar R3 and unchanged physical verification\n\n"+
    "This inactive proposal stages the independently reviewed scalar R3 source, followed by the unchanged physical wrapper. "+
    "All public statements, NineRows, both complete endpoint audits, accepted Foundation identities, runtime and limits are unchanged. "+
    "The physical target remains blocked until scalar compilation, same-object replay and full audit succeed.\n\n"+
    "R0 run 51898797312 reached the fixed heartbeat limit. R1 run 51903096082 and R2 run 51909382398 each emitted only INTERNAL PANIC: out of memory. "+
    "Neither OOM record identifies a declaration. Their complete custody is preserved separately. "+
    "The distinct R2 preparation-only failure 51907304399 was caused by Root placing extra metadata inside an exact payload directory; its original log is also preserved.\n\n"+
    "R3 replaces only private classification proof architecture. Six explicit x/eta cases construct the nine surviving disjuncts directly and isolate impossible cases in small arithmetic lemmas. "+
    "No performance or native result is claimed. The source packet's historical pending-review field is superseded only by the actual independent report bound in R3_SOURCE_REVIEW_BINDING.json.\n\n"+
    "The author ran pure JavaScript data checks only. The preparation model reproduces the genuine failed R2 control and original Foundation copy receipt, then derives the current control. "+
    "Hosted preparation and preflight remain required. Source-independent controller review, candidate publication, branch activation and original custody belong to Root.\n\n"+
    "The strict payload contains only manifest-listed files. Any later controller review, Root binding or publication metadata belongs outside this payload directory. "+
    "Failure packets and review IDs are Git blobs, not commit parents. The sole proposed parent is the actual failed R2 commit.\n");
  put("build_scalar_r3.js",programText);
  for(const path of ["AUTHOR_STATIC_CHECKS.json","payload_manifest.json","BASELINE_PRESERVATION.json"]) {
    files["history/r2-controller/"+path]=clone(old.files[path]);changed.add(path);
  }
  const preservation={};
  for(const [path,row]of Object.entries(old.files)) {
    const target=changed.has(path)?"history/r2-controller/"+path:path;
    req(files[target]&&files[target].content===row.content,"all 58 original R2 payload bodies retained: "+path);
    preservation[path]={current_path:target,bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob};
  }
  put("BASELINE_PRESERVATION.json",json({schema:"p196-scalar-r3-baseline-preservation-v1",
    baseline:pin(inputs.baselineRaw),original_file_count:Object.keys(old.files).length,
    all_original_bodies_retained:true,mapping:preservation}));
  for(const [path,row]of Object.entries(files))
    req(same(pin(row.content),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob}),"complete current payload identity before manifest: "+path);
  req(files["workflow.template.yml"].content.includes("defaults:\n  run:\n    shell: bash\n"),"explicit original bash/pipefail shell retained");
  req(files["workflow.template.yml"].content.includes("permissions:\n  contents: read\n  actions: read\n"),"original read-only hosted permissions retained");
  req(files["workflow.template.yml"].content.includes("timeout-minutes: 210\n"),"original workflow time budget retained");
  req(files["workflow.template.yml"].content.includes("sudo mkdir -p /workspace/scratch/ffba608bf883\n")&&
      files["workflow.template.yml"].content.includes('sudo chown "$USER" /workspace/scratch/ffba608bf883\n'),"unchanged narrow authorized runtime destination setup");
  req(files["export_console_evidence.py"].content.includes('PREFIX = "P196_R91_Q5_NINE_ROWS_R3_BYTES_V1"'),"distinct original R3 console framing");
  req(files[old.driver].content.includes('h.require(h.NATIVE_PROCESSES == 6,'),"exact six-new-stage total retained");
  req(files[old.driver].content.includes('[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)]'),"original strict one-thread compiler invocation retained");
  req(files[old.driver].content.includes('records.append(h.run_stage("replay", [checker, "-v", current]'),"same-object replay command retained");
  const report={schema:"p196-scalar-r3-controller-author-checks-v1",status:"PASS_EXECUTED_PURE_JS_DATA_AND_EXACT_DELTAS",
    check_count:checks.length,checks:checks.slice(),source_review:pin(inputs.reviewRaw),source_packet:pin(inputs.sourcePacketRaw),
    prepared_control:controlPin,unchanged_function_count:unchangedFunctions.length,
    generated_python_executed:false,new_native_executions:0,old_native_executions:0,provider_requests:0,ref_mutations:0};
  put("AUTHOR_STATIC_CHECKS.json",json(report));
  delete files["payload_manifest.json"];
  const manifest={schema:"p196-q5-nine-rows-payload-v1",
    files:Object.fromEntries(Object.keys(files).sort().map(path=>[path,{bytes:files[path].bytes,sha256:files[path].sha256}]))};
  put("payload_manifest.json",json(manifest));
  const manifestPin=pin(files["payload_manifest.json"].content);
  const workflow=files["workflow.template.yml"].content.replaceAll("__PAYLOAD_MANIFEST_SHA256__",manifestPin.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",controlPin.sha256);
  const finalChecks=[],finalReq=(ok,name)=>{if(!ok)throw Error(name);finalChecks.push(name);};
  finalReq(!workflow.includes("__PAYLOAD_MANIFEST")&&!workflow.includes("__PREPARED_CONTROL"),"rendered workflow resolves all control pins");
  finalReq(workflow.includes(branch)&&workflow.includes(directory)&&workflow.includes(workflowPath),"rendered workflow uses only new R3 locations");
  finalReq(!workflow.includes("r91-q5-nine-rows-r2"),"rendered workflow contains no stale R2 execution path");
  finalReq(Object.keys(manifest.files).length+1===Object.keys(files).length,"strict manifest covers all and only payload members");
  for(const [path,row]of Object.entries(files)) {
    finalReq(same(pin(row.content),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob}),"final raw payload pin: "+path);
    if(path!=="payload_manifest.json")finalReq(manifest.files[path].bytes===row.bytes&&manifest.files[path].sha256===row.sha256,"final payload manifest entry: "+path);
  }
  for(const [path,row]of Object.entries(preservation))
    finalReq(files[row.current_path].content===old.files[path].content,"final preserved exact R2 body: "+path);
  finalReq(reproduceRowsPreparation(files).control_raw===prepared.control_raw,"final payload deterministically derives exact current prepared control");
  const tree=payloadGitTree(files);
  finalReq(tree.file_count===Object.keys(files).length,"binary Git tree covers every payload member");
  const changedPaths=Object.keys(old.files).filter(p=>files[p]?.content!==old.files[p].content);
  const addedPaths=Object.keys(files).filter(p=>!old.files[p]);
  finalReq(changedPaths.every(p=>changed.has(p))&&changedPaths.length===changed.size,"exact baseline change accounting");
  return {schema:"p196-q5-nine-rows-r3-inactive-proposal-v1",
    status:"SOURCE_REVIEW_BOUND_READY_FOR_INDEPENDENT_CONTROLLER_REVIEW_NO_ACTIVATION",
    repository:old.repository,directory,branch,workflow_path:workflowPath,driver:old.driver,
    scope:clone(old.scope),files,payload_file_count:Object.keys(files).length,manifest:manifestPin,expected_prepared_control:controlPin,
    workflow:{content:workflow,...pin(workflow)},tree,candidate:null,
    proposed_primary_parent:failure.binding.candidate,proposed_additional_parents:[],
    branch_created:false,workflow_installed:false,activated:false,
    source_authorities:clone(input.source_origins),source_repair:clone(sp.source_repair),
    author_checks:{count:report.check_count,checks:report.checks,report:pin(files["AUTHOR_STATIC_CHECKS.json"].content)},
    final_snapshot_checks:{count:finalChecks.length,checks:finalChecks},
    source_review_binding:binding,baseline_preservation:preservation,
    baseline_changes:{changed_paths:changedPaths,added_paths:addedPaths,deleted_paths:[]},
    controller_author:"verification_route",independent_controller_reviewer:"Root, pending",
    source_author:"verification_route",independent_source_reviewer:"support_witness_lean",
    native_executions:0,old_native_executions:0,provider_proof_archives_acquired:0,provider_log_acquisitions:0,
    strict_payload_note:"Root review, Root binding and publication records must be outside the exact payload directory.",
    limitations:["R3 remains native-unexecuted; neither compilation success nor performance improvement is claimed.",
      "Only pure JavaScript data checks ran. Hosted Python preparation and preflight remain mandatory.",
      "All three genuine native failures and the distinct preparation-only failure remain preserved.",
      "The independently reviewed current source is bound; controller review, candidate publication and activation remain Root-owned."]};
}
