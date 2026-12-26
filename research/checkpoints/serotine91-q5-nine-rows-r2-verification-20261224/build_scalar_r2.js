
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


function buildScalarR2(inputs, binding, programText) {
  const json=x=>JSON.stringify(x,null,2)+"\n";
  const clone=x=>JSON.parse(JSON.stringify(x));
  const pin=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const checks=[],changes=[];
  const req=(ok,name)=>{if(!ok)throw Error(name);checks.push(name);};
  req(typeof inputs.reviewRaw==="string"&&inputs.reviewRaw.length>0,"actual independent source review supplied");
  req(binding&&binding.review_pin&&binding.review_pin.git_blob,"actual review pin supplied");
  const old=JSON.parse(inputs.baselineRaw),sp=JSON.parse(inputs.sourcePacketRaw),review=JSON.parse(inputs.reviewRaw);
  req(pin(inputs.baselineRaw).git_blob==="52f35a855a7fc9ed449614a1c3d1032423e8dcae","exact R1 controller baseline");
  req(pin(inputs.sourcePacketRaw).git_blob==="76f1b627dcd1dd7c062f19d9c4dd0386f09df5f4","exact independently reviewed R2 source packet");
  req(same(pin(inputs.reviewRaw),binding.review_pin),"exact independent R2 review bytes");
  req(pin(inputs.failureR0Raw).git_blob==="69e70438e6ae196f1e1567c641f43e8366455eff","complete separate R0 timeout custody");
  req(pin(inputs.failureR1Raw).git_blob==="f09389d7db03a154c953311551a8aa988050839a","complete separate R1 OOM custody");
  const files=clone(old.files),changed=new Set();
  function put(path,content){
    const previous=old.files[path];
    if(previous&&previous.content!==content){
      const history="history/r1-controller/"+path;
      if(files[history]&&!same(files[history],previous))throw Error("Baseline history collision "+history);
      files[history]=clone(previous);changed.add(path);
    }
    files[path]={content,...pin(content)};
  }
  function replace(path,from,to,expected){
    const content=files[path].content,count=content.split(from).length-1;
    req(count===expected,"exact literal multiplicity: "+path+" / "+from.slice(0,65));
    changes.push({path,from,to,count});put(path,content.split(from).join(to));
  }
  const directory="research/checkpoints/serotine91-q5-nine-rows-r2-verification-20261224";
  const branch="research/serotine91-q5-nine-rows-r2-verify-20261224";
  const workflowPath=".github/workflows/serotine91-q5-nine-rows-r2.yml";
  const scalar="P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar";
  const short="ElevenFiveFourFiveNextScalar",prefix="targets/"+short+"/";
  const source=sp.files[short+".r2.lean.txt"].content;
  const audit=sp.files["ImportedAudit.lean.txt"].content;
  req(pin(source).bytes===5586&&pin(source).sha256==="97bbfbb023e36efde04df783c7056988641d0c38dfa9881606c946bc06e22001","exact R2 source");
  req(audit===old.files["audits/"+short+".lean.txt"].content,"entire scalar full1 audit unchanged");
  req(review.status===binding.status&&review[binding.check_count_key]===binding.check_count&&review[binding.math_count_key]===binding.math_count,"actual independent source review status and cardinalities");
  for(const kind of ["source","audit"]){
    const p=pin(kind==="source"?source:audit);
    req(["bytes","sha256","git_blob"].every(k=>review[kind][k]===p[k]),"actual independent reviewed "+kind+" identity");
  }
  req(review[binding.audit_field]===audit,"independent literal full audit exact");
  const oldReview=JSON.parse(old.files[prefix+"support_source_review.json"].content);
  req(binding.public_type_prefix+review[binding.public_type_field]===oldReview.reviewed_public_type,"independent R2 public type equals R1 after exact declaration-name prefix");
  req(sp.source_repair.public_statement_byte_identical&&sp.source_repair.public_proof_byte_identical,"source packet preserves complete public theorem");
  req(sp.source_repair.resource_limits_changed===false&&source.includes("set_option maxHeartbeats 4000000\n"),"unchanged source resource options");
  put("sources/"+short+".lean.txt",source);
  put(prefix+"SOURCE_PACKET.json",inputs.sourcePacketRaw);
  put(prefix+"support_source_review.json",inputs.reviewRaw);
  put("history/failures/R0_COMPLETE_FAILURE_CUSTODY.json",inputs.failureR0Raw);
  put("history/failures/R1_COMPLETE_FAILURE_CUSTODY.json",inputs.failureR1Raw);
  replace("prepare_rows.py",old.directory,directory,1);
  replace("prepare_rows.py",old.branch,branch,1);
  replace("prepare_rows.py","5f3b185f40a67e3cd5f21a06fb81bdc2d6a408a2",pin(inputs.sourcePacketRaw).git_blob,1);
  replace("prepare_rows.py","fe9e02e6b7867920c170389461f2bbeadd214f55",pin(inputs.reviewRaw).git_blob,1);
  const oldSourceGuard="            require(file_body(packet['files'][short+'.lean.txt']).encode()==source and file_body(packet['files']['ImportedAudit.lean.txt']).encode()==audit,'Exact source packet bodies differ')";
  const newSourceGuard="            source_name=short+('.r2.lean.txt' if index == 0 else '.lean.txt')\n            require(file_body(packet['files'][source_name]).encode()==source and file_body(packet['files']['ImportedAudit.lean.txt']).encode()==audit,'Exact source packet bodies differ')";
  replace("prepare_rows.py",oldSourceGuard,newSourceGuard,1);
  const oldReviewGuard="                require(review['status']=='PASS_SOURCE_DELTA_API_MATH_NATIVE_PENDING' and review['check_count']==52 and review['mathematical_finding_count']==13 and review['full_imported_audit']==audit.decode(),'Exact repaired scalar review scope differs')";
  req(typeof binding.python_review_guard==="string"&&binding.python_review_guard.startsWith("                require("),"actual review validation code present");
  replace("prepare_rows.py",oldReviewGuard,binding.python_review_guard,1);
  const oldTypeGuard="prior['reviewed_public_type']==review['reviewed_public_type']";
  replace("prepare_rows.py",oldTypeGuard,"prior['reviewed_public_type']==("+JSON.stringify(binding.public_type_prefix)+"+review["+JSON.stringify(binding.public_type_field)+"])",1);
  replace(old.driver,old.branch,branch,1);
  replace(old.driver,"5f3b185f40a67e3cd5f21a06fb81bdc2d6a408a2",pin(inputs.sourcePacketRaw).git_blob,1);
  replace(old.driver,"fe9e02e6b7867920c170389461f2bbeadd214f55",pin(inputs.reviewRaw).git_blob,1);
  replace("export_console_evidence.py","r91-q5-nine-rows-r1-","r91-q5-nine-rows-r2-",46);
  replace("export_console_evidence.py","P196_R91_Q5_NINE_ROWS_R1_BYTES_V1","P196_R91_Q5_NINE_ROWS_R2_BYTES_V1",1);
  replace("save_job_outcomes.py","p196-q5-nine-rows-r1-original-job-outcomes-v1","p196-q5-nine-rows-r2-original-job-outcomes-v1",1);
  replace("workflow.template.yml",old.directory,directory,5);
  replace("workflow.template.yml",old.branch,branch,1);
  replace("workflow.template.yml",old.workflow_path,workflowPath,1);
  replace("workflow.template.yml","r91-q5-nine-rows-r1-","r91-q5-nine-rows-r2-",25);
  replace("workflow.template.yml","group: serotine91-q5-nine-rows-r1","group: serotine91-q5-nine-rows-r2",1);
  replace("workflow.template.yml","name: serotine91-q5-nine-rows-r1-"+"$"+"{{","name: serotine91-q5-nine-rows-r2-"+"$"+"{{",1);
  replace("workflow.template.yml","name: Serotine91 Q5 Nine Row Scalar R1 and Physical","name: Serotine91 Q5 Nine Row Scalar R2 and Physical",1);

  const oldInput=JSON.parse(old.files["input.json"].content),input=clone(oldInput);
  const origin={...input.source_origins[scalar],
    kind:"EXACT_R2_SOURCE_PACKET_WITH_INDEPENDENT_DELTA_AND_FULL1_REVIEW",
    packet_blob:pin(inputs.sourcePacketRaw).git_blob,packet_bytes:pin(inputs.sourcePacketRaw).bytes,
    packet_sha256:pin(inputs.sourcePacketRaw).sha256,review_blob:pin(inputs.reviewRaw).git_blob,
    review_bytes:pin(inputs.reviewRaw).bytes,review_sha256:pin(inputs.reviewRaw).sha256,
    source_blob:pin(source).git_blob,audit_blob:pin(audit).git_blob,source_owner_commit:null};
  input.expected_branch=branch;
  input.modules[0].source_bytes=pin(source).bytes;
  input.modules[0].source_sha256=pin(source).sha256;
  input.modules[0].source_origin=clone(origin);
  input.source_origins[scalar]=clone(origin);
  req(same(input.modules[1],oldInput.modules[1]),"entire physical row byte-value unchanged");
  for(const key of ["module","imports","endpoints","audit_print_names","type_examples","audit_header","audit_layout","audit_bytes","audit_sha256","audit_path","original_source_commit"])
    req(same(input.modules[0][key],oldInput.modules[0][key]),"scalar row protected field: "+key);
  for(const key of ["dependencies","toolchain","checker_commit","runtime","scope","schema","status"])
    req(same(input[key],oldInput[key]),"input protected section: "+key);
  req(same(input.modules.map(x=>x.imports),[["P196.Foundations.LychrelDigitSums"],[scalar]]),"literal Foundation then scalar project import graph");
  put("input.json",json(input));
  const baselineModel=reproduceRowsPreparation(old.files);
  req(baselineModel.control_raw===old.files["PREPARED_CONTROL_REPRODUCED.json"].content,"fresh preparation model reproduces exact R1 control");
  const failureR1=JSON.parse(inputs.failureR1Raw),failureR0=JSON.parse(inputs.failureR0Raw);
  const originals=failureR1.decoded.files;
  req(baselineModel.control_raw===originals["r91-q5-nine-rows-r1-prepare/packet/control.json"].text,"model equals actual failed-run prepared control");
  req(baselineModel.receipt_raw===originals["r91-q5-nine-rows-r1-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json"].text,"model equals actual Foundation copy receipt");
  const prepared=reproduceRowsPreparation(files),controlPin=pin(prepared.control_raw);
  req(same(prepared.control.dependencies,baselineModel.control.dependencies),"prepared exact accepted Foundation identity unchanged");
  req(same(Object.keys(prepared.files),Object.keys(baselineModel.files)),"same twenty prepared member paths");
  req(prepared.receipt_raw===baselineModel.receipt_raw,"new preparation derives byte-identical old-copy receipt");
  req(!prepared.control_raw.includes("PENDING")&&!prepared.control_raw.includes("__"),"no unresolved source/review/control placeholder");
  put("PREPARED_CONTROL_REPRODUCED.json",prepared.control_raw);
  put("PREPARATION_FILE_MAP.json",json({
    status:"DATA_ONLY_MODEL_MATCHED_ACTUAL_R1_AND_RECONSTRUCTED_R2",files:prepared.files,
    baseline_actual_control_sha256:pin(baselineModel.control_raw).sha256,
    baseline_actual_foundation_copy_receipt_sha256:pin(baselineModel.receipt_raw).sha256,
    original_foundation_bytes_reacquired:false,generated_preparer_executed:false,
    generated_driver_executed:false,provider_requests:0,native_processes:0}));
  const protectedFiles=["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json",
    "ENDPOINT_PRINT_BINDING.json","sources/ElevenFiveFourFiveNextPhysical.lean.txt",
    "audits/ElevenFiveFourFiveNextPhysical.lean.txt","audits/ElevenFiveFourFiveNextScalar.lean.txt",
    "targets/ElevenFiveFourFiveNextScalar/ENDPOINTS.json","targets/ElevenFiveFourFiveNextPhysical/ENDPOINTS.json",
    "targets/ElevenFiveFourFiveNextPhysical/SOURCE_PACKET.json","targets/ElevenFiveFourFiveNextPhysical/support_source_review.json"];
  for(const path of protectedFiles)req(files[path].content===old.files[path].content,"protected payload byte-exact: "+path);

  const executablePaths=["prepare_rows.py",old.driver,"export_console_evidence.py","save_job_outcomes.py","workflow.template.yml"];
  for(const path of executablePaths){
    let reconstructed=old.files[path].content;
    for(const c of changes.filter(x=>x.path===path)){
      req(reconstructed.split(c.from).length-1===c.count,"recipe forward multiplicity: "+path);
      reconstructed=reconstructed.split(c.from).join(c.to);
    }
    req(reconstructed===files[path].content,"entire executable forward reconstruction: "+path);
    let inverse=files[path].content;
    for(const c of changes.filter(x=>x.path===path).reverse()){
      req(inverse.split(c.to).length-1===c.count,"recipe inverse multiplicity: "+path);
      inverse=inverse.split(c.to).join(c.from);
    }
    req(inverse===old.files[path].content,"entire executable inverse reconstruction: "+path);
  }
  const driverMain=s=>s.slice(s.indexOf("\ndef main():"));
  req(driverMain(files[old.driver].content)===driverMain(old.files[old.driver].content),"whole driver main/native/replay/audit/failure implementation unchanged");
  req(files["prepare_rows.py"].content.slice(files["prepare_rows.py"].content.indexOf("\ndef require("),files["prepare_rows.py"].content.indexOf("\ndef main():"))===old.files["prepare_rows.py"].content.slice(old.files["prepare_rows.py"].content.indexOf("\ndef require("),old.files["prepare_rows.py"].content.indexOf("\ndef main():")),"whole preparer helper/fetch/path-validation implementations unchanged");
  req(files["export_console_evidence.py"].content.slice(files["export_console_evidence.py"].content.indexOf("\ndef sha256("))===old.files["export_console_evidence.py"].content.slice(old.files["export_console_evidence.py"].content.indexOf("\ndef sha256(")),"whole exporter framing/path/budget implementation unchanged");
  req(files["successor_gate.py"].bytes===29007&&files["successor_gate.py"].sha256==="a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6","exact original native helper");
  req(files["consumer_runtime_hydrate.py"].bytes===10813&&files["consumer_runtime_hydrate.py"].sha256==="801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867","exact original runtime hydrator");
  for(const row of input.modules){
    const expected=row.audit_header+row.type_examples.join("\n")+"\n"+row.audit_print_names.map(n=>"#print axioms "+n+"\n").join("");
    req(expected===files[row.audit_path].content,"full literal endpoint audit: "+row.module);
    req(row.type_examples.length===1&&row.endpoints.length===1,"exact full1 scope: "+row.module);
  }
  req(failureR0.binding.run===51898797312&&failureR0.binding.compile.seconds===417.927899204,"exact original R0 run/time");
  req(failureR1.root_binding.run===51903096082&&failureR1.root_binding.compile.seconds===359.35025857,"exact original R1 run/time");
  req(failureR1.root_binding.raw_error==="INTERNAL PANIC: out of memory\n","unlocalized actual OOM retained");
  req(same(failureR1.root_binding.accepted_prefix,[])&&same(JSON.parse(failureR0.files["r91-q5-nine-rows-run/result.json"].text).accepted_modules,[]),"both original accepted prefixes empty");
  put("R2_REPAIR.json",json({
    schema:"p196-q5-nine-rows-r2-repair-binding-v1",status:"INDEPENDENT_SOURCE_REVIEWED_NATIVE_PENDING",
    original_r1_controller:pin(inputs.baselineRaw),source_packet:pin(inputs.sourcePacketRaw),independent_source_review:pin(inputs.reviewRaw),
    failure_r0:{run:51898797312,job:160457141190,seconds:417.927899204,custody:pin(inputs.failureR0Raw),kind:"DETERMINISTIC_FOUR_MILLION_HEARTBEAT_TIMEOUT",accepted_prefix:[],physical_started:false},
    failure_r1:{run:51903096082,job:160470932308,seconds:359.35025857,custody:pin(inputs.failureR1Raw),kind:"LITERAL_OOM_WITHOUT_DECLARATION_LOCATION",accepted_prefix:[],physical_started:false},
    source_packet_author_time_review_status_is_historical:true,current_independent_review_bound:true,
    original_public_type:oldReview.reviewed_public_type,new_native_processes_planned:6,old_native_processes:0,
    performance_improvement_verified:false,source_r2_native_executions:0}));
  put("CONTROLLER_DERIVATION.json",json({
    schema:"p196-q5-nine-rows-r2-exact-controller-delta-v1",baseline:pin(inputs.baselineRaw),
    source:pin(inputs.sourcePacketRaw),review:pin(inputs.reviewRaw),changes,scope:clone(old.scope),
    protected_files:protectedFiles.map(path=>({path,...pin(files[path].content)})),
    unchanged_driver_main:true,unchanged_preparer_helpers:true,unchanged_exporter_functions:true,
    preparation_model_matches_actual_r1:true,original_failure_packets:[pin(inputs.failureR0Raw),pin(inputs.failureR1Raw)],
    python_execution:false,new_native_executions:0,old_native_executions:0,
    limitation:"Only pure JavaScript data/source/hash reconstruction ran. Hosted Python preparation and preflight are mandatory before new native stages."}));

  put("R2_SOURCE_REVIEW_BINDING.json",json(binding));
  put("README.md","# Q5 nine-row scalar R2 and unchanged physical verification\n\nThis inactive proposal stages the exact independently reviewed scalar R2 source, then the unchanged physical wrapper. The original R0 run 51898797312 hit its fixed heartbeat limit; R1 run 51903096082 emitted only INTERNAL PANIC: out of memory. Both complete original failure packets are retained separately, with no accepted prefix and no physical execution. The R1 diagnostic does not identify a declaration.\n\nThe public statements, both literal full1 audits, native implementation, exact Foundation reuse, runtime and limits remain unchanged. The physical module remains blocked until the scalar completes compile, same-object replay and full audit. Only new sources run; the old Foundation is copied from its exact existing Git blobs.\n\nThe current source packet is 76f1b627dcd1dd7c062f19d9c4dd0386f09df5f4, bound to the genuine independent R2 source review recorded in R2_SOURCE_REVIEW_BINDING.json. That report represents its public type without the theorem-name line; preparation adds exactly the fixed declaration prefix before comparing it with the original full1 review. No binder or logical field is normalized away.\n\nThe author executed only pure JavaScript source/hash/control reconstruction. The model reproduces the actual R1 prepared control and Foundation copy receipt exactly, then derives the current control. Hosted Python preparation and preflight remain mandatory. Six new native stages are planned; no native execution, performance claim, activation or acceptance is made here. Root independently reviews this controller and alone owns publication, activation and original custody.\n");
  put("build_scalar_r2.js",programText);
  for(const path of ["AUTHOR_STATIC_CHECKS.json","payload_manifest.json"]){
    const history="history/r1-controller/"+path;
    files[history]=clone(old.files[path]);changed.add(path);
  }
  const preservation={};
  for(const [path,row] of Object.entries(old.files)){
    const target=changed.has(path)?"history/r1-controller/"+path:path;
    req(files[target]&&files[target].content===row.content,"all R1 payload bodies retained: "+path);
    preservation[path]={current_path:target,bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob};
  }
  put("BASELINE_PRESERVATION.json",json({
    schema:"p196-scalar-r2-baseline-preservation-v1",baseline:pin(inputs.baselineRaw),
    original_file_count:Object.keys(old.files).length,all_original_bodies_retained:true,mapping:preservation
  }));
  for(const [path,row] of Object.entries(files)){
    const p=pin(row.content);
    req(p.bytes===row.bytes&&p.sha256===row.sha256&&p.git_blob===row.git_blob,"full payload pin before final manifest: "+path);
  }
  req(files["workflow.template.yml"].content.includes("defaults:\n  run:\n    shell: bash\n"),"explicit unchanged bash/pipefail workflow shell");
  req(files["workflow.template.yml"].content.includes("permissions:\n  contents: read\n  actions: read\n"),"read-only unchanged hosted permissions");
  req(files["workflow.template.yml"].content.includes("timeout-minutes: 210\n"),"unchanged workflow budget");
  req(files["export_console_evidence.py"].content.includes('PREFIX = "P196_R91_Q5_NINE_ROWS_R2_BYTES_V1"'),"distinct original R2 console framing");
  req(files[old.driver].content.includes('h.require(h.NATIVE_PROCESSES == 6,'),"exact six-stage total retained");
  const report={schema:"p196-scalar-r2-controller-author-checks-v1",status:"PASS_EXECUTED_PURE_JS_DATA_AND_EXACT_DELTAS",
    check_count:checks.length,checks:checks.slice(),source_review:pin(inputs.reviewRaw),
    source_packet:pin(inputs.sourcePacketRaw),prepared_control:controlPin,
    generated_python_executed:false,native_executions:0,provider_requests:0,ref_mutations:0};
  put("AUTHOR_STATIC_CHECKS.json",json(report));
  delete files["payload_manifest.json"];
  const manifest={schema:"p196-q5-nine-rows-payload-v1",
    files:Object.fromEntries(Object.keys(files).sort().map(path=>[path,{bytes:files[path].bytes,sha256:files[path].sha256}]))};
  put("payload_manifest.json",json(manifest));
  const manifestPin=pin(files["payload_manifest.json"].content);
  const workflow=files["workflow.template.yml"].content.replaceAll("__PAYLOAD_MANIFEST_SHA256__",manifestPin.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",controlPin.sha256);
  const finalChecks=[];
  function finalReq(ok,name){if(!ok)throw Error(name);finalChecks.push(name);}
  finalReq(!workflow.includes("__PAYLOAD_MANIFEST")&&!workflow.includes("__PREPARED_CONTROL"),"rendered workflow has no unresolved control pins");
  finalReq(workflow.includes(branch)&&workflow.includes(directory)&&workflow.includes(workflowPath),"rendered workflow uses only assigned R2 locations");
  finalReq(Object.keys(manifest.files).length+1===Object.keys(files).length,"manifest covers all payload members");
  for(const [path,row] of Object.entries(files)){
    const p=pin(row.content);
    finalReq(p.bytes===row.bytes&&p.sha256===row.sha256&&p.git_blob===row.git_blob,"final raw payload identity: "+path);
    if(path!=="payload_manifest.json")finalReq(manifest.files[path].bytes===row.bytes&&manifest.files[path].sha256===row.sha256,"final manifest identity: "+path);
  }
  for(const [path,row] of Object.entries(preservation))
    finalReq(files[row.current_path].content===old.files[path].content,"final preserved R1 original: "+path);
  finalReq(reproduceRowsPreparation(files).control_raw===prepared.control_raw,"final frozen inputs reproduce same exact current control");
  const tree=payloadGitTree(files);
  finalReq(tree.file_count===Object.keys(files).length,"binary Git tree includes all payload leaves");
  return {
    schema:"p196-q5-nine-rows-r2-inactive-proposal-v1",
    status:"SOURCE_REVIEW_BOUND_READY_FOR_INDEPENDENT_CONTROLLER_REVIEW_NO_ACTIVATION",
    repository:old.repository,directory,branch,workflow_path:workflowPath,driver:old.driver,
    scope:clone(old.scope),files,payload_file_count:Object.keys(files).length,manifest:manifestPin,
    expected_prepared_control:controlPin,workflow:{content:workflow,...pin(workflow)},tree,
    candidate:null,proposed_primary_parent:"ff046bcb165d6ea0e86ea4065ea77744e1473414",
    proposed_additional_parents:[],branch_created:false,workflow_installed:false,activated:false,
    source_authorities:clone(input.source_origins),source_repair:clone(sp.source_repair),
    author_checks:{count:report.check_count,checks:report.checks,report:pin(files["AUTHOR_STATIC_CHECKS.json"].content)},
    final_snapshot_checks:{count:finalChecks.length,checks:finalChecks},
    source_review_binding:binding,baseline_preservation:preservation,
    controller_author:"verification_route",independent_controller_reviewer:"Root, pending",
    native_executions:0,old_native_executions:0,provider_proof_archives_acquired:0,provider_log_acquisitions:0,
    limitations:["No native execution of R2 or physical target is claimed.","Only pure JavaScript preparation modelling ran; mandatory hosted preparation/preflight remain.",
      "The actual source review is bound; independent controller review and Root activation remain outstanding.",
      "Both original failure packets are exact and separate. The R1 OOM has no declaration location."]
  };
}
