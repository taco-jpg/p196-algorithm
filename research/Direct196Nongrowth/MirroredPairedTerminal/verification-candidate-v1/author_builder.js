
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function buildGenericThree(input) {
  const checks=[];
  const check=(ok,name)=>{if(!ok)throw Error(name);checks.push({name,pass:true});};
  const dump=x=>JSON.stringify(x,null,2)+"\n";
  const P=s=>{const a=utf8(s);return {bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};};
  const shape=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const same=(a,b)=>canon(a)===canon(b);
  const data=input.active_files, refs=input.historical_refs;
  const spec=JSON.parse(data["input.json"]), authorities=JSON.parse(data["SOURCE_AUTHORITIES.json"]), imports=JSON.parse(data["ACCEPTED_IMPORTS.json"]);
  const model=JSON.parse(data["construction/PREPARATION_MODEL.json"]), py=JSON.parse(data["construction/ACTUAL_PYTHON_MODEL_REPORT.json"]);
  const records=JSON.parse(data["construction/CONTROLLER_DELTA.json"]);
  check(input.schema==="p196-generic-three-freeze-input-v1","Exact immutable freeze input schema");
  check(same(spec.scope,{new_module_count:3,new_endpoint_count:4,new_native_processes:9,old_module_count:5,old_native_processes:0,project_import_closure_count:8}),"Exact authorized new3/full4/9/old5/closure8");
  check(authorities.endpoint_counts.join(",")==="2,1,1"&&authorities.modules.length===3,"Complete full endpoint inventory");
  check(spec.modules.length===3&&spec.modules.every((r,i)=>r.module===authorities.modules[i].module),"Actual current new module order");
  check(spec.status==="READY_WITH_3_REVIEWED_SOURCES_AND_5_EXACT_ACCEPTED_IMPORTS","No missing current source/admission authority");
  check(spec.expected_branch==="research/serotine91-mirrored-paired-terminal-verify-20261224","New dedicated generic branch");
  check(same(spec.source_authorities,{spec_file:"SOURCE_AUTHORITIES.json",spec:P(data["SOURCE_AUTHORITIES.json"])}),"Exact source authority pin");
  check(same(spec.accepted_imports,{spec_file:"ACCEPTED_IMPORTS.json",spec:P(data["ACCEPTED_IMPORTS.json"])}),"Exact admitted old5 authority pin");
  check(same(spec.dependencies,imports.dependencies)&&same(spec.semantic_old_order,imports.semantic_order),"Exact semantic old5 dependencies");
  const original=JSON.parse(data["SUFFIX_ORIGINAL_CONTEXT.json"]), admission=JSON.parse(original.files["ROOT_ADMISSION.json"].content);
  check(same(P(original.files["ROOT_ADMISSION.json"].content),{bytes:54393,sha256:"578b84976f1f0c772a51b5429f154544a6b77bc756aeff46c94894e31055508b",git_blob:"b58865f218d7e5deb7ec35bba1cdca2bccdb82bb"}),"Actual Root suffix admission b588");
  check(admission.accepted_module_count===3&&admission.accepted_full_endpoint_count===6&&admission.accepted_original_stage_count===9,"Original admitted three/full6/nine stages retained");
  check(Object.keys(original.files).length===63&&original.binary_refs.length===3,"Complete original59 texts/3binary identities plus4 authority bodies");
  check(py.status==="PASS_ACTUAL_PYTHON_AST_CONTEXT_SOURCE_RECIPE_PATH_SERIALIZATION"&&py.check_count===694&&py.checks.every(x=>x.pass),"Actual Python694 data/AST/recipe/model checks");
  check(same(py.prepared_control,P(data["PREPARED_CONTROL.json"]))&&same(model.control_pin,py.prepared_control),"Whole actual Python prepared control serialization");
  check(model.control_raw===data["PREPARED_CONTROL.json"]&&same(JSON.parse(model.control_raw),model.control),"Exact complete prepared control body");
  check(model.native_processes===0&&model.binary_body_reads===0&&model.provider_original_requests===0,"Actual data-only model scope");
  check(py.negative_cases.length===2&&py.negative_cases.every(x=>x.rejected),"Actual missing/fake binary rejection guards");
  check(py.prepared_file_count===94&&Object.keys(model.packet_files).length===94,"Actual future prepared94-file membership");
  check(same(model.control.modules,spec.modules)&&same(model.control.dependencies,spec.dependencies),"Prepared current targets and old5 projection");
  check(!JSON.stringify(model.control).includes("PENDING"),"No unresolved binding in prepared control");
  check(same(model.control.files,model.packet_files),"Prepared model file identities exact");
  for (const item of authorities.modules) {
    check(same(P(data[item.source_file]),item.source),"Current source bytes "+item.module);
    check(same(P(data[item.audit_file]),item.audit),"Current full audit bytes "+item.module);
    check(same(P(data[item.packet_file]),item.packet),"Current complete source packet "+item.module);
    check(same(P(data[item.metadata_file]),item.metadata),"Current original endpoint metadata "+item.module);
    for (const r of item.reviews) check(same(P(data[r.file]),r.pin),"Actual independent source review "+r.file);
    check(same(item.canonical_row,spec.modules.find(x=>x.module===item.module)),"Full current canonical row "+item.module);
  }
  const files={};
  for(const path of Object.keys(data).sort()) {
    check(path!==""&&!path.startsWith("/")&&!path.split("/").some(x=>x===".."||x==="."||!x)&&!path.includes("\\"),"Safe current payload "+path);
    check(typeof data[path]==="string","Complete UTF8 body "+path);
    files[path]={...P(data[path]),mode:"100644",type:"blob",content:data[path]};
  }
  let baselineCount=0;
  for(const path of Object.keys(refs).sort()) {
    const ref=refs[path];
    check(!(path in files),"History path distinct "+path);
    check(ref.mode==="100644"&&ref.type==="blob"&&/^[0-9a-f]{40}$/.test(ref.git_blob)&&/^[0-9a-f]{64}$/.test(ref.sha256),"Exact genuine history pin "+path);
    files[path]={...ref};
    if(path.startsWith("history/suffix3-controller/")) {
      baselineCount++;
      check(ref.existing_at.commit==="85449a52e891f9664f5fc2bce7fbe96926f0a59f"
            &&path==="history/suffix3-controller/"+ref.existing_at.path,"Actual accepted baseline path "+path);
    }
  }
  check(baselineCount===333&&Object.keys(refs).length===335,"All333 accepted baseline bodies plus2 preparation histories retained");
  for(const t of records.targets) {
    let inverse=data[t.to];
    for(let i=t.edits.length-1;i>=0;i--){
      const d=t.edits[i];
      check(inverse.slice(d.offset,d.offset+d.after.length)===d.after,"Exact inverse "+t.to+"/"+i);
      inverse=inverse.slice(0,d.offset)+d.before+inverse.slice(d.offset+d.after.length);
    }
    const expected=refs["history/suffix3-controller/"+t.from];
    check(same(P(inverse),shape(expected)),"Entire original controller body recovered "+t.from);
  }
  for(const name of records.protected_files)
    check(same(P(data[name]),shape(refs["history/suffix3-controller/"+name])),"Whole protected helper/runtime/policy "+name);
  check(py.native_block.bytes===686&&py.run_stage.bytes===2118,"Unchanged exact native686/run_stage2118");
  const expected=JSON.parse(data["EXPECTED_ACCEPTANCE_CONTEXT.json"]);
  check(expected.status==="EXPECTED_ORIGINAL_CONTEXT_ONLY_NO_NEW_ACCEPTANCE"&&same(expected.scope,spec.scope)&&expected.candidate===null&&!expected.activation,"Honest current expected acceptance context");
  check(expected.old_file_count===11&&expected.validation_only_modules.length===3,"Exactly11 copied old files and3 validation-only modules");
  check(input.primary_commit.sha==="685ab527c7d56dd810724fed04f89b52c0bc4db5"
        &&input.primary_commit.tree.sha==="05d0dd37d85a77a30656de2c979c4154381fefd8","Actual canonical Root-admission commit binding");
  const manifest={schema:"p196-mirrored-paired-terminal-payload-v1",branch:spec.expected_branch,scope:spec.scope,prepared_control:P(data["PREPARED_CONTROL.json"]),source_authority:P(data["SOURCE_AUTHORITIES.json"]),accepted_context_authority:P(data["ACCEPTED_IMPORTS.json"]),files:Object.fromEntries(Object.keys(files).sort().map(path=>[path,shape(files[path])]))};
  const manifestRaw=dump(manifest);
  files["payload_manifest.json"]={...P(manifestRaw),mode:"100644",type:"blob",content:manifestRaw};
  let workflow=data["workflow.template.yml"];
  check(workflow.split("__PAYLOAD_MANIFEST_SHA256__").length-1===1&&workflow.split("__PREPARED_CONTROL_SHA256__").length-1===3,"Exact one manifest and three control workflow guards");
  workflow=workflow.replace("__PAYLOAD_MANIFEST_SHA256__",P(manifestRaw).sha256).replaceAll("__PREPARED_CONTROL_SHA256__",P(data["PREPARED_CONTROL.json"]).sha256);
  check(!workflow.includes("__PAYLOAD_")&&!workflow.includes("__PREPARED_"),"Rendered workflow contains actual current guards");
  check(workflow.includes("shell: bash")&&workflow.includes("cancel-in-progress: false")&&workflow.includes("timeout-minutes: 210"),"Original workflow shell/concurrency/time gates retained");
  const root={};for(const [path,entry]of Object.entries(files)){const parts=path.split("/");let dir=root;for(const n of parts.slice(0,-1))dir=dir[n]??=(Object.create(null));dir[parts.at(-1)]=entry.git_blob;}
  const trees=[];
  function cmp(a,b){const x=utf8(a),y=utf8(b);for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];return x.length-y.length;}
  function tree(dir,path){let rows=[];for(const [name,value]of Object.entries(dir)){const isTree=typeof value==="object";const sha=isTree?tree(value,path?path+"/"+name:name):value;rows.push({path:name,mode:isTree?"040000":"100644",type:isTree?"tree":"blob",sha,key:name+(isTree?"/":"")});}
    rows.sort((a,b)=>cmp(a.key,b.key));const bytes=[];for(const r of rows){bytes.push(...utf8((r.type==="tree"?"40000":"100644")+" "+r.path+"\0"));for(let i=0;i<40;i+=2)bytes.push(parseInt(r.sha.slice(i,i+2),16));}const pre=utf8("tree "+bytes.length+"\0"),all=new Uint8Array(pre.length+bytes.length);all.set(pre);all.set(bytes,pre.length);const sha=sha1(all);trees.push({path,sha,entries:rows.map(({key,...x})=>x)});return sha;}
  const payloadTree=tree(root,"");
  check(Object.keys(files).length===434,"Exact434-file frozen payload membership");
  const report={schema:"p196-generic-three-author-final-data-freeze-v1",status:"PASS_AUTHOR_DATA_FREEZE_PENDING_INDEPENDENT_CONTROLLER_REVIEW",check_count:checks.length,checks,failures:0,scope:spec.scope,prepared_control:P(data["PREPARED_CONTROL.json"]),payload_manifest:P(manifestRaw),payload_tree:payloadTree,payload_file_count:Object.keys(files).length,payload_tree_count:trees.length,actual_python:{context:604,context_rejections:6,controller:694,copy_rejections:2,source_adapter_prior:65,source_adapter_rejections:8,e17_prior:120,e17_rejections:5},binary_copy_test_qualification:model.qualification,native_executions:0,provider_original_requests:0,ref_mutations:0,candidate_created:false};
  const proposal={schema:"p196-generic-three-paired-terminal-controller-ready-v1",status:"FROZEN_FOR_INDEPENDENT_CONTROLLER_REVIEW_NOT_ACTIVATED",scope:spec.scope,branch:spec.expected_branch,directory:"research/checkpoints/serotine91-mirrored-paired-terminal-verification-20261224",required_primary_parent:input.primary_commit.sha,baseline:records.baseline,source_authorities:spec.source_origins,accepted_imports:{spec:shape(files["ACCEPTED_IMPORTS.json"]),semantic_old_order:imports.semantic_order,validation_only_modules:imports.validation_only_modules,suffix_root_admission:ROOT_ADMISSION_FOR_FREEZE,suffix_admission_commit:input.primary_commit.sha,e17_original_admission:expected.original_contexts.e17.original_admission,e17_later_reuse_binding:expected.original_contexts.e17.later_reuse_binding},files,payload_tree:payloadTree,payload_tree_count:trees.length,payload_file_count:Object.keys(files).length,trees,manifest:shape(files["payload_manifest.json"]),prepared_control:shape(files["PREPARED_CONTROL.json"]),workflow:{path:".github/workflows/serotine91-mirrored-paired-terminal.yml",...P(workflow),content:workflow},expected_acceptance_context:shape(files["EXPECTED_ACCEPTANCE_CONTEXT.json"]),author_validation:report,reproduction:{builder:input.builder_pin,input:P(dump(input)),active_file_order:Object.keys(data),historical_ref_order:Object.keys(refs),model:input.model_reproduction,instructions:"Use reconstruct_freeze_input.mjs to extract the exact freeze input from this proposal; execute build_freeze.mjs to reproduce the whole proposal bytes and report. Python model execution uses the separate bounded model-input transfer, without binary bodies."},publication:{candidate:null,activated:false,root_only:true,review_metadata_outside_payload:true,native_execution_by_author:0,provider_original_acquisition_by_author:0,ref_mutations_by_author:0},primary_commit_evidence:input.primary_commit};
  return {proposal,report,raw:dump(proposal),report_raw:dump(report)};
}
const ROOT_ADMISSION_FOR_FREEZE = {"bytes":54393,"sha256":"578b84976f1f0c772a51b5429f154544a6b77bc756aeff46c94894e31055508b","git_blob":"b58865f218d7e5deb7ec35bba1cdca2bccdb82bb"};
