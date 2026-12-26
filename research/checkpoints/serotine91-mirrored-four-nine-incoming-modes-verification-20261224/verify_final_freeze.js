// Pure JavaScript source/API review. Entry: reviewEightSixIncoming(JSON.parse(inputsText)).
// No host, native compiler, provider acquisition or repository-ref action.

function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}


function computeGitTrees(filePins) {
 const nodes={};
 for(const [path,pin] of Object.entries(filePins)){
  if(path.startsWith("/")||path.includes("\\")||path.split("/").some(x=>!x||x==="."||x===".."))throw Error("Unsafe tree path "+path);
  const pieces=path.split("/");let cur=nodes;
  for(const name of pieces.slice(0,-1)){if(cur[name]?.kind==="blob")throw Error("Tree/file conflict");cur[name]??={kind:"tree",children:{}};cur=cur[name].children;}
  const name=pieces.at(-1);if(Object.hasOwn(cur,name))throw Error("Duplicate tree path");cur[name]={kind:"blob",sha:pin.git_blob};
 }
 const trees={};
 const hex=s=>Array.from({length:s.length/2},(_,i)=>parseInt(s.slice(i*2,i*2+2),16));
 const build=(node,path)=>{
  const entries=Object.entries(node).map(([name,item])=>({name,type:item.kind==="tree"?"tree":"blob",sha:item.kind==="tree"?build(item.children,path?path+"/"+name:name):item.sha}));
  entries.sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
  const bytes=[];
  for(const e of entries)bytes.push(...utf8((e.type==="tree"?"40000":"100644")+" "+e.name+"\0"),...hex(e.sha));
  const sha=sha1([...utf8("tree "+bytes.length+"\0"),...bytes]);
  trees[path]={sha,entries};return sha;
 };
 const root=build(nodes,"");return {root,trees};
}


function verifyModesFrozenProposal(p) {
 const E={"facts":{"repository":"taco-jpg/p196-algorithm","directory":"research/checkpoints/serotine91-mirrored-four-nine-incoming-modes-verification-20261224","branch":"research/serotine91-mirrored-four-nine-incoming-modes-verify-20261224","workflow_path":".github/workflows/serotine91-mirrored-four-nine-incoming-modes.yml","driver":"mirrored_incoming_modes_gate.py","preparer":"prepare_incoming_modes.py","temp_prefix":"r91-mirrored-four-nine-incoming-modes","manifest_schema":"p196-mirrored-four-nine-incoming-modes-payload-v1","input_schema":"p196-r91-mirrored-four-nine-incoming-modes-input-v1","control_schema":"p196-r91-mirrored-four-nine-incoming-modes-control-v1","module":"P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineIncomingModes","short":"ElevenFiveFourMirroredFourNineIncomingModes","scope":{"new_module_count":1,"new_endpoint_count":1,"new_native_processes":3,"old_module_count":1,"old_native_processes":0,"project_import_closure_count":2},"group":"five_four_mirrored_four_nine_incoming_modes1","scope_description":"One new generic SAME-row mirrored incoming-modes endpoint. Preserve the complete actual A-to-E growth relation, four successor-column carry relations, three conditional predecessor modes and every exceptional boundary alternative. Only the exact accepted Foundation is copied; no old compiler or checker stage.","source_packet_blob":"05cf7cb287a752ba134a84b113a0b6e4687b1524","source_review_blob":"e05b62ec00d0594752491f575ea24a1c4228a4a0","baseline_controller_blob":"8290e38cebe6e54a7140b825ba2176ddd35ad057","baseline_root_approval":"5c19853d7c1ff4168ad00108dec18cb134d8eb36","baseline_controller_review":"e1463d4245d227f28755b10a9be505a894bc7334","proposed_primary_parent":"9cf2a98cac68c4a928e8e89676c23720f4f231b4","proposed_additional_commit_parents":[]},"source":{"bytes":28083,"sha256":"ae0ca8452035af5a028ab209bc5f4c3215ece37f3b6b5792f7fe9f928627d73d","git_blob":"9528d8b935f227f04e4ec0599f55fa9fbca5bfc7"},"audit":{"bytes":2853,"sha256":"ecdd337aca03842aeabcff8344f1498204cb5539e8224848ea9165f40d597e69","git_blob":"b5f49a9e019826276cab2431fc1e263d13513772"},"source_packet":{"bytes":219090,"sha256":"802033d167bd7618a16a8441465a167b5206a54fc46d707940964cbd19f2db2b","git_blob":"05cf7cb287a752ba134a84b113a0b6e4687b1524"},"source_review":{"bytes":47317,"sha256":"af7cfd697bfaa5de1ef459917cabe0b909a1db639045c6b8fc034290b780128e","git_blob":"e05b62ec00d0594752491f575ea24a1c4228a4a0"},"baseline":{"bytes":2375363,"sha256":"64eddd93a5fd0c824b5c38a49cb5b9751bc99923a515215d7f32377ce52ab96b","git_blob":"8290e38cebe6e54a7140b825ba2176ddd35ad057"},"baseline_original_control":{"bytes":14507,"sha256":"b205cacf2f65a911e70224408046cf5667209347469b78cba48a9a974ef20d32","git_blob":"7eee16bcfb657b847d96b02112a7eeedc41c3fdc"},"prepared_control":{"bytes":9272,"sha256":"d79f9ca1749328814e27919470a875aadc00282feccc365721fd7d4752134a28","git_blob":"2128349fee8bcbe506b4392357bbc98de4b07597"},"author_checks":747,"author_findings":18,"recipes":44,"retained_baseline_files":98,"prepared_files":15}, checks=[];
 const P=s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)}};
 const B=x=>typeof x==="string"?x:x.content;
 const ck=(name,ok,evidence)=>{checks.push({name,passed:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);};
 const same=(name,a,b)=>ck(name,a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob);
 ck("Dedicated immutable proposal scope",JSON.stringify(p.scope)===JSON.stringify(E.facts.scope));
 for(const k of ["repository","directory","branch","workflow_path","driver","preparer"])ck("Exact "+k,p[k]===E.facts[k]);
 ck("No candidate/ref activation",p.candidate===null&&p.branch_created===false&&p.workflow_installed===false&&p.activated===false);
 ck("No claimed independent controller verdict",p.independent_controller_review===null&&p.independent_controller_review_required===true);
 ck("No host or native action",p.native_executions===0&&p.old_native_executions===0&&p.host_executed===false&&p.generated_controller_executed===false&&p.python_ast_executed===false);
 ck("No provider acquisition",p.provider_proof_archives_acquired===0&&p.provider_log_acquisitions===0);
 ck("Exact actual primary commit",p.proposed_primary_parent===E.facts.proposed_primary_parent&&p.proposed_additional_commit_parents.length===0);
 ck("Roles separated",p.source_author==="direct196_frontier"&&p.source_independent_reviewer==="Root / Serotine129"&&p.controller_author==="verification_route"&&p.activation_and_original_custody_owner==="Root");
 const files=Object.fromEntries(Object.entries(p.files).map(([k,v])=>[k,B(v)]));
 ck("Exact final126 payload members",Object.keys(files).length===126&&p.payload_file_count===126);
 const pins={};
 for(const [path,raw]of Object.entries(files)){
  ck("Safe ordinary path "+path,!path.startsWith("/")&&!path.includes("\\")&&path.split("/").every(s=>s&&s!=="."&&s!==".."));
  pins[path]=P(raw);same("Complete raw file "+path,pins[path],p.files[path]);
 }
 const manifest=JSON.parse(files["payload_manifest.json"]);
 ck("Exact manifest schema",manifest.schema===E.facts.manifest_schema);
 ck("Strict manifest membership",JSON.stringify(Object.keys(manifest.files).sort())===JSON.stringify(Object.keys(files).filter(k=>k!=="payload_manifest.json").sort()));
 for(const [path,pin]of Object.entries(manifest.files))ck("Manifest bytes/hash "+path,pin.bytes===pins[path].bytes&&pin.sha256===pins[path].sha256&&Object.keys(pin).length===2);
 same("Exact manifest identity",pins["payload_manifest.json"],p.manifest);
 const trees=computeGitTrees(pins);
 ck("Exact payload root",trees.root===p.computed_payload_tree);
 ck("All computed directories",JSON.stringify(trees.trees)===JSON.stringify(p.computed_trees));
 const template=files["workflow.template.yml"],control=p.expected_prepared_control;
 same("Prepared control raw pin",P(control.content),E.prepared_control);
 same("Prepared control descriptor",control,E.prepared_control);
 const rendered=template.replaceAll("__PAYLOAD_MANIFEST_SHA256__",p.manifest.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",control.sha256);
 ck("Complete rendered workflow",rendered===p.workflow.content);
 same("Rendered workflow raw identity",P(rendered),p.workflow);
 ck("Workflow external path",p.workflow.path===E.facts.workflow_path&&!Object.hasOwn(files,p.workflow.path));
 ck("No unresolved render tokens",!rendered.includes("__PAYLOAD_MANIFEST_SHA256__")&&!rendered.includes("__PREPARED_CONTROL_SHA256__"));
 ck("Exactly one manifest and three control arguments",rendered.split("--expected-manifest "+p.manifest.sha256).length-1===1&&rendered.split("--expected-control "+control.sha256).length-1===3);

 const spec=JSON.parse(files["input.json"]),row=spec.modules[0],short=E.facts.short,prefix="targets/"+short+"/";
 ck("One exact new module",spec.modules.length===1&&row.module===E.facts.module);
 same("Current literal source",pins["sources/"+short+".lean.txt"],E.source);
 same("Current full1 audit",pins["audits/"+short+".lean.txt"],E.audit);
 same("Current full source packet",pins[prefix+"SOURCE_PACKET.json"],E.source_packet);
 same("Current independent source review",pins[prefix+"support_source_review.json"],E.source_review);
 const report=JSON.parse(files["AUTHOR_CHECKS.json"]);
 ck("Author747 exact successful checks",report.checks_passed===E.author_checks&&report.checks.length===E.author_checks&&report.checks.every(x=>x.passed===true));
 ck("Author18 findings",report.findings_count===E.author_findings&&report.findings.length===E.author_findings);
 ck("All44 recorded reversible recipes",report.recipes.length===E.recipes&&JSON.parse(files["CONTROLLER_DERIVATION.json"]).recipes.length===E.recipes);
 same("Author prepared control binding",report.prepared_control,E.prepared_control);
 ck("Exact15 prepared files",report.prepared_file_count===E.prepared_files);
 const retention=JSON.parse(files["BASELINE_RETENTION.json"]);
 const retained=retention.entries;
 ck("Retention envelope original count",retention.original_files===E.retained_baseline_files);
 ck("Retained baseline98 membership",retained.length===E.retained_baseline_files);
 for(const r of retained)same("Preserved original body "+r.original_path,pins[r.preserved_path],r);
 same("Original baseline control still exact",pins["history/D38_R1_ACTUAL_PREPARED_CONTROL.json"],E.baseline_original_control);
 const re=JSON.parse(files["REPRODUCTION.json"]);
 same("Reproducer builder raw",pins["build_controls.js"],re.builder);
 same("Reproducer validator raw",pins["AUTHOR_CHECKS.js"],re.validator);
 same("Reproducer wrapper raw",pins["reproduce_author_checks.js"],re.replay);
 same("Independent current source packet authority",p.source_authorities.packet,E.source_packet);
 same("Independent current source review authority",p.source_authorities.review,E.source_review);
 ck("Strict reviewer metadata placement",p.strict_payload_note.includes("outside")&&p.strict_payload_note.includes("payload"));
 return {schema:"p196-modes-controller-final-freeze-checks-v1",status:"PASS_FINAL_FREEZE_DATA_ONLY_INACTIVE_INDEPENDENT_REVIEW_PENDING",
 check_count:checks.length,checks,computed_payload_tree:trees.root,payload_files:Object.keys(files).length,trees:Object.keys(trees.trees).length,
 prepared_control:E.prepared_control,scope:E.facts.scope,native:0,host:0,provider:0,ref:0};
}
