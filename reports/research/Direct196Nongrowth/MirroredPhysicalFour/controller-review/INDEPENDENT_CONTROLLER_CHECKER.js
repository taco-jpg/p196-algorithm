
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

function reviewPhysicalFour(I) {
 const checks=[];
 const ok=(name,value,details={})=>{checks.push({name,pass:value===true,...details});if(value!==true)throw Object.assign(new Error(name),{checks});};
 const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
 const eq=(a,b)=>canon(a)===canon(b);
 const J=v=>JSON.stringify(v,null,2)+"\n";
 const memo=new Map();
 const P=s=>{if(memo.has(s))return memo.get(s);const b=utf8(s),p={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};memo.set(s,p);return p;};
 const shape=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const at=(o,p)=>p.reduce((v,k)=>v[k],o);
 const bshape=p=>({bytes:p.bytes,sha256:p.sha256});
 const count=(s,t)=>t? s.split(t).length-1:0;
 const F="P196.Foundations.LychrelDigitSums",Q="P196.Direct196Nongrowth.QNineCarryLocalControl",IN="P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore";
 const shorts=["ElevenFiveFourMirroredNext","ElevenFiveFourMirroredEightOneIncoming","ElevenFiveFourMirroredFourNineInlet","ElevenFiveFourMirroredSevenFiveReturn"];
 const modules=shorts.map(n=>"P196.Direct196Nongrowth."+n),old=[F,Q,IN];
 const expectedScope={new_module_count:4,new_endpoint_count:8,new_native_processes:12,old_module_count:3,old_native_processes:0,project_import_closure_count:7};
 const p=JSON.parse(I.proposal_raw),t=JSON.parse(I.transfer_raw),r=JSON.parse(I.reproduction_raw),f=p.payload_files;
 const baseFiles=Object.fromEntries(Object.entries(r.baseline_files).map(([k,v])=>[k,typeof v==="string"?v:v.raw]));
 const json=path=>JSON.parse(f[path]);
 ok("proposal complete joined identity",eq(P(I.proposal_raw),{bytes:4431618,sha256:"a443f79da0fe5eda33370654bfc98fe765511115db3de58dd686309a4f058b91",git_blob:"d77dbc5d3847876920090310466a8839868e959c"}));
 ok("transfer manifest identity",eq(P(I.transfer_raw),{bytes:7517,sha256:"8f7c6f495706ce9147a7f2d464bcb71fe5a1f432b4f510ab54439e915041c5bd",git_blob:"9740453b37afd03b75bc18c1d9b68cab551ca87e"}));
 ok("author reproduction inputs identity",eq(P(I.reproduction_raw),{bytes:3712846,sha256:"b10215785174f02e28539025f4a5b784129bd0bc876b8740440e95bf9994ccc8",git_blob:"5dbf63d3caccc00a809d3cbae42fb775c169e47b"}));
 ok("computed full proposal not claimed created",t.proposal.full_git_blob_created===false);
 ok("proposal no candidate/native/ref/intake",p.candidate===null&&p.root_tree===null&&p.new_workflow_revision_installed===false&&p.native_executions===0&&p.provider_original_acquisitions===0&&p.ref_mutations===0);
 ok("sole activation and original collector ownership",p.activation_owner==="/root"&&p.original_collection_owner==="/root"&&p.independent_review_metadata_outside_payload===true);
 ok("fixed scope",eq(p.scope,expectedScope)&&eq(t.scope,expectedScope));
 ok("exact module order and full2 per target",eq(p.module_order,modules)&&eq(p.endpoint_counts,[2,2,2,2])&&eq(p.old_module_order,old));
 ok("fixed branch and workflow",p.branch==="research/serotine91-mirrored-physical-four-verify-20261224"&&p.workflow_path===".github/workflows/serotine91-mirrored-physical-four.yml"&&p.controller_directory==="research/checkpoints/serotine91-mirrored-physical-four-verification-20261224");
 ok("original carriers remain distinct",eq(p.custody_commits,["0dac45699453510d3bed502a8ce350ac410f83da","52364b279ba8eef70240cef5fd325932b71b4fa3"]));
 ok("payload exact114 membership",Object.keys(f).length===114&&p.payload_file_count===114&&eq(Object.keys(f).sort(),Object.keys(p.payload_pins).sort()));
 for(const path of Object.keys(f).sort()){
  ok("safe payload path "+path,!path.startsWith("/")&&!path.includes("\\")&&!path.split("/").some(x=>x===""||x==="."||x==="..")&&typeof f[path]==="string");
  ok("payload byte/hash/Git "+path,eq(P(f[path]),p.payload_pins[path]));
 }
 const manifest=json("payload_manifest.json");
 ok("manifest exact113 plus itself",Object.keys(manifest.files).length===113&&eq(Object.keys(manifest.files).sort(),Object.keys(f).filter(k=>k!=="payload_manifest.json").sort()));
 for(const [path,pin] of Object.entries(manifest.files))ok("manifest pin "+path,eq(P(f[path]),pin));
 ok("manifest authority/scope",manifest.schema==="p196-physical-four-payload-v1"&&manifest.branch===p.branch&&eq(manifest.scope,expectedScope)&&eq(P(f["payload_manifest.json"]),p.manifest));
 const treeIndex={};
 const treeNode={dirs:{},files:{}};
 for(const path of Object.keys(f).sort()){const seg=path.split("/");let n=treeNode;for(const s of seg.slice(0,-1))n=n.dirs[s]||(n.dirs[s]={dirs:{},files:{}});n.files[seg.at(-1)]=P(f[path]);}
 const trees=(n,path)=>{
   let es=[];for(const [name,c]of Object.entries(n.dirs))es.push({name,mode:"40000",type:"tree",sha:trees(c,path?path+"/"+name:name)});
   for(const [name,x]of Object.entries(n.files))es.push({name,mode:"100644",type:"blob",sha:x.git_blob,size:x.bytes});
   es.sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
   const parts=[];let len=0;for(const e of es){const q=utf8(e.mode+" "+e.name+"\0"),b=new Uint8Array(20);for(let i=0;i<20;i++)b[i]=parseInt(e.sha.slice(i*2,i*2+2),16);parts.push(q,b);len+=q.length+20;}
   const body=new Uint8Array(len);let k=0;for(const b of parts){body.set(b,k);k+=b.length;}
   const h=utf8("tree "+len+"\0"),all=new Uint8Array(h.length+len);all.set(h);all.set(body,h.length);const sha=sha1(all);treeIndex[path]={sha,bytes:len,entries:es};return sha;
 };
 const treeRoot=trees(treeNode,"");
 ok("all38 Git trees root",treeRoot==="33c1b5a502215e4e680da0eaa1887a7c8255d01d"&&Object.keys(treeIndex).length===38);
 for(const [path,tree]of Object.entries(treeIndex))ok("exact Git tree "+(path||"/"),eq(tree,p.payload_tree.trees[path]));
 ok("tree index membership",eq(Object.keys(treeIndex).sort(),Object.keys(p.payload_tree.trees).sort())&&p.payload_tree.root===treeRoot);
 const d=json("CONTROLLER_DELTA.json");
 ok("delta current pin",eq(P(f["CONTROLLER_DELTA.json"]),shape(p.delta)));
 ok("baseline full packet not falsely claimed",d.all548_baseline_bodies_claimed===false&&d.baseline_candidate==="5f4d64d5b56c921a2e21beba0ed86e087d231f70"&&d.preserved_baseline_raw_file_count===14);
 const bm=JSON.parse(r.baseline_manifest_raw);
 ok("Native15 original manifest identity",P(r.baseline_manifest_raw).git_blob==="9c5d1d73ee2217260398b09929ab83e8ebf3c25c");
 ok("Native15 prior independent report identity",P(r.baseline_review_raw).git_blob==="9167710c66f87211aabfb7da8c1e3a879c8076ff");
 ok("Native15 prepared control identity",eq(P(r.baseline_control_raw),{bytes:310754,sha256:"642a68d9b3d20c2406a5a1bfd597053e9aafdf1308ea6f65b5a46e165ccde627",git_blob:"93723032fe34ec90fca8a4c7cb4e0bcdbbb00421"}));
 ok("Native15 baseline14 context/control bodies",Object.keys(r.baseline_files).length===14);
 for(const[path,raw]of Object.entries(baseFiles)){ok("original baseline manifest bound "+path,eq(P(raw),bm.files[path]));ok("retained exact history "+path,f["history/native15/"+path]===raw);}
 const histExtra={"payload_manifest.json":r.baseline_manifest_raw,"PREPARED_CONTROL.json":r.baseline_control_raw,"WORKFLOW.yml":r.baseline_workflow_raw,"INDEPENDENT_CONTROLLER_REVIEW.json":r.baseline_review_raw,"TRANSFER_MANIFEST.json":r.baseline_transfer_manifest_raw};
 for(const[path,raw]of Object.entries(histExtra))ok("retained extra baseline history "+path,f["history/native15/"+path]===raw);
 ok("all19 baseline history paths",Object.keys(f).filter(k=>k.startsWith("history/native15/")).length===19);
 let recipeCount=0;
 for(const[path,rec]of Object.entries(d.recipes)){
  const base=baseFiles[rec.baseline_file];ok("recipe baseline "+path,typeof base==="string"&&eq(P(base),rec.baseline));
  let s=base;
  for(let i=0;i<rec.steps.length;i++){const e=rec.steps[i];ok("forward exact occurrence "+path+" "+i,e.before.length>0&&count(s,e.before)===e.count);s=s.split(e.before).join(e.after);recipeCount++;}
  ok("forward complete code "+path,s===f[path]&&eq(P(s),rec.current));
  for(let i=rec.steps.length-1;i>=0;i--){const e=rec.steps[i];ok("inverse exact occurrence "+path+" "+i,e.after.length>0&&count(s,e.after)===e.count);s=s.split(e.after).join(e.before);}
  ok("whole inverse "+path,s===base&&rec.whole_inverse_exact===true);
 }
 ok("exact73 reversible steps",recipeCount===73);
 const pyFunction=(src,name)=>{const a=src.search(new RegExp("^def "+name+"\\(","m"));if(a<0)throw new Error("Missing Python function "+name);const tail=src.slice(a);const m=tail.slice(1).search(/^(?:def |if __name__)/m);return m<0?tail:tail.slice(0,m+1);};
 ok("exact63 inherited function records",d.unchanged_function_spans.length===63);
 for(const sp of d.unchanged_function_spans){
  const rec=d.recipes[sp.file],a=pyFunction(f[sp.file],sp.function),b=pyFunction(baseFiles[rec.baseline_file],sp.function);
  ok("unchanged function body "+sp.file+"."+sp.function,a===b);
  ok("unchanged function descriptor "+sp.file+"."+sp.function,eq(P(a),shape(sp)));
 }
 ok("whole native helper runtime policy outcomes retained",["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","save_job_outcomes.py"].every(k=>f[k]===baseFiles[k]));
 const nativeStart=f["physical_four_gate.py"].indexOf('            records.append(h.run_stage("compile",');
 const nativeEnd=f["physical_four_gate.py"].indexOf('            axioms = ',nativeStart);
 const nativeBlock=f["physical_four_gate.py"].slice(nativeStart,nativeEnd);
 ok("exact686 native three-call span",eq(P(nativeBlock),d.native_call_block)&&P(nativeBlock).bytes===686);
 ok("exact2118 run_stage helper",eq(P(pyFunction(f["successor_gate.py"],"run_stage").trimEnd()+"\n"),d.run_stage)&&d.run_stage.bytes===2118);
 const sourceSpec=json("SOURCE_AUTHORITIES.json"),input=json("input.json"),oldSpec=json("ACCEPTED_CONTEXTS.json"),projection=json("PREPARATION_PROJECTION.json");
 ok("current input scope and authority pins",eq(input.scope,expectedScope)&&eq(input.accepted_imports.spec,P(f["ACCEPTED_CONTEXTS.json"]))&&eq(input.source_authorities.spec,P(f["SOURCE_AUTHORITIES.json"])));
 ok("source order/full8",eq(sourceSpec.module_order,modules)&&eq(sourceSpec.endpoint_counts,[2,2,2,2])&&sourceSpec.modules.length===4&&input.modules.length===4);
 const stripLean=src=>{let i=0,out="",depth=0;while(i<src.length){if(depth){if(src.startsWith("/-",i)){depth++;i+=2;}else if(src.startsWith("-/",i)){depth--;i+=2;}else{if(src[i]==="\n")out+="\n";i++;}}else if(src.startsWith("/-",i)){depth=1;i+=2;}else if(src.startsWith("--",i)){const j=src.indexOf("\n",i);i=j<0?src.length:j;}else if(src[i]==='"'){out+='""';i++;while(i<src.length){if(src[i]==="\\"){i+=2;continue;}if(src[i++]==='"')break;}}else out+=src[i++];}return out;};
 const imports=s=>[...stripLean(s).matchAll(/^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const safeLean=s=>{const c=stripLean(s);return !/(^|[^\w.'])(sorry|admit|native_decide)(?![\w'])|^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?axiom\s|set_option\s+debug\.|(^|[^\w.'])(run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab|#eval)(?![\w'])|@\[\s*extern/m.test(c);};
 const expectedAudit=row=>row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(x=>"#print axioms "+x+"\n").join("");
 const sourceReceiptModules=[],newSources={},auditBodies={};let allEndpoints=[];
 const packetPins=["5ab057f8410b9c4df9de863b02e02f2b57dff9f2","87482f3f01bcc9e56ad23920962212cdd3a3ac9b","e0f77eca73c5d33cfdebcc4681ab9ff5239d1314","81c78fae3855c40cbd141819b39a0d65237beb1e"];
 const reviewPins=["69a5d6a0b2071c67df070479c8c7472ba8396126","42d2dab1ef2fe2aee806be277840cd3c8e25c431","d647ac5b03394484c174264a42c3f1b4a7bec45d","74d982f73aff915fd981cc79da0a6f58edbc9f98"];
 for(let ix=0;ix<4;ix++){
  const item=sourceSpec.modules[ix],row=input.modules[ix],name=modules[ix],src=f[item.source_file],audit=f[item.audit_file],pr=f[item.packet_file],pkt=JSON.parse(pr),meta=JSON.parse(f[item.metadata_file]),orig=JSON.parse(f[item.metadata_file.replace("ENDPOINTS.json","ORIGINAL_ENDPOINTS.json")]);
  ok("source row complete "+name,item.module===name&&eq(item.canonical_row,row)&&row.original_source_commit===null);
  for(const[key,raw]of [["source",src],["audit",audit],["packet",pr],["metadata",f[item.metadata_file]]])ok("source authority exact "+name+" "+key,eq(P(raw),item[key]));
  ok("known immutable packet "+name,P(pr).git_blob===packetPins[ix]);
  for(const pointer of item.source_packet_body_pointers)ok("literal source packet body "+name+" "+JSON.stringify(pointer),at(pkt,pointer)===src);
  for(const pointer of item.audit_packet_body_pointers)ok("literal audit packet body "+name+" "+JSON.stringify(pointer),at(pkt,pointer)===audit);
  const op=pkt.files["ENDPOINTS.json"];ok("original metadata retained "+name,(typeof op==="string"?op:op.content)===f[item.metadata_file.replace("ENDPOINTS.json","ORIGINAL_ENDPOINTS.json")]);
  for(const key of ["module","imports","endpoints","audit_header","type_examples","audit_layout"]){ok("old full source contract retained "+name+" "+key,eq(meta[key],orig[key]));ok("prepared full source contract "+name+" "+key,eq(row[key],meta[key]));}
  const normalized={module:orig.module,imports:orig.imports,endpoints:orig.endpoints,audit_header:orig.audit_header,type_examples:orig.type_examples,audit_layout:orig.audit_layout,audit_query_order:"examples_then_queries",source:P(src),audit:P(audit),source_packet:P(pr)};
  ok("metadata only declared normalization "+name,eq(meta,normalized));
  ok("literal full2 audit "+name,audit===expectedAudit(row)&&row.endpoints.length===2&&row.type_examples.length===2&&row.audit_layout==="batched"&&row.audit_query_order==="examples_then_queries");
  ok("source and audit row pin "+name,row.source_bytes===P(src).bytes&&row.source_sha256===P(src).sha256&&row.audit_bytes===P(audit).bytes&&row.audit_sha256===P(audit).sha256);
  ok("source lexical guard "+name,safeLean(src)&&eq(imports(src),row.imports));
  ok("audit lexical/import/full2 examples "+name,safeLean(audit)&&eq(imports(audit),[name])&&stripLean(audit).split("\n").filter(l=>l==="example"||l.startsWith("example ")||l.startsWith("example:")).length===2);
  const reviews=[];
  for(const rv of item.reviews){
   const raw=f[rv.file],j=JSON.parse(raw);ok("exact historical source review "+name,eq(P(raw),rv.pin)&&rv.pin.git_blob===reviewPins[ix]);
   ok("historical source review verdict "+name,at(j,rv.status_pointer)===rv.expected_status);
   for(const[k,v]of Object.entries(rv.identity_fields))ok("review identity "+name+" "+k,eq(j[k],v));
   const cs=at(j,rv.checks_pointer),fs=at(j,rv.findings_pointer),fmt=rv.checks_format;
   ok("historical complete checks and findings "+name,cs.length===rv.declared_check_count&&fs.length===rv.declared_finding_count&&cs.every(x=>fmt.kind==="passing_check_name_strings"?typeof x==="string"&&x.length>0:x[fmt.field]===fmt.value));
   ok("review current source and full audit binding "+name,rv.source_pin_pointers.length>0&&rv.audit_pin_pointers.length>0&&rv.source_pin_pointers.every(q=>at(j,q)===P(src).sha256)&&rv.audit_pin_pointers.every(q=>at(j,q)===P(audit).sha256));
   reviews.push(rv.pin.git_blob);
  }
  const o=row.source_origin;
  ok("source origins authority map "+name,eq(o,input.source_origins[name])&&o.packet_blob===P(pr).git_blob&&o.packet_bytes===P(pr).bytes&&o.packet_sha256===P(pr).sha256&&o.source_blob===P(src).git_blob&&o.audit_blob===P(audit).git_blob&&eq(o.review_blobs,reviews)&&o.review_blob===reviews.at(-1));
  sourceReceiptModules.push({module:name,source:P(src),audit:P(audit),packet:P(pr),review_blobs:reviews,full_endpoint_count:2});
  newSources[name]=src;auditBodies[name]=audit;allEndpoints.push(...row.endpoints);
 }
 ok("all8 distinct full endpoint names",allEndpoints.length===8&&new Set(allEndpoints).size===8);


 const evidence=oldSpec.evidence,origin=json(oldSpec.foundation_origin_file);
 ok("exact old3 scope",oldSpec.semantic_count===3&&eq(oldSpec.semantic_order,old)&&eq(Object.keys(oldSpec.dependencies).sort(),old.slice().sort())&&eq(Object.keys(oldSpec.materials).sort(),old.slice().sort())&&oldSpec.old_native_processes===0&&eq(oldSpec.validation_only_source_modules,[]));
 ok("same old dependencies/runtime in current input",eq(input.dependencies,oldSpec.dependencies)&&eq(input.runtime,oldSpec.runtime)&&input.toolchain===oldSpec.toolchain&&input.checker_commit===oldSpec.checker_commit);
 ok("original44 text records preserved",Object.keys(r.original_text).length===44);
 for(const[path,value]of Object.entries(r.original_text)){
  const raw=typeof value==="string"?value:value.raw;
  ok("exact original text reproduction "+path,f[path]===raw);
 }
 for(const[path,pin]of Object.entries(evidence))ok("accepted original evidence hash "+path,eq(P(f[path]),shape(pin)));
 ok("exact48 retained evidence files",Object.keys(evidence).length===48&&Object.keys(f).filter(k=>k.startsWith("accepted-evidence/")).length===48);
 ok("existing Foundation immutable origin",origin.schema==="p196-exact-accepted-foundation-git-origin-v1"&&origin.carrier==="17b2cf7b36f12dc5536cda75ca7510ac842755c3"&&eq(origin.accepted_identity,oldSpec.dependencies[F])&&eq(origin.material,oldSpec.materials[F].material));
 ok("Foundation source literal/identity",f["accepted-source-reference/"+F.replaceAll(".","/")+".lean.txt"]===r.foundation_source_raw&&eq(P(r.foundation_source_raw),shape(origin.material[".lean"])));
 ok("two original contexts exact order",eq(oldSpec.groups.map(g=>g.id),["qnine","inlet"]));
 const originalSummaries=[];
 const compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean",checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker";
 const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200};
 const parseAxioms=(s,names)=>{
  const re=/'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs,all=[...s.matchAll(re)];
  const result={};for(const m of all){if(result[m[1]]!==undefined)throw new Error("Duplicate axiom output "+m[1]);result[m[1]]=(m[2]||"").split(",").map(x=>x.trim()).filter(Boolean);}
  return {result,valid:all.length===names.length&&eq(Object.keys(result).sort(),names.slice().sort())&&Object.values(result).every(a=>a.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)))&&s.replace(re,"").trim()===""};
 };
 const asciiJ=o=>J(o).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 for(const g of oldSpec.groups){
  const name=g.module,label=g.id,control=json(g.control_file),root=json(g.root_result_file),result=json(g.result_file),runtime=json(g.runtime_receipt_file),approval=json(g.root_approval_file),entry=approval.record||approval.entry,row=control.modules[0],n=label==="qnine"?3:2;
  ok(label+" exact original module/order/count",name===(label==="qnine"?Q:IN)&&control.modules.length===1&&eq(g.original_module_order,[name])&&eq(g.original_endpoint_counts,[n])&&row.module===name&&row.endpoints.length===n&&row.type_examples.length===n&&eq(row.imports,[F]));
  ok(label+" original control schema/current old1",control.schema===g.original_control_schema&&eq(control.dependencies,g.original_dependencies)&&eq(control.dependencies,{[F]:oldSpec.dependencies[F]})&&g.original_old_count===1&&control.dependency_compilations===0&&control.dependency_replays===0);
  ok(label+" accepted runtime context exact",control.toolchain===oldSpec.toolchain&&control.checker_commit===oldSpec.checker_commit&&eq(control.runtime,oldSpec.runtime));
  for(const[suffix,mat]of Object.entries(origin.material))ok(label+" original Foundation "+suffix,eq(control.files["work/"+F.replaceAll(".","/")+suffix],bshape(mat)));
  ok(label+" original root result identity/status",root.status===g.original_root_status&&root.source_commit===g.original_candidate&&String(root.workflow_run)===String(g.original_run)&&root.native_processes===3&&root.dependency_compilations===0&&root.dependency_replays===0&&root.accepted_modules.length===1&&eq(root.endpoints,row.endpoints));
  const agg=root.accepted_modules[0],without=Object.fromEntries(Object.entries(agg).filter(([k])=>!["result_path","result_sha256"].includes(k)));
  ok(label+" original aggregate embedded result exact",eq(without,result)&&agg.result_path==="modules/00-"+name.split(".").at(-1)+"/result.json"&&agg.result_sha256===P(f[g.result_file]).sha256);
  ok(label+" original strict three-stage accepted result",result.status==="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"&&result.module===name&&result.source_commit===g.original_candidate&&String(result.workflow_run)===String(g.original_run)&&result.original_source_commit===row.original_source_commit&&result.native_processes===3&&result.dependency_compilations===0&&result.dependency_replays===0);
  ok(label+" original complete source/object/full type pins",result.source_sha256===row.source_sha256&&row.source_sha256===g.source.sha256&&result.audit_sha256===row.audit_sha256&&row.audit_sha256===g.audit.sha256&&result.object_sha256===g.object.sha256&&result.object_bytes===g.object.bytes&&eq(result.endpoints,row.endpoints)&&eq(result.explicit_type_examples,row.type_examples)&&result.full_type_examples===n);
  ok(label+" original literal source/audit",eq(P(f[g.source_file]),g.source)&&eq(P(f[g.audit_file]),g.audit)&&f[g.audit_file]===expectedAudit(row)&&P(f[g.source_file]).bytes===row.source_bytes&&P(f[g.audit_file]).bytes===row.audit_bytes);
  ok(label+" copied actual source matches accepted reference",f[g.source_file]===f["accepted-source-reference/"+name.replaceAll(".","/")+".lean.txt"]);
  ok(label+" exact original per-module control",eq(json(g.module_control_file),row));
  ok(label+" prepared control and driver digest",result.control_sha256===P(f[g.control_file]).sha256&&result.driver_sha256===g.driver_sha256&&control.files[g.driver_filename].sha256===g.driver_sha256);
  ok(label+" no preceding new modules or old native in original reuse",eq(json(g.reuse_file),{original_dependencies:control.dependencies,accepted_prior_targets:[],dependency_compilations:0,dependency_replays:0}));
  ok(label+" records contain compile replay audit exactly",eq(result.records.map(x=>x.stage),["compile","replay","audit"])&&result.records.length===3&&g.stages.length===3);
  for(let j=0;j<3;j++){
   const item=g.stages[j],record=json(item.receipt_file),stage=["compile","replay","audit"][j];
   const sourcePath=g.original_work+"/"+name.replaceAll(".","/")+".lean",objectPath=sourcePath.slice(0,-5)+".olean",auditPath="/home/runner/work/_temp/"+g.original_module_folder+"/ImportedAudit.lean";
   const cmd=stage==="compile"?[compiler,"-DwarningAsError=true","-j1","-o",objectPath,sourcePath]:stage==="replay"?[checker,"-v",name]:[compiler,"-DwarningAsError=true","-j1",auditPath];
   ok(label+" "+stage+" original exact receipt and command",item.stage===stage&&eq(record,result.records[j])&&eq(record.command,cmd));
   ok(label+" "+stage+" PASS actual same source/object/audit",record.status==="PASS"&&record.exit_code===0&&record.source_sha256===row.source_sha256&&record.object_sha256===g.object.sha256&&record.object_bytes===g.object.bytes&&record.audit_source_sha256===row.audit_sha256);
   ok(label+" "+stage+" fixed limits/context/log/reuse",eq(record.limits,limits)&&record.LEAN_NUM_THREADS==="1"&&record.cwd===g.original_work&&record.LEAN_PATH===g.original_work&&typeof record.seconds==="number"&&Number.isFinite(record.seconds)&&record.seconds>=0&&record.log_sha256===P(f[item.log_file]).sha256&&record.dependency_reuse_sha256===P(f[g.reuse_file]).sha256);
   if(stage!=="compile")ok(label+" "+stage+" same original input object",record.input_object_sha256===g.object.sha256);
   if(stage==="audit"){const ax=parseAxioms(f[item.log_file],row.endpoints);ok(label+" exact full axiom output",ax.valid&&eq(ax.result,result.axioms));}
  }
  ok(label+" original runtime no-native full accepted archive",runtime.status==="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"&&runtime.artifact_id===17786433755&&runtime.records_verified===5145&&runtime.regular_files_verified===4672&&runtime.native_processes_launched===0&&runtime.runtime_builds===0&&runtime.p196_compilations===0&&runtime.p196_replays===0&&runtime.proof_acceptance_credit===0&&runtime.manifest_sha256===oldSpec.runtime.manifest_sha256&&runtime.export_receipt_sha256===oldSpec.runtime.export_receipt_sha256);
  ok(label+" runtime catalogue failure retained",runtime.source_workflow_catalogue_failure_preserved===true&&runtime.source_workflow_outcomes.outcomes.CATALOG_OUTCOME==="failure"&&runtime.source_workflow_outcomes.outcomes.TOOLCHAIN_OUTCOME==="success"&&runtime.source_workflow_outcomes.outcomes.CHECKER_OUTCOME==="success"&&runtime.source_workflow_outcomes.p196_compilations===0&&runtime.source_workflow_outcomes.p196_replays===0);
  if(label==="qnine"){
   const ledger=json(g.original_ledger_file),pub=json(g.publication_manifest_file);
   ok("QNine genuine Root13 approval",approval.status==="EXACT_EXISTING_ACCEPTANCE_EXTRACT_NO_REVERIFICATION"&&entry.status==="ACCEPTED_INDEPENDENT_FULL16_ROOT13_BINDINGS_PASS"&&Object.keys(entry.root_checks).length===13&&Object.values(entry.root_checks).every(x=>x===true)&&entry.carrier===g.original_carrier);
   ok("QNine independent full16 original ledger",entry.ledger.sha256===P(f[g.original_ledger_file]).sha256&&ledger.status==="PASS_FULL16_ORIGINAL_SOURCE_OBJECT_RECEIPTS_FULL_TYPES"&&ledger.original_candidate===g.original_candidate&&ledger.original_object_git_blob===g.object.git_blob&&ledger.reviewer_native_executions===0);
   ok("QNine full3 accepted publication",pub.status==="ONE_MODULE_THREE_ENDPOINTS_PASS"&&pub.gate_status===pub.status&&eq(pub.validation_errors,[])&&pub.accepted_modules.length===1&&pub.accepted_modules[0].module===name&&eq(pub.accepted_endpoints,row.endpoints));
   ok("QNine original trace not invented",g.trace_status==="NO_TRACE_IN_ORIGINAL_CONTROL_OR_APPROVED_IDENTITY"&&!("trace_sha256" in oldSpec.dependencies[name])&&!(".trace" in oldSpec.materials[name].material));
  }else{
   ok("Inlet genuine Root78 approval",approval.owned_groups_before===153&&approval.owned_groups_after===154&&entry.status==="ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT"&&approval.root_binding.checks_passed===78&&approval.root_binding.checks.length===78&&approval.root_binding.checks.every(x=>typeof x==="string"&&x.length>0)&&entry.accepted_import.result.sha256===P(f[g.result_file]).sha256);
   ok("Inlet exact original custody and explicit trace absence",entry.complete_custody_blob===g.complete_custody.git_blob&&g.complete_custody.git_blob==="76fcc0377875fda937144b1a2abea12960de920b"&&g.trace_status==="EXPLICIT_ABSENT_IN_76fcc037"&&!(".trace" in oldSpec.materials[name].material));
   const copy=json(g.foundation_copy_file);
   ok("Inlet original Foundation copy had no old native",copy.dependency_compilations===0&&copy.dependency_replays===0);
   ok("Inlet prepared/run controls equal JSON",eq(json(g.run_control_file),control));
   ok("Inlet control encoding distinction preserved",f[g.control_file]!==f[g.run_control_file]&&f[g.control_file]===J(control)&&f[g.run_control_file]===asciiJ(control));
   ok("Inlet result uses prepared control raw hash",result.control_sha256===P(f[g.control_file]).sha256&&result.control_sha256!==P(f[g.run_control_file]).sha256);
   const outcomes=json("accepted-evidence/inlet/r91-mirrored-inlet-job-outcomes.json");
   ok("Inlet actual original source run identity",outcomes.source_commit===g.original_candidate&&String(outcomes.workflow_run)===String(g.original_run)&&outcomes.canonical_acceptance_claimed===false);
  }
  ok(label+" complete Root acceptance source/object/full types",entry.source_sha256===row.source_sha256&&entry.audit_sha256===row.audit_sha256&&entry.object_sha256===g.object.sha256&&entry.object_bytes===g.object.bytes&&eq(entry.records,result.records)&&eq(entry.axioms,result.axioms)&&eq(entry.endpoints,row.endpoints)&&eq(entry.full_types,row.type_examples)&&String(entry.run)===String(g.original_run));
  ok(label+" staged original object authority",eq(shape(oldSpec.materials[name].material[".lean"]),g.source)&&eq(shape(oldSpec.materials[name].material[".olean"]),g.object));
  originalSummaries.push({id:label,module:name,original_module_count:1,original_endpoint_count:n,original_dependency_count:1,original_accepted_count:1,original_native_processes:3,current_old_native_processes:0});
 }
 const oldSources={},copied=[];
 for(const name of old){
  const mat=oldSpec.materials[name],src=f["accepted-source-reference/"+name.replaceAll(".","/")+".lean.txt"];
  oldSources[name]=src;
  ok("approved material identity "+name,mat.module===name&&eq(mat.identity,oldSpec.dependencies[name])&&eq(P(src),shape(mat.material[".lean"])));
  ok("old actual source closure import "+name,eq(imports(src),name===F?["Std"]:[F]));
  for(const[suffix,key]of [[".lean","source_sha256"],[".olean","object_sha256"],[".trace","trace_sha256"]]){
   const pin=mat.material[suffix];if(!pin){ok("only approved absent trace "+name,suffix===".trace"&&!(key in mat.identity));continue;}
   ok("bounded immutable material "+name+suffix,/^[a-f0-9]{40}$/.test(pin.git_blob)&&/^[a-f0-9]{64}$/.test(pin.sha256)&&Number.isInteger(pin.bytes)&&pin.bytes>0&&pin.bytes<=32*1024*1024&&pin.sha256===mat.identity[key]);
   copied.push({module:name,suffix,...shape(pin)});
  }
 }
 ok("seven copied original members three sources three objects one trace",copied.length===7&&copied.filter(x=>x.suffix===".trace").length===1&&copied.find(x=>x.suffix===".trace").module===F);
 let available=new Set(old);for(const row of input.modules){ok("topological current imports "+row.module,row.imports.filter(x=>x.startsWith("P196.")).every(x=>available.has(x)));available.add(row.module);}
 const allSources={...oldSources,...newSources},todo=modules.slice(),closure=new Set();
 while(todo.length){const n=todo.pop();if(closure.has(n))continue;ok("reachable source present "+n,typeof allSources[n]==="string");closure.add(n);todo.push(...imports(allSources[n]).filter(x=>x.startsWith("P196.")));}
 ok("minimal reachable seven-module closure",eq([...closure].sort(),old.concat(modules).sort()));
 const sourceReceipt={schema:"p196-r91-four-current-source-review-bindings-v1",status:"ALL_4_CURRENT_SOURCES_8_FULL_AUDITS_AND_4_REVIEW_RECORDS_VALIDATED_NO_NATIVE",module_count:4,full_endpoint_count:8,independent_review_record_count:4,modules:sourceReceiptModules,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
 const contextReceipt={schema:"p196-r91-exact-3-accepted-original-contexts-v1",status:"EXACT_ROOT_ACCEPTED_ORIGINAL_CONTEXTS_VALIDATED_NO_NATIVE",semantic_old_modules:old,semantic_old_count:3,original_context_groups:originalSummaries,validation_only_source_modules:[],dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0,native_processes:0};
 const copyReceipt={schema:"p196-r91-3-accepted-import-copy-receipt-v1",status:"EXACT_3_ROOT_ACCEPTED_GIT_IMPORTS_COPIED_NO_NATIVE",contexts:contextReceipt,files:copied,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0,native_processes:0};
 ok("independent source receipt projection",eq(sourceReceipt,projection.source_review_receipt));
 ok("independent context receipt projection",eq(contextReceipt,projection.accepted_context_receipt));
 ok("independent copy receipt descriptor projection",eq(copyReceipt,projection.copy_receipt_projection));
 ok("author copy projection is not physical binary readback",projection.copy_byte_validation_deferred_to_hosted_preparer===true&&projection.author_binary_fetches===0&&projection.author_python_executions===0&&projection.author_native_executions===0&&projection.provider_original_acquisitions===0);


 const staged={};
 const add=(path,raw)=>{ok("unique prepared path "+path,!(path in staged));staged[path]=bshape(P(raw));};
 for(const path of ["physical_four_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","accepted_context_binding.py","source_authority_binding.py"])add(path,f[path]);
 for(const name of old)for(const[suffix,mat]of Object.entries(oldSpec.materials[name].material)){
  const path="work/"+name.replaceAll(".","/")+suffix;ok("unique old prepared material "+path,!(path in staged));staged[path]=bshape(mat);
 }
 for(const row of input.modules){add("work/"+row.module.replaceAll(".","/")+".lean",newSources[row.module]);add(row.audit_path,auditBodies[row.module]);}
 const required=new Set(["SOURCE_AUTHORITIES.json"]);
 for(const item of sourceSpec.modules){for(const key of ["packet_file","source_file","audit_file","metadata_file"])required.add(item[key]);for(const rv of item.reviews)required.add(rv.file);}
 for(const path of [...required].sort())if(!path.startsWith("sources/")&&!path.startsWith("audits/"))add("provenance/"+path,f[path]);
 for(const path of Object.keys(evidence).sort())add("provenance/"+path,f[path]);
 for(const path of ["input.json","ACCEPTED_CONTEXTS.json"])add("provenance/"+path,f[path]);
 add("provenance/ACCEPTED_CONTEXT_VALIDATION.json",J(contextReceipt));
 add("provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json",J(copyReceipt));
 add("provenance/SOURCE_VALIDATION.json",J(sourceReceipt));
 const preparedFiles=Object.fromEntries(Object.entries(staged).sort(([a],[b])=>a<b?-1:a>b?1:0));
 const prepared={schema:"p196-r91-physical-four-control-v1",status:input.status,modules:input.modules,dependencies:input.dependencies,accepted_imports:input.accepted_imports,source_authorities:input.source_authorities,toolchain:input.toolchain,checker_commit:input.checker_commit,runtime:input.runtime,source_origins:input.source_origins,dependency_compilations:0,dependency_replays:0,files:preparedFiles};
 const preparedRaw=J(prepared),preparedPin=P(preparedRaw);
 ok("prepared87 entries exclude self-control",Object.keys(preparedFiles).length===87&&!Object.hasOwn(preparedFiles,"control.json")&&projection.prepared_file_count===87);
 ok("entire independent prepared control reconstruction",preparedRaw===f["PREPARED_CONTROL.json"]&&eq(preparedPin,p.prepared_control)&&eq(preparedPin,manifest.prepared_control)&&eq(preparedPin,projection.prepared_control));
 for(const[path,pin]of Object.entries(json("PREPARED_CONTROL.json").files))ok("individual prepared file projection "+path,eq(staged[path],pin));
 ok("same file-map no extra native objects",Object.keys(staged).filter(k=>k.endsWith(".olean")).length===3&&Object.keys(staged).filter(k=>k.endsWith(".trace")).length===1&&modules.every(n=>!Object.hasOwn(staged,"work/"+n.replaceAll(".","/")+".olean")));
 ok("manifest source/accepted authority exact",eq(manifest.source_authority,P(f["SOURCE_AUTHORITIES.json"]))&&eq(manifest.accepted_context_authority,P(f["ACCEPTED_CONTEXTS.json"])));
 const tmpl=f["workflow.template.yml"],wf=p.workflow.content;
 ok("workflow two fixed token counts",count(tmpl,"__PAYLOAD_MANIFEST_SHA256__")===1&&count(tmpl,"__PREPARED_CONTROL_SHA256__")===3);
 ok("entire rendered workflow",wf===tmpl.replace("__PAYLOAD_MANIFEST_SHA256__",P(f["payload_manifest.json"]).sha256).split("__PREPARED_CONTROL_SHA256__").join(preparedPin.sha256)&&eq(P(wf),shape(p.workflow))&&P(wf).bytes===5043);
 ok("fixed workflow manifests",count(wf,P(f["payload_manifest.json"]).sha256)===1&&count(wf,preparedPin.sha256)===3);
 const requireText=(file,label,tokens)=>ok(label,tokens.every(x=>f[file].includes(x)));
 const forbidText=(file,label,tokens)=>ok(label,tokens.every(x=>!f[file].includes(x)));
 requireText("prepare_physical_four.py","preparer strict immutable payload and branch",[
 "os.environ.get('GITHUB_ACTIONS')=='true'","os.environ.get('GITHUB_REF_NAME')==BRANCH","os.environ.get('GITHUB_REPOSITORY')==REPOSITORY",
 "set(manifest['files'])|{'payload_manifest.json'}","pin(manifest_raw)['sha256']==args.expected_manifest","'Unsafe relative path'","'Symlink rejected'","with path.open('xb')",
 "engine.NATIVE_PROCESSES==0","source_adapter.validate_sources(","old_adapter.validate_contexts(","old_adapter.make_copy_receipt(","pin(raw)['sha256']==args.expected_control"]);
 requireText("prepare_physical_four.py","preparer fetch restricted to exact bounded Git objects",[
 "raise ValueError('Unexpected Git-blob redirect')","0<=descriptor['bytes']<=32*1024*1024","https://api.github.com/repos/","/git/blobs/","response.read(limit+1)","timeout=120",
 "blob['sha']==git and blob['encoding']=='base64' and blob['size']==descriptor['bytes']","base64.b64decode(''.join(blob['content'].split()),validate=True)","pin(raw)=={k:descriptor[k] for k in ('bytes','sha256','git_blob')}"]);
 forbidText("prepare_physical_four.py","preparer no native/ref/provider-original acquisition",["subprocess","os.system(","Popen(","actions/jobs/","actions/runs/","actions/artifacts/","git/refs","/pulls"]);
 requireText("physical_four_gate.py","driver immutable complete prepared control",[
 'digest(packet / "control.json") != args.expected_control','actual != set(control["files"]) | {"control.json"}','f.is_symlink() or not f.resolve().is_relative_to(packet)',
 'digest(__file__) != control["files"]["physical_four_gate.py"]["sha256"]','len(control["dependencies"]) == 3','len(endpoints) == len(set(endpoints)) == 8','row["original_source_commit"] is None','len(closure) == 7']);
 requireText("physical_four_gate.py","driver current source and accepted copy adapters revalidate",[
 "old_adapter.validate_contexts(","old_adapter.make_copy_receipt(","source_adapter.validate_sources(",
 'json.loads((packet / "provenance/ACCEPTED_CONTEXT_VALIDATION.json").read_bytes()) == original_context',
 'json.loads((packet / "provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json").read_bytes()) == copied',
 'json.loads((packet / "provenance/SOURCE_VALIDATION.json").read_bytes()) == reviewed']);
 requireText("physical_four_gate.py","driver no old native and closure/order guards",[
 'control["dependency_compilations"] == control["dependency_replays"] == 0','h.NATIVE_PROCESSES == 0','project_imports <= available',
 'not (packet / rel).with_suffix(".olean").exists()','h.require(not obj.exists(), "New target object must be absent")',
 'h.require(h.NATIVE_PROCESSES == 12','h.require(result["native_processes"] == 3']);
 requireText("physical_four_gate.py","driver preserves completed prefixes and failures",[
 '"accepted_prior_targets": [','for item in accepted','"result_sha256": item["result_sha256"]','h.save(output / "progress.json"',
 '"status": "FAILED", "module": current, "error": repr(error), "completed_records": records','"accepted_modules": accepted, "native_processes": h.NATIVE_PROCESSES','"Only separately completed module results retain acceptance"']);
 requireText("physical_four_gate.py","driver strict compile same-object replay and full audit",[
 '[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)]','[checker, "-v", current]',
 '[compiler, "-DwarningAsError=true", "-j1", str(audit)]','h.parse_axioms((module_output / "evidence/audit.log").read_text(), row["endpoints"])',
 'h.require(digest(obj) == object_hash','h.check_snapshots(snapshots)','h.validate_runtime(args, control)','LEAN_NUM_THREADS="1"','os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})']);
 requireText("successor_gate.py","native caps and proof audit policy unchanged",[
 "MEMORY = 8 * 1024**3","SECONDS = 1200","ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}",
 "process.wait(timeout=SECONDS)","preexec_fn=limits, start_new_session=True","os.killpg(process.pid, signal.SIGKILL)",
 "record.get('input_object_sha256') == record.get('object_sha256')","check_snapshots(snapshots)","save(args.output / 'evidence' / (stage + '.json'), record)",
 "len(found) == len(expected) == len(parsed) and set(parsed) == set(expected)","not AXIOMS.sub('', text).strip()"]);
 requireText("lean_source.py","protected source policy includes custom elaboration restrictions",["native_decide","run_elab","addAndCompile","implemented_by","modifyEnv","builtin_initialize","elab_rules","elab","@\\[\\s*extern"]);
 const adapter=f["accepted_context_binding.py"];
 requireText("accepted_context_binding.py","new adapter verifies complete original receipts and actual copied bytes",[
 'set(raw_by_path) == set(spec["evidence"])','pin(raw(path)) == shape(descriptor)','set(source_by_module) == set(order)',
 'read_json(group["run_control_file"]) == control','result["control_sha256"] == digest(raw(group["control_file"]))',
 'record == result["records"][number]','record["command"] == command','record["log_sha256"] == digest(raw(item["log_file"]))',
 'record["input_object_sha256"] == group["object"]["sha256"]','parse_axioms(raw(item["log_file"]).decode("utf-8"), row["endpoints"])',
 'raw(group["audit_file"]).decode("utf-8") == expected_audit(row)','entry["full_types"] == row["type_examples"]',
 'len(entry["root_checks"]) == 13','binding["checks_passed"] == 78','len(binding["checks"]) == 78',
 'NO_TRACE_IN_ORIGINAL_CONTROL_OR_APPROVED_IDENTITY','EXPLICIT_ABSENT_IN_76fcc037',
 'set(materials[name]) == set(expected)','actual == shape(expected[suffix])','len(copied) == 7']);
 forbidText("accepted_context_binding.py","new adapter is data-only",["subprocess","urllib","requests","Popen","os.system","eval(","exec(","importlib"]);
 requireText("source_authority_binding.py","full eight source/audit/review contracts bound",[
 'item["canonical_row"] == row','pin(raw) == item[key]','source_packet_body_pointers','audit_packet_body_pointers',
 'audit.decode("utf-8") == expected_audit(row)','current_source_bound and current_audit_bound',
 'review_spec["declared_check_count"]','review_spec["declared_finding_count"]',
 'len(endpoints) == len(set(endpoints)) == 8','len(distinct_reviews) == 4','engine.NATIVE_PROCESSES == 0']);
 const workflowTokens=[
 'permissions:\n  contents: read\n  actions: read','defaults:\n  run:\n    shell: bash','timeout-minutes: 210','cancel-in-progress: false',
 'actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683','persist-credentials: false',
 'actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02','--prepare-only',
 'actions/artifacts/17786433755/zip','--retry 3 --retry-all-errors','if-no-files-found: warn','retention-days: 30'];
 ok("workflow fixed read-only preparation/runtime/native/evidence route",workflowTokens.every(x=>wf.includes(x)));
 ok("workflow isolated exact branch/path",wf.includes("branches: ["+p.branch+"]")&&wf.includes("'"+p.controller_directory+"/**'")&&wf.includes("'"+p.workflow_path+"'")&&!wf.includes("workflow_dispatch")&&!wf.includes("pull_request")&&!wf.includes("contents: write"));
 ok("workflow no old proof/imported controller invocation",!wf.includes("whole_parent_fifteen_gate.py")&&!wf.includes("qnine_carry_local_control_gate.py")&&!wf.includes("mirrored_inlet_core_gate.py")&&!wf.includes("lake build"));
 ok("workflow failure evidence steps unconditional",count(wf,"if: always()")===3&&wf.includes("export_console_evidence.py --runner-temp")&&wf.includes("PREPARE_OUTCOME:")&&wf.includes("RUNTIME_OUTCOME:")&&wf.includes("NATIVE_OUTCOME:"));
 const exp=f["export_console_evidence.py"],allow=[...exp.matchAll(/^    \("([^"]+)", (\d+)\),$/gm)].map(m=>[m[1],Number(m[2])]);
 const prefix="r91-mirrored-physical-four";
 const expectedAllow=[
 [prefix+"-prepare/preparation.json",131072],[prefix+"-prepare/packet/control.json",2097152],
 [prefix+"-prepare/packet/provenance/input.json",2097152],[prefix+"-prepare/packet/provenance/ACCEPTED_CONTEXT_VALIDATION.json",262144],
 [prefix+"-prepare/packet/provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json",262144],[prefix+"-prepare/packet/provenance/SOURCE_VALIDATION.json",262144],
 [prefix+"-preflight/control.json",2097152],[prefix+"-preflight/result.json",131072],[prefix+"-runtime-receipt.json",262144],
 [prefix+"-run/control.json",2097152],[prefix+"-run/result.json",4194304],[prefix+"-run/progress.json",4194304]];
 for(let i=0;i<4;i++){
  const n=shorts[i],src=modules[i].replaceAll(".","/"),mp=prefix+"-run/modules/"+String(i).padStart(2,"0")+"-"+n;
  expectedAllow.push([prefix+"-prepare/packet/work/"+src+".lean",131072],[prefix+"-prepare/packet/audits/"+n+".lean.txt",131072],[prefix+"-run/work/"+src+".lean",131072],[mp+"/ImportedAudit.lean",131072],[mp+"/result.json",524288],[mp+"/evidence/control.json",262144],[mp+"/evidence/dependency-reuse.json",262144]);
  for(const stage of ["compile","replay","audit"])expectedAllow.push([mp+"/evidence/"+stage+".json",262144],[mp+"/evidence/"+stage+".log",1048576]);
 }
 for(const suffix of ["prepare.log","preflight.log","runtime.log","gate.log"])expectedAllow.push([prefix+"-"+suffix,1048576]);
 expectedAllow.push([prefix+"-job-outcomes.json",65536]);
 for(const name of modules)expectedAllow.push([prefix+"-run/work/"+name.replaceAll(".","/")+".olean",16777216],[prefix+"-run/work/"+name.replaceAll(".","/")+".trace",1048576]);
 ok("all77 literal evidence entries exact",eq(allow,expectedAllow)&&allow.length===77&&new Set(allow.map(x=>x[0])).size===77);
 ok("only four new native objects exported",allow.filter(x=>x[0].endsWith(".olean")).length===4&&old.every(n=>!allow.some(x=>x[0].includes(n.replaceAll(".","/")))));
 requireText("export_console_evidence.py","bounded data-only exporter preserves absence and omission",[
 "CHUNK_BYTES = 32768","MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024","MAX_CONSOLE_BYTES = 36 * 1024 * 1024","FOOTER_RESERVE_BYTES = 262144",
 'os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK','"ABSENT"','"FILE_LIMIT"','"TOTAL_RAW_LIMIT"','"CONSOLE_LIMIT"',
 '"complete_original_archive_remains_authoritative": True','"omitted_or_absent_files_are_not_claimed_as_exported": True','"network_calls": 0','"file_writes": 0']);
 ok("source inventory fixed Native15 preserved",f["PHYSICAL_SOURCE_INVENTORY.json"]===r.inventory_raw&&P(r.inventory_raw).git_blob==="752f483df48bc09c813c69f7376ca1e544f116bc"&&json("PHYSICAL_SOURCE_INVENTORY.json").fixed_native15_unchanged===true);
 for(const rd of I.direct_readbacks||[])ok("separate immutable authority readback "+rd.path,rd.full_raw_exact===true&&eq(shape(rd),P(f[rd.path])));
 ok("seven direct immutable authority readbacks recorded",(I.direct_readbacks||[]).length===7);
 const priorHold=I.held_baseline_comparison;
 ok("independent retained Native15 cache baseline14 equality",priorHold&&priorHold.baseline_manifest_blob==="9c5d1d73ee2217260398b09929ab83e8ebf3c25c"&&priorHold.comparisons.length===14&&priorHold.comparisons.every(x=>x.exact===true&&eq(x.pin,P(baseFiles[x.path]))));
 return {status:"PASS_INDEPENDENT_PHYSICAL4_CONTROLLER_STATIC_REVIEW",checks,check_count:checks.length,
  proposal:P(I.proposal_raw),transfer:P(I.transfer_raw),reproduction_inputs:P(I.reproduction_raw),
  scope:expectedScope,payload_file_count:114,payload_tree:treeRoot,tree_count:Object.keys(treeIndex).length,
  reversible_recipe_count:recipeCount,unchanged_function_span_count:63,
  prepared_control:preparedPin,prepared_member_count_without_control:87,prepared_member_count_with_control:88,
  manifest:P(f["payload_manifest.json"]),workflow:P(wf),source_bindings:sourceReceiptModules,
  original_context_summaries:originalSummaries,old_materials:copied,exported_allowlist_count:77,
  source_receipt:sourceReceipt,context_receipt:contextReceipt,copy_receipt_descriptor_projection:copyReceipt,
  native_executions:0,old_native_executions:0,Python_or_AST_executions:0,provider_original_acquisitions:0,ref_mutations:0,
  physical_old_binary_readbacks_claimed:false,hosted_preparation_and_native_pending:true};
}
