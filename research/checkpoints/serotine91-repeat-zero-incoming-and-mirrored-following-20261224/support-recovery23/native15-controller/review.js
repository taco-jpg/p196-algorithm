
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


function independentNative15Review(proposalRaw, transferRaw, H) {
"use strict";
const checks=[],observations=[],cache=H.memo||new Map();
function C(name,ok,evidence){if(ok!==true)throw new Error("INDEPENDENT REVIEW: "+name+(evidence?" "+JSON.stringify(evidence):""));checks.push({name,pass:true,...(evidence===undefined?{}:{evidence})});}
const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
const eq=(a,b)=>canon(a)===canon(b),j=x=>JSON.stringify(x,null,2)+"\n";
const shape=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
function pin(s){if(cache.has(s))return cache.get(s);const b=H.utf8(s),p={bytes:b.length,sha256:H.sha256(b),git_blob:H.gitBlob(b)};cache.set(s,p);return p;}
function at(x,path){for(const k of path){if(x===null||x===undefined||!(k in Object(x)))throw Error("Missing supplied JSON pointer "+path.join("/"));x=x[k];}return x;}
const ptr=(raw,path)=>at(JSON.parse(raw),path);
const safe=p=>typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&p.split("/").every(s=>s&&s!=="."&&s!=="..");
const transfer=JSON.parse(transferRaw),p=JSON.parse(proposalRaw),f=Object.fromEntries(Object.entries(p.files).map(([k,v])=>[k,v.content])),read=path=>JSON.parse(f[path]);
const FIXED={bytes:19735558,sha256:"b0d0fff4ccba9bba8252848fa9b0efe3e7a66ba8b15e414c5dafb6d259ef3c3f",git_blob:"8222a1744e5f90b92265cce7a6507f80c2361c8e"};
C("Full recovered proposal exact UTF8 length SHA256 and computed Git identity",eq(pin(proposalRaw),FIXED),FIXED);
C("Fourteen-part transfer binds same proposal without inventing a full remote blob",eq(shape(transfer.full),FIXED)&&transfer.parts.length===14&&transfer.full_blob_created===false&&transfer.full_git_identity_computed_only===true);
C("Transfer manifest exact immutable authority",eq(pin(transferRaw),{bytes:7826,sha256:"6b0182f4fd91500011705d3f2dc3bed898607ccc057f1358c3eb2ee4d1275299",git_blob:"73baef7e21b8b864787f8677177c8b69d69d0283"}));
const names=Object.keys(f);
C("Exact548 unique safe payload members",names.length===548&&names.every(safe)&&new Set(names).size===548);
const actualPins={};
for(const name of names){actualPins[name]=pin(f[name]);C("Payload bytes "+name,eq(actualPins[name],shape(p.files[name])),actualPins[name]);}
function tree(map) {
 const root={children:new Map()},all={};
 for(const [path,pn] of Object.entries(map)){
  if(!safe(path))throw Error("Unsafe tree path");const bits=path.split("/");let n=root;
  for(let i=0;i<bits.length-1;i++){const k=bits[i];if(n.children.has(k)&&!n.children.get(k).children)throw Error("Tree conflict");if(!n.children.has(k))n.children.set(k,{children:new Map()});n=n.children.get(k);}
  if(n.children.has(bits[bits.length-1]))throw Error("Duplicate tree leaf");n.children.set(bits[bits.length-1],{leaf:pn});
 }
 function finish(n,path){
  const entries=[...n.children].map(([name,v])=>{if(v.children){const r=finish(v,path?path+"/"+name:name);return{name,mode:"40000",type:"tree",sha:r.sha};}return{name,mode:"100644",type:"blob",sha:v.leaf.git_blob,size:v.leaf.bytes};});
  entries.sort((a,b)=>{const x=H.utf8(a.name+(a.type==="tree"?"/":"")),y=H.utf8(b.name+(b.type==="tree"?"/":""));for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];return x.length-y.length;});
  const chunks=entries.map(e=>{const head=H.utf8(e.mode+" "+e.name+"\0"),b=new Uint8Array(head.length+20);b.set(head);for(let i=0;i<20;i++)b[head.length+i]=parseInt(e.sha.slice(2*i,2*i+2),16);return b;});
  const size=chunks.reduce((n,b)=>n+b.length,0),hdr=H.utf8("tree "+size+"\0"),whole=new Uint8Array(hdr.length+size);whole.set(hdr);let pos=hdr.length;for(const b of chunks){whole.set(b,pos);pos+=b.length;}
  const r={sha:H.sha1(whole),bytes:size,entries};all[path]=r;return r;
 }
 return{root:finish(root,"").sha,trees:all};
}
const built=tree(actualPins);
C("Payload Git subtree independently reconstructed",built.root==="2155c216aa8cc9d44c3f7bc0b876183ef1189017"&&built.root===p.computed_payload_tree);
C("Exact37 Git trees including payload root",Object.keys(built.trees).length===37&&eq(Object.keys(built.trees).sort(),Object.keys(p.computed_trees).sort()));
for(const [path,t] of Object.entries(built.trees))C("Git tree bytes entries "+(path||"<root>"),eq(t,p.computed_trees[path]),{sha:t.sha,bytes:t.bytes,entries:t.entries.length});
const scope={new_module_count:15,new_endpoint_count:19,new_native_processes:45,old_module_count:43,old_native_processes:0,project_import_closure_count:58};
C("Exact current15 full19 stages45 old43 native0 closure58",eq(p.scope,scope)&&eq(transfer.scope,scope));
C("Controller remains inactive and has no native/Python/original/ref execution credit",p.candidate===null&&p.branch_created===false&&p.workflow_installed===false&&p.activated===false&&p.native_executions===0&&p.old_native_executions===0&&p.python_executed===false&&p.ast_executed===false&&p.generated_preparer_executed===false&&p.provider_proof_archives_acquired===0&&p.provider_log_acquisitions===0&&p.ref_mutations===0);
const input=read("input.json"),srcspec=read("SOURCE_AUTHORITIES.json"),old=read("ACCEPTED_CONTEXTS.json"),manifest=read("payload_manifest.json"),ret=read("BASELINE_RETENTION.json"),delta=read("CONTROLLER_DELTA.json");
C("Strict manifest excludes exactly itself",eq(Object.keys(manifest.files).sort(),names.filter(n=>n!=="payload_manifest.json").sort()));
for(const [name,d] of Object.entries(manifest.files))C("Manifest exact member "+name,eq(d,actualPins[name]));
C("Manifest hash and current branch/scope",eq(pin(f["payload_manifest.json"]),p.manifest)&&manifest.branch===p.branch&&eq(manifest.scope,scope));
C("Exact dedicated repository branch directory workflow",p.repository==="taco-jpg/p196-algorithm"&&p.branch==="research/serotine91-q5-whole-parent-fifteen-verify-20261224"&&p.directory==="research/checkpoints/serotine91-q5-whole-parent-fifteen-verification-20261224"&&p.workflow_path===".github/workflows/serotine91-q5-whole-parent-fifteen.yml");
C("Retained accepted A6 baseline authority",ret.baseline_blob==="9d21002361f7cec96d9f076310cf336e46ec4bc4"&&ret.files.length===168&&ret.retained_payload_files===168);
const baseline={},basePins={};
for(const x of ret.files){C("A6 baseline exact body "+x.original_path,!!Object.prototype.hasOwnProperty.call(f,x.current_path)&&eq(pin(f[x.current_path]),x.pin));baseline[x.original_path]=f[x.current_path];basePins[x.original_path]=x.pin;}
C("All168 original payload paths unique",Object.keys(baseline).length===168);
C("Retained A6 baseline Git tree reconstructs accepted root",tree(basePins).root==="398a2d5c69208ee4fe9c3d7a7eae55be2c500fa7");
C("Only19 reversible control recipes with no source mutation",delta.recipes.length===19&&delta.source_modifications===0&&delta.old_native_processes===0);
const grouped={};for(const r of delta.recipes)(grouped[r.path]??=[]).push(r);
for(const [path,rs] of Object.entries(grouped)){
 const prior=delta.renamed_controls[path]||path;let body=baseline[prior];if(typeof body!=="string")throw Error("Missing baseline control "+prior);
 for(const r of rs){C("Recipe literal pins "+path+" "+r.label,eq(pin(r.before),r.before_pin)&&eq(pin(r.after),r.after_pin)&&r.occurrences===1&&body.split(r.before).length-1===r.occurrences);body=body.split(r.before).join(r.after);}
 C("Forward full control reconstruction "+path,body===f[path],pin(body));
 for(const r of [...rs].reverse()){C("Reverse literal occurrence "+path+" "+r.label,body.split(r.after).length-1===r.occurrences);body=body.split(r.after).join(r.before);}
 C("Inverse full accepted control "+prior,body===baseline[prior],pin(body));
}
function functionsOf(s){const matches=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out={};for(let i=0;i<matches.length;i++){const start=matches[i].index,next=i+1<matches.length?matches[i+1].index:s.indexOf("\nif __name__",start);out[matches[i][1]]=s.slice(start,next<0?s.length:next);}return out;}
const protectedNames=["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"];
for(const name of protectedNames)C("Whole protected accepted helper unchanged "+name,f[name]===baseline[name],pin(f[name]));
const oldDriver=baseline["eight_six_incoming_gate.py"],driver=f["whole_parent_fifteen_gate.py"],prep=f["prepare_whole_parent_fifteen.py"],exporter=f["export_console_evidence.py"],srcAdapter=f["source_authority_binding.py"],oldAdapter=f["accepted_context_binding.py"];
const unchangedFunctions=[];
for(const path of ["whole_parent_fifteen_gate.py","prepare_whole_parent_fifteen.py","save_job_outcomes.py","export_console_evidence.py"]){
 const prior=delta.renamed_controls[path]||path,aa=functionsOf(baseline[prior]),bb=functionsOf(f[path]);
 for(const [name,body] of Object.entries(aa)){if(name==="main")continue;C("Unchanged inherited function "+path+"::"+name,body===bb[name]);unchangedFunctions.push({path,name,pin:pin(body)});}
}
const runStage=functionsOf(f["successor_gate.py"]).run_stage;
C("Exact2118-byte accepted process launcher",eq(pin(runStage.trimEnd()+"\n"),p.native_invariants.run_stage_function_including_terminal_lf));
const start=driver.indexOf('        records.append(h.run_stage("compile"'),end=driver.indexOf("\n",driver.indexOf('h.require(h.NATIVE_PROCESSES ==',start));
observations.push({kind:"protected_function_spans",unchangedFunctions});
function stripLean(s){let out="",i=0,depth=0;while(i<s.length){if(depth){if(s.startsWith("/-",i)){depth++;i+=2;}else if(s.startsWith("-/",i)){depth--;i+=2;}else{if(s[i]==="\n")out+="\n";i++;}}else if(s.startsWith("/-",i)){depth=1;i+=2;}else if(s.startsWith("--",i)){const e=s.indexOf("\n",i);i=e<0?s.length:e;}else if(s[i]==='"'){out+='""';i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"')break;}}else out+=s[i++];}return out;}
function imports(s){return[...stripLean(s).matchAll(/^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));}
function checkPolicy(label,s,imps){const clean=stripLean(s);C(label+" exact lexical import list",eq(imports(s),imps));C(label+" protected lexical source guard",!/(?<![\w.'])(sorry|admit|native_decide)(?![\w'])|^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?axiom\s/m.test(clean)&&!/set_option\s+debug\.|(?<![\w.'])(run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab|#eval)(?![\w'])|@\[\s*extern/m.test(clean));}
function audit(row){const ns=row.audit_print_names||row.endpoints;if(row.audit_layout==="interleaved")return row.audit_header+row.type_examples.map((e,i)=>e+"\n#print axioms "+ns[i]+"\n").join("\n");return row.audit_header+row.type_examples.join("\n")+"\n"+ns.map(n=>"#print axioms "+n+"\n").join("");}


function pythonJsonConstant(text,name){const m=text.match(new RegExp("^"+name+"\\s*=\\s*(.+)$","m"));if(!m)throw Error("Missing Python JSON constant "+name);return JSON.parse(m[1]);}
for(const [role,text] of [["driver",driver],["preparer",prep]]){
 C("Exact emitted "+role+" target/dependency/count constants",eq(pythonJsonConstant(text,"MODULES"),input.modules.map(r=>r.module))&&eq(pythonJsonConstant(text,"OLD_MODULES"),old.semantic_order)&&eq(pythonJsonConstant(text,"COUNTS"),[1,3,3,1,1,1,1,1,1,1,1,1,1,1,1])&&pythonJsonConstant(text,"BRANCH")===p.branch);
}
C("Driver actual audit order and immutable source-review constants",eq(pythonJsonConstant(driver,"AUDIT_QUERY_ORDERS"),input.modules.map(r=>r.audit_query_order))&&Object.entries(pythonJsonConstant(driver,"SOURCE_AUTHORITIES")).every(([n,x])=>Object.entries(x).every(([k,v])=>eq(input.source_origins[n][k],v)))&&eq(pythonJsonConstant(driver,"BINDING_PINS"),{accepted_imports:pin(f["ACCEPTED_CONTEXTS.json"]),source_authorities:pin(f["SOURCE_AUTHORITIES.json"])}));
C("Driver exact Foundation runtime identity",eq(pythonJsonConstant(driver,"FOUNDATION_IDENTITY"),old.dependencies["P196.Foundations.LychrelDigitSums"]));

C("Input current branch and scope match",input.expected_branch===p.branch&&eq(input.scope,scope)&&input.modules.length===15);
C("Current source inventory and endpoint counts",eq(srcspec.module_order,input.modules.map(r=>r.module))&&eq(srcspec.endpoint_counts,[1,3,3,1,1,1,1,1,1,1,1,1,1,1,1]));
C("Current source and old-context authority pins",eq(input.source_authorities,{spec_file:"SOURCE_AUTHORITIES.json",spec:pin(f["SOURCE_AUTHORITIES.json"])})&&eq(input.accepted_imports,{spec_file:"ACCEPTED_CONTEXTS.json",spec:pin(f["ACCEPTED_CONTEXTS.json"])}));
const reviewIds=new Set(),endpoints=[],sourceBindings=[];
for(let i=0;i<srcspec.modules.length;i++){
 const item=srcspec.modules[i],row=input.modules[i],name=row.module,sp=read(item.packet_file),md=read(item.metadata_file);
 C("Canonical source row "+name,eq(item.canonical_row,row)&&row.module===item.module&&row.original_source_commit===null);
 for(const [path,key] of [[item.source_file,"source"],[item.audit_file,"audit"],[item.metadata_file,"metadata"],[item.packet_file,"packet"]])C("Frozen source authority "+name+" "+key,eq(actualPins[path],item[key]));
 C("Source and audit literal packet bodies "+name,item.source_packet_body_pointers.length>0&&item.audit_packet_body_pointers.length>0&&item.source_packet_body_pointers.every(x=>at(sp,x)===f[item.source_file])&&item.audit_packet_body_pointers.every(x=>at(sp,x)===f[item.audit_file]));
 C("Complete metadata rather than endpoint names only "+name,["module","imports","endpoints","audit_header","type_examples","audit_layout","audit_query_order"].every(k=>eq(md[k],row[k]))&&eq(md.source,item.source)&&eq(md.audit,item.audit)&&eq(md.source_packet,item.packet));
 C("Current row source/audit hash and byte pins "+name,row.source_sha256===item.source.sha256&&row.source_bytes===item.source.bytes&&row.audit_sha256===item.audit.sha256&&row.audit_bytes===item.audit.bytes);
 C("Full expanded type audit rendered exactly "+name,row.endpoints.length===row.type_examples.length&&row.endpoints.length===srcspec.endpoint_counts[i]&&row.audit_layout==="batched"&&row.audit_query_order==="examples_then_queries"&&audit(row)===f[item.audit_file]);
 C("Audit examples and endpoint calls "+name,stripLean(f[item.audit_file]).split("\n").filter(l=>l==="example"||l.startsWith("example ")||l.startsWith("example:")).length===row.endpoints.length&&row.type_examples.every((e,k)=>e.includes(row.endpoints[k])));
 checkPolicy("Current source "+name,f[item.source_file],row.imports);checkPolicy("Current audit "+name,f[item.audit_file],[name]);
 const origin=input.source_origins[name];C("Current row and authority source origin "+name,eq(origin,row.source_origin)&&origin.packet_blob===item.packet.git_blob&&origin.packet_sha256===item.packet.sha256&&origin.packet_bytes===item.packet.bytes&&origin.source_blob===item.source.git_blob&&origin.audit_blob===item.audit.git_blob);
 let sourceBound=false,auditBound=false;const ids=[];
 for(const rs of item.reviews){
  const rev=read(rs.file),rpin=pin(f[rs.file]);C("Independent review immutable full body "+rs.file,eq(rpin,rs.pin),rpin);
  C("Independent review status and identity "+rs.file,at(rev,rs.status_pointer)===rs.expected_status&&Object.entries(rs.identity_fields).every(([k,v])=>eq(rev[k],v)));
  const cs=at(rev,rs.checks_pointer),fs=at(rev,rs.findings_pointer),fmt=rs.checks_format;
  C("Independent passing checks and complete findings "+rs.file,Array.isArray(cs)&&cs.length===rs.declared_check_count&&Array.isArray(fs)&&fs.length===rs.declared_finding_count&&(fmt.kind==="passing_check_name_strings"?cs.every(x=>typeof x==="string"&&x.length>0):fmt.kind==="result_field"&&cs.every(x=>x[fmt.field]===fmt.value)));
  C("Independent review current-source/audit pointers "+rs.file,rs.source_pin_pointers.every(x=>at(rev,x)===item.source.sha256)&&rs.audit_pin_pointers.every(x=>at(rev,x)===item.audit.sha256));
  sourceBound ||= rs.source_pin_pointers.length>0;auditBound ||=rs.audit_pin_pointers.length>0;reviewIds.add(rpin.git_blob);ids.push(rpin.git_blob);
 }
 C("Genuine current-source and full-audit review binding "+name,sourceBound&&auditBound&&eq(origin.review_blobs,ids));
 const active=item.reviews.filter(r=>r.source_pin_pointers.length).at(-1);
 C("Active review pin matches current repaired bytes "+name,origin.review_blob===active.pin.git_blob&&origin.review_bytes===active.pin.bytes&&origin.review_sha256===active.pin.sha256);
 sourceBindings.push({module:name,source:item.source,audit:item.audit,packet:item.packet,review_blobs:ids,full_endpoint_count:srcspec.endpoint_counts[i]});endpoints.push(...row.endpoints);
}
C("Exact19 distinct full endpoint audits and18 genuine review records",endpoints.length===19&&new Set(endpoints).size===19&&reviewIds.size===18);
C("Historical Q4 307+24 report remains unrecovered and replaced by fresh exact review",srcspec.historical_review_gap.historical_307_plus_24_raw_recovered===false&&srcspec.historical_review_gap.current_fresh_review_blob==="00451b247b10efbb4ee48a53311369960f7c7669"&&srcspec.historical_review_gap.current_review_replaces_missing_historical_raw_authority===true);
C("Exact43 semantic old suppliers and no overlap with15 new targets",old.semantic_count===43&&old.semantic_order.length===43&&new Set(old.semantic_order).size===43&&eq(Object.keys(old.dependencies).sort(),old.semantic_order.slice().sort())&&eq(old.dependencies,input.dependencies)&&input.modules.every(r=>!old.semantic_order.includes(r.module)));
C("Seven validation-only histories never enter copied imports",old.validation_only_source_modules.length===7&&old.validation_only_source_modules.every(n=>!old.semantic_order.includes(n)));
C("Every original216 evidence member present and exact",Object.keys(old.evidence).length===216&&Object.keys(old.evidence).every(x=>x in f));
for(const [path,pn] of Object.entries(old.evidence))C("Original cached text "+path,eq(actualPins[path],shape(pn)));
const sm=read("ACCEPTED_SOURCE_CONTEXT_MAP.json"),oldSources={};
C("All43 current old source texts supplied",sm.files.length===43&&eq(sm.files.map(x=>x.module),old.semantic_order));
for(const x of sm.files){
 const mat=old.materials[x.module];C("Old source body and genuine material pin "+x.module,eq(actualPins[x.path],x.pin)&&eq(x.pin,shape(mat.material[".lean"]))&&eq(mat.identity,input.dependencies[x.module]));
 oldSources[x.module]=f[x.path];
}
const originalControl=read(old.original17_control_file),originalApproval=read(old.original17_root_approval_file),originalInput=read(old.original17_input_file),narrow=read(old.original17_root_review_file);
C("Original17 accepted only through unchanged records and actual Root181 review",originalApproval.status==="ACCEPTED_FROM_UNCHANGED_ORIGINAL_PROOF_RECORDS"&&eq(originalApproval.registry_update,{...originalApproval.registry_update,prior_original_groups:136,new_original_groups:17,total_original_groups:153,new_full_endpoints:23})&&narrow.status==="PASS_ROOT_NARROW_COUNT_CORRECTION_AND_ORIGINAL_BINDING_REVIEW"&&narrow.check_count===181&&narrow.checks.length===181&&narrow.checks.every(x=>x.ok===true));
C("Failed original publisher and unexecuted correction remain preserved",originalApproval.original_publication_status==="PUBLICATION_VALIDATION_FAILED"&&originalApproval.original_publication_accepted_modules.length===0&&originalApproval.corrected_publisher_executed===false&&["native_reruns","old_native_reruns","provider_redownloads","source_proof_audit_or_runtime_edits","original_evidence_edits"].every(k=>originalApproval[k]===0));
C("Original publisher correction only literal count, inverse exact",originalApproval.correction.changed_literals===1&&originalApproval.correction.removed_bytes===3&&originalApproval.correction.exact_inverse_verified===true&&eq(originalApproval.correction.old_literal.slice(1),originalApproval.correction.new_literal));
C("Original17 expanded36 versus base1 context retained",originalControl.modules.length===17&&Object.keys(originalControl.dependencies).length===36&&originalInput.modules.length===17&&Object.keys(originalInput.dependencies).length===1&&originalControl.modules.reduce((n,r)=>n+r.endpoints.length,0)===23&&eq(originalApproval.shared_original_context.original_dependencies,originalControl.dependencies));
const earlier=originalApproval.shared_original_context.accepted_incoming_eleventh_original_context;
C("Original IncomingEleventh accepted-prefix remains full18/full26/old35 failed context",earlier.mode==="ORIGINAL_BATCH_CONTEXT_WITH_ACCEPTED_PREFIX"&&earlier.original_module_count===18&&earlier.original_full_type_count===26&&earlier.original_dependency_count===35&&earlier.accepted_original_prefix_count===1&&earlier.original_batch_index===0&&earlier.original_root_status==="FAILED"&&earlier.original_publication_status==="FAILED"&&earlier.original_root_native_processes===4&&earlier.current_restoration_only_native_processes===0&&Object.keys(earlier.raw_sixteen_pins).length===16);
for(let i=0;i<17;i++){const a=originalControl.modules[i],b=originalInput.modules[i];C("Original17 row retains full source audit and types "+i,a.module===b.module&&a.source_bytes===b.source.bytes&&a.source_sha256===b.source.sha256&&a.original_source_commit===b.source.original_commit&&a.audit_bytes===b.audit.bytes&&a.audit_sha256===b.audit.sha256&&["imports","endpoints","type_examples","audit_header","audit_layout"].every(k=>eq(a[k],b[k])));}
const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200},allowed=new Set(["propext","Classical.choice","Quot.sound"]);
function axioms(log,names){const matches=[...log.matchAll(/'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/g)],x={};for(const m of matches)x[m[1]]=m[2].split(",").map(v=>v.trim()).filter(Boolean);return{parsed:x,exact:matches.length===names.length&&Object.keys(x).length===names.length&&eq(Object.keys(x).sort(),names.slice().sort())&&Object.values(x).every(a=>a.every(v=>allowed.has(v)))&&!log.replace(/'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/g,"").trim()};}
const originalSummary=[],selectedOld=new Set();let fullOriginalModuleResults=0,fullOriginalNativeRecords=0;
for(const group of old.groups){
 const g=group.id,approval=read(group.approval_file),control=read(group.control_file),root=read(group.root_result_file),runtime=read(group.runtime_receipt_file),rows=control.modules;
 C("Original group identity and complete order "+g,root.source_commit===group.original_candidate&&String(root.workflow_run)===String(group.original_run)&&eq(rows.map(r=>r.module),group.original_module_order)&&eq(rows.map(r=>r.endpoints.length),group.original_endpoint_counts));
 C("Original group old dependency/runtime context "+g,Object.keys(control.dependencies).length===group.original_old_count&&eq(control.dependencies,group.original_dependencies)&&control.dependency_compilations===0&&control.dependency_replays===0&&control.toolchain===old.toolchain&&control.checker_commit===old.checker_commit&&eq(control.runtime,old.runtime));
 C("Original aggregate status and ordered accepted prefix "+g,root.status===group.original_root_status&&root.native_processes===group.original_native_processes&&root.accepted_modules.length===group.original_accepted_count&&(group.approval_status===null||approval.status===group.approval_status));
 C("Original runtime exact artifact and catalog failure distinction "+g,runtime.status==="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"&&runtime.artifact_id===17786433755&&runtime.records_verified===5145&&runtime.regular_files_verified===4672&&["native_processes_launched","runtime_builds","p196_compilations","p196_replays","proof_acceptance_credit"].every(k=>runtime[k]===0)&&runtime.manifest_sha256===old.runtime.manifest_sha256&&runtime.export_receipt_sha256===old.runtime.export_receipt_sha256&&runtime.source_workflow_catalogue_failure_preserved===true&&runtime.source_workflow_outcomes.outcomes.CATALOG_OUTCOME==="failure"&&runtime.source_workflow_outcomes.outcomes.TOOLCHAIN_OUTCOME==="success"&&runtime.source_workflow_outcomes.outcomes.CHECKER_OUTCOME==="success");
 if(group.run_control_file)C("Prepared/run original control identical "+g,eq(control,read(group.run_control_file)));
 if(g!=="ten_seven")C("Complete original batch results without replacing partial status "+g,root.accepted_modules.length===rows.length&&root.native_processes===3*rows.length&&root.dependency_compilations===0&&root.dependency_replays===0&&eq(root.endpoints,rows.flatMap(r=>r.endpoints)));
 if(g==="ordinary_prefix"){
  const entry=at(approval,group.root_registry_entry),intake=read(group.root_intake_file);
  C("OrdinaryPrefix genuine Root13 and full ledger authority",entry.status==="ACCEPTED_INDEPENDENT_FULL16_ROOT13_BINDINGS_PASS"&&Object.keys(entry.root_checks).length===13&&Object.values(entry.root_checks).every(x=>x===true)&&entry.ledger.sha256===pin(f[group.root_intake_file]).sha256&&intake.original_candidate===group.original_candidate&&intake.reviewer_native_executions===0&&read(group.original_publish_manifest_file).status==="ONE_MODULE_ONE_ENDPOINT_PASS");
 }
 if(g==="q5_center")C("Q5 original archive1 and two unavailable log requests retained",approval.check_count===426&&approval.checks.length===426&&approval.native_processes_executed_by_review===0&&approval.original_log_requests===2&&approval.original_log_bytes_acquired===0&&approval.original_log_request_failures.length===2&&approval.original_archive_acquisitions===1);
 if(g==="scalar_physical"||g==="corrected3"){const n=g==="scalar_physical"?103:176;C("Original Root full receipt validation "+g,approval.root_check_count===n&&approval.checks.length===n&&approval.checks.every(x=>x.passed===true)&&approval.old_native_processes===0&&approval.new_native_processes===group.original_native_processes);}
 if(g==="repeat_zero")C("RepeatZero Root264 hosted2624 archive authority",approval.check_count===264&&approval.checks.length===264&&approval.hosted_data_validation_checks===2624&&approval.native_processes_executed_by_review===0&&approval.proof_reruns===0);
 if(g==="ten_seven"){
  const failure=read(group.failed_compile_file);C("TenSeven genuine first success plus second failure retained",root.status==="FAILED"&&root.accepted_modules.length===1&&root.native_processes===4&&root.failed_module===group.preserved_failed_module&&failure.status==="FAIL"&&failure.exit_code!==0&&!("object_sha256"in failure)&&failure.log_sha256===pin(f[group.failed_log_file]).sha256&&!group.selected_current_modules.includes(group.preserved_failed_module));
  C("TenSeven declared143 and actual145 count preserved",approval.checks_passed===143&&approval.checks.length===145&&approval.checks.every(x=>x.pass===true));
 }
 for(let i=0;i<root.accepted_modules.length;i++){
  const result=root.accepted_modules[i],row=rows[i],label=g+"["+i+"]";fullOriginalModuleResults++;
  C("Original accepted module source/full type binding "+label,result.status==="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"&&result.module===row.module&&result.source_commit===group.original_candidate&&String(result.workflow_run)===String(group.original_run)&&result.source_sha256===row.source_sha256&&result.audit_sha256===row.audit_sha256&&eq(result.endpoints,row.endpoints)&&eq(result.explicit_type_examples,row.type_examples)&&result.full_type_examples===row.type_examples.length&&result.native_processes===3&&result.dependency_compilations===0&&result.dependency_replays===0);
  C("Original logical axiom sets "+label,eq(Object.keys(result.axioms).sort(),row.endpoints.slice().sort())&&Object.values(result.axioms).every(a=>Array.isArray(a)&&a.every(v=>allowed.has(v))));
  C("Original three stage sequence "+label,eq(result.records.map(r=>r.stage),["compile","replay","audit"]));
  for(const rec of result.records){fullOriginalNativeRecords++;C("Original same-object strict native receipt "+label+" "+rec.stage,rec.status==="PASS"&&rec.exit_code===0&&rec.source_sha256===row.source_sha256&&rec.object_sha256===result.object_sha256&&rec.object_bytes===result.object_bytes&&rec.audit_source_sha256===row.audit_sha256&&eq(rec.limits,limits)&&rec.LEAN_NUM_THREADS==="1"&&typeof rec.seconds==="number"&&Number.isFinite(rec.seconds)&&rec.seconds>=0&&rec.cwd===rec.LEAN_PATH&&rec.cwd.startsWith("/home/runner/work/_temp/"));}
 }
 for(const item of group.modules){
  const row=rows[item.index],result=read(item.result_file),reuse=read(item.reuse_file),rr=root.accepted_modules[item.index],bind=item.approval_binding,approvalRow=at(approval,bind.pointer),label=g+" "+item.module;
  C("Original raw row source full audit and module result "+label,eq(read(item.row_file),row)&&row.module===item.module&&eq(pin(f[item.source_file]),shape(item.source))&&eq(pin(f[item.audit_file]),shape(item.audit))&&eq(pin(f[item.result_file]),shape(item.result))&&row.source_sha256===item.source.sha256&&row.source_bytes===item.source.bytes&&row.audit_sha256===item.audit.sha256&&row.audit_bytes===item.audit.bytes&&audit(row)===f[item.audit_file]);
  C("Original full result agrees with aggregate subrecord "+label,eq(Object.fromEntries(Object.entries(rr).filter(([k])=>!["result_path","result_sha256"].includes(k))),result)&&rr.result_sha256===pin(f[item.result_file]).sha256);
  C("Root-approved original source object audit endpoints and full types "+label,at(approvalRow,bind.source_sha)===item.source.sha256&&at(approvalRow,bind.object_sha)===item.object.sha256&&at(approvalRow,bind.audit_sha)===item.audit.sha256&&eq(at(approvalRow,bind.endpoints),row.endpoints)&&eq(at(approvalRow,bind.types),row.type_examples));
  C("Original full dependency map and accepted-prefix order "+label,eq(reuse.original_dependencies,control.dependencies)&&reuse.dependency_compilations===0&&reuse.dependency_replays===0&&eq(reuse.accepted_prior_targets,root.accepted_modules.slice(0,item.index).map(r=>({module:r.module,source_sha256:r.source_sha256,object_sha256:r.object_sha256,result_sha256:r.result_sha256}))));
  C("Original control driver same source/object pins "+label,result.control_sha256===pin(f[group.control_file]).sha256&&result.driver_sha256===item.driver_sha256&&result.source_sha256===item.source.sha256&&result.object_sha256===item.object.sha256&&result.object_bytes===item.object.bytes);
  for(let n=0;n<3;n++){const st=item.stages[n],rec=read(st.receipt_file),stage=["compile","replay","audit"][n],source=item.original_work+"/"+item.module.replaceAll(".","/")+".lean",object=source.slice(0,-5)+".olean",auditPath="/home/runner/work/_temp/"+item.original_module_folder+"/ImportedAudit.lean";
   const command=stage==="compile"?["/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean","-DwarningAsError=true","-j1","-o",object,source]:stage==="replay"?["/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker","-v",item.module]:["/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean","-DwarningAsError=true","-j1",auditPath];
   C("Original raw command log and reuse "+label+" "+stage,st.stage===stage&&eq(rec,result.records[n])&&eq(rec.command,command)&&rec.cwd===item.original_work&&rec.LEAN_PATH===item.original_work&&rec.log_sha256===pin(f[st.log_file]).sha256&&rec.dependency_reuse_sha256===pin(f[item.reuse_file]).sha256);
   if(stage==="audit"){const aa=axioms(f[st.log_file],row.endpoints);C("Original raw imported axiom audit "+label,aa.exact&&eq(aa.parsed,result.axioms));}
  }
  if(item.semantic_copy){C("Selected original semantic copy "+label,old.semantic_order.includes(item.module)&&eq(shape(old.materials[item.module].material[".lean"]),shape(item.source))&&eq(shape(old.materials[item.module].material[".olean"]),shape(item.object))&&oldSources[item.module]===f[item.source_file]);selectedOld.add(item.module);}
 }
 originalSummary.push({id:g,original_module_count:rows.length,original_endpoint_count:group.original_endpoint_counts.reduce((a,b)=>a+b,0),original_dependency_count:group.original_old_count,original_accepted_count:group.original_accepted_count,original_native_processes:group.original_native_processes,selected_current_modules:group.selected_current_modules,current_old_native_processes:0});
}


let legacyCount=0,materialCount=0,objectCount=0,traceCount=0;const copied=[];
for(const name of old.semantic_order){
 const x=old.materials[name],dep=input.dependencies[name];
 C("Verbatim current dependency identity "+name,x.module===name&&eq(x.identity,dep)&&eq(pin(oldSources[name]),shape(x.material[".lean"])));
 for(const [suffix,key] of [[".lean","source_sha256"],[".olean","object_sha256"],[".trace","trace_sha256"]]){
  const d=x.material[suffix];if(!d){C("Optional absent trace matches identity "+name,suffix===".trace"&&!(key in dep));continue;}
  materialCount++;if(suffix===".olean")objectCount++;if(suffix===".trace")traceCount++;
  C("Original copy descriptor "+name+suffix,Number.isInteger(d.bytes)&&d.bytes>0&&d.bytes<=32*1024*1024&&/^[a-f0-9]{40}$/.test(d.git_blob)&&/^[a-f0-9]{64}$/.test(d.sha256)&&d.sha256===dep[key]);
  copied.push({module:name,suffix,...shape(d)});
 }
 if(name in originalControl.dependencies){legacyCount++;selectedOld.add(name);C("Retained genuine old36 identity "+name,eq(dep,originalControl.dependencies[name]));
  for(const [suffix,d] of Object.entries(x.material))C("Genuine original17 material "+name+suffix,eq({bytes:d.bytes,sha256:d.sha256},originalControl.files["work/"+name.replaceAll(".","/")+suffix])&&d.commit==="17b2cf7b36f12dc5536cda75ca7510ac842755c3");
 }
}
C("All91 copied material descriptors are43 sources43 objects5 traces",materialCount===91&&objectCount===43&&traceCount===5&&legacyCount===31&&selectedOld.size===43&&eq([...selectedOld].sort(),old.semantic_order.slice().sort()));
const allSources={...oldSources},available=new Set(old.semantic_order);
for(const row of input.modules){C("Current import order has no forward or missing project dependency "+row.module,row.imports.filter(x=>x.startsWith("P196.")).every(x=>available.has(x)));available.add(row.module);allSources[row.module]=f["sources/"+row.module.split(".").at(-1)+".lean.txt"];}
const closure=new Set(),todo=input.modules.map(r=>r.module);
while(todo.length){const n=todo.pop();if(closure.has(n))continue;if(!(n in allSources))throw Error("Missing source closure "+n);closure.add(n);todo.push(...imports(allSources[n]).filter(x=>x.startsWith("P196.")));}
C("Reachable project closure exactly58 with all43 accepted imports necessary",closure.size===58&&eq([...closure].sort(),Object.keys(allSources).sort()));
const contextReceipt={schema:"p196-r91-exact-43-accepted-original-contexts-v1",status:"EXACT_ROOT_ACCEPTED_ORIGINAL_CONTEXTS_VALIDATED_NO_NATIVE",semantic_old_modules:old.semantic_order,semantic_old_count:43,original_context_groups:originalSummary,validation_only_source_modules:old.validation_only_source_modules,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0,native_processes:0};
const copyReceipt={schema:"p196-r91-43-accepted-import-copy-receipt-v1",status:"EXACT_43_ROOT_ACCEPTED_GIT_IMPORTS_COPIED_NO_NATIVE",contexts:contextReceipt,files:copied,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0,native_processes:0};
const sourceReceipt={schema:"p196-r91-fifteen-current-source-review-bindings-v1",status:"ALL_15_CURRENT_SOURCES_19_FULL_AUDITS_AND_18_REVIEW_RECORDS_VALIDATED_NO_NATIVE",module_count:15,full_endpoint_count:19,independent_review_record_count:18,modules:sourceBindings,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
const staged={},texts={};
function stage(path,pn,raw){if(path in staged)throw Error("Duplicate prepared path "+path);staged[path]={bytes:pn.bytes,sha256:pn.sha256};if(raw!==undefined)texts[path]=raw;}
function stageText(path,raw){stage(path,pin(raw),raw);}
for(const name of ["whole_parent_fifteen_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","accepted_context_binding.py","source_authority_binding.py"])stageText(name,f[name]);
for(const x of copied)stage("work/"+x.module.replaceAll(".","/")+x.suffix,x);
for(const row of input.modules){stageText("work/"+row.module.replaceAll(".","/")+".lean",f["sources/"+row.module.split(".").at(-1)+".lean.txt"]);stageText(row.audit_path,f[row.audit_path]);}
const provenance=new Set(["SOURCE_AUTHORITIES.json","input.json","ACCEPTED_CONTEXTS.json",...Object.keys(old.evidence)]);
for(const item of srcspec.modules){provenance.add(item.packet_file);provenance.add(item.metadata_file);for(const r of item.reviews)provenance.add(r.file);}
for(const n of provenance)stageText("provenance/"+n,f[n]);
stageText("provenance/ACCEPTED_CONTEXT_VALIDATION.json",j(contextReceipt));
stageText("provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json",j(copyReceipt));
stageText("provenance/SOURCE_VALIDATION.json",j(sourceReceipt));
const pathCmp=(a,b)=>{const aa=a.split("/"),bb=b.split("/");for(let i=0;i<Math.min(aa.length,bb.length);i++)if(aa[i]!==bb[i])return aa[i]<bb[i]?-1:1;return aa.length-bb.length;};
const stagedOrdered=Object.fromEntries(Object.keys(staged).sort(pathCmp).map(k=>[k,staged[k]]));
const prepared={schema:"p196-r91-q5-whole-parent-fifteen-control-v1",status:input.status,modules:input.modules,dependencies:input.dependencies,accepted_imports:input.accepted_imports,source_authorities:input.source_authorities,toolchain:input.toolchain,checker_commit:input.checker_commit,runtime:input.runtime,source_origins:input.source_origins,dependency_compilations:0,dependency_replays:0,files:stagedOrdered};
const preparedRaw=j(prepared),preparedPin=pin(preparedRaw);
C("Independent prepared control exact raw310754 bytes",preparedRaw===f["PREPARED_CONTROL.json"]&&eq(preparedPin,{bytes:310754,sha256:"642a68d9b3d20c2406a5a1bfd597053e9aafdf1308ea6f65b5a46e165ccde627",git_blob:"93723032fe34ec90fca8a4c7cb4e0bcdbbb00421"}),preparedPin);
C("Prepared397 includes only old43 objects and all58 source texts",Object.keys(staged).length===397&&Object.keys(staged).filter(n=>n.endsWith(".olean")).length===43&&Object.keys(staged).filter(n=>n.startsWith("work/")&&n.endsWith(".lean")).length===58&&input.modules.every(r=>!("work/"+r.module.replaceAll(".","/")+".olean"in staged)));
const projection=read("PREPARATION_PROJECTION.json");
C("Independent receipts reproduce author projection without reading object bodies",eq(projection.receipts,{context:contextReceipt,copies:copyReceipt,sources:sourceReceipt})&&projection.file_count===397&&eq(projection.control,preparedPin)&&projection.method.actual_old_binary_bodies_read===false);
C("Prepared control and frozen manifest bind same full authority",eq(p.expected_prepared_control,preparedPin)&&eq(manifest.prepared_control,preparedPin)&&eq(manifest.source_authority,pin(f["SOURCE_AUTHORITIES.json"]))&&eq(manifest.accepted_context_authority,pin(f["ACCEPTED_CONTEXTS.json"])));
const workflow=f["workflow.template.yml"].replaceAll("__PAYLOAD_MANIFEST_SHA256__",pin(f["payload_manifest.json"]).sha256).replaceAll("__PREPARED_CONTROL_SHA256__",preparedPin.sha256);
C("Rendered workflow exact body and identity",workflow===p.workflow.content&&eq(pin(workflow),shape(p.workflow))&&p.workflow.path===p.workflow_path);
C("Read-only isolated branch explicit bash and no cancellation",workflow.includes("branches: ["+p.branch+"]")&&workflow.includes("contents: read\n  actions: read")&&workflow.includes("defaults:\n  run:\n    shell: bash\n")&&workflow.includes("cancel-in-progress: false")&&workflow.includes("persist-credentials: false")&&workflow.includes("fetch-depth: 1")&&workflow.includes("timeout-minutes: 210"));
C("Pinned checkout and uploader with same original runtime artifact",workflow.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683")&&workflow.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02")&&workflow.includes("actions/artifacts/17786433755/zip")&&!/git push|gh api|workflow_dispatch|contents:\s*write/.test(workflow));
C("Workflow hosted preparation and preflight precede the sole new-driver invocation",workflow.indexOf("prepare_whole_parent_fifteen.py")<workflow.indexOf("--prepare-only")&&workflow.indexOf("--prepare-only")<workflow.indexOf("Hydrate the unchanged")&&workflow.indexOf("Hydrate the unchanged")<workflow.indexOf("Compile15 new targets")&&workflow.split(preparedPin.sha256).length-1===3);
C("Always outcomes console and complete original upload retained",workflow.split("if: always()").length-1===3&&workflow.includes("r91-q5-whole-parent-fifteen-prepare\n")&&workflow.includes("r91-q5-whole-parent-fifteen-run\n")&&workflow.includes("if-no-files-found: warn"));
C("Preparer exact frozen membership before validation and install",prep.includes("==set(manifest['files'])|{'payload_manifest.json'}")&&prep.includes("pin(manifest_raw)['sha256']==args.expected_manifest")&&prep.includes("Fresh output required")&&prep.includes("'xb'")&&prep.includes("Exact staged readback differs"));
C("Hosted repository and branch guards remain before any copied old download",prep.indexOf("os.environ.get('GITHUB_ACTIONS')=='true'")<prep.indexOf("raw=fetch(descriptor)")&&prep.includes("os.environ.get('GITHUB_REPOSITORY')==REPOSITORY")&&prep.includes("os.environ.get('GITHUB_REF_NAME')==BRANCH"));
C("Old importer restricted to immutable bounded Git blobs",prep.includes("class NoRedirect")&&prep.includes("Unexpected Git-blob redirect")&&prep.includes("'/git/blobs/'+git")&&prep.includes("base64.b64decode")&&prep.includes("validate=True")&&prep.includes("32*1024*1024")&&!/actions\/runs|actions\/artifacts|subprocess|os\.system/.test(prep));
C("New data adapters have only data imports and no native/network/file-write API",/^import hashlib\nimport json\n/m.test(srcAdapter)&&/^import hashlib\nimport json\nimport math\nimport re\n/m.test(oldAdapter)&&![srcAdapter,oldAdapter].some(s=>/\b(?:subprocess|urllib|requests|socket|os\.system|Popen|exec|eval|open|write_bytes|write_text)\s*[.(]/.test(s)));
C("All actual copied91 bytes are rehashed and compared before proof work",oldAdapter.includes("actual = pin(materials[name][suffix])")&&oldAdapter.includes("actual == shape(expected[suffix])")&&oldAdapter.includes('len(copied) == 91')&&driver.includes("old_adapter.make_copy_receipt(old_spec, original_context, old_materials)"));
C("Driver revalidates original context source authority and prepared receipts",driver.includes("old_adapter.validate_contexts(")&&driver.includes("source_adapter.validate_sources(")&&driver.includes("ACCEPTED_CONTEXT_VALIDATION.json")&&driver.includes("ACCEPTED_IMPORT_COPY_RECEIPT.json")&&driver.includes("SOURCE_VALIDATION.json"));
C("Unchanged strict memory CPU wall caps and warning-as-error",f["successor_gate.py"].includes("MEMORY = 8 * 1024**3")&&f["successor_gate.py"].includes("SECONDS = 1200")&&driver.includes('LEAN_NUM_THREADS="1"')&&driver.includes('os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})')&&driver.includes('"-DwarningAsError=true", "-j1"'));
const stageBegin=driver.indexOf('            records.append(h.run_stage("compile",'),stageEnd=driver.indexOf('            axioms = h.parse_axioms',stageBegin),stageSpan=driver.slice(stageBegin,stageEnd);
C("Three native calls remain exact686-byte accepted span",stageBegin>=0&&eq(pin(stageSpan),p.native_invariants.driver_three_stage_call_span),pin(stageSpan));
C("Only fifteen current rows enter the native loop",driver.includes("for index, row in enumerate(rows):")&&driver.includes('h.NATIVE_PROCESSES == 45')&&driver.includes('result["native_processes"] == 3')&&driver.match(/h\.run_stage\(/g).length===3);
C("Prepared-only branch returns zero before hosted native loop",driver.indexOf("if args.prepare_only:")<driver.indexOf("h.validate_runtime(args, control)")&&driver.slice(driver.indexOf("if args.prepare_only:"),driver.indexOf("h.validate_runtime(args, control)")).includes("return 0"));
C("Snapshot protection covers old materials every stage and same replay object",driver.includes('snapshots[str(src)] = pin["sha256"]')&&driver.includes('snapshots[str(dest)] = pin["sha256"]')&&driver.includes('snapshots[str(obj)] = object_hash')&&runStage.includes("check_snapshots(snapshots)")&&runStage.includes("record.get('input_object_sha256') == record.get('object_sha256')"));
C("Failure preserves completed prefix and failed record without accepting current target",driver.includes('"Only separately completed module results retain acceptance"')&&driver.includes('"failed_module": current')&&driver.includes('"accepted_modules": accepted')&&driver.includes('"completed_records": records'));
const list=read("CONSOLE_ALLOWLIST.json"),literal=[...exporter.matchAll(/^\s*\("([^"]+)", (\d+)\),$/gm)].map(m=>[m[1],Number(m[2])]);
C("All242 literal export members equal frozen list",literal.length===242&&eq(literal,list)&&new Set(literal.map(x=>x[0])).size===242&&literal.every(x=>safe(x[0])));
const expectedList=[],pre="r91-q5-whole-parent-fifteen-prepare",run="r91-q5-whole-parent-fifteen-run";
expectedList.push([pre+"/preparation.json",131072],[pre+"/packet/control.json",2097152],[pre+"/packet/provenance/input.json",2097152],[pre+"/packet/provenance/ACCEPTED_CONTEXT_VALIDATION.json",262144],[pre+"/packet/provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json",262144],[pre+"/packet/provenance/SOURCE_VALIDATION.json",262144],["r91-q5-whole-parent-fifteen-preflight/control.json",2097152],["r91-q5-whole-parent-fifteen-preflight/result.json",131072],["r91-q5-whole-parent-fifteen-runtime-receipt.json",262144],[run+"/control.json",2097152],[run+"/result.json",4194304],[run+"/progress.json",4194304]);
for(let i=0;i<input.modules.length;i++){const r=input.modules[i],short=r.module.split(".").at(-1),m=run+"/modules/"+String(i).padStart(2,"0")+"-"+short;
 expectedList.push([pre+"/packet/work/"+r.module.replaceAll(".","/")+".lean",131072],[pre+"/packet/"+r.audit_path,131072],[run+"/work/"+r.module.replaceAll(".","/")+".lean",131072],[m+"/ImportedAudit.lean",131072],[m+"/result.json",524288],[m+"/evidence/control.json",262144],[m+"/evidence/dependency-reuse.json",262144]);
 for(const st of["compile","replay","audit"])expectedList.push([m+"/evidence/"+st+".json",262144],[m+"/evidence/"+st+".log",1048576]);
}
expectedList.push(["r91-q5-whole-parent-fifteen-prepare.log",1048576],["r91-q5-whole-parent-fifteen-preflight.log",1048576],["r91-q5-whole-parent-fifteen-runtime.log",1048576],["r91-q5-whole-parent-fifteen-gate.log",1048576],["r91-q5-whole-parent-fifteen-job-outcomes.json",65536]);
for(const r of input.modules){const x=run+"/work/"+r.module.replaceAll(".","/");expectedList.push([x+".olean",16777216],[x+".trace",1048576]);}
C("Independent evidence scope reconstruction matches every source audit receipt log object trace",eq(list,expectedList));
C("Old accepted bodies never enter literal export allowlist",old.semantic_order.every(n=>!list.some(([path])=>path.includes("/work/"+n.replaceAll(".","/")+"."))));
C("Bounded text-first export and exact omission footer preserve complete archive authority",exporter.includes("MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024")&&exporter.includes("MAX_CONSOLE_BYTES = 36 * 1024 * 1024")&&exporter.includes("FOOTER_RESERVE_BYTES = 262144")&&exporter.includes('"complete_original_archive_remains_authoritative": True')&&exporter.includes('"omitted_or_absent_files_are_not_claimed_as_exported": True')&&exporter.includes('"CHANGED_DURING_READ"')&&exporter.includes("os.O_NOFOLLOW | os.O_NONBLOCK"));
C("Exact supplied source and audit sizes fit all per-file export bounds",input.modules.every(r=>r.source_bytes<=131072&&r.audit_bytes<=131072&&pin(j(r)).bytes<=262144));
observations.push({kind:"scope",scope},{kind:"source_bindings",modules:sourceBindings},{kind:"original_contexts",groups:originalSummary,full_original_module_results_checked:fullOriginalModuleResults,full_original_native_records_checked:fullOriginalNativeRecords,raw_evidence_members:216,semantic_copied_sources:43,semantic_copied_objects:43,semantic_copied_traces:5,validation_only_modules:old.validation_only_source_modules},{kind:"prepared_control",pin:preparedPin,files:Object.keys(staged).length,source_context_validation:pin(j(contextReceipt)),actual_copy_receipt_projection:pin(j(copyReceipt)),source_review_validation:pin(j(sourceReceipt)),actual_original_binary_bodies_read:false},{kind:"current_payload",tree:built.root,files:names.length,trees:Object.keys(built.trees).length,manifest:pin(f["payload_manifest.json"]),workflow:pin(workflow)});
return{status:"PASS_INDEPENDENT_NATIVE15_CONTROLLER_STATIC_DATA_REVIEW",reviewer:"support_witness_lean",controller_author:"verification_route",proposal:FIXED,transfer:pin(transferRaw),full_proposal_blob_created:false,scope,check_count:checks.length,checks,observations,source_or_control_edits:0,host_calls:0,Python_or_AST_executions:0,native_processes:0,old_native_processes:0,provider_original_acquisitions:0,ref_mutations:0,activation_owner:"Root",candidate_bound:false};
}


function runIndependentNative15Review(proposalRaw,transferRaw) {
  return independentNative15Review(proposalRaw,transferRaw,{utf8,sha256,sha1,gitBlob});
}
if (typeof module !== 'undefined') module.exports={runIndependentNative15Review};
