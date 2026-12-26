
function utf8(s){let n=0;for(const c of s){const v=c.codePointAt(0);n+=v<128?1:v<2048?2:v<65536?3:4;}const a=new Uint8Array(n);let i=0;for(const c of s){const v=c.codePointAt(0);if(v<128)a[i++]=v;else if(v<2048){a[i++]=192|(v>>6);a[i++]=128|(v&63);}else if(v<65536){a[i++]=224|(v>>12);a[i++]=128|((v>>6)&63);a[i++]=128|(v&63);}else{a[i++]=240|(v>>18);a[i++]=128|((v>>12)&63);a[i++]=128|((v>>6)&63);a[i++]=128|(v&63);}}return a;}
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

function pinText(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)}}

function stable(x){if(Array.isArray(x))return"["+x.map(stable).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";return JSON.stringify(x)}
function same(a,b){return stable(a)===stable(b)}
function jsonText(x){return JSON.stringify(x,null,2)+"\n"}
function corePin(x){return{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}}
function componentOrder(a,b){const x=a.split("/"),y=b.split("/");for(let i=0;i<Math.min(x.length,y.length);i++){if(x[i]!==y[i])return x[i]<y[i]?-1:1;}return x.length-y.length}
function makeTrees(pins){const dirs={"":{}};for(const[path,pin]of Object.entries(pins)){const parts=path.split("/");let d="";for(let i=0;i<parts.length-1;i++){const next=d?d+"/"+parts[i]:parts[i];(dirs[d]??={})[parts[i]]={type:"tree",path:next};dirs[next]??={};d=next;}dirs[d][parts.at(-1)]={type:"blob",sha:pin.git_blob,size:pin.bytes};}const out={};function visit(path){const entries=Object.entries(dirs[path]).map(([name,d])=>d.type==="blob"?{name,mode:"100644",type:"blob",sha:d.sha,size:d.size}:{name,mode:"40000",type:"tree",sha:visit(d.path)}).sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0});const bytes=[];for(const e of entries){bytes.push(...utf8(e.mode+" "+e.name+"\0"));for(let i=0;i<40;i+=2)bytes.push(parseInt(e.sha.slice(i,i+2),16));}const prefix=utf8("tree "+bytes.length+"\0"),raw=new Uint8Array(prefix.length+bytes.length);raw.set(prefix);raw.set(bytes,prefix.length);const sha=sha1(raw);out[path]={sha,bytes:bytes.length,entries};return sha;}return{root:visit(""),trees:out}}
function pyFunctions(s){const lines=s.split("\n"),out={};for(let i=0;i<lines.length;i++){const m=lines[i].match(/^(\s*)(?:async\s+)?def\s+([A-Za-z_]\w*)\(/);if(!m)continue;const indent=m[1].length;let h=i,depth=0,quote=null,escaped=false,colon=-1;for(;h<lines.length;h++){const line=lines[h];for(let k=h===i?line.indexOf("("):0;k<line.length;k++){const c=line[k];if(quote){if(escaped){escaped=false;continue;}if(c==="\\"){escaped=true;continue;}if(c===quote)quote=null;continue;}if(c==="'"||c==='"'){quote=c;continue;}if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;else if(c===":"&&depth===0){colon=k;break;}}if(colon>=0)break;}if(h===lines.length)throw Error("Function header missing colon "+m[2]);if(lines[h].slice(colon+1).trim()&&!lines[h].slice(colon+1).trim().startsWith("#")){out[m[2]]=lines.slice(i,h+1).join("\n");continue;}let j=h+1;while(j<lines.length){if(lines[j].trim()&&!lines[j].trim().startsWith("#")&&lines[j].match(/^\s*/)[0].length<=indent)break;j++;}let end=j;while(end>i&&!lines[end-1].trim())end--;out[m[2]]=lines.slice(i,end).join("\n");}return out}
function at(x,path){for(const k of path)x=x[k];return x}
function auditOf(row){return row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(e=>"#print axioms "+e+"\n").join("")}
function importNames(s){return[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1])}
function reviewSuffixThree(I){
 const P=I.proposal,checks=[];
 function C(name,passed,evidence){checks.push({name,passed:!!passed,...(evidence===undefined?{}:{evidence})});if(!passed)throw Error("CHECK FAILED: "+name);}
 function E(name,a,b){C(name,same(a,b));}
 const F=path=>Object.hasOwn(P.files,path)?P.files[path]:I.raw_by_git[P.reused_files[path]?.git_blob];
 const V=path=>{const raw=F(path);C("Required exact text available: "+path,typeof raw==="string");return JSON.parse(raw)};
 const base=Object.fromEntries(I.baseline_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 const hist="history/physical4-r2-prefix1/";
 C("Current canonical proposal raw identity",same(pinText(jsonText(P)),{bytes:2430753,sha256:"ab11a6f49892ae77288b69797b69b741112e2aeb1459abbf2bf9e9543583d82d",git_blob:"226d99d34655deb6f0c8c4c06cd46c7ffd69c9ae"}));
 C("Actual baseline tree complete",I.baseline_tree.sha==="f8338c44b81cab1fec50a65cfe18af90a30582d2"&&!I.baseline_tree.truncated&&Object.keys(base).length===230);
 C("Actual current tree complete",I.current_tree.sha===P.payload_tree.root&&!I.current_tree.truncated&&I.current_tree.tree.filter(x=>x.type==="blob").length===333);
 E("Immutable candidate ordered parents",I.candidate.parents.map(x=>x.sha),["ee4dfb234507c43ac1dc2dddc8716d7a3c4ac318","bba4d8bea56f72d184a8b4184eec34a1698c1e41"]);
 C("Immutable unreferenced candidate identity",I.candidate.sha==="85449a52e891f9664f5fc2bce7fbe96926f0a59f"&&I.candidate.tree.sha==="df0bc6134b1adc1ecf40e6089a5c0a1bf811d4ce");
 const direct=I.baseline_tree.tree.filter(x=>!x.path.includes("/"));
 E("Actual baseline directory child identities",I.baseline_directory.map(x=>[x.name,x.sha,x.type==="dir"?"tree":"blob"]).sort(),direct.map(x=>[x.path,x.sha,x.type]).sort());
 C("Inline/reused maps exact and disjoint",Object.keys(P.files).length===75&&Object.keys(P.reused_files).length===258&&Object.keys(P.files).every(k=>!Object.hasOwn(P.reused_files,k)));
 for(const[path,raw]of Object.entries(P.files))E("Exact inline raw payload pin: "+path,pinText(raw),P.payload_pins[path]);
 for(const[path,d]of Object.entries(P.reused_files)){
  E("Current referenced identity: "+path,corePin(d),P.payload_pins[path]);
  if(d.role==="EXACT_PUBLISHED_BASELINE_BODY"){const oldPath=d.path.slice(P.controller_directory.length+1);C("Genuine actual baseline blob reference: "+path,d.commit==="884f6d51c1f106dbb0c8ba17a7096813020dd21c"&&d.path.startsWith(P.controller_directory+"/")&&base[oldPath]?.sha===d.git_blob&&base[oldPath]?.size===d.bytes);}
  else C("Explicit original binary/log custody reference: "+path,["GENUINE_ORIGINAL_PREFIX_BINARY_NOT_READ_BY_AUTHOR","GENUINE_CLOSED_ORIGINAL_LOG_NO_REACQUISITION"].includes(d.role)&&d.commit==="281a739d25ce30fda952a5797a1f1d62f47330d5");
 }
 for(const r of I.raw_reads)E("Fresh selected immutable raw read: "+r.path,pinText(I.raw_by_git[r.git_blob]),corePin(r));
 const actualLeaves=Object.fromEntries(I.current_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 E("Actual current leaf membership",Object.keys(actualLeaves).sort(),Object.keys(P.payload_pins).sort());
 for(const[path,pin]of Object.entries(P.payload_pins)){const a=actualLeaves[path];C("Actual installed blob/mode/size: "+path,a.sha===pin.git_blob&&a.size===pin.bytes&&a.mode==="100644");}
 const calculated=makeTrees(P.payload_pins);E("Independent binary Git tree reconstruction",calculated.root,"75b795746d870b0f3a4ac3114eb8ca2e0157a42e");
 E("All97 recorded directory memberships",calculated.trees,P.payload_tree.trees);
 for(const[path,t]of Object.entries(calculated.trees)){if(!path)continue;const a=I.current_tree.tree.find(x=>x.path===path);C("Actual directory identity: "+path,a?.type==="tree"&&a.mode==="040000"&&a.sha===t.sha);}
 const R=V("suffix3/ORIGINAL_BODY_RETENTION.json");
 C("All230 original payload bodies retained",R.count===230&&R.files.length===230&&R.all_preserved===true);
 E("Retention original membership",R.files.map(x=>x.path).sort(),Object.keys(base).sort());
 for(const r of R.files){C("Original body retained by exact Git identity: "+r.path,base[r.path].sha===r.pin.git_blob&&base[r.path].size===r.pin.bytes&&same(P.payload_pins[r.retained_at],r.pin));}
 const changed=Object.keys(base).filter(k=>P.payload_pins[k].git_blob!==base[k].sha).sort(),added=Object.keys(P.payload_pins).filter(k=>!base[k]).sort(),deleted=Object.keys(base).filter(k=>!P.payload_pins[k]).sort();
 E("Exact18 changed paths",changed,P.payload_delta.changed.slice().sort());E("Exact103 additions",added,P.payload_delta.added.slice().sort());E("No original deletion",deleted,[]);C("Bounded delta cardinalities",changed.length===18&&added.length===103);
 const manifest=V("payload_manifest.json");E("Manifest raw identity",pinText(F("payload_manifest.json")),P.manifest);
 E("Strict manifest membership",Object.keys(manifest.files).sort(),Object.keys(P.payload_pins).filter(x=>x!=="payload_manifest.json").sort());
 for(const[path,pin]of Object.entries(manifest.files)){C("Manifest exact member: "+path,pin.bytes===P.payload_pins[path].bytes&&pin.sha256===P.payload_pins[path].sha256);}
 const D=V("CONTROLLER_DELTA.json"),working={};
 function initial(path){if(Object.hasOwn(working,path))return working[path];return F(hist+path)??F(path);}
 function step(r,path){
  const before=initial(path);C("Recipe input body available: "+r.label,typeof before==="string");
  E("Recipe input pin: "+r.label,pinText(before),r.input);
  let after;
  if(r.kind==="exact_offset_utf16"){C("Exact offset old text: "+r.label,before.slice(r.offset,r.offset+r.before.length)===r.before);after=before.slice(0,r.offset)+r.after+before.slice(r.offset+r.before.length);C("Exact inverse offset: "+r.label,after.slice(0,r.offset)+r.before+after.slice(r.offset+r.after.length)===before);}
  else{const hits=[];let pos=0;while(true){const n=before.indexOf(r.before,pos);if(n<0)break;hits.push(n);pos=n+Math.max(1,r.before.length);}E("Exact replacement occurrence count: "+r.label,hits.length,r.count);if(r.before_offsets_utf16)E("Exact replacement offsets: "+r.label,hits,r.before_offsets_utf16);after=before.split(r.before).join(r.after);const offsets=r.after_offsets_utf16||hits;let inverse=after;for(const off of [...offsets].reverse()){C("Inverse exact inserted text: "+r.label,inverse.slice(off,off+r.after.length)===r.after);inverse=inverse.slice(0,off)+r.before+inverse.slice(off+r.after.length);}E("Whole exact inverse: "+r.label,inverse,before);}
  E("Recipe output pin: "+r.label,pinText(after),r.output);working[path]=after;
 }
 for(const r of D.source_recipes){if(r.kind==="whole_file_by_retained_body"){if(r.before)E("Retained whole-file input: "+r.label,P.payload_pins[r.before_path],r.before);E("Whole-file current output: "+r.label,P.payload_pins[r.after_path],r.after);}else step(r,r.path);}
 for(const r of [...D.control_recipes,...D.support_recipes])step(r,r.path);
 for(const[path,raw]of Object.entries(working))E("Exact final changed executable/source body: "+path,raw,F(path));
 let adapter=F("construction/prior_tenseven_prefix_binding.py");
 working["prefix-derived"]=adapter;
 for(const r of D.prefix_adapter_recipes)step(r,"prefix-derived");
 E("Complete51-recipe prefix adapter",working["prefix-derived"],F("physical4_prefix_binding.py"));
 E("Expected recipe counts",[D.source_recipes.length,D.control_recipes.length,D.support_recipes.length,D.prefix_adapter_recipes.length],[18,54,5,51]);
 const py=JSON.parse(I.python_report_raw);
 E("Genuine saved actual Python report",pinText(I.python_report_raw),corePin(P.actual_python_report));
 E("Actual Python report body is retained",I.python_report_raw,F("suffix3/ACTUAL_PYTHON_REPORT.json"));
 E("Actual Python program is retained",I.python_program_raw,F("suffix3/author_data_check.py"));
 C("Actual prior Python255/70 and no native claim",py.check_count===255&&py.checks.length===255&&py.checks.every(x=>typeof x==="string"&&x.length)&&py.protected_function_count===70&&py.native_executions===0&&!py.controller_main_invoked&&!py.runtime_or_native_helper_invoked);
 for(const name of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","accepted_context_binding.py","save_job_outcomes.py"])C("Whole inherited component unchanged: "+name,P.payload_pins[name].git_blob===base[name].sha);
 for(const label of py.protected_functions){const[path,name]=label.split("::");const current=pyFunctions(F(path)),old=pyFunctions(F(hist+path)??F(path));C("Independent protected lexical function identity: "+label,typeof current[name]==="string"&&current[name]===old[name]);}
 const gate=F("physical_four_gate.py"),oldGate=F(hist+"physical_four_gate.py"),engine=F("successor_gate.py");
 const start='            records.append(h.run_stage("compile",',end='            axioms = h.parse_axioms';
 const dispatch=gate.slice(gate.indexOf(start),gate.indexOf(end));
 C("Exact686-byte native dispatch",dispatch===oldGate.slice(oldGate.indexOf(start),oldGate.indexOf(end))&&pinText(dispatch).bytes===686);
 C("Exact2118-byte stage function",pinText(pyFunctions(engine).run_stage+"\n").bytes===2118);
 C("Hosted native loop only current3",gate.includes("for index, row in enumerate(rows):")&&gate.includes('h.require(h.NATIVE_PROCESSES == 9,')&&gate.includes('"native_processes": 9'));
 const prefixCode=F("physical4_prefix_binding.py");
 E("Prefix data-only imports",[...prefixCode.matchAll(/^import (\w+)$/gm)].map(x=>x[1]),["hashlib","json"]);
 C("No prefix process/network/dynamic-code path",!/\b(?:subprocess|urllib|requests|eval|exec|compile|__import__)\s*[.(]/.test(prefixCode));
 C("No unresolved prefix stub",!prefixCode.includes("PENDING_ACTUAL_ROOT_PHYSICAL4_R2_PREFIX1_ADMISSION"));

 const input=V("input.json"),authority=V("SOURCE_AUTHORITIES.json"),old=V("ACCEPTED_CONTEXTS.json"),prefix=V("ACCEPTED_PREFIX.json"),projection=V("PREPARATION_PROJECTION.json");
 const expectedModules=["P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming","P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet","P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn"];
 const oldOrder=["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.QNineCarryLocalControl","P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore","P196.Direct196Nongrowth.ElevenFiveFourMirroredNext"];
 const scope={new_module_count:3,new_endpoint_count:6,new_native_processes:9,old_module_count:4,old_native_processes:0,project_import_closure_count:7};
 E("Exact new3/full6/9 old4/zero-native/closure7 scope",P.scope,scope);E("Input scope",input.scope,scope);
 E("Only three unaccepted suffix targets",input.modules.map(x=>x.module),expectedModules);E("Proposal module order",P.module_order,expectedModules);
 E("Original old3 preserved",old.semantic_order,oldOrder.slice(0,3));E("Copied prefix1 exact",prefix.prefix_order,oldOrder.slice(3));E("Actual old4 dependency union",input.dependencies,{...old.dependencies,...prefix.dependencies});
 E("Actual inherited runtime metadata",input.runtime,old.runtime);E("Toolchain remains original",input.toolchain,old.toolchain);E("Checker commit remains original",input.checker_commit,old.checker_commit);
 for(const[field,file]of [["accepted_imports","ACCEPTED_CONTEXTS.json"],["source_authorities","SOURCE_AUTHORITIES.json"],["accepted_prefix","ACCEPTED_PREFIX.json"]])E("Exact input authority binding: "+field,input[field],{spec_file:file,spec:pinText(F(file))});
 E("Source authority module order",authority.module_order,expectedModules);E("Source endpoint counts",[...authority.endpoint_counts,...P.endpoint_counts],[2,2,2,2,2,2]);
 const reviews=new Set(),fullTypes=[],sourceReceipt={schema:"p196-r91-physical-four-suffix-three-source-review-bindings-v1",status:"ALL_3_CURRENT_SOURCES_6_FULL_AUDITS_AND_3_REVIEW_RECORDS_VALIDATED_NO_NATIVE",module_count:3,full_endpoint_count:6,independent_review_record_count:3,modules:[],native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
 for(let i=0;i<3;i++){
  const a=authority.modules[i],row=input.modules[i],name=row.module;
  E("Canonical current row: "+name,a.canonical_row,row);E("Current origin mapping: "+name,row.source_origin,input.source_origins[name]);
  const packet=V(a.packet_file),meta=V(a.metadata_file),src=F(a.source_file),audit=F(a.audit_file);
  for(const[k,file]of [["packet",a.packet_file],["source",a.source_file],["audit",a.audit_file],["metadata",a.metadata_file]])E("Source-authority exact raw "+k+": "+name,pinText(F(file)),a[k]);
  C("Current actual immutable source origin: "+name,row.original_source_commit===null&&row.source_origin.packet_blob===a.packet.git_blob);
  for(const pointer of a.source_packet_body_pointers)E("Source packet whole body: "+name+" "+pointer.join("/"),at(packet,pointer),src);
  for(const pointer of a.audit_packet_body_pointers)E("Audit packet whole body: "+name+" "+pointer.join("/"),at(packet,pointer),audit);
  for(const key of ["module","imports","endpoints","audit_header","type_examples","audit_layout","audit_query_order"])E("Full public metadata "+key+": "+name,meta[key],row[key]);
  E("Current source metadata",meta.source,a.source);E("Current audit metadata",meta.audit,a.audit);E("Current packet metadata",meta.source_packet,a.packet);
  C("Current source/audit row identity: "+name,row.source_bytes===a.source.bytes&&row.source_sha256===a.source.sha256&&row.audit_bytes===a.audit.bytes&&row.audit_sha256===a.audit.sha256);
  E("Literal source imports: "+name,importNames(src),row.imports);E("Literal imported audit module: "+name,importNames(audit),[name]);
  E("Complete two-example audit rendered byte exactly: "+name,auditOf(row),audit);
  C("Two full typed examples and two axiom queries: "+name,row.endpoints.length===2&&row.type_examples.length===2&&(audit.match(/^example(?:\s|:|$)/gm)||[]).length===2&&(audit.match(/^#print axioms /gm)||[]).length===2);
  C("Source local strict options: "+name,src.includes("set_option autoImplicit false")&&src.includes("set_option maxHeartbeats 4000000")&&!/\bsorry\b|\badmit\b|\bunsafe\s+(?:def|theorem)\b/.test(src));
  const rb=[];let sb=false,ab=false;
  for(const r of a.reviews){const review=V(r.file);E("Current independent authority exact pin: "+name,pinText(F(r.file)),r.pin);E("Independent verdict: "+name,at(review,r.status_pointer),r.expected_status);
   for(const[k,v]of Object.entries(r.identity_fields))E("Independent identity "+k+": "+name,review[k],v);
   const rc=at(review,r.checks_pointer),rf=at(review,r.findings_pointer);
   C("Complete passing review cardinality: "+name,rc.length===r.declared_check_count&&rf.length===r.declared_finding_count);
   if(r.checks_format.kind==="passing_check_name_strings")C("Passing check strings: "+name,rc.every(x=>typeof x==="string"&&x.length>0));else C("Passing check records: "+name,rc.every(x=>x[r.checks_format.field]===r.checks_format.value));
   for(const p of r.source_pin_pointers){E("Reviewed current source hash: "+name,at(review,p),a.source.sha256);sb=true;}
   for(const p of r.audit_pin_pointers){E("Reviewed unchanged full audit hash: "+name,at(review,p),a.audit.sha256);ab=true;}
   rb.push(r.pin.git_blob);reviews.add(r.pin.git_blob);
  }
  C("Current source and full audit both reviewed: "+name,sb&&ab);E("Current review chain origin: "+name,row.source_origin.review_blobs,rb);
  sourceReceipt.modules.push({module:name,source:a.source,audit:a.audit,packet:a.packet,review_blobs:rb,full_endpoint_count:2});
  row.endpoints.forEach((endpoint,j)=>fullTypes.push({module:name,endpoint,full_type_example:row.type_examples[j],source:a.source,audit:a.audit}));
 }
 C("Three distinct active independent source reviews",reviews.size===3);
 E("Exact reviewed current repair packet",authority.modules[0].packet.git_blob,"be7d2de2a4ed8c33d4511e2273b7550f898d45b0");
 E("Exact current132+10 source authority",authority.modules[0].reviews[0].pin.git_blob,"15092d3341700291511f573dd15b752d8b04bade");
 for(let i=1;i<3;i++){const short=expectedModules[i].split(".").at(-1);C("Later source and audit unchanged: "+short,P.payload_pins["sources/"+short+".lean.txt"].git_blob===base["sources/"+short+".lean.txt"].sha&&P.payload_pins["audits/"+short+".lean.txt"].git_blob===base["audits/"+short+".lean.txt"].sha);}
 const allSources={};for(const n of oldOrder)allSources[n]=F("accepted-source-reference/"+n.replaceAll(".","/")+".lean.txt");
 for(const a of authority.modules)allSources[a.module]=F(a.source_file);
 const todo=expectedModules.slice(),closure=new Set();
 while(todo.length){const n=todo.pop();if(closure.has(n))continue;C("Exact reachable source exists: "+n,typeof allSources[n]==="string");closure.add(n);todo.push(...importNames(allSources[n]).filter(x=>x.startsWith("P196.")));}
 E("Exact seven-module reachable import closure",[...closure].sort(),[...expectedModules,...oldOrder].sort());
 C("Accepted MirroredNext not a new target",!expectedModules.includes(oldOrder[3])&&input.modules.every(x=>x.module!==oldOrder[3]));
 for(const[path,pin]of Object.entries(old.evidence))E("Preserved old3 original evidence binding: "+path,P.payload_pins[path],pin);
 C("Original old3 zero-native context",projection.accepted_context_receipt.semantic_old_count===3&&projection.accepted_context_receipt.native_processes===0&&projection.accepted_context_receipt.dependency_compilations===0&&projection.accepted_context_receipt.dependency_replays===0);
 for(const n of old.semantic_order){const material=old.materials[n].material;E("Exact old source reference: "+n,pinText(allSources[n]),corePin(material[".lean"]));}
 const admission=V(prefix.root_admission.file),peer=V(prefix.independent_review.file),orig=V(prefix.original_control_file),runControl=V(prefix.original_run_control_file),origInput=V(prefix.original_input_file),aggregate=V(prefix.original_root_result_file),item=prefix.modules[0],result=V(item.result_file);
 const acceptedPin={bytes:20741,sha256:"cd327a4891bb6a750157f51413c0605be3398e898dc53fa186a3b2b44a380ce3",git_blob:"7a7546a5cc439f909b9339d7135aebafef64ac1f"};
 E("Genuine separate Root7a754 acceptance raw binding",pinText(F(prefix.root_admission.file)),acceptedPin);E("Proposal actual acceptance binding",P.actual_prefix_admission.pin,acceptedPin);
 C("Root acceptance actual status/identity",admission.schema==="p196-root-mirrored-next-original-prefix1-acceptance-v1"&&admission.status==="ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT"&&admission.candidate===P.expected_existing_branch_head&&admission.run_id===51965751021&&admission.job_id===160668996244&&admission.attempt===1);
 E("Original prepared/run control semantic equality",orig,runControl);E("Original input rows match prepared",orig.modules,origInput.modules);E("Original input dependencies match prepared",orig.dependencies,origInput.dependencies);
 E("Original four-target/full8 scope",orig.modules.map(x=>x.endpoints.length),[2,2,2,2]);E("Original old3 identity",orig.dependencies,old.dependencies);
 C("Whole original mixed outcome retained",aggregate.status==="FAILED"&&aggregate.failed_module===orig.modules[1].module&&aggregate.native_processes===4&&aggregate.accepted_modules.length===1);
 const a0={...aggregate.accepted_modules[0]};delete a0.result_path;delete a0.result_sha256;E("Original successful prefix complete result",result,a0);
 E("Original aggregate result hash",aggregate.accepted_modules[0].result_sha256,pinText(F(item.result_file)).sha256);
 E("Root whole original module result pin",admission.original_module_result,pinText(F(item.result_file)));
 E("Root all full2 literal intended types",admission.full_type_examples,orig.modules[0].type_examples);E("Root original3 stage table",admission.original_stage_table,result.records);
 E("Root accepted source exact",admission.source,item.source);E("Root accepted object exact",admission.object,item.object);E("Root accepted full2 audit exact",admission.audit,item.audit);
 E("Root original old3 context",admission.old3_context,old.dependencies);E("Root exact original runtime",orig.runtime,old.runtime);
 E("Root original prepared bytes",admission.original_prepared_control,pinText(F(prefix.original_control_file)));E("Root original run bytes",admission.original_run_control,pinText(F(prefix.original_run_control_file)));
 E("Original result binds prepared control raw hash",result.control_sha256,admission.original_prepared_control.sha256);
 E("Original module control projection",V(item.control_file),orig.modules[0]);
 E("Original source identity",pinText(allSources[item.module]),item.source);E("Original full2 audit",pinText(F(item.audit_file)),item.audit);
 E("Original exact full audit renderer",F(item.audit_file),auditOf(orig.modules[0]));
 E("Original old3 snapshot with empty prior targets",V(item.dependency_file),{original_dependencies:old.dependencies,accepted_prior_targets:[],dependency_compilations:0,dependency_replays:0});
 E("Genuine independent original prefix482 report pin",pinText(F(prefix.independent_review.file)),admission.independent_original_review);
 C("Original peer482 complete acceptance proposal",peer.check_count===482&&peer.checks.length===482&&peer.checks.every(x=>x.passed===true)&&peer.failure_count===0&&peer.finding_count===22);
 E("Original peer complete result",peer.proposal.original_result,result);
 C("Root actually replayed peer482 independently",admission.root_independent_replay.status==="PASS_ROOT_EXECUTED_INDEPENDENT_PYTHON_EXACT_REPORT"&&admission.root_independent_replay.execution.exit_code===0&&admission.root_independent_replay.checks===482);
 E("Original standard axiom endpoint set",Object.keys(result.axioms).sort(),orig.modules[0].endpoints.slice().sort());
 for(const[e,axioms]of Object.entries(result.axioms))E("Original standard logical axioms: "+e,axioms,["propext","Classical.choice","Quot.sound"]);
 const work="/home/runner/work/_temp/r91-mirrored-physical-four-run/work",modPath=item.module.replaceAll(".","/"),compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean",checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker";
 const commands={compile:[compiler,"-DwarningAsError=true","-j1","-o",work+"/"+modPath+".olean",work+"/"+modPath+".lean"],replay:[checker,"-v",item.module],audit:[compiler,"-DwarningAsError=true","-j1","/home/runner/work/_temp/"+item.original_audit_path]};
 for(let i=0;i<3;i++){const stage=["compile","replay","audit"][i],record=result.records[i],s=item.stages[stage];E("Original "+stage+" complete receipt",V(s.receipt),record);E("Original "+stage+" exact argv",record.command,commands[stage]);E("Original "+stage+" unchanged limits",record.limits,{cpu_seconds:1200,memory_bytes:8589934592,wall_seconds:1200});C("Original "+stage+" actual success and object identity",record.exit_code===0&&record.status==="PASS"&&record.object_sha256===item.object.sha256&&record.object_bytes===item.object.bytes&&record.source_sha256===item.source.sha256&&record.audit_source_sha256===item.audit.sha256&&record.cwd===work&&record.LEAN_PATH===work&&record.LEAN_NUM_THREADS==="1");E("Original "+stage+" raw log binding",pinText(F(s.log)).sha256,record.log_sha256);E("Original "+stage+" dependency snapshot",record.dependency_reuse_sha256,pinText(F(item.dependency_file)).sha256);if(i>0)E("Original "+stage+" same object input",record.input_object_sha256,item.object.sha256);}
 C("Source autoImplicit option separate from original argv",allSources[item.module].includes("set_option autoImplicit false")&&!commands.compile.includes("-DautoImplicit=false"));
 const custody=V(prefix.custody.manifest_file);E("Original whole77 custody manifest pin",pinText(F(prefix.custody.manifest_file)),prefix.custody.manifest);
 const exact=custody.members.filter(x=>x.status==="EXACT"),absent=custody.members.filter(x=>x.status==="ABSENT");
 C("All46 exact and31 absent statuses retained",custody.members.length===77&&new Set(custody.members.map(x=>x.path)).size===77&&exact.length===46&&absent.length===31);
 for(const x of exact){const path="original-physical4-r2/actual/"+x.path;E("Whole original export identity: "+x.path,P.payload_pins[path],corePin(x));}
 for(const x of absent)C("Original missing export remains absent: "+x.path,!Object.hasOwn(P.payload_pins,"original-physical4-r2/actual/"+x.path));
 E("Actual original binary readback authority",corePin(admission.root_binary_full_readback),item.object);
 C("Root real binary readback qualification",admission.root_binary_full_readback.status==="PASS_WHOLE_ACTUAL_GIT_BINARY_READBACK"&&admission.root_binary_full_readback.commit===item.material[".olean"].commit&&admission.root_binary_full_readback.path===item.material[".olean"].path);
 E("Root failed EightOne original result retained",admission.excluded.failed_original_result,V(prefix.preserved_failure.result_file));
 E("Root failed EightOne compile retained",admission.excluded.failed_original_compile,V(prefix.preserved_failure.compile_receipt_file));
 E("Final two original modules excluded",admission.excluded.unattempted_modules,orig.modules.slice(2).map(x=>x.module));
 C("No new original-provider acquisition",prefix.custody.original_log_acquisitions===1&&prefix.custody.original_archive_acquisitions===0&&P.provider_original_acquisitions===0);
 const dependency={status:"ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",source_sha256:item.source.sha256,object_sha256:item.object.sha256,acceptance_source_commit:prefix.original_candidate,acceptance_workflow_run:prefix.original_run,acceptance_result_sha256:pinText(F(item.result_file)).sha256,acceptance_audit_sha256:item.audit.sha256,root_acceptance_sha256:acceptedPin.sha256,original_batch_index:0,original_batch_module_count:4,original_batch_full_endpoint_count:8,original_accepted_prefix_count:1,dependency_compilations:0,dependency_replays:0};
 E("Current genuine copied prefix dependency",prefix.dependencies[item.module],dependency);

 E("Current old3 receipt equals original actual receipt",projection.accepted_context_receipt,V(prefix.original_context_receipt_file));
 const oldCopyPath=Object.keys(P.payload_pins).find(k=>k.startsWith("original-physical4-r2/actual/")&&k.endsWith("/provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json"));
 C("Original old3 copy receipt present",!!oldCopyPath);E("Current old3 copy projection unchanged",projection.copy_receipt_projection,V(oldCopyPath));
 const computedPrefixValidation={
  schema:"p196-physical4-r2-original-prefix1-validation-v1",
  status:"EXACT_ROOT_ADMITTED_ORIGINAL_PREFIX1_VALIDATED_NO_NATIVE",
  original_candidate:prefix.original_candidate,original_workflow_run:prefix.original_run,
  original_workflow_job:prefix.original_job,original_attempt:1,
  original_module_count:4,original_full_endpoint_count:8,original_control_sha256:pinText(F(prefix.original_control_file)).sha256,
  original_aggregate_status:"FAILED",original_attempted_stages:4,
  semantic_prefix_count:1,full_endpoint_count:2,original_successful_stage_count:3,root_admission:acceptedPin,
  original_custody:{manifest:pinText(F(prefix.custody.manifest_file)),original_exact_count:46,original_absent_count:31,original_log_acquisitions:1,original_archive_acquisitions:0},
  semantic_prefix_modules:prefix.prefix_order,
  bindings:[{index:0,module:item.module,source:item.source,object:item.object,audit:item.audit,
   result:pinText(F(item.result_file)),full_endpoint_count:2,original_context_count:3,
   original_source_packet:orig.modules[0].source_origin.packet_blob,
   original_source_reviews:orig.modules[0].source_origin.review_blobs,
   original_result_status:result.status,original_native_stages:3,reused_native_stages:0,trace:null,axioms:result.axioms}],
  base_old_context:{count:3,native_processes:0},failed_module_excluded:orig.modules[1].module,
  dependency_compilations:0,dependency_replays:0,native_processes:0,provider_proof_archives_downloaded:0};
 E("Independent complete original-prefix validation projection",projection.prefix_validation,computedPrefixValidation);
 const prefixFiles={};for(const[suffix,role]of [[".lean","source"],[".olean","object"]]){const m=item.material[suffix];E("Actual prefix source/object descriptor: "+suffix,corePin(m),item[role]);prefixFiles["work/"+modPath+suffix]={module:item.module,suffix,...item[role],commit:m.commit,path:m.path};}
 const computedPrefixCopy={schema:"p196-physical4-r2-original-prefix1-copy-receipt-v1",status:"EXACT_ORIGINAL_PREFIX_SOURCE_OBJECT_BYTES_COPIED",root_admission:acceptedPin,original_candidate:prefix.original_candidate,original_workflow_run:prefix.original_run,semantic_old_module_count:1,copied_file_count:2,trace_file_count:0,files:prefixFiles,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
 E("Independent prefix source/object copy projection",projection.prefix_copy,computedPrefixCopy);
 const staged={},preparedBodies={};
 function add(path,raw){C("Prepared member is unique: "+path,!Object.hasOwn(staged,path));const p=pinText(raw);staged[path]={bytes:p.bytes,sha256:p.sha256};preparedBodies[path]=raw;}
 function addDescriptor(path,d){C("Copied original member is unique: "+path,!Object.hasOwn(staged,path));staged[path]={bytes:d.bytes,sha256:d.sha256};}
 for(const name of ["physical_four_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","accepted_context_binding.py","source_authority_binding.py","physical4_prefix_binding.py"])add(name,F(name));
 for(const n of old.semantic_order)for(const[suffix,d]of Object.entries(old.materials[n].material))addDescriptor("work/"+n.replaceAll(".","/")+suffix,d);
 for(const[suffix,d]of Object.entries(item.material))addDescriptor("work/"+modPath+suffix,d);
 for(const a of authority.modules){const row=a.canonical_row;add("work/"+row.module.replaceAll(".","/")+".lean",F(a.source_file));add(row.audit_path,F(a.audit_file));}
 const sourceRequired=new Set(["SOURCE_AUTHORITIES.json"]);for(const a of authority.modules){for(const k of[a.packet_file,a.source_file,a.audit_file,a.metadata_file])sourceRequired.add(k);for(const r of a.reviews)sourceRequired.add(r.file);}
 for(const k of [...sourceRequired].sort())if(!k.startsWith("sources/")&&!k.startsWith("audits/"))add("provenance/"+k,F(k));
 for(const k of Object.keys(old.evidence).sort())add("provenance/"+k,F(k));
 const prefixRequired=new Set([...Object.keys(prefix.evidence),prefix.root_admission.file]);
 for(const k of [...prefixRequired].sort())add("provenance/"+k,F(k));
 for(const k of ["input.json","ACCEPTED_CONTEXTS.json","ACCEPTED_PREFIX.json"])add("provenance/"+k,F(k));
 for(const[k,v]of [
  ["ACCEPTED_CONTEXT_VALIDATION.json",projection.accepted_context_receipt],
  ["ACCEPTED_IMPORT_COPY_RECEIPT.json",projection.copy_receipt_projection],
  ["PHYSICAL4_PREFIX_VALIDATION.json",computedPrefixValidation],
  ["PHYSICAL4_PREFIX_COPY_RECEIPT.json",computedPrefixCopy],
  ["SOURCE_VALIDATION.json",sourceReceipt]])add("provenance/"+k,jsonText(v));
 const ordered=Object.fromEntries(Object.keys(staged).sort(componentOrder).map(k=>[k,staged[k]]));
 E("Entire prepared file set independently reconstructed",ordered,P.prepared_staged_files);
 const control={schema:"p196-r91-physical-four-suffix-three-control-v1",status:input.status,modules:input.modules,
  dependencies:input.dependencies,accepted_imports:input.accepted_imports,source_authorities:input.source_authorities,
  accepted_prefix:input.accepted_prefix,toolchain:input.toolchain,checker_commit:input.checker_commit,runtime:input.runtime,
  source_origins:input.source_origins,dependency_compilations:0,dependency_replays:0,files:ordered};
 const controlRaw=jsonText(control);
 E("Independent exact Python-compatible prepared control",controlRaw,P.prepared_control_raw);
 E("Prepared control installed example exact",F("PREPARED_CONTROL.json"),controlRaw);
 E("52891-byte prepared control independent pin",pinText(controlRaw),P.prepared_control);
 C("Prepared file table excludes control itself",!Object.hasOwn(ordered,"control.json"));
 E("Exact actual Python Path component order",Object.keys(ordered),Object.keys(JSON.parse(P.prepared_control_raw).files));
 C("No unaccepted new object staged",expectedModules.every(n=>!Object.hasOwn(ordered,"work/"+n.replaceAll(".","/")+".olean")));
 E("Exactly nine copied old material files",Object.keys(ordered).filter(k=>oldOrder.some(n=>k.startsWith("work/"+n.replaceAll(".","/")+"."))).length,9);
 const fixtureMap=Object.fromEntries(py.binary_descriptor_fixtures.map(x=>[x.name,x.pin]));
 C("Five descriptor fixtures explicitly not actual bodies",py.binary_descriptor_fixtures.length===5&&py.binary_descriptor_fixtures.every(x=>x.actual_body_read===false));
 for(const n of old.semantic_order)for(const[suffix,d]of Object.entries(old.materials[n].material))if(suffix!==".lean")E("Qualified immutable descriptor fixture: "+n+suffix,fixtureMap[n+suffix],corePin(d));
 E("Qualified new prefix object fixture",fixtureMap[item.module+".olean"],item.object);
 E("Saved actual Python prepared-control result",py.prepared_control,P.prepared_control);
 const M=V("construction/INPUT_MANIFEST.json");E("Real Python exact original input pin retained",py.input,M.author_python_input);
 C("Real Python input size remains bounded",py.input.bytes===2801190&&py.input.sha256==="395f289a9f806126fec11a509d4434233e21d11967ab90e23af85e806df291ac");
 const repro=JSON.parse(I.author_reproduction_report_raw);
 C("Saved author1160 complete reproduction report is qualified",repro.check_count===1160&&repro.checks.length===1160&&repro.checks.every(x=>x.passed===true)&&repro.failure_count===0);
 E("Saved author reproduction proposal pin",repro.proposal,pinText(jsonText(P)));
 C("No unread binary fixtures in production adapters",!prefixCode.includes("DescriptorFixture")&&!F("accepted_context_binding.py").includes("DescriptorFixture"));
 const render=F("workflow.template.yml").replaceAll("__PAYLOAD_MANIFEST_SHA256__",P.manifest.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",P.prepared_control.sha256);
 E("Exact frozen workflow rendering",render,P.workflow.content);E("Workflow full raw pin",pinText(render),corePin(P.workflow));
 C("Workflow bash pipefail behavior remains explicit",render.includes("defaults:\n  run:\n    shell: bash\n"));
 C("Workflow fixed210-minute budget",render.includes("timeout-minutes: 210"));
 C("Workflow read-only scoped permissions",render.includes("permissions:\n  contents: read\n  actions: read\n")&&!render.includes("contents: write"));
 C("Workflow fixed accepted runtime artifact",render.includes("/actions/artifacts/17786433755/zip")&&render.includes("sudo mkdir -p /workspace/scratch/ffba608bf883\n          sudo chown"));
 C("Workflow no automatic native rerun",!render.includes("workflow_run:")&&!render.includes("workflow_dispatch:")&&render.includes("cancel-in-progress: false"));
 C("Workflow preserves actual failure evidence",render.includes("if: always()")&&render.includes("save_job_outcomes.py")&&render.includes("export_console_evidence.py")&&render.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 const exporter=F("export_console_evidence.py"),allow=exporter.slice(exporter.indexOf("ALLOWLIST = ("),exporter.indexOf("\n)\n",exporter.indexOf("ALLOWLIST = ("))+3);
 const allowPaths=[...allow.matchAll(/^\s*\("([^"]+)",\s*(\d+)\),/gm)].map(x=>({path:x[1],max_bytes:Number(x[2])}));
 C("Exact65-entry literal export allowlist",allowPaths.length===65&&new Set(allowPaths.map(x=>x.path)).size===65);
 C("Old accepted object is not a new exported target",allowPaths.every(x=>!x.path.includes("/ElevenFiveFourMirroredNext.olean")&&!x.path.includes("/00-ElevenFiveFourMirroredNext/")));
 for(let i=0;i<3;i++){const short=expectedModules[i].split(".").at(-1),stem="r91-mirrored-physical-four-run/modules/"+String(i).padStart(2,"0")+"-"+short+"/";for(const suffix of ["ImportedAudit.lean","result.json","evidence/control.json","evidence/dependency-reuse.json","evidence/compile.json","evidence/compile.log","evidence/replay.json","evidence/replay.log","evidence/audit.json","evidence/audit.log"])C("Exact new-target outcome export: "+short+"/"+suffix,allowPaths.some(x=>x.path===stem+suffix));}
 C("No current candidate/ref/native claim in author proposal",P.candidate===null&&P.root_tree===null&&P.native_executions===0&&P.ref_mutations===0&&P.provider_original_acquisitions===0);
 C("Root sole activation and collection",P.activation_owner==="/root"&&P.original_collection_owner==="/root"&&P.independent_review_metadata_outside_payload===true);
 const findings=[
 "The independently reconstructed payload has333 files and97 Git trees; actual Git tree75b79574 matches every leaf and directory.",
 "All230 prior bodies remain at their current paths or exact history paths. The current delta is18 modified and103 added paths, with no deletion.",
 "Only EightOne, FourNineInlet and SevenFiveReturn are current native targets. They each carry two complete literal endpoint examples.",
 "Genuinely admitted MirroredNext remains copy-only. The original four-module/full8 mixed outcome, failed EightOne and final two unattempted modules remain explicit.",
 "The exact Root7a754 acceptance and prior independent482 original review are mandatory. A collector record or unsigned proposed result cannot substitute.",
 "Original prepared and exported run controls are compared as JSON values while their distinct raw identities are separately pinned.",
 "Original module result.control_sha256 binds the prepared control raw bytes; original per-module control equals the original first row.",
 "Original source-local autoImplicit false is preserved and is distinguished from the actual native argv, which has no separate autoImplicit argument.",
 "All3 source authorities and their132+10,117+18,99+19 independent reviews bind the current source and complete full2 audits.",
 "The sole EightOne source delta is the reviewed33-byte zero-add normalization; its full2 audit and both later source/audit pairs are unchanged.",
 "Source policy, stage engine, runtime hydrator, old-context validator and outcome writer remain whole-byte exact.",
 "All70 protected Python function spans match; the native dispatch remains686 bytes and the stage helper2118 bytes.",
 "The new prefix adapter is data-only, with hashlib/json imports and no process, network, compiler or dynamic-code calls.",
 "The adapter binds the original46 exact exports and31 absences, three same-object successful stages, old3 context, Root binary readback and standard axioms.",
 "The immutable original object is restored through exact Git descriptors and verified at runtime before native work. No original object body was read or replayed by this reviewer.",
 "The author real-Python255-check report and program were fetched and bound. The host is offline, so no independent Python execution is claimed.",
 "Five binary/trace descriptor fixtures in the isolated author data check are explicit. Production pin/fetch/copy paths retain real-byte checks and contain no fixture substitution.",
 "The independent prepared-control reconstruction reproduces52891 bytes/SHA2add61c9 using Python Path component ordering.",
 "The prepared membership includes exactly nine old material files, excludes control.json from its own table, and contains no prebuilt new target objects.",
 "The fixed8GiB/1200-second/thread1/warning-as-error policy, pinned accepted runtime and210-minute workflow budget are unchanged.",
 "The workflow retains explicit bash, read-only permissions, exact branch scope and always-on original outcome/export/artifact preservation.",
 "The65-entry exporter addresses only the three current targets and their indexed original outcomes; copied MirroredNext is not relabeled a new proof.",
 "An attempted giant author reconstruction was interrupted by a shared Functions reset before verdict. It was not repeated or counted; the bounded independent checks and actual installed tree are the present review basis.",
 "The unreferenced candidate85449a52 has required acceptance primaryee4dfb followed by canonicalbba4d8. Root alone owns its fresh branch guard, activation and original intake."
 ];
 return{schema:"p196-physical4-suffix3-independent-controller-review-v1",status:"PASS_CURRENT_SUFFIX3_CONTROLLER_ROOT_ACTIVATION_PENDING",reviewer:"/root/verification_route",controller_author:"/root/support_witness_lean",
  proposal:pinText(jsonText(P)),transfer:I.transfer_pin,baseline_transfer:I.baseline_transfer_pin,
  candidate:{sha:I.candidate.sha,tree:I.candidate.tree.sha,ordered_parents:I.candidate.parents.map(x=>x.sha),activation_performed_by_reviewer:false},
  payload_file_count:333,payload_tree:calculated.root,tree_count:Object.keys(calculated.trees).length,
  check_count:checks.length,checks,failure_count:0,finding_count:findings.length,findings,
  scope,modules:expectedModules,old_modules:oldOrder,full_endpoint_table:fullTypes,
  prepared_control:P.prepared_control,prepared_file_count:Object.keys(ordered).length,manifest:P.manifest,workflow:corePin(P.workflow),
  source_authorities:authority.modules.map(a=>({module:a.module,source:a.source,audit:a.audit,packet:a.packet,reviews:a.reviews.map(r=>r.pin)})),
  prefix_admission:acceptedPin,source_or_controller_corrections:[],
  author_real_python:{report:pinText(I.python_report_raw),program:pinText(I.python_program_raw),checks:255,protected_functions:70,independent_rerun:false,qualification:py.qualification},
  read_scope:{inline_bodies:75,selected_fresh_immutable_raw_reads:I.raw_reads.length,all333_leaf_identities_from_actual_tree:true,all230_retention_identities_from_actual_baseline_tree:true,closed_original_log_reacquired:false,original_binary_read:false},
  execution:{pure_javascript_data_checks:true,python_execution_by_reviewer:false,native_executions:0,provider_original_acquisitions:0,ref_mutations:0},
  interrupted_author_reconstruction:{status:"NO_VERDICT_RUNTIME_REPLACED",completed_check_count_claimed:0,repeated:false},
  required_activation_guards:{expected_existing_branch_head:P.expected_existing_branch_head,required_primary:P.required_primary_parent,review_archive_outside_payload:true,activation_owner:"/root"}
 };
}
