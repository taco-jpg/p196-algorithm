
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

function reviewHostedSuffix15(input){
 const p=JSON.parse(input.proposal_raw),t=JSON.parse(input.transfer_raw),py=JSON.parse(input.python_report_raw),checks=[];
 function ck(name,value,details){checks.push({name,passed:!!value,...(details===undefined?{}:{details})});if(!value)throw Error(name);}
 function same(a,b){return canon(a)===canon(b);}
 function pinOf(f){return{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob};}
 function hashBody(f,label){ck("Raw content exists "+label,typeof f.content==="string");ck("Exact raw body "+label,same(pinText(f.content),pinOf(f)));}
 function treeFromFiles(files){
  const root={};
  for(const[n,f]of Object.entries(files)){const a=n.split("/");let d=root;for(const s of a.slice(0,-1))d=d[s]??(d[s]={});d[a[a.length-1]]={sha:f.git_blob,blob:true};}
  const out=[];
  function walk(dir,path){
   const es=Object.entries(dir).map(([name,v])=>v.blob?{name,type:"blob",mode:"100644",sha:v.sha}:{name,type:"tree",mode:"40000",sha:walk(v,path?path+"/"+name:name)});
   es.sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
   const pieces=es.map(e=>{const head=utf8((e.type==="tree"?"40000":"100644")+" "+e.name+"\0"),raw=new Uint8Array(head.length+20);raw.set(head);for(let j=0;j<20;j++)raw[head.length+j]=parseInt(e.sha.slice(j*2,j*2+2),16);return raw;});
   const body=new Uint8Array(pieces.reduce((a,b)=>a+b.length,0));let at=0;for(const part of pieces){body.set(part,at);at+=part.length;}
   const h=utf8("tree "+body.length+"\0"),whole=new Uint8Array(h.length+body.length);whole.set(h);whole.set(body,h.length);const sha=sha1(whole);
   out.push({path,sha,entries:es});return sha;
  }
  return{root:walk(root,""),records:out};
 }
 const proposalPin=pinText(input.proposal_raw);
 ck("Exact complete joined frozen proposal",same(proposalPin,{bytes:13607638,sha256:"40bd09a26d3e3e70d97cef677a859eeb5705aad0142f158225e793df0cb5c7bb",git_blob:"8b54e6c6c5cdd4e80e809c8af96460e744366d5d"}));
 ck("Genuine transfer identity",pinText(input.transfer_raw).git_blob==="2e4180df0e4d6076cef0f2c560ec9a8d62d49a7e");
 ck("All twelve parts genuinely named with full readback",t.parts.length===12&&t.parts.every((v,i)=>v.index===i&&v.created&&v.full_readback));
 ck("Whole proposal remains computed-only Git",t.full_proposal.full_blob_created===false&&t.full_proposal.computed_git_only===true);
 ck("Transfer complete bytes and hashes",same(proposalPin,pinOf(t.full_proposal))&&t.parts.reduce((a,b)=>a+b.bytes,0)===proposalPin.bytes);
 const scope={new_modules:15,full_endpoints:17,new_native_stages:45,old_modules:62,old_selected_files:129,old_native_stages:0,project_closure:77};
 ck("Exact authorized suffix scope",same(scope,p.scope)&&same(scope,t.scope));
 ck("No candidate/ref/native/provider mutation",p.candidate===null&&p.ref_action===false&&p.native_action===false&&p.provider_original_action===false);
 ck("Root-owned isolated branch",p.config.branch==="research/serotine91-actual-paired-suffix-fifteen-hosted-20261224"&&p.config.activation_owner==="/root");
 ck("Actual prefix custody is primary parent",p.config.primary_parent==="654a9abb763f86e20650aba2bcfcb14492d71b2f");
 ck("Exact preceding local gate",p.baseline_transfer==="88c38cfef3467be94a1162b4b874b98ccd220f06"&&p.baseline_payload_tree==="3e3f7c692616080fec558d0aeab20ac68bd707d3");
 const paths=Object.keys(p.files).sort();
 ck("Exact208 current payload members",paths.length===208&&p.payload_files===208);
 let embedded=0,referenced=0;
 for(const[n,f]of Object.entries(p.files)){
  ck("Safe relative member "+n,!n.startsWith("/")&&!n.split("/").some(x=>!x||x==="."||x===".."));
  if(typeof f.content==="string"){hashBody(f,n);embedded++;}
  else {ck("Honest accepted binary reference "+n,f.content===null&&f.body_embedded===false&&f.reference_kind==="PINNED_ACCEPTED_FILE_COPY_ONLY"&&/\.(olean|trace)$/.test(n));referenced++;}
 }
 ck("Exactly141 embedded texts and67 deferred binary bodies",embedded===141&&referenced===67);
 for(const[n,f]of Object.entries(p.history.changed_payload_files))hashBody(f,"history/"+n);
 for(const[n,f]of Object.entries(p.support))hashBody(f,"support/"+n);
 hashBody(p.history.original_control,"history/original_control");
 const prior=JSON.parse(p.support.LOCAL_CONTROLLER_REVIEW.content);
 ck("Exact genuine independent local2299 report",pinOf(p.support.LOCAL_CONTROLLER_REVIEW).git_blob==="a188e6ae38781e2f901e156f4ba6eae2ebdebedf"&&prior.check_count===2299&&prior.rejection_count===3&&prior.finding_count===20);
 ck("Original source authority remains be200",JSON.stringify(prior.source_review).includes("be200787169b1c699e59621bbeedf9a90dd80552"));
 const oldManifestRaw=p.history.changed_payload_files["payload_manifest.json"].content,oldManifest=JSON.parse(oldManifestRaw),manifest=JSON.parse(p.files["payload_manifest.json"].content);
 ck("Original local manifest independent hash",pinText(oldManifestRaw).git_blob==="68c3a6054e6e371cd5f7caf2b0c9951da910ef57");
 const oldMap={...oldManifest.files,"payload_manifest.json":pinText(oldManifestRaw)};
 ck("Complete baseline map reconstructed from original manifest",same(oldMap,p.baseline_byte_map)&&Object.keys(oldMap).length===208);
 const changes=paths.filter(n=>!same(pinOf(p.files[n]),oldMap[n]));
 const expectedChanged=["actual_paired_gate.py","archive_inventory.py","frozen_input_binding.py","payload_manifest.json","save_job_outcomes.py","workflow.template.yml"].sort();
 ck("Only six allowed payload changes",same(changes,expectedChanged));
 ck("No payload members added or removed",same(paths,Object.keys(oldMap).sort()));
 for(const n of paths){
  if(changes.includes(n))ck("Exact changed baseline retained "+n,same(pinOf(p.history.changed_payload_files[n]),oldMap[n]));
  else ck("Original member unchanged "+n,same(pinOf(p.files[n]),oldMap[n]));
 }
 ck("All20 source bodies retained",paths.filter(n=>/^targets\/[^/]+\/source\.lean\.txt$/.test(n)).length===20);
 ck("All20 full audit bodies retained",paths.filter(n=>/^targets\/[^/]+\/ImportedAudit\.lean\.txt$/.test(n)).length===20);
 ck("All20 original ENDPOINTS retained",paths.filter(n=>/^targets\/[^/]+\/ENDPOINTS\.json$/.test(n)).length===20);
 for(const n of paths.filter(n=>n.startsWith("targets/")||n.startsWith("work/")))ck("No source/audit/old-material edit "+n,same(pinOf(p.files[n]),oldMap[n]));
 const nt=treeFromFiles(p.files),ot=treeFromFiles(oldMap);
 ck("Exact complete current Git tree independently constructed",nt.root===p.payload_tree&&nt.root==="196e95ae56f88ff438ee3360ab83e6d877c29114");
 ck("Exact original local Git tree reconstructed",ot.root===p.baseline_payload_tree);
 ck("All31 directory records match",p.trees.length===31&&nt.records.length===31);
 for(const r of nt.records){const actual=p.trees.find(x=>x.path===r.path);ck("Exact tree record "+(r.path||"<root>"),actual&&same(actual,r));}
 ck("Manifest contains exactly207 nonself entries",Object.keys(manifest.files).length===207&&same(Object.keys(manifest.files).sort(),paths.filter(n=>n!=="payload_manifest.json")));
 for(const[n,f]of Object.entries(manifest.files))ck("Manifest current file pin "+n,same(f,pinOf(p.files[n])));
 const om=JSON.parse(oldManifestRaw),nm=JSON.parse(p.files["payload_manifest.json"].content);
 const md=Object.keys(nm).filter(k=>k!=="files"&&!same(nm[k],om[k]));
 ck("Only accurate metadata policy text changes",same(md.sort(),["copy_policy","review_metadata_policy"]));
 ck("Correct208 membership text",nm.review_metadata_policy==="Independent review/publication metadata must remain outside this exact208-file membership");
 ck("Correct129 old copied files text",nm.copy_policy==="Copy admitted old62 as129 selected files: original old57/119 plus Root-admitted first5/10; zero old native");
 ck("Exactly22 narrow text recipes",p.delta.recipes.length===22);
 for(const n of [...new Set(p.delta.recipes.map(r=>r.path))]){
  let v=p.history.changed_payload_files[n].content;
  const rs=p.delta.recipes.filter(r=>r.path===n);
  for(const r of rs){
   ck("Recipe before "+r.ordinal,same(pinText(v),r.before));
   ck("Unique recorded occurrence count "+r.ordinal,v.split(r.old).length-1===r.occurrences);
   const pos=[];let k=v.indexOf(r.old);while(k>=0){pos.push(k);k=v.indexOf(r.old,k+r.old.length);}
   ck("Exact recorded original positions "+r.ordinal,same(pos,r.original_positions));
   v=v.split(r.old).join(r.new);ck("Recipe after "+r.ordinal,same(pinText(v),r.after));
  }
  ck("Complete forward recipe "+n,v===p.files[n].content);
  for(const r of rs.slice().reverse())v=v.split(r.new).join(r.old);
  ck("Complete inverse recipe "+n,v===p.history.changed_payload_files[n].content);
 }
 const controlRaw=p.support.PREPARED_CONTROL.content,control=JSON.parse(controlRaw),originalControlRaw=p.history.original_control.content,oc=JSON.parse(originalControlRaw);
 ck("Hosted expected control exact",pinText(controlRaw).git_blob==="8e50ec422d24fc9b2d384cc661849e76c22639c3");
 ck("Exact original local control pin",pinText(originalControlRaw).git_blob==="6563ede83355b4555dff828b3d4e52deb742480d");
 const inverse=JSON.parse(controlRaw);inverse.branch="LOCAL_ROOT_ONLY_ACTUAL20_R3_SUFFIX15";inverse.payload_manifest=pinText(oldManifestRaw);
 for(const n of changes)inverse.files[n]=oldMap[n];
 ck("Whole original control raw bytes reproduced by narrow inverse",JSON.stringify(inverse,null,2)+"\n"===originalControlRaw);
 ck("Current225 selected entries plus control is226",Object.keys(control.files).length===225&&p.prepared_files===226);
 ck("Scope current and original identical",same(control.scope,scope)&&same(oc.scope,scope));
 ck("Fifteen current rows exact original suffix5..19",control.modules.length===15&&control.modules.every((r,i)=>r.index===i&&r.original_index===i+5));
 ck("All17 complete audited endpoints retained",control.modules.reduce((n,r)=>n+r.full_endpoint_count,0)===17&&new Set(control.modules.flatMap(r=>r.endpoints)).size===17);
 ck("All source origins/full examples unchanged",same(control.modules,oc.modules)&&same(control.source_plan,oc.source_plan)&&same(control.current_accepted_api_bindings,oc.current_accepted_api_bindings));
 ck("Old62 descriptors/source/order unchanged",control.old_order.length===62&&same(control.old_order,oc.old_order)&&same(control.dependencies,oc.dependencies)&&Object.keys(control.dependencies).length===62);
 ck("No accepted prefix in new target list",control.new_order.every(n=>!control.old_order.includes(n)));
 const oldFiles=paths.filter(n=>n.startsWith("work/"));
 ck("129 exact old selected files;62source62object5trace",oldFiles.length===129&&oldFiles.filter(n=>n.endsWith(".lean")).length===62&&oldFiles.filter(n=>n.endsWith(".olean")).length===62&&oldFiles.filter(n=>n.endsWith(".trace")).length===5);
 const prefix=JSON.parse(p.files["provenance/ACCEPTED_LOCAL_PREFIX5.json"].content);
 ck("Exact original first5 admission payload",typeof prefix.root_admission.content==="string"&&same(pinText(prefix.root_admission.content),control.root_prefix_admission)&&control.root_prefix_admission.git_blob==="c0b64df5bc70ffe6b71574886aea09ec5d29011e");
 ck("Original first5 are last5 copied dependencies",same(control.old_order.slice(-5),prefix.completed_order)&&same(control.new_order,prefix.remaining_order));
 const custody=JSON.parse(p.support.PREFIX_CUSTODY_BINDING.content);
 ck("Later actual custody binding remains separate",pinText(p.support.PREFIX_CUSTODY_BINDING.content).git_blob==="1cd47fd1e777ce392240e58b5aae09e276309012"&&custody.actual_custody_commit===p.config.primary_parent&&same(custody.admission,control.root_prefix_admission));
 for(const obj of custody.original_objects)ck("Later genuinely published prefix object "+obj.module,same(pinOf(obj),control.dependencies[obj.module].object));
 ck("No old native stages",control.dependency_compilations===0&&control.dependency_replays===0&&control.dependency_audits===0&&control.scope.old_native_stages===0);
 const driver=p.files["actual_paired_gate.py"].content,oldDriver=p.history.changed_payload_files["actual_paired_gate.py"].content;
 function block(s){const start=s.indexOf('            records.append(h.run_stage("compile",'),end=s.indexOf("            axioms =",start);if(start<0||end<0)throw Error("Native block markers");return s.slice(start,end);}
 ck("Whole686 native block unchanged",block(driver)===block(oldDriver)&&pinText(block(driver)).git_blob==="d710b30e5b33686c0fdab07a1006b7f6aaa08aca");
 function fn(s,n){const at=s.indexOf("\ndef "+n+"(");const start=at>=0?at+1:s.startsWith("def "+n+"(")?0:-1;if(start<0)throw Error("Function "+n);const tail=s.slice(start),end=tail.slice(1).search(/\n(?:def |if __name__)/);return(end<0?tail:tail.slice(0,end+1)).trimEnd()+"\n";}
 ck("Whole2118 run_stage accepted helper unchanged",pinText(fn(p.files["successor_gate.py"].content,"run_stage")).git_blob==="3c2e6b3470bc02babcb41ac9e3ed7653fb22d9a7");
 for(const n of["successor_gate.py","consumer_runtime_hydrate.py","prepare_actual_paired.py","lean_source.py"])ck("Whole accepted executable preserved "+n,same(pinOf(p.files[n]),oldMap[n]));
 const binding=p.files["frozen_input_binding.py"].content;
 ck("Only branch identity changes in source/copy binding",binding.replace('BRANCH = "'+p.config.branch+'"',"BRANCH = 'LOCAL_ROOT_ONLY_ACTUAL20_R3_SUFFIX15'")===p.history.changed_payload_files["frozen_input_binding.py"].content);
 ck("Byte-reading copy path retained",binding.includes('observed = {name: file_pin(Path(root) / name) for name in selected}')&&binding.includes('require(observed == selected, "Actual old copied bytes differ'));
 ck("Prepared control must be exact actual reconstruction",driver.includes('binding.require(binding.dumps(expected_control) == control_raw, "Actual prepared control reconstruction differs")'));
 ck("Actual copy receipt must match generated bytes",driver.includes('generated["evidence/OLD62_COPY_RECEIPT.json"] == binding.dumps(actual_copy)'));
 ck("Fresh new objects required",driver.includes('"New object already present before native execution"')&&driver.includes('"New target object must be absent"'));
 ck("Compile/replay/audit same-object guard",driver.includes('"Target object changed between proof stages"')&&driver.includes('h.require(result["native_processes"] == 3'));
 ck("Exactly45 fresh native stages required",driver.includes('h.require(h.NATIVE_PROCESSES == 45'));
 ck("Failed module and completed prefix retained",driver.includes('"completed_records": records')&&driver.includes('"accepted_modules": accepted')&&driver.includes('"uncompleted_modules": MODULES[len(accepted):]'));
 ck("Honest hosted explicit mode replaces local",driver.includes('mode.add_argument("--execute-hosted", action="store_true")')&&!driver.includes("--execute-local"));
 ck("Exact hosted runtime paths",driver.includes('rt = Path("/workspace/scratch/ffba608bf883/native_runtime")')&&driver.includes('args.compiler = rt / "runtime/toolchain/bin/lean"')&&driver.includes('args.checker = rt / "runtime/checker/.lake/build/bin/lean4checker"')&&driver.includes('args.runtime_receipt = rt / "export_evidence/export_receipt.json"'));
 ck("Runtime pins remain original accepted36",same(control.runtime,oc.runtime)&&control.runtime.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&control.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 ck("Standard resources unchanged",same(control.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,jobs:1}));
 const wf=p.support.WORKFLOW.content,template=p.files["workflow.template.yml"].content;
 ck("Workflow exact pin",pinText(wf).git_blob==="89607202af992e22f084903a978052af816b6e72");
 const rendered=template.replaceAll("__PAYLOAD_MANIFEST_SHA256__",p.files["payload_manifest.json"].sha256).replaceAll("__PREPARED_CONTROL_SHA256__",p.support.PREPARED_CONTROL.sha256);
 ck("Exact rendered installed workflow",rendered===wf);
 ck("Only owned push branch selected",wf.includes("branches: ["+p.config.branch+"]")&&!wf.includes("workflow_dispatch"));
 ck("Read-only workflow permissions and explicit bash",wf.includes("permissions:\n  contents: read\n  actions: read")&&wf.includes("defaults:\n  run:\n    shell: bash")&&wf.includes("persist-credentials: false"));
 ck("Every shell step explicitly preserves pipe failure",(wf.match(/set -euo pipefail/g)||[]).length===5);
 ck("Preparation and actual preflight precede runtime and native",wf.indexOf("--prepare-only")<wf.indexOf("Restore the exact unchanged")&&wf.indexOf("Restore the exact unchanged")<wf.indexOf("--execute-hosted"));
 ck("Exact runtime artifact and narrow authorized setup",wf.includes("/actions/artifacts/17786433755/zip")&&wf.includes("sudo mkdir -p /workspace/scratch/ffba608bf883\n          sudo chown \"$USER\" /workspace/scratch/ffba608bf883")&&!wf.includes("chown -R"));
 ck("Always preserve outcomes/inventory/original ZIP",(wf.match(/if: always\(\)/g)||[]).length===3&&wf.includes("include-hidden-files: true")&&wf.includes("if-no-files-found: error")&&wf.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 ck("No native console-binary export or acceptance publisher",control.original_intake.console_binary_export===false&&control.original_intake.root_exclusive_acquisition===true&&!wf.includes("publish_acceptance"));
 ck("Installed workflow retained with original evidence",wf.includes('cp "$GITHUB_WORKSPACE/'+p.config.workflow_path+'" "$ACTUAL20_ORIGINAL/installed-workflow.yml"'));
 ck("Independent Python report full exact pin",pinText(input.python_report_raw).git_blob==="bdc543341656e625e75e9ce3c6f9a8fe6c792b40");
 ck("Independent actual Python207 and10 identity rejections",py.status==="PASS_DATA_ONLY"&&py.check_count===207&&py.executed_identity_rejections.length===10&&py.checks.every(r=>r.passed));
 ck("Actual Python testing remained data-only",py.native===0&&py.old_binary_reads===0&&py.provider_original_acquisitions===0&&py.ref_actions===0);
 ck("All review metadata remains outside strict payload",p.review_metadata_outside_payload&& !paths.some(n=>/INDEPENDENT_REVIEW|ROOT_BINDING/.test(n)));
 const findings=[
 "This is an independent review of the hosted adaptation. The genuine local2299+3+20 review remains unchanged and is reused for the original controller semantics.",
 "All208 payload identities were reconstructed.141 embedded UTF8 bodies were fully rehashed;67 accepted binary/trace references were checked against the genuine prior manifest, not reread as binary bodies.",
 "Exactly six payload files change. All202 others, including20 source/audit/endpoint groups,129 old selected files, helper/runtime/preparer bytes and source authorities, remain exact.",
 "Twenty-two recorded text recipes were checked forward and backward with original positions, occurrence counts and intermediate hashes. Manifest changes are current file pins and two accurate descriptive policies.",
 "Reversing only branch/payload-manifest/changed-file pins reproduces the entire original1558345-byte prepared control e854 exactly; hosted expected control1558373/3550fc is independently bound.",
 "Current native scope remains the fifteen original suffix modules,17 full endpoints and45 stages. Original20/full22 context is retained solely for source and original-prefix validation.",
 "The accepted first5 remain copied dependencies. Genuine c0b64 admission and later654a Git object custody are bound separately; the historical pending-publication wording is not rewritten.",
 "Hosted mode requires the assigned repository, push event, branch/ref,40-hex source SHA,numeric run identity and attempt1. All four success/failure record sites carry actual hosted identity.",
 "The runtime is the unchanged accepted36 compiler/checker/export manifest at its established hosted path.8GiB,1200-second limits,one thread and warningAsError remain exact.",
 "The compile/same-object replay/full-audit686-byte block and2118-byte run_stage are unchanged. No old dependency compiler,replay or audit command is introduced.",
 "The preparer and preflight still validate actual129 copied bodies and exact prepared-control bytes before runtime/native. Current reconstructed tests make no old binary-read credit.",
 "Dormant archive/outcome projections now use suffix indices0–14 and15/full17/old62, while retaining original indices5–19 and original20/full22 provenance.",
 "All raw logs, receipts, partial objects, installed workflow and completed prefix evidence are included in the always-uploaded original ZIP; Root exclusively owns its later acquisition and admission.",
 "Independent Python207 checks with10 identity rejections executed twice byte-exact from reconstructed cloud texts. They evaluated only ASTs,exact recipes,guard expressions and path projections.",
 "The oversized first local transport was rejected before process creation; identical text was transferred in bounded chunks. A reviewer tree-record comparison used040000 instead of the serialized40000 mode; the underlying Git tree already matched and no payload changed.",
 "Four historical compressed input parts for the earlier local2299 review remain unavailable. This hosted review uses the complete genuine current proposal and prior review anchors; it does not claim a new full replay of that lost40MB corpus.",
 "No source proof execution, accepted-object replay, provider-original acquisition, candidate/ref mutation or mathematical acceptance occurred. Root must still bind and activate the actual candidate and collect original outcomes."
 ];
 return{schema:"p196-independent-hosted-suffix15-controller-review-v1",status:"PASS_HOSTED_CONTROLLER_DELTA",reviewer:"/root/verification_route",controller_author:"/root/support_witness_lean",correction_required:false,
 proposal:proposalPin,transfer:pinText(input.transfer_raw),payload:{files:208,tree:nt.root,trees:31,embedded_texts:141,referenced_binary_files:67},scope,
 baseline:{transfer:p.baseline_transfer,payload_tree:ot.root,independent_review:pinOf(p.support.LOCAL_CONTROLLER_REVIEW),original_control:pinText(originalControlRaw)},
 control:pinText(controlRaw),manifest:pinOf(p.files["payload_manifest.json"]),workflow:pinOf(p.support.WORKFLOW),branch:p.config.branch,primary_parent:p.config.primary_parent,
 changed_paths:changes,exact_text_recipes:22,check_count:checks.length,checks,python_data:{report:pinText(input.python_report_raw),checks:207,rejections:10,whole_report_replay_exact:true},
 native_block:pinText(block(driver)),run_stage:pinText(fn(p.files["successor_gate.py"].content,"run_stage")),
 current_order:control.new_order,old_order:control.old_order,root_prefix_admission:control.root_prefix_admission,prefix_custody:pinOf(p.support.PREFIX_CUSTODY_BINDING),
 findings_count:findings.length,findings,native_processes:0,old_binary_reads:0,provider_original_requests:0,ref_actions:0,new_acceptance:false};
}
