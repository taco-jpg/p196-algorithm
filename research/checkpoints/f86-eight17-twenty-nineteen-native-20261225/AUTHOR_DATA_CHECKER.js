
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

function verifyNativePreparation(input){
 const checks=[];const ok=(id,value,detail=null)=>{checks.push({id,pass:!!value,...(detail===null?{}:{detail})});};
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const f=input.files,J=p=>JSON.parse(f[p]),hp=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob_sha1:sha1(utf8("blob "+b.length+"\0").concat(b))};};
 ok("hash.empty",hp("").sha256==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
 ok("hash.abc",hp("abc").sha256==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"&&hp("").git_blob_sha1==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
 const rows=input.baseline_rows,git=new Map(input.baseline_tree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
 ok("baseline.count",rows.length===1330&&git.size===1330&&!input.baseline_tree.truncated);
 for(const r of rows){const a=git.get(r.path);ok("baseline.git."+r.path,!!a&&a.sha===r.git_blob_sha1&&a.mode===r.mode&&a.size===r.bytes);ok("baseline.sha."+r.path,/^[a-f0-9]{64}$/.test(r.sha256)&&r.mode==="100644");}
 ok("baseline.tree",treeFromFiles(rows).sha==="deaae1544731b29df8be08be64e8bfaba012ea6a");
 for(const r of input.current_body_rows){const b=f[r.path];ok("current.body."+r.path,typeof b==="string"&&eq(hp(b),{bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1}));}
 for(const [prefix,inv] of Object.entries(input.source_inventories)){for(const r of inv){ok("source.packet."+prefix+"/"+r.path,eq(hp(f[prefix+"/"+r.path]),{bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1})&&r.mode==="100644");}}
 const p=input.config,old=J("original43/gate_pins.json"),manifest=J("accepted_imports.json"),oldManifest=J("original43/accepted_imports.json"),claim=J("ACTUAL_NATIVE_CLAIM.json").task;
 ok("scope.exact",eq(p.new_scope,{accepted_inputs:44,new_modules:2,new_endpoints:2,native_stages:6}));
 ok("scope.disabled",p.enabled===false&&p.activation_blockers.length===2&&J("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_INDEPENDENT_CONTROL_REVIEW");
 ok("limits.exact",eq(p.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
 ok("claim.exact",eq(claim,{taskId:"p196-r64-eight17-twenty-nineteen-native-44-2-2",agentNumber:64,owner:"bowen",fence:1,expiresAt:1798278300998,status:"active",resultEventId:null,updatedAt:1798277400998})&&p.native_task_fence===1);
 ok("review.descriptor",eq(p.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:hp(f["INDEPENDENT_CONTROL_REVIEW.json"]).sha256}));
 ok("closure.descriptor",eq(p.closure,{file:"accepted_imports.json",sha256:hp(f["accepted_imports.json"]).sha256,expected_import_count:44}));
 ok("runtime.unchanged",eq(p.runtime,old.runtime)&&hp(f["runtime_manifest.json"]).sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9");
 for(const n of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"]){ok("helper.exact."+n,f[n]===f["original43/"+n]&&hp(f[n]).sha256===old.files[n]);}
 const ignored=new Set(["purpose","accepted_roots","imports","eleventh33_extension_authority"]);
 ok("manifest.other_keys",eq(Object.fromEntries(Object.entries(manifest).filter(([k])=>!ignored.has(k))),Object.fromEntries(Object.entries(oldManifest).filter(([k])=>!ignored.has(k)))));
 ok("manifest.schema",manifest.schema==="p196-r71-global-accepted-provider-manifest-v1"&&manifest.enabled===true&&eq(manifest.pending_roots,[])&&eq(manifest.context_conflicts,[])&&eq(manifest.pending_producers,[]));
 ok("manifest.old43",eq(manifest.imports.slice(0,43),oldManifest.imports)&&manifest.imports.length===44);
 const row=J("ELEVENTH33_REUSE_RECORD.json"),acc=J("admitted33/ROOT_NATIVE_ACCEPTANCE.json"),run=J("admitted33/run.json");
 ok("manifest.append",eq(manifest.imports[43],row)&&eq(manifest.accepted_roots,[row.module]));
 ok("admission.genuine_hash",hp(f["admitted33/ROOT_NATIVE_ACCEPTANCE.json"]).sha256==="814b91a08e8ad60507b6e6a6535f28ffec32803d9bd68eb2191cac00a0f35aad");
 ok("admission.status",acc.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT"&&acc.accepted_by==="root64"&&acc.P196_status==="UNDECIDED");
 ok("admission.original_run",eq(acc.original_run,{run_id:51916256586,job_id:160512746735,attempt:1,head:"c0eb07ac3de13e0832eaa9f5e7927c053346be78",artifact_id:17899850844,joblog_acquisitions:1,artifact_acquisitions:1}));
 ok("admission.run_pins",run.pins_sha256===hp(f["original43/gate_pins.json"]).sha256&&run.status==="passed"&&eq(run.runtime,p.runtime)&&eq(acc.runtime,p.runtime));
 ok("admission.scope",eq(run.scope,{accepted_inputs:43,new_modules:1,new_endpoints:1,native_stages:3})&&run.native_processes_started===3&&run.native_launch_attempts===3&&run.targets.length===1&&run.stages.length===3);
 ok("admission.old_counts",run.old_source_compilations===0&&run.old_replays===0&&run.canonical_key_updates===0&&run.version_probes===0&&run.canonical_activation===false);
 ok("admission.unknowns",run.original_compiler_binary_sha256===null&&run.original_full_std_inventory===null&&run.original_unknown_runtime_fields_preserved===true&&row.original_acceptance.trace_provider===null&&row.original_acceptance.original_provider_replay_key===null&&row.original_acceptance.original_canonical_replay_key===null);
 for(const role of ["source","object"]){const v=row[role];ok("admission.provider."+role,v.kind==="repository_file"&&v.commit==="f4ff8a053b57dd1362899579f9dc40cc27cca0ae"&&v.original_mode===420&&v.sha256===acc[role].sha256&&v.bytes===acc[role].bytes&&/selected_originals\/r64-eight17-eleventh-native\//.test(v.path));}
 for(const [i,s] of run.stages.entries()){const pc=s.postcheck;ok("admission.stage."+i,s.stage===["compile","official_replay","imported_audit"][i]&&s.status==="passed"&&s.returncode===0&&hp(f["admitted33/"+s.log]).sha256===s.log_sha256);ok("admission.postcheck."+i,pc.status==="passed"&&pc.accepted_import_count===43&&pc.actual_link_count===43&&eq(pc.restored_objects,{status:"passed",count:43})&&eq(pc.failures,[])&&eq(pc.mode_failures,[])&&pc.runtime.status==="passed"&&pc.runtime.actual_entries===5151&&pc.runtime.actual_records_sha256===pc.runtime.expected_records_sha256);}
 const eps=J("ENDPOINTS.json").endpoints;
 ok("targets.exact_order",eq(p.targets.map(t=>t.module),["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwentySupport","P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenNineteenSupport"]));
 for(const [i,t] of p.targets.entries()){
  const e=eps[i],a=p.source_authorities[t.module],rv=J(a.file),src=f[t.source_file],aud=f[t.audit_file],marker="theorem "+t.endpoints[0].split(".").pop(),st=src.split(marker)[1].split(" := by")[0],at=aud.split("\nexample")[1].split(" :=")[0],pt=J(a.source_packet+"/PUBLIC_TYPES.json");
  ok("target.source."+i,hp(src).bytes===t.source_bytes&&hp(src).sha256===t.source_sha256&&src===f[a.source_packet+"/draft/"+t.module.split(".").pop()+".lean.txt"]);
  ok("target.audit."+i,hp(aud).bytes===t.audit_bytes&&hp(aud).sha256===t.audit_sha256&&aud===f[a.source_packet+"/draft/FullTypeAudit.lean.txt"]);
  ok("source.review."+i,hp(f[a.file]).bytes===a.bytes&&hp(f[a.file]).sha256===a.sha256&&rv.schema===1&&rv.status==="PASS_UNCOMPILED"&&rv.candidate.commit===a.candidate_commit&&rv.module===t.module&&rv.endpoint===t.endpoints[0]&&rv.source.sha256===t.source_sha256&&rv.audit.sha256===t.audit_sha256&&eq(rv.exact_source_scope,{new_modules:1,endpoints:1}));
  ok("source.bindings."+i,hp(f[a.bindings_file]).sha256===a.bindings_sha256&&hp(f[a.bindings_file]).bytes===a.bindings_bytes);
  ok("source.types."+i,e.literal_type===st&&e.audit_literal_type===at&&rv.complete_source_type===st&&rv.complete_literal_audit_type===at&&rv.full_declaration===marker+st&&pt.full_type===st&&pt.full_literal_type===at);
  ok("source.telescope."+i,e.public_telescope===rv.public_telescope&&st.startsWith(e.public_telescope)&&at.startsWith(e.public_telescope)&&rv.original_binders===17&&rv.original_premises===14&&rv.conclusion_implications===5&&(e.public_telescope.match(/\([A-Za-z][A-Za-z0-9_]* :/g)||[]).length===17&&(e.public_telescope.match(/\(h[A-Za-z0-9_]* :/g)||[]).length===14);
  ok("source.input44."+i,eq(J(a.source_packet+"/INPUT_BINDINGS.json").inputs,manifest.imports));
 }
 ok("tuple.only_deleted",eps[0].literal_support.length===20&&eps[1].literal_support.length===19&&eq(eps[1].literal_support,eps[0].literal_support.filter(r=>!eq(r,[17,4,9,1])))&&eps[0].public_telescope===eps[1].public_telescope);
 const cl=J("EXACT_SOURCE_CLOSURE.json"),g=cl.graph,modules=Object.fromEntries(manifest.imports.map(r=>[r.module,r]));
 ok("graph.scope",eq([cl.accepted_inputs,cl.pending_inputs,cl.new_modules,cl.endpoints,cl.total_nodes,cl.project_edges,cl.standard_edges],[44,0,2,2,46,82,5]));
 ok("graph.accepted",eq(cl.accepted_graph,Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports]))));
 const reached=new Set(),active=new Set();let cycle=false,missing=false;
 function visit(n){if(n==="Std")return;if(active.has(n)){cycle=true;return;}if(reached.has(n))return;if(!g[n]){missing=true;return;}active.add(n);for(const d of g[n])visit(d);active.delete(n);reached.add(n);}
 for(const t of p.targets)visit(t.module);
 ok("graph.closed_reachable",!cycle&&!missing&&reached.size===46&&Object.keys(g).length===46&&Object.values(g).flat().filter(n=>n!=="Std").length===82&&Object.values(g).flat().filter(n=>n==="Std").length===5);
 const available=new Set(Object.keys(modules));for(const [i,t]of p.targets.entries()){ok("graph.order."+i,!available.has(t.module)&&t.source_imports.every(n=>available.has(n)));available.add(t.module);}
 const pending=J("source_nineteen/INPUT_BINDINGS.json").pending_dependencies[0],resolution=J("TARGET_DEPENDENCY_RESOLUTION.json");
 ok("pending.unmodified",eq(resolution.historical_pending_descriptor,pending)&&pending.object===null&&pending.native_acceptance===null&&pending.trace===null&&pending.canonical_replay_key===null&&resolution.current_native_acceptance===null);
 for(const file of ["CONTROLLER_DELTA.json","WORKFLOW_DELTA.json"]){const d=J(file);let s=f[d.current_file];ok("delta.after."+file,eq(hp(s),d.after));for(const z of [...d.groups].reverse())for(const at of [...z.offsets_after].reverse()){ok("delta.span."+file+"."+at,s.slice(at,at+z.new.length)===z.new);s=s.slice(0,at)+z.old+s.slice(at+z.new.length);}ok("delta.inverse."+file,s===f[d.baseline_file]&&eq(hp(s),d.before));}
 const cd=J("CONFIG_DELTA.json");let pc=JSON.parse(JSON.stringify(p));for(const d of [...cd.groups].reverse()){if(d.old_present)pc[d.key]=d.old;else delete pc[d.key];}const po=JSON.parse(JSON.stringify(old));delete po.files;ok("config.inverse",eq(pc,po));
 const ctrl=f["run_gate.py"],work=f["WORKFLOW.yml"],start=ctrl.indexOf("        def stage("),end=ctrl.indexOf('        need(len(record["targets"])',start),unit=ctrl.slice(start,end);
 ok("native.unit",hp(unit).bytes===3921&&hp(unit).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 ok("native.first_failure",unit.includes('raise RuntimeError("Actual stage failure: " + label)')&&unit.includes('stage(target, "compile"')&&unit.includes('stage(target, "official_replay"')&&unit.includes('stage(target, "imported_audit"'));
 ok("native.scope_literal",ctrl.includes('len(record["targets"]) == 2 and len(record["stages"]) == 6')&&ctrl.includes('record["native_processes_started"] == 6')&&ctrl.includes('len(objects) == 2'));
 ok("native.no_old_main",ctrl.includes('original.validate_original_authority(prior, prior_pins, helper, restore)')&&!ctrl.includes("original.main(")&&!ctrl.includes("original.preflight("));
 ok("claim.strict_code",ctrl.includes('claim["fence"] == 1')&&ctrl.includes('pins["native_task_fence"] == 1'));
 ok("postcheck.restore_failure",ctrl.includes('if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"'));
 ok("postcheck.mode_failure",ctrl.includes('if result["mode_failures"]:\n            result["status"] = "failed"'));
 ok("postcheck.runtime_failure",ctrl.includes('if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"'));
 ok("workflow.route",work.includes("branches: ["+p.proposed_branch+"]")&&work.includes("refs/heads/"+p.proposed_branch)&&work.includes(p.proposed_workflow));
 ok("workflow.outer",work.includes("timeout-minutes: 150")&&6*1200/60+30===150);
 ok("workflow.before_provider",work.indexOf(' --check')>=0&&work.indexOf(' --check')<work.indexOf("gh api repos/"));
 ok("workflow.before_native",work.indexOf("run_gate.py")<work.indexOf("Restore the exact previously exported runtime"));
 ok("workflow.sealed_projection",work.indexOf("with zipfile.ZipFile(out,'w'")<work.indexOf("text_targets={")&&work.includes("total>16*1024*1024"));
 ok("workflow.no_refs",!/\b(?:git push|gh api.*(?:git\/refs|actions\/workflows.*dispatch))\b/.test(work)&&work.includes("contents: read")&&work.includes("actions: read"));
 for(const t of p.targets)ok("workflow.target."+t.module,work.includes(t.module.replaceAll(".","/")+".olean")&&work.includes(t.source_sha256)&&work.includes(t.audit_sha256));
 return {schema:1,status:checks.every(r=>r.pass)?"PASS_AUTHOR_DATA_ONLY":"FAILED_AUTHOR_DATA_ONLY",checks:checks.length,failed:checks.filter(r=>!r.pass),rows:checks,qualification:"Pure JavaScript DATA verification only. No Python AST, controller/helper, Lean/checker, model, provider or ref invocation; no independent approval."};
}
