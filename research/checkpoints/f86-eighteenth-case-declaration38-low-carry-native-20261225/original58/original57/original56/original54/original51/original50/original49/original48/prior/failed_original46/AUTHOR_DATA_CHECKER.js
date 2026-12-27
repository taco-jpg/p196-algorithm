"use strict";
// Pure DATA checker. Supply complete immutable UTF8 packet bodies as an object.
// This file performs no network, filesystem, subprocess, Lean, model, or original-provider operation.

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




function verifyQFourQOneTwoGate(d) {
 const checks=[],cache=new Map();
 const check=(label,value,detail)=>{checks.push({check:label,passed:!!value,...(detail===undefined?{}:{detail})});};
 const eq=(a,b)=>canon(a)===canon(b);
 const H=s=>{if(!cache.has(s))cache.set(s,pins(s));return cache.get(s);};
 const get=p=>{if(!Object.hasOwn(d.files,p))throw Error("Missing current DATA body: "+p);return d.files[p];};
 const J=p=>JSON.parse(get(p));
 check("SHA256 known vector",H("abc").sha256==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
 check("Git blob known vector",H("").git_blob_sha1==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
 check("exact proposed native scope",eq(d.scope,{accepted_inputs:46,new_modules:2,new_endpoints:2,native_stages:6}));
 check("unchanged per-process limits",eq(d.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
 const filePaths=Object.keys(d.files);
 check("current body paths are unique",new Set(filePaths).size===filePaths.length);
 for(const path of filePaths){
  check("safe current DATA path: "+path,!path.startsWith("/")&&!path.split("/").some(x=>x===".."||x==="."||!x||x.toUpperCase()==="TRANSFER_PRIVATE.JSON")&&!path.includes("\\"));
  check("complete current UTF8 body: "+path,typeof d.files[path]==="string");
 }
 check("entire original1448 rows retained",d.baseline_rows.length===1448);
 check("original1448 exact packet tree",treeFromFiles(d.baseline_rows).sha==="9e6a8b8c78f0ea5375a0b5dedea347c0cbe22dcc");
 const reused=new Map(d.reused.map(r=>[r.path,r]));
 for(const row of d.baseline_rows){
  const copy=reused.get("original44/"+row.path);
  check("unchanged original body: "+row.path,!!copy&&["bytes","sha256","git_blob_sha1","mode"].every(k=>copy[k]===row[k]));
 }
 const sourceRows=d.reused.filter(r=>r.path.startsWith("source_qone/")).map(r=>({...r,path:r.path.slice(12)}));
 check("entire reviewed117 source packet retained",sourceRows.length===117&&treeFromFiles(sourceRows).sha==="5c36aa36d1d140e197d10deab34caa221b448971");
 const qfourRows=sourceRows.filter(r=>r.path.startsWith("prior/qfour/")).map(r=>({...r,path:r.path.slice(12)}));
 check("exact nested42 QFour source packet retained",qfourRows.length===42&&treeFromFiles(qfourRows).sha==="91dba16a0a5e727d699b997e257d3e9b35eecb39");
 for(const r of sourceRows)check("unchanged genuine reviewed source body: "+r.path,r.mode==="100644"&&Number.isInteger(r.bytes)&&/^[0-9a-f]{64}$/.test(r.sha256)&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1));
 const controller=get("run_gate.py"),old=d.baseline_files["run_gate.py"],delta=J("CONTROLLER_DELTA.json");
 let forward=old,inverse=controller;
 for(const g of delta.groups){check("controller forward occurrence: "+g.label,forward.split(g.before).length-1===g.occurrences);forward=forward.split(g.before).join(g.after);}
 for(const g of [...delta.groups].reverse()){check("controller inverse occurrence: "+g.label,inverse.split(g.after).length-1===g.occurrences);inverse=inverse.split(g.after).join(g.before);}
 check("whole controller forward",forward===controller);
 check("whole controller inverse",inverse===old);
 check("controller baseline/current hashes",eq(H(old),{bytes:delta.baseline.bytes,sha256:delta.baseline.sha256,git_blob_sha1:delta.baseline.git_blob_sha1})&&eq(H(controller),{bytes:delta.current.bytes,sha256:delta.current.sha256,git_blob_sha1:delta.current.git_blob_sha1}));
 const native=s=>s.slice(s.indexOf("        def stage(target, stage_name, command, new_object=None):"),s.indexOf('        need(len(record["targets"])'));
 check("native3921 stage and loop exact",native(controller)===native(old)&&H(native(controller)).bytes===3921&&H(native(controller)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 const post=s=>s.slice(s.indexOf("    def postcheck(partial=None):"),s.indexOf("\n    save()\n    try:",s.indexOf("    def postcheck(partial=None):")));
 check("entire postcheck propagation unchanged",post(controller)===post(old));
 check("restored-root failure propagates",post(controller).includes('if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"'));
 check("mode failure propagates",post(controller).includes('if result["mode_failures"]:\n            result["status"] = "failed"'));
 check("runtime failure propagates",post(controller).includes('if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"'));
 check("postcheck save precedes need",post(controller).indexOf("save()")<post(controller).indexOf('need(result["status"] == "passed"'));
 for(const name of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"])check("unchanged current helper/runtime: "+name,get(name)===d.baseline_files[name]&&H(get(name)).sha256===d.baseline_pins.files[name]);
 const workflow=get("WORKFLOW.yml"),wd=J("WORKFLOW_DELTA.json");
 let wf=d.baseline_files["WORKFLOW.yml"],wi=workflow;
 for(const g of wd.groups){check("workflow forward occurrence: "+g.label,wf.split(g.before).length-1===g.occurrences);wf=wf.split(g.before).join(g.after);}
 for(const g of [...wd.groups].reverse()){check("workflow inverse occurrence: "+g.label,wi.split(g.after).length-1===g.occurrences);wi=wi.split(g.after).join(g.before);}
 check("workflow full forward and inverse",wf===workflow&&wi===d.baseline_files["WORKFLOW.yml"]);
 check("quoted colon step",workflow.includes('- name: "Verify QFour then QOneTwo: two new modules and two complete endpoints"'));
 check("outer150 covers six unchanged stages plus30minutes",workflow.includes("timeout-minutes: 150")&&150===6*1200/60+30);
 check("one exact current schema in workflow",workflow.includes("pins.get('schema')!='p196-r64-eight17-qfour-qonetwo-native-v1'"));
 check("mandatory workflow preflight before runtime acquisition",workflow.indexOf('--check')<workflow.indexOf("actions/artifacts/17786433755/zip"));
 check("archive sealed before byte projection",workflow.indexOf("with zipfile.ZipFile(out,'w'")<workflow.indexOf("with zipfile.ZipFile(out,'r'"));
 check("exact allowed new object count",workflow.match(/allowed_objects=\{[^\n]*\}/)?.[0].match(/\.olean/g)?.length===2);
 check("old proof archive exclusion remains",workflow.includes("path.suffix=='.olean' and name not in allowed_objects"));
 for(const t of d.targets)for(const role of ["source","audit"]){
  const body=get(t[role+"_file"]),wanted=t[role+"_sha256"];
  check("selected full "+role+": "+t.module,H(body).sha256===wanted&&H(body).bytes===t[role+"_bytes"]);
  check("workflow exact "+role+" projection pin: "+t.module,workflow.includes('"bytes":'+t[role+"_bytes"]+',"sha256":"'+wanted+'"'));
 }
 const manifest=J("accepted_imports.json"),baseline=d.baseline_manifest,hand=J("ACCEPTED46_HANDOFF.json"),rows=J("TWENTY_NINETEEN_REUSE_RECORDS.json").records;
 check("unchanged loader global schema/enabled",manifest.schema==="p196-r71-global-accepted-provider-manifest-v1"&&manifest.enabled===true);
 check("loader no pending roots/producers/conflicts",eq(manifest.pending_roots,[])&&eq(manifest.pending_producers,[])&&eq(manifest.context_conflicts,[]));
 check("exact44+2 genuine records",manifest.imports.length===46&&rows.length===2&&eq(manifest.imports,[...baseline.imports,...rows]));
 for(let i=0;i<44;i++)check("original accepted record including nulls/modes: "+baseline.imports[i].module,eq(manifest.imports[i],baseline.imports[i]));
 const changed=new Set(["purpose","accepted_roots","imports","twenty_nineteen_extension_authority"]);
 check("all other manifest authority/provider fields unchanged",eq(Object.fromEntries(Object.entries(manifest).filter(([k])=>!changed.has(k))),Object.fromEntries(Object.entries(baseline).filter(([k])=>!changed.has(k)))));
 const md=J("INPUT_MANIFEST_DELTA.json");let fm=JSON.parse(JSON.stringify(baseline)),im=JSON.parse(JSON.stringify(manifest));
 for(const g of md.groups){check("manifest before exact: "+g.key,eq(Object.hasOwn(fm,g.key)?fm[g.key]:null,g.before)&&Object.hasOwn(fm,g.key)===g.before_present);if(g.after_present)fm[g.key]=g.after;else delete fm[g.key];}
 for(const g of [...md.groups].reverse()){if(g.before_present)im[g.key]=g.before;else delete im[g.key];}
 check("manifest full forward and inverse",eq(fm,manifest)&&eq(im,baseline));
 check("exact46 handoff counts",hand.old_inputs===44&&hand.newly_reused_inputs===2&&hand.total_accepted_inputs===46&&hand.current46_manifest.sha256===H(get("accepted_imports.json")).sha256);
 const acc=J("admission20_19/ROOT_NATIVE_ACCEPTANCE.json"),run=J("admitted20_19/run.json");
 check("genuine complete root admission exact",H(get("admission20_19/ROOT_NATIVE_ACCEPTANCE.json")).sha256==="05b8d3b553e69ad632ef5778f69c2eb3fbefdd0a1e71a41ba5b9c06dbdeb8895"&&acc.schema===1&&acc.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT"&&acc.accepted_by==="root64");
 check("actual original6-stages/2-targets, no reexecution",run.status==="passed"&&run.stages.length===6&&run.targets.length===2&&run.native_processes_started===6&&run.old_source_compilations===0&&run.old_replays===0);
 check("actual original parent/pins/scope",run.source_commit==="2313fcbe9a689b58ee7580116a5dfa9b03e7fe97"&&run.pins_sha256===H(d.baseline_files["gate_pins.json"]).sha256&&eq(run.scope,d.baseline_pins.new_scope));
 check("original run whole body",H(get("admitted20_19/run.json")).sha256==="3524177b4b555e74454ecd99e279fd8a6395ec0cc14cbea5a3d607e17293491f");
 check("exact admitted custody/49files",acc.custody.commit==="62c49116b2f76c4120491452e11aa569da8417c6"&&acc.custody.files===49&&acc.independent_root_evidence.actual_custody_checks===3138&&acc.independent_root_evidence.failed===0);
 check("runtime and resource admission unchanged",eq(acc.runtime,d.baseline_pins.runtime)&&eq(acc.resource_limits,d.limits));
 const obj={};
 for(let i=0;i<2;i++){
  const row=rows[i],t=acc.targets[i],oldTarget=d.baseline_pins.targets[i],name=row.module,short=name.split(".").at(-1),authority=row.original_acceptance;
  check("accepted target identity: "+name,t.module===name&&oldTarget.module===name&&t.source.sha256===oldTarget.source_sha256&&t.audit.sha256===oldTarget.audit_sha256&&row.object.sha256===t.object.sha256);
  for(const role of ["source","object","audit"]){
   const spec=role==="audit"?authority.audit:row[role],a=t[role];
   check("exact admitted original provider: "+name+" "+role,eq(spec,{kind:"repository_file",repository:"taco-jpg/p196-algorithm",commit:acc.custody.commit,path:acc.custody.root+"/"+a.custody_path,git_blob:a.git_blob_sha1,bytes:a.bytes,sha256:a.sha256,original_mode:420}));
  }
  check("original null keys and source/object modes: "+name,authority.trace_provider===null&&authority.original_provider_replay_key===null&&authority.original_trace_sha256===null&&authority.original_canonical_replay_key===null&&authority.original_compiler_binary_sha256===null&&authority.original_full_std_inventory===null&&authority.original_source_mode===420&&authority.original_object_mode===420);
  const src=get("admitted20_19/"+short+".lean.txt"),audit=get("admitted20_19/"+short+".FullTypeAudit.lean.txt"),marker="theorem "+t.endpoint.split(".").at(-1);
  check("actual admitted full source and audit: "+name,H(src).sha256===t.source.sha256&&H(audit).sha256===t.audit.sha256&&marker+src.split(marker)[1].split(" := by")[0]===t.full_declaration&&audit.split("\nexample")[1].split(" :=")[0]===t.full_literal_audit_type);
  check("admitted full17/14/five: "+name,t.original_binders===17&&t.original_premises===14&&t.conclusion_implications===5&&t.literal_support.length===(i===0?20:19));
  obj[name.replaceAll(".","/")+".olean"]=row.object.sha256;
  const stages=run.stages.filter(s=>s.module===name);
  check("original stage order: "+name,eq(stages.map(s=>s.stage),["compile","official_replay","imported_audit"]));
  for(const stage of stages){
   const pc=stage.postcheck,raw=get("admitted20_19/"+stage.log);
   check("original stage receipt/log: "+name+" "+stage.stage,stage.status==="passed"&&stage.returncode===0&&H(raw).sha256===stage.log_sha256);
   check("cumulative same original object: "+name+" "+stage.stage,eq(pc.new_object_hashes,obj));
   check("original whole44 preservation: "+name+" "+stage.stage,pc.status==="passed"&&pc.accepted_import_count===44&&pc.actual_link_count===44&&eq(pc.restored_objects,{status:"passed",count:44})&&pc.failures.length===0&&pc.mode_failures.length===0);
   check("original whole5151 runtime: "+name+" "+stage.stage,pc.runtime.status==="passed"&&pc.runtime.actual_entries===5151&&pc.runtime.expected_records_sha256===pc.runtime.actual_records_sha256&&pc.runtime.actual_records_sha256==="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"&&pc.runtime.missing.length===0&&pc.runtime.extra.length===0&&pc.runtime.changed.length===0);
   const axiomReport=/^'([^']+)' depends on axioms:\s*\[([\s\S]*?)\]\s*$/.exec(raw);
   check("original log semantics: "+name+" "+stage.stage,stage.stage==="official_replay"?raw==="":!!axiomReport&&axiomReport[1]===t.endpoint&&eq(axiomReport[2].split(",").map(x=>x.trim()),["propext","Classical.choice","Quot.sound"])&&!raw.includes("sorryAx"));
   const summary=acc.original_stage_commands[i*3+["compile","official_replay","imported_audit"].indexOf(stage.stage)];
   check("root admission exact stage projection: "+name+" "+stage.stage,["module","stage","status","returncode","seconds","command","cwd","log_sha256"].every(k=>eq(stage[k],summary[k]))&&summary.postcheck==="passed"&&eq(summary.new_object_hashes,obj)&&summary.accepted_inputs===44&&summary.runtime_entries===5151);
  }
 }
 const end=J("ENDPOINTS.json").endpoints,bindings=J("SOURCE_REVIEW_BINDINGS.json").authorities;
 for(let i=0;i<2;i++){
  const t=d.targets[i],e=end[i],a=bindings[t.module],r=d.source_reviews[i],src=get(t.source_file),audit=get(t.audit_file);
  const marker="theorem "+e.endpoint.split(".").at(-1),st=src.split(marker)[1].split(" := by")[0],at=audit.split("\nexample")[1].split(" :=")[0];
  check("current genuine source schema: "+t.module,r.schema===1&&r.status==="PASS_UNCOMPILED"&&r.candidate.commit===a.candidate_commit&&r.module===t.module&&r.endpoint===e.endpoint&&eq(r.exact_source_scope,{new_modules:1,endpoints:1}));
  check("current genuine exact source/audit bindings: "+t.module,r.source.sha256===t.source_sha256&&r.source.bytes===t.source_bytes&&r.audit.sha256===t.audit_sha256&&r.audit.bytes===t.audit_bytes);
  check("complete current original17/14/five literal types: "+t.module,st===r.complete_source_type&&at===r.complete_literal_audit_type&&st===e.literal_type&&at===e.audit_literal_type&&marker+st===e.full_declaration&&e.original_binders===17&&e.original_premises===14&&e.conclusion_implications===5);
  check("current type leading LF preserved: "+t.module,st.startsWith("\n")&&at.startsWith("\n")&&e.public_telescope.startsWith("\n"));
  check("original binder/premise census: "+t.module,(e.public_telescope.match(/\([A-Za-z][A-Za-z0-9_]* :/g)||[]).length===17&&(e.public_telescope.match(/\(h[A-Za-z0-9_]* :/g)||[]).length===14);
  check("source explicit import: "+t.module,eq([...src.matchAll(/^import (\S+)\s*$/gm)].map(m=>m[1]),t.source_imports));
  check("audit explicit import: "+t.module,eq([...audit.matchAll(/^import (\S+)\s*$/gm)].map(m=>m[1]),[t.module]));
  const sm=d.source_manifests[i],specs=Array.isArray(sm.files)?sm.files:Object.entries(sm.files).map(([path,s])=>({...s,path}));
  check("actual source manifest schema: "+t.module,(i===0&&Array.isArray(sm.files))||(i===1&&sm.files&&!Array.isArray(sm.files)));
  for(const spec of specs){
   const row=reused.get(a.source_packet+"/"+spec.path);
   check("whole reviewed packet bound by current source manifest: "+a.source_packet+"/"+spec.path,!!row&&row.mode===spec.mode&&row.bytes===spec.bytes&&row.sha256===spec.sha256&&row.git_blob_sha1===spec.git_blob_sha1);
  }
 }
 const four=d.public_types[0],one=d.public_types[1],resolution=J("TARGET_DEPENDENCY_RESOLUTION.json");
 check("exact8/17 conditional current support",end[0].literal_support.length===8&&end[1].literal_support.length===17&&eq(end[0].literal_support,four.literal_support)&&eq(end[1].literal_support,one.literal_rows));
 check("seventeen quadruples are exact Q9=4 removal",eq(one.literal_rows,four.retained_nineteen_rows.filter(r=>r[1]!==4))&&eq(one.removed_rows,[[17,4,5,0],[18,4,14,1]]));
 check("SAME full telescope preserved across targets",end[0].public_telescope===end[1].public_telescope&&one.retained_full_QFour_and_Nineteen===true);
 check("historical source44 records unchanged",d.source_inputs.every(x=>eq(x.inputs,baseline.imports)));
 check("historical pending arrays match",eq(d.source_inputs[1].pending_dependencies.slice(0,2),d.source_inputs[0].pending_dependencies));
 check("all historical native/object/trace/key unknowns intact",d.source_inputs.flatMap(x=>x.pending_dependencies).every(x=>x.native_acceptance===null&&x.object===null&&x.trace===null&&x.canonical_replay_key===null));
 check("separate admitted2 resolution",resolution.accepted_resolution.length===2&&resolution.accepted_resolution.every((r,i)=>eq(r.current_record,rows[i])&&eq(r.historical_descriptor,d.source_inputs[1].pending_dependencies[i])));
 check("QFour remains new sequential dependency",resolution.selected_new_dependency.module===d.targets[0].module&&resolution.selected_new_dependency.native_acceptance===null&&resolution.selected_new_dependency.object===null&&resolution.current_native_acceptance===null);
 const closure=J("EXACT_SOURCE_CLOSURE.json"),graph=closure.graph,accepted=Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports])),targetGraph=Object.fromEntries(d.targets.map(t=>[t.module,t.source_imports]));
 check("complete current48/84/5 graph",Object.keys(graph).length===48&&Object.values(graph).flat().filter(x=>x.startsWith("P196.")).length===84&&Object.values(graph).flat().filter(x=>x==="Std").length===5);
 check("current graph equals exact reviewed historical graph",eq(graph,d.reviewed_final_graph)&&eq(graph,{...accepted,...targetGraph})&&eq(closure.accepted_graph,accepted)&&eq(closure.target_graph,targetGraph));
 const available=new Set(Object.keys(accepted));
 for(const t of d.targets){check("ordered available imports: "+t.module,!available.has(t.module)&&t.source_imports.every(n=>available.has(n)));available.add(t.module);}
 check("current fence2 exact genuine snapshot",eq(J("ACTUAL_NATIVE_CLAIM.json"),{task:{taskId:"p196-r64-eight17-qfour-qonetwo-native-46-2-2",agentNumber:64,owner:"bowen",fence:2,expiresAt:1798287746232,status:"active",resultEventId:null,updatedAt:1798286846232}}));
 check("strict current controller fence checks",controller.includes('type(claim.get("fence")) is int and claim["fence"] == 2')&&controller.includes('type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 2'));
 check("historical f1 preserved",J("history/early_f1_pending/ACTUAL_NATIVE_CLAIM.json").task.fence===1);
 check("current gate disabled, no invented approval",d.pins.enabled===false&&d.pins.activation_blockers.length===2&&J("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW");
 check("control descriptor exact two fields",eq(Object.keys(d.pins.control_review).sort(),["file","sha256"])&&d.pins.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json");
 check("current complete proposed scope and46closure",eq(d.pins.new_scope,d.scope)&&d.pins.closure.expected_import_count===46&&d.pins.closure.sha256===H(get("accepted_imports.json")).sha256);
 const cd=J("CONFIG_DELTA.json"),cfg=JSON.parse(JSON.stringify(d.baseline_pins)),back=JSON.parse(JSON.stringify(d.pins));delete cfg.files;delete back.files;
 for(const g of cd.non_file_groups){if(g.after_present)cfg[g.key]=g.after;else delete cfg[g.key];}
 for(const g of [...cd.non_file_groups].reverse()){if(g.before_present)back[g.key]=g.before;else delete back[g.key];}
 const originalConfig={...d.baseline_pins};delete originalConfig.files;const currentConfig={...d.pins};delete currentConfig.files;
 check("all nonfile config forward and inverse",eq(cfg,currentConfig)&&eq(back,originalConfig));
 check("actual restore metadata-entry checks preserved",get("restore_imports.py").includes('manifest.get("enabled") is True')&&get("restore_imports.py").includes('manifest.get("schema") == GLOBAL_SCHEMA')&&get("restore_imports.py").includes('c["expected_import_count"] == len(manifest.get("imports", []))'));
 check("current wrapper calls only original metadata validation",controller.includes("original.validate_original_authority(prior, prior_pins, helper, restore)")&&!controller.includes("original.main(")&&!controller.includes("original.preflight("));
 check("exact46 restored intake/modes",controller.includes('len(intake["modules"]) == 46')&&controller.includes('stat.S_IMODE(source.stat().st_mode) == stat.S_IMODE(obj.stat().st_mode) == 0o444'));
 check("new receipt retains two added accepted cohorts",controller.includes("accepted_twenty_count=1, accepted_nineteen_count=1"));
 const boundary=J("NATIVE_BOUNDARY.json");
 check("native no retry and earlier objects preserved",boundary.stop_first_failure===true&&boundary.retries===0&&eq(boundary.cumulative_new_object_counts,[1,1,1,2,2,2]));
 const failed=checks.filter(x=>!x.passed);
 return {schema:1,status:failed.length?"FAILED_AUTHOR_DATA_CHECKS":"PASS_AUTHOR_DATA_CHECKS_UNEXECUTED_NATIVE",check_count:checks.length,failed_count:failed.length,checks,
 qualification:"Pure JavaScript DATA/hash/inverse/authority checks only. No Python AST, controller, project helper, Lean, checker, finite model, provider endpoint or ref operation. Historical accepted full-body review is reused explicitly; new current publication readbacks are separate."};
}

