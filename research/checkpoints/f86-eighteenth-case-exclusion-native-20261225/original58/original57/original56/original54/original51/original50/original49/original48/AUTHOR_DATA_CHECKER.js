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





function verifyTwelveFourteenGate(input) {
  const identityCache=new Map(), identity=s=>{if(!identityCache.has(s))identityCache.set(s,pins(s));return identityCache.get(s);};
  const files=input.files, report=[], get=p=>{if(typeof files[p]!=="string")throw Error("Missing complete current body: "+p);return files[p];};
  const json=p=>JSON.parse(get(p)), eq=(a,b)=>canon(a)===canon(b);
  const check=(label,ok)=>report.push({check:label,passed:!!ok});
  check("sha256 known vector",sha256(utf8("abc"))==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
  check("git empty blob known vector",identity("").git_blob_sha1==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
  const baseline=json("BASELINE_CURRENT_GIT_ROWS.json"), oldRows=baseline.rows, oldTree=json("BASELINE_CURRENT_GIT_TREE.json");
  const oldMap=new Map(oldRows.map(r=>[r.path,r])), raw=json("BASELINE_CURRENT_RAW_COMMIT.json");
  check("exact successful baseline",baseline.commit==="beaf48ce6dd3a6a18bd5ada80135e8153851e3b1"&&baseline.packet_tree==="410031f40a2641d55a3e081165bce356b1b6f53d"&&oldRows.length===1774&&oldMap.size===1774);
  check("actual baseline raw commit",raw.sha===baseline.commit&&raw.parents.length===1&&raw.parents[0].sha==="2668a7b9c6dc92b491b19c75b635c896722d2341");
  check("actual complete baseline tree",oldTree.sha===baseline.packet_tree&&oldTree.truncated===false&&oldTree.tree.filter(r=>r.type==="blob").length===1774&&treeFromFiles(oldRows).sha===baseline.packet_tree);
  const actualMap=new Map(oldTree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
  for(const row of oldRows){const a=actualMap.get(row.path);check("baseline_git_"+row.path,!!a&&a.sha===row.git_blob_sha1&&a.size===row.bytes&&a.mode===row.mode);}
  const prior="prior/accepted46_qfour_qonetwo/",oldPins=json(prior+"gate_pins.json"),priorReview=json(prior+"INDEPENDENT_CONTROL_REVIEW.json");
  const oldManifest=json(prior+"accepted_imports.json"),currentPins=json("gate_pins.json"),manifest=json("accepted_imports.json");
  check("original active pins",oldPins.enabled===true&&oldPins.new_scope.accepted_inputs===46&&oldPins.native_task_fence===3&&identity(get(prior+"gate_pins.json")).sha256==="eb36a46fa9860b6230820495b53aa7400ca1ca69871a44e9a6549c3c668cc0b6");
  check("actual genuine prior controls",priorReview.schema===1&&priorReview.status==="PASS_EIGHT17_QFOUR_QONETWO_RETRY1_46_SOURCE_CONTROL_REVIEW_INACTIVE"&&identity(get(prior+"INDEPENDENT_CONTROL_REVIEW.json")).sha256==="58713a9dcd035f6853feb42758773339941fd15023a5f7b2ec48bbe97784d3e6");
  check("genuine prior complete immutable map",eq(priorReview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(oldPins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
  for(const [p,h] of Object.entries(oldPins.files))check("original_pin_"+p,oldMap.get(p)?.sha256===h);
  const preservation=json("BASELINE48_PRESERVATION.json"),pmap=new Map(preservation.rows.map(x=>[x.path,x]));
  check("complete original preservation map",preservation.rows.length===1774&&pmap.size===1774&&preservation.baseline===baseline.commit);
  const rows=new Map();
  for(const old of oldRows){
    const p=pmap.get(old.path);check("preserved_identity_"+old.path,!!p&&["bytes","sha256","git_blob_sha1","mode"].every(k=>p[k]===old[k]));
    if(p.preserved_path===old.path) rows.set(old.path,{path:old.path,mode:old.mode,bytes:old.bytes,sha256:old.sha256,git_blob_sha1:old.git_blob_sha1});
    else check("retained_old_body_"+old.path,identity(get(p.preserved_path)).sha256===old.sha256&&identity(get(p.preserved_path)).git_blob_sha1===old.git_blob_sha1);
  }
  for(const path of Object.keys(files).sort()){
    check("safe_current_path_"+path,path.length>0&&!path.startsWith("/")&&!path.includes("\\")&&!path.split("/").some(x=>x===".."||x==="."||x==="")&&!path.split("/").some(x=>x.toUpperCase()==="TRANSFER_PRIVATE.JSON"));
    rows.set(path,{path,mode:"100644",...identity(files[path])});
  }
  check("no native outputs added",!Object.keys(files).some(p=>p.endsWith(".olean")||p.endsWith(".trace")));
  const all=[...rows.values()].sort((a,b)=>a.path.localeCompare(b.path)),expectedPins=Object.fromEntries(all.filter(r=>r.path!=="gate_pins.json").map(r=>[r.path,r.sha256]));
  check("exact whole current pins map",eq(currentPins.files,expectedPins));
  check("inactive current native scope",currentPins.enabled===false&&currentPins.schema==="p196-r64-eight17-twelve-fourteen-native-v1"&&eq(currentPins.new_scope,{accepted_inputs:48,new_modules:2,new_endpoints:2,native_stages:6})&&currentPins.activation_blockers.length===2);
  const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
  check("unchanged exact process resources",eq(currentPins.limits,limits)&&eq(oldPins.limits,limits));
  check("same runtime descriptor",eq(currentPins.runtime,oldPins.runtime)&&currentPins.runtime.actual_runtime_entry_count===5151);
  const req=json("CONTROL_REVIEW_REQUIREMENTS.json"),review=json("INDEPENDENT_CONTROL_REVIEW.json");
  check("current independent approval pending",review.status==="PENDING_INDEPENDENT_CONTROL_REVIEW"&&review.current_control_approval===null&&req.current_review_pending===true);
  check("exact current review descriptor",eq(currentPins.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:identity(get("INDEPENDENT_CONTROL_REVIEW.json")).sha256}));
  check("required control status and scope",req.required_status==="PASS_EIGHT17_TWELVE_FOURTEEN48_SOURCE_CONTROL_REVIEW_INACTIVE"&&eq(req.scope,currentPins.new_scope)&&eq(req.limits,limits));
  check("exact review map counts",req.expected_current_files===all.length&&req.expected_gate_pins_rows===all.length-1&&req.expected_immutable_approval_rows===all.length-2);
  const requiredFiles=["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"];
  check("four approved code fields",eq(req.required_review_fields.approved_code_sha256,Object.fromEntries(requiredFiles.map(p=>[p,rows.get(p).sha256]))));
  check("current workflow and handoff approval fields",req.required_review_fields.approved_workflow_sha256===identity(get("WORKFLOW.yml")).sha256&&req.required_review_fields.approved_input_handoff_sha256===identity(get("ACCEPTED48_HANDOFF.json")).sha256);
  check("review descriptor exact keys",eq(req.control_review_descriptor_exact_fields,["file","sha256"]));
  const claim=json("ACTUAL_NATIVE_CLAIM.json").task;
  check("genuine exact initial current claim",eq(claim,{taskId:"p196-r64-eight17-twelve-fourteen-native-48-2-2",agentNumber:64,owner:"bowen",fence:1,expiresAt:1798300879389,status:"active",resultEventId:null,updatedAt:1798299979389})&&currentPins.native_task_fence===1);
  const controller=get("run_gate.py"),workflow=get("WORKFLOW.yml"),oldController=get(prior+"run_gate.py"),oldWorkflow=get(prior+"WORKFLOW.yml");
  for(const [name,before,after,expectedCount]of [["CONTROLLER_DELTA.json",oldController,controller,15],["WORKFLOW_DELTA.json",oldWorkflow,workflow,11]]){
    const d=json(name);let x=before,ok=d.groups.length===expectedCount;
    for(const g of d.groups){ok=ok&&x.split(g.before).length-1===g.occurrences;x=x.split(g.before).join(g.after);}
    check("forward_"+name,ok&&x===after&&eq(d.before,identity(before))&&eq(d.after,identity(after)));
    x=after;for(const g of d.groups.slice().reverse()){ok=ok&&x.split(g.after).length-1===g.occurrences;x=x.split(g.after).join(g.before);}
    check("inverse_"+name,ok&&x===before);
  }
  const cfgDelta=json("CONFIG_DELTA.json");let c={...currentPins};
  for(const g of cfgDelta.groups){check("config_after_"+g.key,Object.hasOwn(c,g.key)===g.after_present&&eq(c[g.key],g.after));if(g.before_present)c[g.key]=g.before;else delete c[g.key];}
  delete c.files;const op={...oldPins};delete op.files;check("all_nonfile_config_inverse",eq(c,op)&&cfgDelta.groups.length===15);
  const aDelta=json("ACCEPTED48_MANIFEST_DELTA.json");let am={...manifest};
  for(const g of aDelta.groups){check("manifest_after_"+g.key,eq(am[g.key],g.after));if(g.before_present)am[g.key]=g.before;else delete am[g.key];}
  check("complete_manifest_inverse",eq(am,oldManifest));
  check("all original46 exact inputs",eq(manifest.imports.slice(0,46),oldManifest.imports)&&manifest.imports.length===48&&oldManifest.imports.length===46);
  const allowed=new Set(["purpose","accepted_roots","imports","qfour_qonetwo_extension_authority"]);
  check("all original provider authority fields exact",eq(Object.fromEntries(Object.entries(manifest).filter(([k])=>!allowed.has(k))),Object.fromEntries(Object.entries(oldManifest).filter(([k])=>!allowed.has(k)))));
  check("restorer entry schema",manifest.schema==="p196-r71-global-accepted-provider-manifest-v1"&&manifest.enabled===true&&eq(manifest.pending_roots,[])&&eq(manifest.context_conflicts,[])&&eq(manifest.pending_producers,[]));
  for(const name of requiredFiles.slice(1))check("helper_unchanged_"+name,rows.get(name).sha256===oldPins.files[name]&&get(name)===input.files[name]);
  check("runtime exact whole manifest",rows.get("runtime_manifest.json").sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9");
  const stage=x=>x.slice(x.indexOf("        def stage("),x.indexOf('        need(len(record["targets"]) == 2'));
  check("native3921_exact",stage(controller)===stage(oldController)&&identity(stage(controller)).bytes===3921&&identity(stage(controller)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
  for(const code of ['claim["fence"] == 1','pins["native_task_fence"] == 1','len(intake["modules"]) == 48','result["restored_objects"]["status"] != "passed"','result["runtime"]["status"] != "passed"','result["status"] = "failed"','len(record["stages"]) == 6','validate_accepted46_authority(','validate_twelve_fourteen_boundary(','PASS_EIGHT17_TWELVE_FOURTEEN48_SOURCE_CONTROL_REVIEW_INACTIVE'])
    check("current_guard_"+code,controller.includes(code));
  check("no old strict current fence guard",!controller.includes('claim["fence"] == 3')&&!controller.includes('pins["native_task_fence"] == 3'));
  const oldAuth=oldController.slice(oldController.indexOf("def validate_original_authority("),oldController.indexOf("def source_review_field("));
  const newAuth=controller.slice(controller.indexOf("def validate_accepted46_authority("),controller.indexOf("def validate_original_authority("));
  const normalized=oldAuth.replace("def validate_original_authority(","def validate_accepted46_authority(").replaceAll('packet / "accepted_imports.json"','packet / "prior/accepted46_qfour_qonetwo/accepted_imports.json"').replaceAll('packet / "EXACT_SOURCE_CLOSURE.json"','packet / "prior/accepted46_qfour_qonetwo/EXACT_SOURCE_CLOSURE.json"').replace(/\bEXACT_TARGETS\b/g,"ACCEPTED46_TARGETS");
  check("preserved46_validator_only_declared_path_name_changes",newAuth===normalized);
  check("quoted workflow step avoids prior parser defect",workflow.includes('- name: "Verify Twelve then Fourteen: two new modules and two complete endpoints"'));
  check("workflow strict source schema",workflow.includes("pins.get('schema')!='p196-r64-eight17-twelve-fourteen-native-v1'"));
  check("workflow exact new first-attempt route",workflow.includes("refs/heads/research/f86-eight17-twelve-fourteen-native-20261225")&&workflow.includes("github.run_attempt == 1")&&workflow.includes("timeout-minutes: 150"));
  check("bootstrap check precedes runtime",workflow.indexOf('" --check')>0&&workflow.indexOf('" --check')<workflow.indexOf("- name: Restore the exact previously exported runtime"));
  check("sealed archive precedes byte projection",workflow.indexOf("with zipfile.ZipFile(out,'w'")<workflow.indexOf("# Read-only byte projection after"));
  check("fixed projection limits retained",workflow.includes("total>16*1024*1024")&&workflow.includes("meta['bytes']<=16*1024*1024"));
  const admission=json("admission_qfour_qonetwo/ROOT_NATIVE_ACCEPTANCE.json"),acceptedRun=json("admitted_qfour_qonetwo/run.json"),intake=json("admitted_qfour_qonetwo/intake.json");
  check("genuine current accepted pair exact report",identity(get("admission_qfour_qonetwo/ROOT_NATIVE_ACCEPTANCE.json")).sha256==="9ea7236d27549287f5873e2d74edbf87b597c5370341135314fc2815a0eb3d16"&&admission.status==="ACCEPTED_ORIGINAL_QFOUR_QONETWO_FULL_ENDPOINTS"&&admission.independent_review.failed===0);
  check("complete original run hash",identity(get("admitted_qfour_qonetwo/run.json")).sha256==="545090f2b28fd17d9a20ae1133b9a490bc7b093b22911e2968673496493ecd4a"&&acceptedRun.status==="passed"&&acceptedRun.native_processes_started===6);
  check("original missing job log never reconstructed",admission.original.original_joblog.received===false&&admission.original.original_joblog.requests===1&&admission.original.original_joblog.retry===0);
  check("old native preservation scope",eq(acceptedRun.scope,oldPins.new_scope)&&acceptedRun.accepted_import_count===46&&eq(acceptedRun.runtime,oldPins.runtime)&&acceptedRun.pins_sha256===identity(get(prior+"gate_pins.json")).sha256);
  check("complete intake bound",identity(get("admitted_qfour_qonetwo/intake.json")).sha256===acceptedRun.intake_sha256&&intake.status==="passed"&&intake.modules.length===46&&intake.native_commands_run===0&&eq(intake.object_snapshot,acceptedRun.accepted_import_snapshot));
  for(const row of oldManifest.imports){const x=intake.modules.find(y=>y.module===row.module);check("original_intake_"+row.module,!!x&&eq(x.source_provider,row.source)&&eq(x.object_provider,row.object)&&eq(x.original_acceptance,row.original_acceptance)&&eq(x.imports,row.imports));}
  const reuse=json("QFOUR_QONETWO_REUSE_RECORDS.json"),accepted=manifest.imports.slice(46),custody=json("ADMISSION_CUSTODY_GIT_TREE.json"),custodyMap=new Map(custody.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  check("exact two admitted records",eq(reuse.records,accepted)&&accepted.length===2&&eq(manifest.accepted_roots,[accepted[1].module]));
  const expectedObjects={};
  for(let i=0;i<2;i++){
    const row=accepted[i],a=admission.new_modules[i],short=row.module.split(".").pop(),authority=row.original_acceptance;
    check("accepted_module_"+i,row.module===a.module&&row.source.sha256===a.source_sha256&&authority.audit.sha256===a.audit_sha256&&row.object.sha256===a.object.sha256&&row.object.git_blob===a.object.git_blob_sha1&&row.object.bytes===a.object.bytes);
    check("accepted_nulls_modes_"+i,row.source.original_mode===420&&row.object.original_mode===420&&authority.original_source_mode===420&&authority.original_object_mode===420&&authority.original_trace_sha256===null&&authority.trace_provider===null&&authority.original_provider_replay_key===null&&authority.original_canonical_replay_key===null&&authority.original_compiler_binary_sha256===null&&authority.original_full_std_inventory===null);
    check("root_acceptance_authority_"+i,authority.root_acceptance.commit==="d7d5eedaa42e183407a4db1be943cc044454e8b7"&&authority.root_acceptance.sha256===identity(get("admission_qfour_qonetwo/ROOT_NATIVE_ACCEPTANCE.json")).sha256&&eq(authority.original_target,acceptedRun.targets[i])&&eq(authority.original_native_stages,acceptedRun.stages.slice(i*3,i*3+3)));
    for(const role of ["source","object","audit"]){
      const spec=role==="audit"?authority.audit:row[role],relative=spec.path.slice(admission.custody.root.length+1),actual=custodyMap.get(relative);
      check("saved_provider_"+i+"_"+role,spec.kind==="repository_file"&&spec.commit===admission.custody.commit&&spec.repository==="taco-jpg/p196-algorithm"&&!!actual&&actual.sha===spec.git_blob&&actual.size===spec.bytes&&actual.mode==="100644");
    }
    const source=get("admitted_qfour_qonetwo/"+short+".lean.txt"),audit=get("admitted_qfour_qonetwo/"+short+".FullTypeAudit.lean.txt");
    check("accepted_source_audit_whole_"+i,identity(source).sha256===row.source.sha256&&identity(audit).sha256===authority.audit.sha256&&a.complete_literal_audit===audit&&source.includes(authority.full_declaration+" := by")&&audit.includes(authority.literal_full_type));
    expectedObjects[row.module.replaceAll(".","/")+".olean"]=row.object.sha256;
    const stages=acceptedRun.stages.slice(i*3,i*3+3);
    check("original_stage_order_"+i,eq(stages.map(x=>x.stage),["compile","official_replay","imported_audit"]));
    for(let j=0;j<3;j++){
      const s=stages[j],pc=s.postcheck,log=get("admitted_qfour_qonetwo/"+s.log),summary=a.stages[j];
      check("original_stage_success_"+i+"_"+j,s.status==="passed"&&s.returncode===0&&s.module===row.module&&identity(log).sha256===s.log_sha256);
      check("original_stage_authority_"+i+"_"+j,eq(Object.fromEntries(["stage","command","cwd","returncode","seconds","log","log_sha256","postcheck"].map(k=>[k,s[k]])),summary));
      check("original_stage_all46_modes_objects_"+i+"_"+j,pc.status==="passed"&&pc.accepted_import_count===46&&pc.actual_link_count===46&&eq(pc.restored_objects,{status:"passed",count:46})&&pc.failures.length===0&&pc.mode_failures.length===0&&eq(pc.new_object_hashes,expectedObjects));
      check("original_stage_runtime_"+i+"_"+j,pc.runtime.status==="passed"&&pc.runtime.actual_entries===5151&&pc.runtime.manifest_sha256===currentPins.runtime.inventory.sha256&&pc.runtime.actual_records_sha256==="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"&&pc.runtime.expected_records_sha256===pc.runtime.actual_records_sha256&&["missing","extra","changed"].every(k=>pc.runtime[k].length===0));
      if(j===1)check("empty_original_replay_"+i,log==="");else check("standard_original_axioms_"+i+"_"+j,log.includes("'"+a.endpoint+"' depends on axioms:")&&/\[propext,\s*Classical\.choice,\s*Quot\.sound\]/.test(log)&&!log.includes("sorryAx"));
    }
  }
  const ep=json("ENDPOINTS.json").endpoints,sourceTrees=json("SOURCE_PACKET_GIT_TREES.json"),pres=json("SOURCE_PACKET_PRESERVATION48.json");
  const resolutions=json("CURRENT48_DEPENDENCY_RESOLUTION.json"),twelveInput=json("current_sources/Twelve/INPUT_BINDINGS.json"),fourteenInput=json("current_sources/Fourteen/INPUT_BINDINGS.json");
  check("unmodified frozen46 input source metadata",eq(twelveInput.inputs,oldManifest.imports)&&eq(fourteenInput.inputs,oldManifest.imports)&&eq(twelveInput.providers,oldManifest.providers)&&eq(fourteenInput.providers,oldManifest.providers));
  check("historical pending labels preserved",eq(resolutions.twelve_historical_pending_dependencies,twelveInput.pending_dependencies)&&eq(resolutions.fourteen_historical_pending_dependencies,fourteenInput.pending_dependencies)&&fourteenInput.pending_dependencies.every(x=>x.native_acceptance===null&&x.object===null&&x.trace===null&&x.canonical_replay_key===null));
  check("separate genuine accepted resolution",resolutions.accepted_input_count===48&&resolutions.historical_source_metadata_mutated===false&&resolutions.accepted_resolution.every((x,i)=>eq(x.current_record,accepted[i])&&eq(x.historical_descriptor,twelveInput.pending_dependencies[i])&&x.admission.sha256===reuse.root_acceptance.sha256));
  check("Twelve remains selected new first dependency",eq(resolutions.selected_new_dependency.historical_descriptor,fourteenInput.pending_dependencies[2])&&resolutions.selected_new_dependency.native_acceptance===null&&resolutions.selected_new_dependency.object===null&&fourteenInput.pending_dependencies[2].source.sha256===currentPins.targets[0].source_sha256);
  for(let i=0;i<2;i++){
    const label=i?"Fourteen":"Twelve",pre="current_sources/"+label+"/",t=currentPins.targets[i],pub=json(pre+"PUBLIC_TYPES.json"),
      authority=currentPins.source_authorities[t.module],rev=json(authority.file),source=get(t.source_file),audit=get(t.audit_file),
      marker="theorem "+t.endpoints[0].split(".").pop(),type=source.split(marker)[1].split(" := by")[0],auditType=audit.split("\nexample")[1].split(" :=")[0];
    check("target_exact_source_"+label,identity(source).sha256===t.source_sha256&&identity(source).bytes===t.source_bytes&&source===get(pre+pub.source.file));
    check("target_exact_audit_"+label,identity(audit).sha256===t.audit_sha256&&identity(audit).bytes===t.audit_bytes&&audit===get(pre+pub.audit.file));
    check("target_order_"+label,eq(t.source_imports,[i?currentPins.targets[0].module:accepted[1].module])&&eq(t.audit_imports,[t.module]));
    check("full_source_type_"+label,source.split(marker).length===2&&audit.split("\nexample\n").length===2&&ep[i].literal_type===type&&ep[i].audit_literal_type===auditType&&ep[i].full_declaration===marker+type&&pub.literal_type===type&&pub.full_literal_type===auditType);
    check("type_hashes_"+label,identity(type).sha256===ep[i].literal_type_sha256&&identity(auditType).sha256===ep[i].audit_literal_type_sha256);
    check("full_original17_14_five_"+label,type.startsWith(pub.public_telescope)&&auditType.startsWith(pub.public_telescope)&&pub.public_telescope.startsWith("\n")&&(pub.public_telescope.match(/\([A-Za-z][A-Za-z0-9_]* :/g)||[]).length===17&&(pub.public_telescope.match(/\(h[A-Za-z0-9_]* :/g)||[]).length===14&&ep[i].conclusion_implications===5);
    check("genuine_current_source_review_"+label,rev.schema===1&&rev.status==="PASS_UNCOMPILED"&&rev.candidate.commit===authority.candidate_commit&&rev.source.sha256===t.source_sha256&&rev.audit.sha256===t.audit_sha256&&eq(rev.exact_source_scope,{new_modules:1,endpoints:1})&&rev.complete_source_type===type&&rev.complete_literal_audit_type===auditType&&rev.public_telescope===pub.public_telescope&&rev.original_binders===17&&rev.original_premises===14&&rev.conclusion_implications===5);
    check("whole_review_companion_"+label,identity(get(authority.file)).sha256===authority.sha256&&identity(get(authority.file)).bytes===authority.bytes&&identity(get(authority.bindings_file)).sha256===authority.bindings_sha256&&identity(get(authority.bindings_file)).bytes===authority.bindings_bytes);
    check("current_source_review_checks_"+label,rev.static_verification.check_count===(i?1170:2529)&&rev.static_verification.failed.length===0);
    check("source_and_audit_print_contract_"+label,eq([...source.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),[t.endpoints[0].split(".").pop()])&&eq([...audit.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),t.endpoints));
    const sm=json(pre+"SOURCE_MANIFEST.json"),tr=sourceTrees[label],actual=new Map(tr.tree.filter(x=>x.type==="blob").map(x=>[x.path,x])),rlist=[];
    check("source_package_count_"+label,tr.truncated===false&&actual.size===(i?55:70));
    for(const [p,a]of actual){const pbody=get(pre+p),pin=identity(pbody);check("source_git_"+label+"_"+p,pin.bytes===a.size&&pin.git_blob_sha1===a.sha&&a.mode==="100644");rlist.push({path:p,mode:a.mode,...pin});}
    check("source_whole_tree_"+label,treeFromFiles(rlist).sha===tr.sha&&pres.packets[i].packet_tree===tr.sha);
    for(const row of sm.files){const p=identity(get(pre+row.path));check("source_manifest_"+label+"_"+row.path,p.bytes===row.bytes&&p.sha256===row.sha256&&p.git_blob_sha1===row.git_blob_sha1&&row.mode==="100644");}
    for(const role of ["source","audit"])check("workflow_projection_"+label+"_"+role,workflow.includes(JSON.stringify({bytes:t[role+"_bytes"],sha256:t[role+"_sha256"]})));
  }
  const tp=json("current_sources/Twelve/PUBLIC_TYPES.json"),fp=json("current_sources/Fourteen/PUBLIC_TYPES.json");
  check("exact12 retained in both endpoints",tp.literal_rows.length===12&&eq(ep[0].literal_support,tp.literal_rows)&&eq(ep[1].literal_support,tp.literal_rows)&&fp.retained_Twelve_conclusion_exact===true&&fp.retained_support_count===12&&fp.tuple_deletions===0);
  check("same original telescope and conclusion-only antecedent",ep[0].public_telescope===ep[1].public_telescope&&fp.new_conditional_antecedent==="columnSum d L 10 = 14"&&tp.new_public_width_or_witness_premises===0&&fp.new_public_width_or_witness_premises===0);
  const closure=json("EXACT_SOURCE_CLOSURE.json"),graph=Object.fromEntries(manifest.imports.map(x=>[x.module,x.imports])),targetGraph=Object.fromEntries(currentPins.targets.map(x=>[x.module,x.source_imports])),full={...graph,...targetGraph};
  check("exact50_node_graph",eq(closure.accepted_graph,graph)&&eq(closure.target_graph,targetGraph)&&eq(closure.graph,full)&&closure.accepted_inputs===48&&closure.pending_inputs===0&&closure.total_nodes===50&&closure.project_edges===86&&closure.standard_edges===5&&Object.keys(full).length===50);
  check("frozen source graph agreement",eq(json("current_sources/Fourteen/EXACT_SOURCE_CLOSURE.json").graph,full)&&eq(json("current_sources/Twelve/EXACT_SOURCE_CLOSURE.json").graph,Object.fromEntries(Object.entries(full).filter(([k])=>k!==currentPins.targets[1].module))));
  const done=new Set(),active=new Set(),topo=[];let cycle=false;
  function visit(n){if(n==="Std")return;if(!full[n]||active.has(n)){cycle=true;return;}if(done.has(n))return;active.add(n);full[n].forEach(visit);active.delete(n);done.add(n);topo.push(n);}
  currentPins.targets.forEach(x=>visit(x.module));
  check("closed minimal dependency graph",!cycle&&done.size===50&&eq(topo,closure.topological_order)&&Object.values(full).flat().filter(x=>x!=="Std").length===86&&Object.values(full).flat().filter(x=>x==="Std").length===5);
  const handoff=json("ACCEPTED48_HANDOFF.json");check("current48 handoff",handoff.old_inputs===46&&handoff.newly_reused_inputs===2&&handoff.total_accepted_inputs===48&&handoff.all48_physical_restoration_performed===false&&handoff.current48_manifest.sha256===identity(get("accepted_imports.json")).sha256&&eq(handoff.target_graph,targetGraph));
  const excluded=["gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json","SOURCE_MANIFEST.json","BODY_BINDINGS.json"],mapRows=all.filter(x=>!excluded.includes(x.path)).map(({path,mode,bytes,sha256,git_blob_sha1})=>({path,mode,bytes,sha256,git_blob_sha1}));
  for(const name of ["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]){const m=json(name);check("whole_map_"+name,m.file_count===all.length&&eq(m.exclusions,excluded)&&eq(m.files,mapRows)&&m.bound_row_count===mapRows.length);}
  const failed=report.filter(x=>!x.passed);
  return{schema:1,status:failed.length?"FAIL_AUTHOR_DATA":"PASS_AUTHOR_DATA_INACTIVE_ONLY",scope:currentPins.new_scope,checks:report.length,passed:report.length-failed.length,failed,records:report,
    coverage:{baseline_rows:1774,complete_current_changed_or_additive_bodies:Object.keys(files).length,complete_source_package_bodies:125,all_current_files:all.length,whole_current_Git_tree_checked_after_publication:false},
    execution:{pure_JavaScript_DATA:true,controller:0,helper:0,Python_AST:0,Lean:0,checker:0,model:0,original_endpoint:0,ref:0},
    independent_approval:false,native_acceptance:null};
}
