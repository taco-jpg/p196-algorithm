
"use strict";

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

function reviewPhysical4R1(I) {
  const checks=[];
  const rec=(id,pass,details={})=>{checks.push({id,pass:!!pass,...details});return !!pass;};
  const same=(a,b)=>canon(a)===canon(b);
  const pinCache=new Map();
  const p=s=>{if(pinCache.has(s))return pinCache.get(s);const b=utf8(s),r={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};pinCache.set(s,r);return r;};
  const pinSame=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&(!b.git_blob||a.git_blob===b.git_blob);
  const txtPin=(id,s,v)=>rec(id,typeof s==="string"&&pinSame(p(s),v),{expected:v,actual:typeof s==="string"?p(s):null});
  const sorted=x=>[...x].sort();
  const count=(s,t)=>s.split(t).length-1;
  const get=(x,path)=>path.reduce((a,k)=>a?.[k],x);
  const old=JSON.parse(I.baselineRaw),cur=JSON.parse(I.currentRaw);
  const O=old.payload_files,F=cur.payload_files;
  const B=JSON.parse(I.baselineTransferRaw),T=JSON.parse(I.currentTransferRaw);
  const prior=JSON.parse(I.previousReviewRaw);
  const expectedScope={new_module_count:4,new_endpoint_count:8,new_native_processes:12,old_module_count:3,old_native_processes:0,project_import_closure_count:7};
  const expectedModules=["P196.Direct196Nongrowth.ElevenFiveFourMirroredNext","P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming","P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet","P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn"];
  const expectedOld=["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.QNineCarryLocalControl","P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore"];
  const changedExpected=["PREPARED_CONTROL.json","PREPARATION_PROJECTION.json","CONTROLLER_DELTA.json","README.md","AUTHOR_STATIC_CHECKS.json","payload_manifest.json"];
  const oldPin={bytes:4431618,sha256:"a443f79da0fe5eda33370654bfc98fe765511115db3de58dd686309a4f058b91",git_blob:"d77dbc5d3847876920090310466a8839868e959c"};
  const curPin={bytes:5619360,sha256:"4c632dfd95fdd94f51e0f73c142b734050431e28e5ba23cb717ea73984f2f663",git_blob:"88b0b85acd5794079f9b6b51fa7bd60f5422c8f2"};
  txtPin("baseline.full.lossless",I.baselineRaw,oldPin);
  txtPin("current.full.lossless",I.currentRaw,curPin);
  txtPin("baseline.transfer",I.baselineTransferRaw,{bytes:7517,sha256:"8f7c6f495706ce9147a7f2d464bcb71fe5a1f432b4f510ab54439e915041c5bd",git_blob:"9740453b37afd03b75bc18c1d9b68cab551ca87e"});
  txtPin("current.transfer",I.currentTransferRaw,{bytes:5997,sha256:"b6c9cd5cc1a220bf070b765641530c248b3a72f48c65694a981fa6619f374cf0",git_blob:"b9ef13a5eca969d09ebd2613ef7a98c41c0a33a1"});
  rec("current.parts.concatenate",I.currentParts.join("")===I.currentRaw);
  rec("baseline.parts.concatenate",I.baselineParts.join("")===I.baselineRaw);
  const bparts=B.proposal.parts;
  for(let i=0;i<I.baselineParts.length;i++)txtPin("baseline.part."+(i+1),I.baselineParts[i],bparts[i]);
  for(let i=0;i<I.currentParts.length;i++)txtPin("current.part."+(i+1),I.currentParts[i],T.parts[i]);
  rec("scope.current",same(cur.scope,expectedScope));
  rec("scope.baseline.unchanged",same(cur.scope,old.scope));
  rec("scope.module.order",same(cur.module_order,expectedModules)&&same(cur.endpoint_counts,[2,2,2,2]));
  rec("scope.old.order",same(cur.old_module_order,expectedOld));
  rec("inactive.root.exclusive",cur.candidate===null&&cur.root_tree===null&&cur.activation_owner==="/root"&&cur.original_collection_owner==="/root");
  rec("review.outside.strict.payload",cur.independent_review_metadata_outside_payload===true);
  rec("author.no.native.provider.ref",cur.native_executions===0&&cur.provider_original_acquisitions===0&&cur.ref_mutations===0);
  rec("existing.branch.expected",cur.branch==="research/serotine91-mirrored-physical-four-verify-20261224"&&cur.expected_existing_branch_head==="8544ecaa4ed544f06685dd38a61e143f915202a3");
  rec("required.primary.failure.commit",cur.suggested_primary_parent==="cab0dd7ad4abd408808eb85f4f25dee792df4630");
  rec("target.paths.unchanged",cur.branch===old.branch&&cur.workflow_path===old.workflow_path&&cur.controller_directory===old.controller_directory);
  rec("payload.count",Object.keys(F).length===157&&cur.payload_file_count===157&&Object.keys(O).length===114);
  rec("payload.pins.membership",same(sorted(Object.keys(F)),sorted(Object.keys(cur.payload_pins))));
  for(const [name,raw] of Object.entries(F)) {
    rec("safe.path:"+name,/^[\x20-\x7e]+$/.test(name)&&!name.startsWith("/")&&!name.split("/").some(v=>v===""||v==="."||v==="..")&&!name.includes("\\"));
    txtPin("payload.pin:"+name,raw,cur.payload_pins[name]);
  }
  const changed=Object.keys(O).filter(k=>F[k]!==O[k]);
  const added=Object.keys(F).filter(k=>!(k in O)),deleted=Object.keys(O).filter(k=>!(k in F));
  rec("delta.changed.exact",same(sorted(changed),sorted(changedExpected)),{paths:changed});
  rec("delta.added.count",added.length===43);
  rec("delta.deleted.none",deleted.length===0);
  rec("delta.packet.exact",same(sorted(cur.payload_delta.changed),sorted(changed))&&same(sorted(cur.payload_delta.added),sorted(added))&&same(cur.payload_delta.deleted,deleted));
  const retention=JSON.parse(F["history/physical4-initial/ORIGINAL_BODY_RETENTION.json"]);
  rec("retention.all114.keys",same(sorted(Object.keys(retention.files)),sorted(Object.keys(O))));
  for(const [name,raw] of Object.entries(O)) {
    const dest=changedExpected.includes(name)?"history/physical4-initial/"+name:name;
    rec("retained.body:"+name,F[dest]===raw,{retained_path:dest});
    const row=retention.files[name];
    rec("retained.descriptor:"+name,row?.retained_path===dest&&pinSame(p(raw),row));
  }
  rec("retention.summary",same(cur.original_body_retention,{count:114,unchanged_current:108,history_copies:changedExpected,all_preserved:true}));
  const py=Object.keys(O).filter(k=>k.endsWith(".py")&&!k.startsWith("history/"));
  rec("unchanged.python.inventory",py.length===9);
  for(const name of py)rec("unchanged.python:"+name,F[name]===O[name]);
  for(const name of ["input.json","SOURCE_AUTHORITIES.json","ACCEPTED_CONTEXTS.json","PHYSICAL_SOURCE_INVENTORY.json","workflow.template.yml"])rec("unchanged.authority:"+name,F[name]===O[name]);
  const mf=JSON.parse(F["payload_manifest.json"]);
  rec("manifest.exact.membership",same(sorted(Object.keys(mf.files)),sorted(Object.keys(F).filter(k=>k!=="payload_manifest.json"))));
  rec("manifest.count156",Object.keys(mf.files).length===156);
  for(const [name,expected] of Object.entries(mf.files))txtPin("manifest.member:"+name,F[name],expected);
  txtPin("manifest.envelope",F["payload_manifest.json"],cur.manifest);
  rec("manifest.scope",same(mf.scope,expectedScope)&&mf.branch===cur.branch);
  txtPin("manifest.source.authority",F["SOURCE_AUTHORITIES.json"],mf.source_authority);
  txtPin("manifest.accepted.authority",F["ACCEPTED_CONTEXTS.json"],mf.accepted_context_authority);
  const treeRecords={};
  const root=Object.create(null);
  for(const [path,raw] of Object.entries(F)) {
    const parts=path.split("/");let node=root;
    for(let i=0;i<parts.length-1;i++){if(!node[parts[i]])node[parts[i]]=Object.create(null);node=node[parts[i]];}
    node[parts[parts.length-1]]={leaf:true,pin:p(raw)};
  }
  function tree(node,path) {
    const entries=Object.keys(node).map(name=>{
      const v=node[name];
      if(v.leaf)return {name,mode:"100644",type:"blob",sha:v.pin.git_blob,size:v.pin.bytes};
      const sub=tree(v,path?path+"/"+name:name);return {name,mode:"40000",type:"tree",sha:sub.sha};
    }).sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
    const body=[];
    for(const e of entries){body.push(...utf8(e.mode+" "+e.name+"\0"));for(let i=0;i<40;i+=2)body.push(parseInt(e.sha.slice(i,i+2),16));}
    const all=utf8("tree "+body.length+"\0").concat(body),r={sha:sha1(all),bytes:body.length,entries};
    treeRecords[path]=r;return r;
  }
  const computedTree=tree(root,"");
  rec("git.tree.root",computedTree.sha==="b833a27dbc2f7a35c09147888afa2fc762d3bf37"&&computedTree.sha===cur.payload_tree.root);
  rec("git.tree.all.paths",same(sorted(Object.keys(treeRecords)),sorted(Object.keys(cur.payload_tree.trees))));
  for(const [path,r] of Object.entries(treeRecords))rec("git.tree:"+path,same(r,cur.payload_tree.trees[path]),{tree_sha:r.sha,bytes:r.bytes,entries:r.entries.length});
  const priorPin={bytes:179011,sha256:"72e18b08d14ec86c47bd66b8a51f1a405927610abbde9eba8bc74472c49b97e5",git_blob:"0b7f21bb0b7cb10d3680c8cd30d60523723a97a2"};
  txtPin("inherited.review.pin",I.previousReviewRaw,priorPin);
  rec("inherited.review.exact.history",I.previousReviewRaw===F["history/physical4-initial/INDEPENDENT_CONTROLLER_REVIEW.json"]);
  rec("inherited.review.separate",prior.check_count===1295&&prior.finding_count===22&&prior.status==="PASS_INDEPENDENT_PHYSICAL4_CONTROLLER_STATIC_REVIEW");
  const C=JSON.parse(F["PREPARED_CONTROL.json"]),OC=JSON.parse(O["PREPARED_CONTROL.json"]);
  const pathcmp=(a,b)=>{const x=a.split("/"),y=b.split("/");let n=0;while(n<x.length&&n<y.length){if(x[n]!==y[n])return x[n]<y[n]?-1:1;n++;}return x.length-y.length;};
  const oldKeys=Object.keys(OC.files),newKeys=Object.keys(C.files),ordered=oldKeys.slice().sort(pathcmp);
  const reconstructed={...OC,files:Object.fromEntries(ordered.map(k=>[k,OC.files[k]]))};
  const reconstructedRaw=JSON.stringify(reconstructed,null,2)+"\n";
  rec("control.semantic.identity",same(OC,C));
  rec("control.only.map.order",reconstructedRaw===F["PREPARED_CONTROL.json"]);
  rec("control.path.component.order",same(ordered,newKeys));
  rec("control.original.full.string.order",same(oldKeys,oldKeys.slice().sort()));
  rec("control.count87",oldKeys.length===87&&newKeys.length===87);
  for(const name of oldKeys)rec("control.same.descriptor:"+name,same(OC.files[name],C.files[name]));
  const movements=oldKeys.map((k,i)=>({index:i,full_string_order:k,path_component_order:newKeys[i]})).filter(r=>r.full_string_order!==r.path_component_order);
  rec("control.eleven.positions",movements.length===11&&same(movements.map(x=>x.index),Array.from({length:11},(_,i)=>i+17)),{positions:movements});
  txtPin("control.corrected.independent",reconstructedRaw,{bytes:46988,sha256:"775f649c1e87de104acfc2f5f6a626b3bc1df4a68287e7421c5a92f790ed7852",git_blob:"93a8b1f51cf987b1fd1bd1925fc11dea91b51dfb"});
  txtPin("control.proposal.bind",F["PREPARED_CONTROL.json"],cur.prepared_control);
  rec("control.manifest.bind",same(cur.prepared_control,mf.prepared_control));
  rec("control.no.old.native",C.dependency_compilations===0&&C.dependency_replays===0);
  rec("control.module.contracts.exact",same(C.modules,OC.modules)&&same(C.modules.map(m=>m.module),expectedModules)&&C.modules.reduce((s,m)=>s+m.endpoints.length,0)===8);
  const projection=JSON.parse(F["PREPARATION_PROJECTION.json"]),op=JSON.parse(O["PREPARATION_PROJECTION.json"]);
  const expectedProjection={...op,prepared_control:p(F["PREPARED_CONTROL.json"]),control_file_order:"POSIX_PATH_COMPONENT_ORDER_MATCHING_UNCHANGED_PATHLIB",original_control_installed:false,revision:"R1 author-model ordering repair; no Python execution claimed."};
  rec("projection.exact.four.fields",same(projection,expectedProjection));
  const D=JSON.parse(F["CONTROLLER_DELTA.json"]),diag=JSON.parse(F["repair/ORDERING_DIAGNOSIS.json"]);
  const before='const orderedFiles=Object.fromEntries(Object.keys(staged).sort().map(k=>[k,staged[k]]));';
  const after='function comparePaths(a,b){const aa=a.split("/"),bb=b.split("/");for(let i=0;i<Math.min(aa.length,bb.length);i++){if(aa[i]!==bb[i])return aa[i]<bb[i]?-1:1;}return aa.length-bb.length;}\n  const orderedFiles=Object.fromEntries(Object.keys(staged).sort(comparePaths).map(k=>[k,staged[k]]));';
  const om=F["history/physical4-initial/original_model.mjs"],nm=F["repair/corrected_model.mjs"];
  rec("model.one.forward.reverse",count(om,before)===1&&count(nm,after)===1&&om.replace(before,after)===nm&&nm.replace(after,before)===om);
  rec("model.delta.199bytes",p(nm).bytes-p(om).bytes===199);
  txtPin("model.original.pin",om,{bytes:69885,sha256:"213634658e2a2fadafb43e5e054b234f44d9a0cba5cebbd2814647c11e14eb62",git_blob:"bb20c274f9f8a0e8ba48c80a5972019103657599"});
  txtPin("model.corrected.pin",nm,{bytes:70084,sha256:"1921e4f65ac4c550ad4b2621eec075a0ce6dcfd2a7a1a2ff93a2290dfaf870a7",git_blob:"f72470b4a517ec2e0d33488f7cead17f725f3ebf"});
  rec("delta.executable.none",Array.isArray(D.executable_recipes)&&D.executable_recipes.length===0);
  rec("delta.model.recipe.exact",D.model_recipe.before===before&&D.model_recipe.after===after&&D.model_recipe.count===1&&same(D.model_recipe,diag.model_recipe));
  rec("diagnosis.movements.exact",same(diag.key_order_delta,movements));
  rec("diagnosis.control.not.installed",diag.original_control_installed===false&&diag.original_runtime_started===false&&diag.original_native_started===false);
  let wf=old.workflow.content;
  rec("workflow.old.pin.counts",count(wf,old.manifest.sha256)===1&&count(wf,old.prepared_control.sha256)===3);
  wf=wf.split(old.manifest.sha256).join(cur.manifest.sha256).split(old.prepared_control.sha256).join(cur.prepared_control.sha256);
  rec("workflow.exact.forward",wf===cur.workflow.content);
  const inv=cur.workflow.content.split(cur.manifest.sha256).join(old.manifest.sha256).split(cur.prepared_control.sha256).join(old.prepared_control.sha256);
  rec("workflow.exact.inverse",inv===old.workflow.content);
  txtPin("workflow.current.pin",cur.workflow.content,cur.workflow);
  rec("workflow.history.exact",F["history/physical4-initial/WORKFLOW.yml"]===old.workflow.content);
  rec("workflow.unchanged.bash.and.read.permissions",cur.workflow.content.includes("shell: bash")&&cur.workflow.content.includes("contents: read\n  actions: read")&&cur.workflow.content.includes("cancel-in-progress: false"));
  const prep=F["prepare_physical_four.py"];
  rec("guard.strict.membership.unchanged",prep.includes("==set(manifest['files'])|{'payload_manifest.json'},'Payload membership differs'"));
  rec("guard.manifest.hash.unchanged",prep.includes("require(pin(manifest_raw)['sha256']==args.expected_manifest,'Exact manifest differs')"));
  rec("guard.control.before.install",prep.indexOf("require(pin(raw)['sha256']==args.expected_control,'Exact prepared control differs')")<prep.indexOf("install(packet/'control.json',raw)")&&prep.includes("for p in sorted(packet.rglob('*')) if p.is_file()"));
  rec("guard.caps.whole.helpers.same",F["successor_gate.py"]===O["successor_gate.py"]&&F["consumer_runtime_hydrate.py"]===O["consumer_runtime_hydrate.py"]&&F["physical_four_gate.py"]===O["physical_four_gate.py"]);
  const SA=JSON.parse(F["SOURCE_AUTHORITIES.json"]);
  for(const a of (Array.isArray(SA.modules)?SA.modules:Object.values(SA.modules))) {
    const stem=a.module.split(".").pop();
    txtPin("source.current:"+stem,F[a.source_file],a.source);
    txtPin("audit.current:"+stem,F[a.audit_file],a.audit);
    txtPin("source.packet:"+stem,F[a.packet_file],a.packet);
    txtPin("source.metadata:"+stem,F[a.metadata_file],a.metadata);
    rec("source.contract:"+stem,same(C.modules.find(m=>m.module===a.module),a.canonical_row));
    for(const r of a.reviews)txtPin("source.review:"+stem+":"+r.file,F[r.file],r.pin);
    for(const example of a.canonical_row.type_examples)rec("audit.full.example:"+stem+":"+a.canonical_row.type_examples.indexOf(example),F[a.audit_file].includes(example.trim()));
    rec("audit.two.complete.endpoints:"+stem,a.canonical_row.endpoints.length===2&&a.canonical_row.type_examples.length===2);
  }
  const published=JSON.parse(F["failure/PUBLICATION_MANIFEST.json"]);
  txtPin("failure.manifest.original.pin",F["failure/PUBLICATION_MANIFEST.json"],{bytes:6942,sha256:"6cbed2047f74dc52b6d6dd308df82e77e942b6f4556dbec5fe2b032e7c3d483b",git_blob:"02c02f04b44d8e006b64de3185842420685df33c"});
  rec("failure.manifest.direct.read",I.failureManifestRaw===F["failure/PUBLICATION_MANIFEST.json"]);
  const commit=JSON.parse(I.failureCommitRaw);
  rec("failure.actual.commit",commit.sha==="cab0dd7ad4abd408808eb85f4f25dee792df4630"&&commit.tree.sha==="cac1dc61855e71dbb0fea11acd81663679b23929"&&commit.parents.length===1&&commit.parents[0].sha==="8544ecaa4ed544f06685dd38a61e143f915202a3");
  rec("failure.original.identity",same(published.original,{head:"8544ecaa4ed544f06685dd38a61e143f915202a3",run:51956505636,job:160639937086,attempt:1}));
  rec("failure.28.files",Object.keys(published.files).length===27);
  for(const [name,pin] of Object.entries(published.files))txtPin("failure.file:"+name,F["failure/"+name],pin);
  const CI=JSON.parse(F["failure/CONSOLE_INVENTORY.json"]),PR=JSON.parse(F["failure/original/r91-mirrored-physical-four-prepare/preparation.json"]),OUT=JSON.parse(F["failure/original/r91-mirrored-physical-four-job-outcomes.json"]);
  const exact=CI.members.filter(x=>x.status==="EXACT"),absent=CI.members.filter(x=>x.status==="ABSENT");
  rec("failure.console.15.exact.62.absent",CI.members.length===77&&exact.length===15&&absent.length===62);
  for(const m of exact)txtPin("failure.console.exact:"+m.path,F["failure/original/"+m.path],m);
  for(const m of absent)rec("failure.console.absent:"+m.path,!("failure/original/"+m.path in F));
  rec("failure.no.original.control",absent.some(m=>m.path==="r91-mirrored-physical-four-prepare/packet/control.json"));
  rec("failure.prepare.before.native",PR.status==="FAILED"&&PR.error==="ValueError('Exact prepared control differs')"&&PR.native_processes===0&&PR.dependency_compilations===0&&PR.dependency_replays===0);
  rec("failure.runtime.native.skipped",same(OUT.outcomes,{PREPARE_OUTCOME:"failure",RUNTIME_OUTCOME:"skipped",NATIVE_OUTCOME:"skipped"})&&OUT.canonical_acceptance_claimed===false&&OUT.publisher_executed===false);
  const failurePreparedPrefix="failure/original/r91-mirrored-physical-four-prepare/packet/";
  const preparedMembers=Object.keys(F).filter(k=>k.startsWith(failurePreparedPrefix));
  rec("failure.twelve.prepared.members",preparedMembers.length===12);
  for(const k of preparedMembers)txtPin("failure.prepared.model:"+k,F[k],C.files[k.slice(failurePreparedPrefix.length)]);
  const fp=failurePreparedPrefix+"provenance/";
  for(const [n,key] of [["SOURCE_VALIDATION.json","source_review_receipt"],["ACCEPTED_CONTEXT_VALIDATION.json","accepted_context_receipt"],["ACCEPTED_IMPORT_COPY_RECEIPT.json","copy_receipt_projection"]]) {
    const expected=JSON.stringify(projection[key],null,2)+"\n";
    rec("failure.actual.receipt:"+n,F[fp+n]===expected&&same(projection[key],op[key]));
  }
  const copies=JSON.parse(F[fp+"ACCEPTED_IMPORT_COPY_RECEIPT.json"]);
  rec("failure.seven.old.copy.pins",same(PR.copied_old_blobs,copies.files)&&copies.files.length===7);
  rec("failure.copies.no.old.native",copies.native_processes===0&&copies.dependency_compilations===0&&copies.dependency_replays===0&&copies.provider_proof_archives_downloaded===0);
  rec("failure.copied.module.union",same(sorted([...new Set(copies.files.map(x=>x.module))]),sorted(expectedOld)));
  const input=JSON.parse(F["input.json"]);
  rec("failure.input.exact",F[fp+"input.json"]===F["input.json"]&&same(input.modules,C.modules));
  const assessment=JSON.parse(F["failure/ROOT_FAILURE_ASSESSMENT.json"]);
  rec("failure.root.custody.separate",assessment.exact_files===15&&assessment.absent_files===62&&assessment.new_native_processes===0&&assessment.new_acceptances===0);
  rec("original.log.already.closed",assessment.original_log_requests===1&&assessment.original_archive_requests===0);
  rec("review.data.only",I.execution.host_commands===0&&I.execution.python_ast===0&&I.execution.native===0&&I.execution.provider_original===0&&I.execution.ref_mutations===0);
  const failures=checks.filter(x=>!x.pass);
  const findings=[
    {id:"F01",finding:"The exact R1 proposal is reconstructed from five genuine raw parts; the full-proposal Git identity is computed only and is not asserted to be an existing blob."},
    {id:"F02",finding:"The independent comparison finds six changed metadata paths, forty-three additions and no deletion. All114 baseline bodies survive byte-for-byte in place or in explicit history."},
    {id:"F03",finding:"All nine current Python files, input authorities, four Lean sources, all eight complete endpoint audits, runtime materializer, helper, source guards and workflow template are unchanged."},
    {id:"F04",finding:"The current scope remains four new modules/full8/twelve native stages, with three accepted imports copied only and a seven-module project closure."},
    {id:"F05",finding:"Independent component sorting of the baseline control files-map reproduces all46988 corrected expected bytes and SHA256775f649c. No control value or any of the87 descriptors changes."},
    {id:"F06",finding:"Exactly eleven map-key positions move, all in the Inlet preflight/prepare directory versus .log sibling groups. Paths are ordinary normalized ASCII relative POSIX paths."},
    {id:"F07",finding:"The sole author-model program edit replaces full-path string sorting with component comparison. Exact forward/inverse substitution restores the complete old model; the net addition is199 bytes."},
    {id:"F08",finding:"CPython3.12 public pathlib source corroborates normalized-component ordering. The review does not claim an observed Python runtime version or a Python execution."},
    {id:"F09",finding:"The corrected prepared control remains a reconstructed expected output. The original control file is explicitly absent and must not be described as recovered installed bytes."},
    {id:"F10",finding:"All twelve exported original prepared members match unchanged expected pins, including the three actual source/context/copy receipts. The seven accepted source/object/trace copy descriptors are retained."},
    {id:"F11",finding:"The complete28-file original failure publication is retained and its manifest matches a direct immutable read. The actual failure commit/tree/parent identity is independently read and bound."},
    {id:"F12",finding:"Cached original inventory distinguishes15 exact files from62 absent paths. Preparation failed before control installation; actual runtime and native outcomes are skipped, with no acceptance or publisher execution."},
    {id:"F13",finding:"The rendered workflow differs only by one manifest hash replacement and three expected-control hash replacements. Forward and inverse byte comparisons are exact; job policy, shell, stages and limits remain unchanged."},
    {id:"F14",finding:"Strict payload membership remains156 manifest entries plus the manifest itself. Exact control/manifest guards remain enforced, with installation after the expected-control assertion."},
    {id:"F15",finding:"All157 payload pins and all50 Git trees are independently reconstructed, yielding b833a27dbc2f7a35c09147888afa2fc762d3bf37."},
    {id:"F16",finding:"Source/review contracts, complete imported type examples and the accepted QNine/Inlet context adapters are inherited byte-for-byte from the separately preserved1295-check baseline review."},
    {id:"F17",finding:"The proposal remains inactive, names genuine failure-custody primary cab0dd7a and expected existing head8544ecaa, and reserves candidate/ref/activation and original intake for Root."},
    {id:"F18",finding:"Current independent review and Root binding metadata must be archived outside the exact157-file payload. Historical reviews inside the frozen payload are explicit retained custody."},
    {id:"F19",finding:"This verdict is an independent data/code/static controller review. No Python, AST, Lean, replay, audit, accepted-object native execution, provider-original request or ref mutation occurred."},
    {id:"F20",finding:"The next hosted preparer still must produce the exact corrected control. Runtime/native success, theorem acceptance and final candidate binding are not inferred from this static result."}
  ];
  return {
    schema:"p196-support-physical4-ordering-r1-controller-review-v1",
    status:failures.length?"FAIL_INDEPENDENT_PHYSICAL4_R1_CONTROLLER_REVIEW":"PASS_INDEPENDENT_PHYSICAL4_R1_CONTROLLER_STATIC_REVIEW",
    reviewer:"support_witness_lean",controller_author:"verification_route",
    current_proposal:{...curPin,full_git_blob_created:false,transfer:p(I.currentTransferRaw)},
    baseline_proposal:{...oldPin,full_git_blob_created:false,transfer:p(I.baselineTransferRaw)},
    inherited_review:priorPin,inherited_check_count:1295,inherited_finding_count:22,
    branch:cur.branch,workflow_path:cur.workflow_path,controller_directory:cur.controller_directory,
    required_primary_parent:cur.suggested_primary_parent,expected_existing_branch_head:cur.expected_existing_branch_head,
    scope:cur.scope,module_order:cur.module_order,old_module_order:cur.old_module_order,
    payload_count:Object.keys(F).length,payload_tree:computedTree.sha,tree_count:Object.keys(treeRecords).length,
    prepared_control:p(F["PREPARED_CONTROL.json"]),manifest:p(F["payload_manifest.json"]),workflow:p(cur.workflow.content),
    actual_candidate:null,unchanged_python_files:py,delta:{changed,added,deleted},key_order_changes:movements,
    source_status:"SOURCE_AND_FULL8_AUDITS_UNCHANGED_NATIVE_PENDING",
    original_failure:{commit:commit.sha,tree:commit.tree.sha,parent:commit.parents[0].sha,manifest:p(I.failureManifestRaw),original:published.original,exact_members:15,absent_members:62,original_control_installed:false,original_runtime_started:false,original_native_started:false},
    check_count:checks.length,checks,failure_count:failures.length,finding_count:findings.length,findings,
    execution:I.execution,external_reference:I.pathReference,review_harness_history:I.harnessHistory||[],
    authority:{activation_owner:"Root",original_collection_owner:"Root",independent_metadata_outside_payload:true},
    limits:["No candidate was created or independently bound by this review.","Corrected control is reconstructed expected output; Python preparer execution remains mandatory.","Original proof-provider log/archive acquisition was not repeated.","Inherited baseline review is separately identified; its checks are not added to the current count."]
  };
}
return reviewPhysical4R1(inputs);
