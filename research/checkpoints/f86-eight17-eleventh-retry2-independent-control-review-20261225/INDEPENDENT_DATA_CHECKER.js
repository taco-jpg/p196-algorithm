
function utf8(s) {
 const out=[];
 for (const ch of s) {
  const c=ch.codePointAt(0);
  if(c<128)out.push(c);
  else if(c<2048)out.push(192|(c>>6),128|(c&63));
  else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));
  else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));
 }
 return out;
}
function padded(bytes) {
 const a=bytes.slice(),bits=bytes.length*8;
 a.push(128);while(a.length%64!==56)a.push(0);
 const hi=Math.floor(bits/4294967296),lo=bits>>>0;
 for(const x of [hi,lo])for(let sh=24;sh>=0;sh-=8)a.push((x>>>sh)&255);
 return a;
}
function sha256bytes(bytes) {
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=padded(bytes),w=new Int32Array(64);
 const rr=(v,n)=>(v>>>n)|(v<<(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))|0;}
  let [A,B,C,D,E,F,G,H]=h;
  for(let i=0;i<64;i++){const t1=(H+(rr(E,6)^rr(E,11)^rr(E,25))+((E&F)^(~E&G))+K[i]+w[i])|0,t2=((rr(A,2)^rr(A,13)^rr(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}
  [A,B,C,D,E,F,G,H].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function sha1bytes(bytes){
 const a=padded(bytes),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Int32Array(80);
 const rl=(v,n)=>(v<<n)|(v>>>(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<80;i++)w[i]=rl(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let[A,B,C,D,E]=h;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rl(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rl(B,30);B=A;A=t;}
  [A,B,C,D,E].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function fingerprint(s){const b=utf8(s);return{bytes:b.length,sha256:sha256bytes(b),git_blob_sha1:sha1bytes(utf8("blob "+b.length+"\0").concat(b)),mode:"100644"};}

function reviewEleventhRetry2(input) {
 const b=input.bodies, now=input.current, before=input.baseline, checks=[];
 const ck=(label,passed,detail)=>checks.push({label,passed:!!passed,...(detail===undefined?{}:{detail})});
 const parse=p=>JSON.parse(b[p]);
 const stable=v=>JSON.stringify((function sort(x){return Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;})(v));
 const eq=(a,c)=>stable(a)===stable(c), keys=x=>Object.keys(x).sort();
 const currentMap=Object.fromEntries(now.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 const oldMap=Object.fromEntries(before.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 const pins=parse("gate_pins.json"), oldPins=parse("prior/retry1_activation_d45/gate_pins.json");
 const oldReview=parse("prior/retry1_activation_d45/INDEPENDENT_CONTROL_REVIEW.json");
 const requirements=parse("CONTROL_REVIEW_REQUIREMENTS.json"), preservation=parse("RETRY2_BASELINE_PRESERVATION.json");
 const fpCache={};
 for(const x of input.readbacks){ck("whole current read "+x.path,x.passed);if(x.passed)fpCache[x.expected.sha]=x.actual;}
 const id=p=>{
  const row=currentMap[p];
  if(!row)return null;
  if(!fpCache[row.sha] && typeof b[p]==="string")fpCache[row.sha]=fingerprint(b[p]);
  return fpCache[row.sha]||null;
 };
 const originalHashes={...oldPins.files,"gate_pins.json":fingerprint(b["prior/retry1_activation_d45/gate_pins.json"]).sha256};
 ck("current and baseline nontruncated",now.truncated===false&&before.truncated===false);
 ck("actual file counts",keys(currentMap).length===1330&&keys(oldMap).length===1264);
 ck("genuine prior review exact",fingerprint(b["prior/retry1_activation_d45/INDEPENDENT_CONTROL_REVIEW.json"]).sha256==="58e520c41a24e4fdbc30e9da54286171deb9e963cd806ec2e8228746534e7514"&&oldReview.candidate.commit==="760adc8a864801de3c971d27535cd01cba602bf4"&&oldReview.status==="PASS_EIGHT17_ELEVENTH43_SOURCE_CONTROL_REVIEW_INACTIVE");
 ck("preservation complete cardinality",preservation.rows.length===1264&&new Set(preservation.rows.map(x=>x.path)).size===1264);
 for(const row of preservation.rows){
  const a=oldMap[row.path],c=currentMap[row.preserved_at];
  ck("baseline identity and exact retained body "+row.path,!!a&&!!c&&a.sha===row.git_blob_sha1&&c.sha===a.sha&&a.size===row.bytes&&c.size===a.size&&a.mode===row.mode&&c.mode===a.mode&&row.sha256===originalHashes[row.path]);
  if(!["gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"].includes(row.path))ck("genuine baseline immutable authority "+row.path,oldReview.approved_immutable_input_sha256[row.path]===originalHashes[row.path]);
 }
 const added=keys(currentMap).filter(p=>!oldMap[p]),modified=keys(currentMap).filter(p=>oldMap[p]&&(oldMap[p].sha!==currentMap[p].sha||oldMap[p].mode!==currentMap[p].mode));
 const unchanged=keys(oldMap).filter(p=>currentMap[p]?.sha===oldMap[p].sha&&currentMap[p]?.mode===oldMap[p].mode);
 ck("exact20 modified66 added1244 unchanged no deletions",modified.length===20&&added.length===66&&unchanged.length===1244&&keys(oldMap).every(p=>currentMap[p]));
 const inventory=parse("CHANGE_INVENTORY.json");
 ck("change inventory exact",eq(inventory.modified.map(x=>x.path).sort(),modified)&&eq(inventory.added.slice().sort(),added)&&inventory.deletions===0);
 const hashes={};
 for(const p of keys(currentMap)){
  const a=currentMap[p],fresh=id(p);
  if(fresh){ck("current complete byte identity "+p,fresh.bytes===a.size&&fresh.git_blob_sha1===a.sha);hashes[p]=fresh.sha256;}
  else {ck("current inherited identity "+p,!!oldMap[p]&&oldMap[p].sha===a.sha&&oldMap[p].mode===a.mode&&oldMap[p].size===a.size&&typeof originalHashes[p]==="string");hashes[p]=originalHashes[p];}
  ck("regular current Git mode "+p,a.mode==="100644");
 }
 ck("complete current1330 hashes",keys(hashes).length===1330&&Object.values(hashes).every(x=>/^[0-9a-f]{64}$/.test(x)));
 ck("exact1329 pins",eq(keys(pins.files),keys(currentMap).filter(p=>p!=="gate_pins.json")));
 for(const [p,h] of Object.entries(pins.files))ck("current pin "+p,h===hashes[p]);
 for(const n of ["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]){
  const map=parse(n),rows=map.files;
  ck(n+" exact exclusions",eq(rows.map(x=>x.path).sort(),keys(currentMap).filter(p=>!map.exclusions.includes(p))));
  for(const r of rows){const a=currentMap[r.path];ck(n+" row "+r.path,!!a&&r.git_blob_sha1===a.sha&&r.bytes===a.size&&r.mode===a.mode&&r.sha256===hashes[r.path]);}
 }
 function treeHash(map){
  const root={};
  for(const p of keys(map)){
   let node=root;const parts=p.split("/");
   for(let i=0;i<parts.length-1;i++){if(!node[parts[i]])node[parts[i]]={directory:{}};node=node[parts[i]].directory;}
   node[parts[parts.length-1]]={blob:map[p]};
  }
  function walk(node){
   const entries=Object.keys(node).map(name=>({name,...node[name]}));
   entries.sort((a,c)=>{const x=utf8(a.name+(a.directory?"/":"")),y=utf8(c.name+(c.directory?"/":""));for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];return x.length-y.length;});
   const raw=[];
   for(const e of entries){
    const h=e.directory?walk(e.directory):e.blob.sha;
    raw.push(...utf8((e.directory?"40000":e.blob.mode)+" "+e.name+"\0"));
    for(let i=0;i<40;i+=2)raw.push(parseInt(h.slice(i,i+2),16));
   }
   return sha1bytes([...utf8("tree "+raw.length+"\0"),...raw]);
  }
  return walk(root);
 }
 const currentTree=treeHash(currentMap),baselineTree=treeHash(oldMap);
 ck("whole current Git tree",currentTree==="1a9654d640f2161bee7bc044a623c949ec03065b"&&currentTree===now.sha);
 ck("whole baseline Git tree",baselineTree==="dce7264bcdbe01ed78825091e0d6514b8ecd519f"&&baselineTree===before.sha);

 for(const [file,deltaFile] of [["run_gate.py","CONTROLLER_DELTA.json"],["WORKFLOW.yml","WORKFLOW_DELTA.json"]]){
  const delta=parse(deltaFile),prior=b["prior/retry1_activation_d45/"+file],current=b[file];
  ck(file+" baseline identity",fingerprint(prior).sha256===delta.baseline.sha256);
  ck(file+" current identity",fingerprint(current).sha256===delta.current.sha256);
  let forward=prior;
  for(const step of delta.substitutions){
   ck(file+" "+step.id+" before",fingerprint(forward).sha256===step.before_sha256);
   ck(file+" "+step.id+" count",forward.split(step.old).length-1===step.count);
   if(Number.isInteger(step.character_offset_at_step))ck(file+" "+step.id+" offset",forward.slice(step.character_offset_at_step,step.character_offset_at_step+step.old.length)===step.old);
   forward=forward.split(step.old).join(step.new);
   ck(file+" "+step.id+" after",fingerprint(forward).sha256===step.after_sha256);
  }
  let inverse=current;
  for(const step of delta.substitutions.slice().reverse()){
   if(Number.isInteger(step.character_offset_at_step)){
    const n=step.character_offset_at_step;ck(file+" "+step.id+" inverse offset",inverse.slice(n,n+step.new.length)===step.new);
    inverse=inverse.slice(0,n)+step.old+inverse.slice(n+step.new.length);
   }else{ck(file+" "+step.id+" inverse count",inverse.split(step.new).length-1===step.count);inverse=inverse.split(step.new).join(step.old);}
  }
  ck(file+" complete forward and inverse",forward===current&&inverse===prior);
 }
 const config=parse("CONFIG_DELTA.json");
 const beforeNon=Object.fromEntries(Object.entries(oldPins).filter(([k])=>k!=="files"));
 const afterNon=Object.fromEntries(Object.entries(pins).filter(([k])=>k!=="files"));
 ck("config exact before after",eq(beforeNon,config.before_non_files)&&eq(afterNon,config.after_non_files));
 ck("config allowed eight fields",eq(config.changes.map(x=>x.field).sort(),["enabled","targets","control_review","activation_blockers","proposed_branch","proposed_workflow","source_authorities","current_source_commit"].sort()));
 const fwd=JSON.parse(JSON.stringify(oldPins)),inv=JSON.parse(JSON.stringify(pins));
 for(const c of config.changes){ck("config old and new "+c.field,eq(oldPins[c.field],c.old)&&eq(pins[c.field],c.new));fwd[c.field]=c.new;inv[c.field]=c.old;}
 fwd.files=pins.files;inv.files=oldPins.files;
 ck("config complete forward bytes",JSON.stringify(Object.fromEntries(config.current_key_order.map(k=>[k,fwd[k]])),null,2)+"\n"===b["gate_pins.json"]);
 ck("config complete inverse bytes",JSON.stringify(Object.fromEntries(config.original_key_order.map(k=>[k,inv[k]])),null,2)+"\n"===b["prior/retry1_activation_d45/gate_pins.json"]);
 const metadata=parse("METADATA_DELTA.json");
 for(const r of metadata.modified_metadata){
  const oldBody=b[r.old_body_preserved_at],newBody=b[r.path];
  ck("metadata whole inverse "+r.path,fingerprint(oldBody).sha256===r.old.sha256&&fingerprint(oldBody).git_blob_sha1===oldMap[r.path].sha);
  ck("metadata whole current "+r.path,fingerprint(newBody).sha256===r.new.sha256&&fingerprint(newBody).git_blob_sha1===currentMap[r.path].sha);
 }
 const code=b["run_gate.py"],oldCode=b["prior/retry1_activation_d45/run_gate.py"],workflow=b["WORKFLOW.yml"];
 const tail=code.slice(code.indexOf("def bind_restored(")),oldTail=oldCode.slice(oldCode.indexOf("def bind_restored("));
 ck("entire15986 native binding and main suffix unchanged",tail===oldTail&&fingerprint(tail).bytes===15986&&fingerprint(tail).sha256==="47775b268f437c2a4b1620991f7bc1948431988d5dc7f054bece0fc85a839a4f");
 const main=code.slice(code.indexOf("def main("));
 ck("entire12191 main unchanged",main===oldCode.slice(oldCode.indexOf("def main("))&&fingerprint(main).sha256==="8ff7d85367fc618565798894487fe61e2510b342d9fd42a64a49c34f0dc9de0b");
 const start=code.indexOf("        def stage("),end=code.indexOf('        need(len(record["targets"])',start),stage=code.slice(start,end);
 ck("complete3921 native stage exact",fingerprint(stage).bytes===3921&&fingerprint(stage).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 ck("approved native scope unchanged",eq(pins.new_scope,{accepted_inputs:43,new_modules:1,new_endpoints:1,native_stages:3})&&eq(pins.new_scope,oldPins.new_scope)&&eq(requirements.approved_scope,pins.new_scope));
 ck("approved native resource limits unchanged",eq(pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864})&&eq(pins.limits,oldPins.limits)&&eq(requirements.approved_limits,pins.limits));
 ck("entire runtime descriptor unchanged",eq(pins.runtime,oldPins.runtime)&&pins.runtime.actual_runtime_entry_count===5151&&pins.runtime.inventory_entry_count===5145&&pins.runtime.hydrator_parent_count===6);
 ck("same Lean toolchain and source schema",pins.toolchain==="leanprover/lean4:v4.19.0"&&pins.schema===oldPins.schema&&workflow.includes("pins.get('schema')!='"+pins.schema+"'"));
 ck("disabled current gate",pins.enabled===false&&pins.activation_blockers.length===3);
 ck("review exact file/hash shape",eq(keys(pins.control_review),["file","sha256"])&&pins.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json");
 ck("native route retry2 exact",pins.proposed_branch==="research/f86-eight17-eleventh-correlated-retry2-native-20261225"&&pins.proposed_workflow===".github/workflows/research-f86-eight17-eleventh-correlated-retry2-native-20261225.yml"&&workflow.includes(pins.proposed_branch)&&code.includes("BRANCH = '"+pins.proposed_branch+"'"));
 ck("same first-attempt push no dispatch and90minute outer",workflow.includes("github.run_attempt == 1")&&workflow.includes("github.event_name == 'push'")&&workflow.includes("timeout-minutes: 90")&&!workflow.includes("workflow_dispatch:"));
 for(const [path,sha] of Object.entries(requirements.approved_code_sha256))ck("approved exact code "+path,hashes[path]===sha&&(path==="run_gate.py"||oldReview.approved_code_sha256[path]===sha&&oldMap[path].sha===currentMap[path].sha));
 ck("exact workflow approval",hashes["WORKFLOW.yml"]===requirements.approved_workflow_sha256);
 ck("exact handoff approval",hashes["ACCEPTED43_HANDOFF.json"]===requirements.approved_input_handoff_sha256);
 const claim=parse("ACTUAL_NATIVE_CLAIM.json").task;
 ck("genuine historical same-fence issuance",eq(claim,requirements.current_task_snapshot)&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.taskId==="p196-r64-eight17-eleventh-native-43-1-1"&&claim.status==="active"&&Number.isInteger(claim.fence)&&claim.fence===pins.native_task_fence&&claim.fence===1&&claim.expiresAt-claim.updatedAt===900000);
 ck("original accepted43 source/object/provider bytes unchanged",currentMap["accepted_imports.json"].sha===oldMap["accepted_imports.json"].sha&&hashes["accepted_imports.json"]===pins.closure.sha256&&eq(pins.closure,oldPins.closure)&&pins.closure.expected_import_count===43);
 const accepted=parse("accepted_imports.json");
 ck("accepted43 exact count and no failed Eight49 provider",accepted.imports.length===43&&!accepted.imports.some(x=>x.module.endsWith("OuterElevenTenEightFourNineNext")||x.object.sha256==="e00861e2983e20180a1b5fdfeda0c30d0a79fe349cb013051f68c5179e234a3c"));

 const sourceReview=parse("source_repair2_review/INDEPENDENT_SOURCE_REVIEW.json");
 const r1Review=parse("source_repair_review/INDEPENDENT_SOURCE_REVIEW.json");
 const initialReview=parse("source_reviews/OuterElevenTenEightSeventeenEleventhSupport.json");
 const target=pins.targets[0],source=b[target.source_file],audit=b["source_repair2/draft/FullTypeAudit.lean.txt"];
 ck("genuine source review fresh whole body",b["source_repair2_review/INDEPENDENT_SOURCE_REVIEW.json"]===input.sourceAuthority&&fingerprint(input.sourceAuthority).sha256==="2401b6807256355be5374de71fe9268d6be482a7bcbbe6705554ea43ac97df86");
 ck("genuine source review schema scope independence",sourceReview.schema===1&&sourceReview.status==="PASS_UNCOMPILED"&&sourceReview.review_kind==="INDEPENDENT_ELEVENTH43_EXPLICIT_UNFOLD_REPAIR2_SOURCE_REVIEW"&&sourceReview.candidate.commit==="0b816d22ee340d058893ebca53d414bed324bb87"&&sourceReview.candidate_commit===sourceReview.candidate.commit&&sourceReview.reviewer.current_source_author===false&&sourceReview.reviewer.current_candidate_editor===false&&sourceReview.approval_limits.source_review_only===true&&sourceReview.approval_limits.control_review===false&&sourceReview.approval_limits.native_activation===false);
 ck("current source and literal audit identities",fingerprint(source).sha256===target.source_sha256&&fingerprint(source).bytes===32024&&target.source_sha256===sourceReview.source.sha256&&fingerprint(audit).sha256===target.audit_sha256&&fingerprint(audit).bytes===2476&&target.audit_sha256===sourceReview.audit.sha256);
 ck("exact1 module1 endpoint and43 selected inputs",pins.targets.length===1&&target.endpoints.length===1&&eq(requirements.native_source_audits,pins.targets)&&eq(sourceReview.exact_source_scope,{new_modules:1,endpoints:1})&&eq(sourceReview.scope,{accepted_inputs:43,new_modules:1,endpoints:1}));
 ck("original17/14/five33 unchanged no new premises",sourceReview.original_binders===17&&sourceReview.original_premises===14&&sourceReview.conclusion_implications===5&&sourceReview.literal_quadruples===33&&sourceReview.new_premises===0&&sourceReview.literal_support.length===33);
 ck("complete original current source type and literal audit match",sourceReview.full_type===sourceReview.complete_source_type&&sourceReview.full_type===r1Review.full_type&&sourceReview.full_type===initialReview.full_type&&sourceReview.full_literal_type===sourceReview.complete_literal_audit_type&&sourceReview.full_literal_type===r1Review.full_literal_type&&sourceReview.full_literal_type===initialReview.full_literal_type&&sourceReview.full_audit_text===audit&&eq(sourceReview.public_telescope,initialReview.public_telescope));
 const endpoints=parse("ENDPOINTS.json").endpoints;
 ck("literal33 endpoint contract identical",endpoints.length===1&&eq(sourceReview.literal_support,endpoints[0].literal_support));
 const sourceBindings=parse("source_repair2_review/INDEPENDENT_BINDINGS.json"),sourceChecks=parse("source_repair2_review/INDEPENDENT_DATA_CHECKS.json");
 ck("complete genuine492 DATA checks retained",sourceChecks.count===492&&sourceChecks.passed===492&&sourceChecks.failed.length===0&&sourceChecks.all_checks.length===492&&sourceChecks.all_checks.every(x=>x.passed===true)&&sourceReview.independent_data_checks.count===492&&sourceReview.independent_data_checks.whole_bodies===15);
 for(const row of sourceBindings.all_current_files){const path="source_repair2/"+row.path,actual=currentMap[path],fresh=id(path);ck("all15 genuine source body "+row.path,!!actual&&!!fresh&&fresh.sha256===row.sha256&&fresh.bytes===row.bytes&&fresh.git_blob_sha1===row.git_blob_sha1&&actual.mode===row.mode&&row.actual_mode===row.mode);}
 ck("complete source proof review selected",sourceBindings.all_current_files.length===15&&eq(sourceBindings.candidate,sourceReview.candidate));
 const sd=parse("source_repair2/EXACT_SOURCE_DELTA.json"),oldSource=b["source_repair2/original/FailedR1.lean.txt"];
 let forwardSource=oldSource,inverseSource=source;
 ck("three proof-local spans only",sd.spans.length===3&&sd.byte_difference===-63&&fingerprint(oldSource).sha256===r1Review.source.sha256&&sd.original.sha256===r1Review.source.sha256&&sd.repaired.sha256===target.source_sha256);
 for(const span of sd.spans){const n=span.character_offset;ck("source forward offset "+span.id,Number.isInteger(n)&&n>=0&&forwardSource.slice(n,n+span.old.length)===span.old&&forwardSource.split(span.old).length-1===1);forwardSource=forwardSource.slice(0,n)+span.new+forwardSource.slice(n+span.old.length);}
 for(const span of sd.spans.slice().reverse()){const n=span.character_offset;ck("source inverse offset "+span.id,inverseSource.slice(n,n+span.new.length)===span.new);inverseSource=inverseSource.slice(0,n)+span.old+inverseSource.slice(n+span.new.length);}
 ck("whole current proof forward and inverse",forwardSource===source&&inverseSource===oldSource);
 const publicStart=source.lastIndexOf("theorem "+sourceReview.endpoint.split(".").pop()),oldPublicStart=oldSource.lastIndexOf("theorem "+sourceReview.endpoint.split(".").pop());
 ck("entire public theorem suffix identical",publicStart>=0&&oldPublicStart>=0&&source.slice(publicStart)===oldSource.slice(oldPublicStart));
 ck("native/source approval still separate",sourceReview.native_evidence.repaired_source_compiled===false&&sourceReview.native_evidence.repaired_source_officially_replayed===false&&sourceReview.native_evidence.repaired_literal_audit_executed===false&&sourceReview.native_evidence.repaired_axioms===null&&sourceReview.native_evidence.failed_recovery_sorryAx_rejected===true);
 const failedRun=parse("original_r1_failure/original_projected/r64-eight17-eleventh-native/evidence/run.json"),capture=parse("original_r1_failure/ORIGINAL_FAILURE_CAPTURE.json");
 ck("original failure exact identity",capture.run_id===51908317653&&capture.job_id===160487508690&&capture.head===failedRun.source_commit&&failedRun.source_commit==="d45d080445969b24ee98dd98093ce29f8d23133b");
 ck("original failure not accepted",failedRun.status==="failed"&&failedRun.targets.length===0&&failedRun.stages.length===1&&failedRun.stages[0].stage==="compile"&&failedRun.stages[0].returncode===1&&failedRun.native_processes_started===1);
 ck("original postchecks exact",failedRun.stages[0].postcheck.status==="passed"&&failedRun.stages[0].postcheck.accepted_import_count===43&&failedRun.stages[0].postcheck.runtime.actual_entries===5151);
 const immutable=Object.fromEntries(Object.entries(pins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"));
 ck("operative1328 immutable approvals",keys(immutable).length===1328&&requirements.approved_immutable_input_count===1328&&requirements.packet_file_count===1330);
 ck("exact requested finalization shape",eq(requirements.allowed_root_finalization.gate_pin_fields,["enabled","activation_blockers","control_review","files.INDEPENDENT_CONTROL_REVIEW.json"])&&requirements.allowed_root_finalization.install_exact_active_workflow===pins.proposed_workflow&&requirements.allowed_root_finalization.no_other_mutation===true);
 return {schema:1,status:checks.every(x=>x.passed)?"PASS":"FAIL",count:checks.length,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed),checks,approved_immutable_input_sha256:immutable,current_hashes:hashes,current_tree:currentTree,baseline_tree:baselineTree,changed_paths:modified,added_paths:added,unchanged_paths:unchanged,full_fresh_body_count:input.readbacks.length,whole_current_change_paths:86,scope:pins.new_scope,limits:pins.limits};
}
