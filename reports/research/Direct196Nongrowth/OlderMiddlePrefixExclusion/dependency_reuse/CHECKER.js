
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


function verifyOlderForksAvailability(input) {
  const checks=[];
  const ck=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name+": "+JSON.stringify(detail));};
  const pin=s=>({bytes:utf8(s).length,sha256:sha256(utf8(s)),git_blob:gitBlob(utf8(s))});
  const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
  const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
  const records={};
  for(const [key,r]of Object.entries(input.records)){
    ck("record-git:"+key,pin(r.text).git_blob===r.git_blob);
    try{records[key]=JSON.parse(r.text);}catch{}
  }
  const target="P196.Direct196Nongrowth.ActualElevenOlderIncomingForks";
  const commit=JSON.parse(input.git_commit_response),tree=JSON.parse(input.actual_tree_response),moduleTree=JSON.parse(input.modules_tree_response);
  const c=records.control,m=records.manifest,r=records.result,reuse=records.reuse,pre=records.preparation,u=records.dependencyUnion;
  const accepted=r.accepted_modules[0],mc=c.modules[0],byPath=Object.fromEntries(tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  ck("carrier",commit.sha===input.carrier&&input.carrier==="98c6166493cf90d3bf9b4cc801612fe01043f5fd");
  ck("candidate-is-parent",commit.parents.length===1&&commit.parents[0].sha===r.source_commit&&r.source_commit==="43fac2d09414887af1056c254e11dc3bcc8ca720");
  ck("original-source-owner",mc.original_source_commit==="d6b9b2bf0610a54e34e231e1493a608f4e1067ca");
  ck("complete-actual-tree",tree.sha==="5098aa2bfa8b08aff54afffc5fd512c9f69949c3"&&tree.truncated===false);
  ck("complete-evidence-tree",moduleTree.sha==="dee2fcede7003699687e76c46b0e68b39d9766c6"&&moduleTree.truncated===false);
  ck("67-retained-members",Object.keys(byPath).length===67);
  const graph={};
  for(const s of input.sources){
    const p=pin(s.text),mod=s.path.replace(/\.lean$/,"").replaceAll("/",".");
    const t=byPath[s.path],mf=m.files["actual-files/"+s.path];
    ck("source-git:"+mod,p.git_blob===s.git_blob&&p.git_blob===t.sha);
    ck("source-bytes:"+mod,p.bytes===s.bytes&&p.bytes===t.size&&p.bytes===mf.bytes);
    ck("source-sha:"+mod,p.sha256===mf.sha256&&(mod===target||p.sha256===c.dependencies[mod].source_sha256));
    graph[mod]=s.text.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());
  }
  const seen=new Set(),active=new Set(),order=[],external=new Set();
  function visit(mod){
    if(!mod.startsWith("P196.")){external.add(mod);return;}
    if(seen.has(mod))return;
    ck("acyclic-provider:"+mod,!active.has(mod)&&Array.isArray(graph[mod]));
    active.add(mod);graph[mod].forEach(visit);active.delete(mod);seen.add(mod);order.push(mod);
  }
  visit(target);
  const old=Object.keys(c.dependencies);
  ck("exact31-reachable",seen.size===31&&input.sources.length===31&&Object.keys(graph).every(x=>seen.has(x)));
  ck("onlyStdExternal",eq([...external],["Std"]));
  ck("target-imports",eq(graph[target],mc.imports));
  ck("exact30-old",old.length===30&&old.every(x=>seen.has(x)&&x!==target));
  ck("reuse-control",eq(reuse.original_dependencies,c.dependencies));
  ck("preparation-control",eq(pre.dependencies,c.dependencies));
  ck("union-control",u.old_modules===30&&u.project_import_closure===31&&u.comparison.conflicts.length===0&&eq(u.dependencies,c.dependencies));
  ck("old-native0",c.dependency_compilations===0&&c.dependency_replays===0&&reuse.dependency_compilations===0&&reuse.dependency_replays===0&&r.dependency_compilations===0&&r.dependency_replays===0);
  const table=order.map(mod=>{
    const base=mod.replaceAll(".","/"),items={module:mod,imports:graph[mod],prior_acceptance:mod===target?null:c.dependencies[mod]};
    for(const [kind,ext]of [["source","lean"],["object","olean"],["trace","trace"]]){
      const path=base+"."+ext,t=byPath[path],mf=m.files["actual-files/"+path];
      if(kind==="trace"&&!t){items.trace=null;continue;}
      ck(kind+"-tree:"+mod,!!t&&t.mode==="100644"&&t.size===mf.bytes);
      if(kind!=="source"&&mod!==target)ck(kind+"-receipt:"+mod,c.dependencies[mod][kind+"_sha256"]===mf.sha256);
      items[kind]={path:input.prefix+"/actual-files/"+path,git_blob:t.sha,...mf};
    }
    return items;
  });
  const tr=table.find(x=>x.module===target);
  ck("target-source",tr.source.git_blob==="d067bee0694afb3281454df90e9d1fd12998c798"&&tr.source.bytes===11170);
  ck("target-object",tr.object.git_blob==="1bc664564c018c22d9c919053475bf766796e927"&&tr.object.bytes===1008928&&tr.object.sha256==="f2724c88543a2975af5d60445ddfd85eccaf2ec19bbc64acd273b71d16a12faa");
  ck("original-context",r.workflow_run==="51781580479"&&m.workflow_run===51781580479&&m.workflow_attempt===1);
  ck("original-success",r.status==="ONE_MODULE_ONE_ENDPOINT_PASS"&&m.gate_status===r.status&&r.native_processes===3&&r.accepted_modules.length===1);
  ck("full1-endpoint",eq(r.endpoints,[target+".actual196_older_incoming_forks"])&&eq(mc.endpoints,r.endpoints)&&eq(mc.type_examples,accepted.explicit_type_examples)&&mc.type_examples.length===1);
  const audit=mc.audit_header+mc.type_examples.join("\n")+"\n#print axioms "+r.endpoints[0]+"\n";
  ck("literal-full1-audit",input.records.audit.text===audit,{actual:pin(input.records.audit.text),expected:pin(audit)});
  ck("audit-pin",pin(audit).sha256===mc.audit_sha256&&pin(audit).bytes===9159);
  ck("standard-axioms",eq(accepted.axioms[r.endpoints[0]],["propext","Classical.choice","Quot.sound"]));
  ck("standard-audit-log",input.records.auditLog.text==="'"+r.endpoints[0]+"' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n");
  for(const [i,key]of ["compileRecord","replayRecord","auditRecord"].entries()){
    const s=records[key],name=["compile","replay","audit"][i],log=input.records[i===1?"replayLog":"auditLog"].text;
    ck("stage-result:"+name,eq(s,accepted.records[i]));
    ck("stage-pass:"+name,s.stage===name&&s.exit_code===0&&s.status==="PASS");
    ck("stage-pins:"+name,s.source_sha256===tr.source.sha256&&s.audit_source_sha256===mc.audit_sha256&&s.object_sha256===tr.object.sha256&&s.object_bytes===tr.object.bytes&&(i===0||s.input_object_sha256===tr.object.sha256));
    ck("stage-limits:"+name,eq(s.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200})&&s.LEAN_NUM_THREADS==="1");
    ck("stage-log:"+name,pin(log).sha256===s.log_sha256);
    ck("stage-reuse:"+name,pin(input.records.reuse.text).sha256===s.dependency_reuse_sha256);
    ck("stage-command:"+name,i===1?s.command[0].endsWith("/lean4checker")&&s.command[1]==="-v"&&s.command[2]===target:s.command.includes("-DwarningAsError=true")&&s.command.includes("-j1"));
  }
  ck("runtime-compiler",c.runtime.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
  ck("runtime-checker",c.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&c.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f");
  ck("runtime-binding",records.runtime.export_receipt_sha256===c.runtime.export_receipt_sha256&&records.runtime.manifest_sha256===c.runtime.manifest_sha256);
  ck("pending-history-separated",records.provenance.status==="SOURCE_ONLY_PENDING_PARENT_ORIGINALS");
  const parents=["twoRankIntake","branchesIntake"].map(key=>{
    const p=records[key],row=table.find(x=>x.module===p.accepted_import.module);
    ck("parent-original-object:"+key,p.original_object_git_blob===row.object.git_blob&&p.actual_acceptance.carrier===p.accepted_import.carrier_commit);
    return {module:row.module,...p.actual_acceptance,source_owner:p.original_source_owner,candidate:p.original_candidate,object:row.object};
  });
  return {schema:"older-forks-copy-only-availability-v1",status:"PASS_DATA_ONLY_REUSE_ROUTE",check_count:checks.length,checks,
    carrier:{commit:input.carrier,tree:commit.tree.sha,prefix:input.prefix,actual_files_tree:tree.sha,source_owner:mc.original_source_commit,candidate:r.source_commit,run:r.workflow_run,attempt:1},
    target:tr,original_stages:accepted.records.map(x=>({stage:x.stage,seconds:x.seconds,exit_code:x.exit_code,object_sha256:x.object_sha256})),
    runtime:c.runtime,closure:{project_modules:31,old_dependencies:30,external_imports:[...external],trace_count:table.filter(x=>x.trace).length,object_bytes:table.reduce((s,x)=>s+x.object.bytes,0),all_member_bytes:Object.values(byPath).reduce((s,x)=>s+x.size,0),topological:order,table},
    alternate_direct_parent_carriers:parents,
    qualification:{fresh_binary_reads:0,fresh_binary_hash_checks:0,binary_basis:"Fresh Git tree identities and sizes plus retained original publication/stage receipts; restored bytes must be hashed before reuse.",current179_strict25_overlap:"Not inspected; no compact inventory supplied. Compare exact pins and copy only missing originals.",library_archive_membership:"Unverified: metadata-only archive names/versions are not proof of internal members.",new_forward_backward_leaves:"Separate native-pending inputs; no new leaf/wrapper acceptance conferred.",actions:"Read-only cloud source/metadata inspection and DATA verification; no host/native/provider-original/controller/ref/main action."},
    library_metadata_candidates:input.library_metadata_only,new_native_processes:0,provider_original_acquisitions:0,ref_mutations:0};
}
if(typeof module!=="undefined") module.exports={verifyOlderForksAvailability};
