(function(){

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

function treeIdentity(files){
 const root={children:{}};
 for(const r of files){let n=root;const p=r.path.split("/");for(let i=0;i<p.length;i++){const k=p[i];if(!k||k==="."||k==="..")throw new Error("Unsafe tree path");if(i===p.length-1){if(n.children[k])throw new Error("Duplicate tree leaf");n.children[k]={sha:r.git_blob_sha1,mode:r.mode||"100644"};}else{if(!n.children[k])n.children[k]={children:{}};if(!n.children[k].children)throw new Error("Tree path collision");n=n.children[k];}}}
 const walk=n=>{const data=[];for(const k of Object.keys(n.children).sort((a,b)=>{const x=a+(n.children[a].children?"/":""),y=b+(n.children[b].children?"/":"");return x<y?-1:x>y?1:0;})){const x=n.children[k],sha=x.children?walk(x):x.sha,mode=x.children?"40000":x.mode;data.push(...utf8(mode+" "+k+"\0"));for(let i=0;i<40;i+=2)data.push(parseInt(sha.slice(i,i+2),16));}return sha1bytes([...utf8("tree "+data.length+"\0"),...data]);};return walk(root);
}


function check(input){
  const files=input.files,rows=input.rows;
  const byPath=Object.fromEntries(rows.map(x=>[x.path,x])),checks=[];
  function ck(name,pass){checks.push({name,pass:!!pass});if(!pass)throw new Error(name);}
  const get=p=>{if(typeof files[p]!=="string")throw new Error("missing whole DATA input "+p);return files[p];};
  const json=p=>JSON.parse(get(p));
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const fp=x=>fingerprint(x);
  const types=json("PUBLIC_TYPES.json"),scope=json("ROOT_SCOPE.json");
  const s=get(types.source.file),a=get(types.audit.file);
  ck("source.identity",fp(s).sha256===types.source.sha256&&fp(s).bytes===types.source.bytes);
  ck("audit.identity",fp(a).sha256===types.audit.sha256&&fp(a).bytes===types.audit.bytes);
  ck("source.type",s.includes("theorem "+types.endpoint.split(".").at(-1)+types.complete_source_type+" := by"));
  ck("audit.type",a.includes("example"+types.complete_literal_audit_type+" := by"));
  ck("source.telescope",types.complete_source_type.startsWith(types.public_telescope+" :"));
  ck("audit.telescope",types.complete_literal_audit_type.startsWith(types.public_telescope+" :"));
  ck("original.contract",types.original_binders===17&&types.original_premises===14&&types.conclusion_implications===5&&types.new_premises===0);
  const old=json("historical/eight_pair/PUBLIC_TYPES.json");
  ck("prior.source_type_exact",types.retained_source_type===old.complete_source_type);
  ck("prior.audit_type_exact",types.retained_literal_type===old.complete_literal_audit_type);
  ck("prior.telescope_exact",types.public_telescope===old.public_telescope);
  const marker="    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →\n";
  function extend(t){const k=t.indexOf(marker)+marker.length;return t.slice(0,k)+"    (\n"+t.slice(k)+"\n    ) ∧\n"+types.new_conditional;}
  ck("full.retained_source_conjunct",extend(old.complete_source_type)===types.complete_source_type);
  ck("full.retained_literal_conjunct",extend(old.complete_literal_audit_type)===types.complete_literal_audit_type);
  for(const word of ["sorry","admit","native_decide","by_contra"])ck("forbidden:"+word,!new RegExp("\\b"+word+"\\b").test(s+"\n"+a));
  ck("audit.no_reintro",!a.includes("intro t ht"));
  ck("no_claimed_original_row_exclusion",types.original_support_tuple_exclusions===0&&types.eight_pair_tuple_exclusions===0);
  ck("current.support",eq(types.new_Q18_support,[2,6,7,8]));
  ck("claim.snapshot_qualification",scope.current_claim_qualification.includes("historical"));
  for(const row of rows){
    ck("row.mode:"+row.path,row.mode==="100644");
    ck("row.identity_shape:"+row.path,Number.isInteger(row.bytes)&&row.bytes>=0&&/^[0-9a-f]{64}$/.test(row.sha256)&&/^[0-9a-f]{40}$/.test(row.git_blob_sha1));
    if(typeof files[row.path]==="string"){const h=fp(files[row.path]);ck("whole.body:"+row.path,h.bytes===row.bytes&&h.sha256===row.sha256&&h.git_blob_sha1===row.git_blob_sha1);}
  }
  const priorManifest=json("historical/eight_pair/SOURCE_MANIFEST.json");
  const priorRows=Array.isArray(priorManifest.rows)?priorManifest.rows:priorManifest.files;
  ck("prior.manifest_rows",Array.isArray(priorRows));
  for(const r of priorRows){const n=byPath["historical/eight_pair/"+r.path];ck("historical.preservation:"+r.path,!!n&&n.bytes===r.bytes&&n.sha256===r.sha256&&n.git_blob_sha1===r.git_blob_sha1&&n.mode===r.mode);}
  const priorSource=get("historical/eight_pair/draft/OuterElevenTenEightEighteenThreeEightSeventeenthJoint.lean.txt");
  const cp=json("COPY_BINDINGS.json");
  ck("copy.segment_count",cp.copies.length===45&&cp.declaration_count===46);
  for(const c of cp.copies.concat(cp.copied_definitions)){
    const origin=priorSource.slice(c.origin.character_offset,c.origin.character_offset+c.character_length);
    const now=s.slice(c.current_character_offset,c.current_character_offset+c.character_length);
    ck("copy.text:"+c.name,origin===now);
    ck("copy.identity:"+c.name,fp(now).sha256===c.body.sha256&&fp(now).bytes===c.body.bytes);
  }
  const decls=json("DECLARATION_BINDINGS.json").declarations;
  ck("declaration.count",decls.length===60);
  for(let j=0;j<decls.length;j++){const d=decls[j],end=j+1<decls.length?decls[j+1].character_offset:s.indexOf("#print axioms",d.character_offset),b=s.slice(d.character_offset,end),h=b.slice(0,b.indexOf(":="));
    ck("declaration.body:"+d.name,fp(b).sha256===d.body_identity.sha256);
    ck("declaration.header:"+d.name,h===d.header&&fp(h).sha256===d.header_identity.sha256);
    ck("declaration.offset:"+d.name,utf8(s.slice(0,d.character_offset)).length===d.utf8_byte_offset);
  }
  const ad=json("INCOMING_ADAPTATION.json");let v=get(ad.origin_file);for(const [n,x]of ad.groups.entries()){ck("adaptation.forward_unique:"+n,v.split(x.old).length===2);v=v.replace(x.old,x.new);}
  ck("adaptation.current_body",s.includes(v)&&fp(v).sha256===ad.current.sha256);
  for(const [n,x]of [...ad.groups].reverse().entries()){ck("adaptation.inverse_unique:"+n,v.split(x.new).length===2);v=v.replace(x.new,x.old);}
  ck("adaptation.exact_inverse",v===get(ad.origin_file)&&priorSource.includes(v));
  const apis=json("API_BINDINGS.json").bindings;ck("API.count",apis.length===22);
  for(const x of apis){const row=byPath[x.provider_file];ck("API.provider:"+x.name,!!row&&row.sha256===x.provider.sha256&&row.git_blob_sha1===x.provider.git_blob_sha1);
    ck("API.header_identity:"+x.name,fp(x.header).sha256===x.header_identity.sha256);
    if(typeof files[x.provider_file]==="string"){const p=files[x.provider_file];ck("API.current_whole_header:"+x.name,p.slice(x.character_offset,x.character_offset+x.header.length)===x.header&&utf8(p.slice(0,x.character_offset)).length===x.utf8_byte_offset);}
  }
  const inputs=json("INPUT_BINDINGS.json"),oldInputs=json("historical/eight_pair/INPUT_BINDINGS.json"),repairInputs=json("reference/current_repair/INPUT_BINDINGS.json");
  ck("accepted.48",inputs.accepted_records.length===48&&inputs.accepted_inputs===48);
  ck("accepted.original47_exact",eq(inputs.accepted_records.slice(0,47),oldInputs.accepted_records));
  ck("accepted.current48_exact",eq(inputs.accepted_records,repairInputs.accepted_records));
  ck("accepted.provider_context_exact",eq(inputs.accepted_provider_maps,oldInputs.accepted_provider_maps));
  ck("accepted.unknown_fields_preserved",inputs.accepted_records[47].trace_sha256===null&&inputs.accepted_records[47].canonical_replay_key===null);
  ck("accepted.seven_real_admission",inputs.accepted_records[47].original_acceptance.commit==="8d7ee726bbca1c4dd3ae6cddbdaac75e507106f7");
  const sel=json("CURRENT_DEPENDENCY_SELECTION.json");ck("current.four_reviews",sel.targets.length===4&&sel.current_repair.current_independent_source_review==="020145166ecd658765efa40cfcab9c79aef8c172");
  for(const t of sel.targets){
    const os=get(t.previous_source.file),ns=get(t.current_source.file),short=t.endpoint.split(".").at(-1),m="theorem "+short;
    ck("repair.public_suffix:"+t.name,os.slice(os.indexOf(m))===ns.slice(ns.indexOf(m)));
    ck("repair.audit:"+t.name,fp(get(t.audit.file)).sha256===t.audit.sha256);
    const rev=json(t.current_source_review.file);
    ck("repair.genuine_status:"+t.name,rev.status==="PASS_UNCOMPILED"&&rev.candidate.commit==="843d9f45c944cba4fdb0f9b76717e162a21fe8a8");
    ck("repair.genuine_source:"+t.name,rev.source.sha256===t.current_source.sha256&&rev.audit.sha256===t.audit.sha256);
    ck("repair.full_types:"+t.name,rev.complete_source_type===t.public_type&&rev.complete_literal_audit_type===t.literal_audit_type);
  }
  const g=json("EXACT_SOURCE_CLOSURE.json"),pg=json("historical/eight_pair/EXACT_SOURCE_CLOSURE.json");
  ck("closure.counts",g.nodes===59&&g.project_edges===95&&g.standard_edges===5&&Object.keys(g.graph).length===59);
  ck("closure.accepted_pending",g.accepted_inputs===48&&g.pending_inputs===10&&inputs.pending_dependencies.length===10);
  ck("closure.prior_edges_exact",eq(g.edges.slice(0,-1),pg.edges));
  ck("closure.new_edge",eq(g.graph[types.module],[old.module]));
  const imports=[...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);ck("closure.source_imports",eq(imports,g.direct_target_imports)&&eq(imports,[old.module]));
  const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const n of g.graph[m]??[])if(!/^(Std|Init|Lean)(\.|$)/.test(n))visit(n);}visit(types.module);
  ck("closure.reachable",seen.size===59&&eq([...seen].sort(),g.reachable_nodes));
  for(const [m,b]of Object.entries(g.accepted_source_bindings)){const r=byPath[b.file];ck("accepted_source_row:"+m,!!r&&r.sha256===b.sha256&&r.git_blob_sha1===b.git_blob_sha1);}
  for(const p of inputs.pending_dependencies){for(const kind of ["source","audit"]){const r=byPath[p[kind].file];ck("pending_"+kind+":"+p.module,!!r&&r.sha256===p[kind].sha256&&r.git_blob_sha1===p[kind].git_blob_sha1);}
    ck("pending.no_object:"+p.module,p.object===null&&p.native_receipt===null&&p.admission===null);
  }
  ck("new.no_execution",scope.models_executed===0&&scope.Lean_processes===0&&scope.original_requests===0&&scope.ref_actions===0);
  ck("same.A_P_witness",s.includes("incoming_three_four_bounds (columnSum a V) (columnSum p W)")&&s.includes("hA9 hP8 hP9 hP10lo hP10hi hU10eq hPCut10"));
  ck("same.future_D18_D19",s.includes("(hFuture.2 18 (Nat.lt_trans hi18 (Nat.lt_succ_self L)))")&&s.includes("(hFuture.2 19 (Nat.lt_trans hi19 (Nat.lt_succ_self L)))"));
  return {schema:1,status:"PASS_DATA_ONLY",check_count:checks.length,failed:checks.filter(x=>!x.pass).length,checks,execution:{Lean:0,model:0,controller:0,helper:0,original_endpoint:0,ref:0},qualification:"This checker validates exact source/type/authority/graph data. It neither elaborates Lean nor evaluates a mathematical model."};
}
return {check};
})()
