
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


function verifyTwelfthSeven(input) {
  const files=input.files, prior=input.priorFiles, rows=input.priorRows;
  const checks=[]; const ck=(name,passed,detail)=>{checks.push({name,passed:!!passed,...(detail===undefined?{}:{detail})});};
  const J=p=>JSON.parse(files[p]), Z=p=>JSON.parse(prior[p]);
  const body=p=>p.startsWith("prior/zero_tail/")?prior[p.slice(16)]:files[p];
  const ty=J("PUBLIC_TYPES.json"), src=files[ty.source.file], audit=files[ty.audit.file];
  const old=Z("PUBLIC_TYPES.json"), admission=J("authority/QFIVESIX_ROOT_ACCEPTANCE.json");
  const fp=(name,s,r)=>{const f=fingerprint(s); for(const k of ["bytes","sha256","git_blob_sha1"])ck(name+" "+k,f[k]===r[k]);};
  fp("current source",src,ty.source);fp("current audit",audit,ty.audit);
  ck("sole project import",JSON.stringify([...src.matchAll(/^import (\S+)/gm)].map(m=>m[1]))===JSON.stringify([old.module]));
  ck("public telescope identical",ty.public_telescope===old.public_telescope);
  ck("seventeen telescope binders",[...ty.public_telescope.matchAll(/\((\w+)\s*:/g)].length===17);
  ck("fourteen original premises",ty.original_premises===14&&old.original_premises===14);
  ck("five original implications",ty.conclusion_implications===5&&old.conclusion_implications===5);
  ck("no new public premise",ty.new_premises===0);
  ck("full source extraction",src.includes("theorem "+ty.endpoint.split(".").pop()+ty.complete_source_type+" := by"));
  ck("literal audit extraction",audit.includes("example"+ty.complete_literal_audit_type+" := by"));
  const sep="columnSum d L 9 = 18 →\n";
  ck("entire old source conclusion retained",ty.complete_source_type.includes(old.complete_source_type.split(sep)[1]));
  ck("entire old literal conclusion retained",ty.complete_literal_audit_type.includes(old.complete_literal_audit_type.split(sep)[1]));
  ck("new conditional kept in conclusion",ty.complete_source_type.endsWith(ty.new_conditional)&&ty.complete_literal_audit_type.endsWith(ty.new_conditional));
  ck("literal new antecedent U12 zero",ty.new_conditional.includes("columnSum d L 12 = 0 →"));
  for(const s of ["Q (columnSum d L) L 12 = 7","carry (columnSum d L) (L - 13) = 1","carry (T (columnSum d L) L) (L - 13) = 1","carry (R (columnSum d L) L) (L - 13) = 1"])ck("new literal "+s,ty.new_conditional.includes(s));
  ck("no original tuple deletion",ty.tuple_exclusions.length===0);
  ck("forbidden proof tokens absent",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|classical)\b/.test(src));
  for(const s of ["autoImplicit false","Elab.async false","maxRecDepth 1024","maxHeartbeats 8000000"])ck("preserved option "+s,src.includes("set_option "+s));
  const composition=J("SOURCE_COMPOSITION.json");
  ck("eight exact private copies",composition.copies.length===8);
  for(const c of composition.copies) {
    const ps=body(c.provider_file);ck("provider body available "+c.name,typeof ps==="string");
    fp("copy "+c.name,c.exact_declaration,c);
    ck("exact provider slice "+c.name,ps.slice(c.provider_start_utf16,c.provider_start_utf16+c.exact_declaration.length)===c.exact_declaration);
    ck("exact target slice "+c.name,src.slice(c.current_start_utf16,c.current_start_utf16+c.exact_declaration.length)===c.exact_declaration);
    ck("provider utf8 offset "+c.name,utf8(ps.slice(0,c.provider_start_utf16)).length===c.provider_start_utf8);
    ck("target utf8 offset "+c.name,utf8(src.slice(0,c.current_start_utf16)).length===c.current_start_utf8);
  }
  ck("single same ancestor witness call",src.split("OuterElevenTenEightFourNineEighteen.actual196_0001000_ten_eight_four_nine_eighteen").length===2);
  for(const s of ["private def IncomingNineState","induction n with","last_offset W s hs","hP.2.2.2.1 0 hP.1","folded_emission_overflow P W 0 hP.1 hGrowP","incoming_nine_impossible P U W L","hAP 10","hAP 11","hAP 12","hAP 13","hPU 11","hPU 12","hPU 13","ancestor_thirteen_lower","compatible_sixteen_four_or_seven","gap_not_middle","hFuture.1 11"])ck("symbolic proof structure "+s,src.includes(s));
  const decls=J("DECLARATION_BINDINGS.json");
  ck("one public theorem",decls.counts.public_theorems===1);ck("one state definition",decls.counts.definitions===1);
  ck("declaration count",decls.counts.total===46&&decls.counts.theorems===45);
  for(let i=0;i<decls.declarations.length;i++){const d=decls.declarations[i],end=i+1<decls.declarations.length?decls.declarations[i+1].start:src.indexOf("\n#print axioms",d.start),s=src.slice(d.start,end).trimEnd()+"\n";fp("declaration "+d.name,s,d);ck("declaration header "+d.name,s.startsWith(d.header));}
  for(const a of J("API_BINDINGS.json").apis){const ps=body(a.provider_source.file);ck("API full body "+a.declaration_name,typeof ps==="string");fp("API provider "+a.declaration_name,ps,a.provider_source);const excerpt=a.header||a.exact_definition;ck("API exact header "+a.declaration_name,ps.slice(a.start_utf16,a.start_utf16+excerpt.length)===excerpt);ck("API byte offset "+a.declaration_name,utf8(ps.slice(0,a.start_utf16)).length===a.start_utf8);}
  const inp=J("INPUT_BINDINGS.json"),oldInp=Z("INPUT_BINDINGS.json");
  ck("current46 accepted",inp.accepted_inputs===46&&inp.accepted_records.length===46);
  ck("one pending",inp.pending_inputs===1&&inp.pending_dependencies.length===1);
  ck("original45 exact",JSON.stringify(inp.accepted_records.slice(0,45))===JSON.stringify(oldInp.accepted_records));
  ck("old provider maps exact",JSON.stringify(inp.accepted_provider_maps)===JSON.stringify(oldInp.accepted_provider_maps));
  const aq=inp.accepted_records[45];
  for(const k of ["source","object"])ck("new accepted exact "+k,JSON.stringify(aq[k])===JSON.stringify(admission[k]));
  ck("genuine acceptance status",admission.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_TYPE_AUDIT");
  ck("exact native original",admission.original.run===51956758293&&admission.original.job===160640728057&&admission.original.attempt===1);
  ck("original native three stages",admission.stages.length===3);
  for(const st of admission.stages){ck("stage "+st.stage+" pass",st.status==="passed"&&st.returncode===0);ck("stage "+st.stage+" old45 intact",st.postcheck.accepted_import_count===45&&st.postcheck.restored_objects.status==="passed");ck("stage "+st.stage+" runtime5151",st.postcheck.runtime.status==="passed"&&st.postcheck.runtime.actual_entries===5151);}
  ck("trace remains null",admission.trace_sha256===null);ck("canonical key remains null",admission.canonical_replay_key===null);
  ck("original artifact0 honest",admission.original.artifact_calls_spent===0&&admission.original.full_original_zip_custody===false);
  ck("source matches accepted bytes",fingerprint(prior["reference/pending_qfive/Source.lean.txt"]).sha256===admission.source.sha256);
  ck("audit matches accepted bytes",fingerprint(prior["reference/pending_qfive/FullTypeAudit.lean.txt"]).sha256===admission.audit.sha256);
  ck("accepted full type exact",admission.full_type===Z("reference/pending_qfive/PUBLIC_TYPES.json").complete_source_type);
  ck("ZeroTail is pending",inp.pending_dependencies[0].module===old.module&&inp.pending_dependencies[0].object===null&&inp.pending_dependencies[0].admission===null);
  const g=J("EXACT_SOURCE_CLOSURE.json"),og=Z("EXACT_SOURCE_CLOSURE.json");
  ck("48 graph nodes",Object.keys(g.graph).length===48&&g.nodes===48);ck("46accepted1pending1target",g.accepted_inputs===46&&g.pending_inputs===1&&g.new_modules===1);
  for(const [n,imps] of Object.entries(og.graph))ck("prior graph exact "+n,JSON.stringify(g.graph[n])===JSON.stringify(imps));
  ck("only added direct target edge",JSON.stringify(g.graph[ty.module])===JSON.stringify([old.module]));
  const es=Object.entries(g.graph).flatMap(([from,imps])=>imps.map(to=>({from,to,kind:to==="Std"?"standard":"project"})));
  ck("exact edge array",JSON.stringify(es)===JSON.stringify(g.edges));
  ck("84 project edges",es.filter(e=>e.kind==="project").length===84&&g.project_edges===84);
  ck("5 standard edges",es.filter(e=>e.kind==="standard").length===5&&g.standard_edges===5);
  const seen=new Set();function visit(n){if(n==="Std"||seen.has(n))return;seen.add(n);ck("resolved graph node "+n,Array.isArray(g.graph[n]));(g.graph[n]||[]).forEach(visit);}visit(ty.module);
  ck("all48 reached",seen.size===48&&JSON.stringify([...seen].sort())===JSON.stringify(g.reachable_nodes));
  for(const [m,r] of Object.entries(g.accepted_source_bindings)){const ps=body(r.file);if(typeof ps==="string"){fp("accepted source "+m,ps,r);ck("accepted source imports "+m,JSON.stringify([...ps.matchAll(/^import (\S+)/gm)].map(x=>x[1]))===JSON.stringify(g.graph[m]));}else{const row=rows.find(x=>x.path===r.file);ck("accepted reused identity "+m,!!row&&row.bytes===r.bytes&&row.sha256===r.sha256&&row.git_blob_sha1===r.git_blob_sha1);}}
  ck("prior86 rows",rows.length===86);
  for(const r of rows){const p=r.path.slice(16);ck("prior row path "+p,r.path==="prior/zero_tail/"+r.reuse.path);ck("prior row mode "+p,r.mode==="100644");if(typeof prior[p]==="string")fp("prior whole text "+p,prior[p],r);else ck("prior exact reuse "+p,/^[0-9a-f]{40}$/.test(r.git_blob_sha1)&&/^[0-9a-f]{64}$/.test(r.sha256)&&r.reuse.readback==="59461ecb0af064cafe975091f756f7936fa87035");}
  const claim=J("ACTUAL_TASK_CLAIM.json");ck("genuine current source claim",claim.taskId==="p196-r64-eight18-qfive-nine-zero-tail-symbolic"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===2&&claim.updatedAt===1798293565784&&claim.expiresAt===1798294465784&&claim.resultEventId===null);
  ck("historical claim unchanged",Z("ACTUAL_TASK_CLAIM.json").fence===1);
  const ready=J("READINESS.json");ck("target no admission",ready.status==="SOURCE_ONLY_UNCOMPILED"&&ready.native_authorization===false&&ready.independent_source_review==="PENDING");
  ck("no models or native",J("PREPARATION_OBSERVATIONS.json").native_processes===0&&J("PREPARATION_OBSERVATIONS.json").model_runs===0);
  return {schema:1,status:checks.every(x=>x.passed)?"PASS_AUTHOR_DATA_ONLY":"FAIL_AUTHOR_DATA_ONLY",check_count:checks.length,checks,failed:checks.filter(x=>!x.passed),qualification:"String/hash/JSON/graph checks only. No Lean, tactic, model, controller, helper or proof execution. This is author verification, not independent source approval."};
}
