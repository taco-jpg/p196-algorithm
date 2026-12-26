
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

function review(I){
 const checks=[],failed=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(ok,name)=>{checks.push({name,passed:!!ok});if(!ok)failed.push(name);};
 const safe=p=>!p.startsWith("/")&&!p.split("/").some(x=>!x||x==="."||x==="..")&&!p.includes("\\");
 const blobs=t=>Object.fromEntries(t.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 const A=I.authorities,C=blobs(A.r17_packet),B=blobs(I.baseline_tree),S=blobs(I.source_tree),known={};
 for(const r of I.whole_bodies.concat(I.source_remaining)){const f=fingerprint(r.body);check(f.git_blob_sha1===r.sha,"full Git body "+r.path);if(known[r.sha])check(known[r.sha].body===r.body,"alias "+r.path);known[r.sha]={body:r.body,...f};}
 const historical=fingerprint(I.prior_genuine_controls.body);check(historical.sha256==="7898b474ec4aa924689fa8e5ac84eb8013d0eefc7f26f32c22dc2d9278ea28d1"&&historical.git_blob_sha1===I.prior_genuine_controls.sha,"historical genuine controls");
 known[historical.git_blob_sha1]={body:I.prior_genuine_controls.body,...historical};
 const body=p=>known[C[p]?.sha]?.body,json=p=>JSON.parse(body(p));
 const pins=json("gate_pins.json"),oldPins=json("prior/bypassed_simp_preparation/gate_pins.json"),req=json("CONTROL_REVIEW_REQUIREMENTS.json"),commit=A.r17_commit;
 check(commit.sha==="0c3c3949c731d9a71fc76141c455534471612def"&&commit.tree.sha==="2a2b5b67b177e6ea623d6c34a6dfdeb99e47a240"&&eq(commit.parents.map(x=>x.sha),["99c3ab709f3f18bc4f643c3596e825ab94647845"]),"candidate exact commit/tree/parent");
 check(!A.r17_packet.truncated&&Object.keys(C).length===1021&&A.r17_packet.sha==="97c3db0f732fcf380f01b6e9ddcfc600c897198b","complete current1021");
 check(!I.baseline_tree.truncated&&Object.keys(B).length===968&&I.baseline_tree.sha==="dfa22591d839e90dc8452f3b0983e03850e7fd29","complete baseline968");
 check(!I.source_tree.truncated&&Object.keys(S).length===23&&I.source_tree.sha==="e2ba4baba08fa4c11fcb0e684b0deb9e433ac234","complete reviewed source23");
 for(const[a,b,allowed,add]of [[A.r17_root,A.r17_parent_root,"research",false],[A.r17_research,A.r17_parent_research,"checkpoints",false],[A.r17_checkpoints,A.r17_parent_checkpoints,"f86-eight17-explicit-carry-native-20261225",true]]){
  const m=Object.fromEntries(a.tree.map(x=>[x.path,x])),n=Object.fromEntries(b.tree.map(x=>[x.path,x]));check(!a.truncated&&!b.truncated,"complete enclosing tree "+allowed);
  for(const k of new Set([...Object.keys(m),...Object.keys(n)]))if(k!==allowed)check(eq(m[k],n[k]),"unchanged enclosing "+a.sha+"/"+k);
  check(!!m[allowed]&&(!add||!n[allowed]),"sole allowed enclosing entry "+allowed);
 }
 const catalog={};
 for(const[p,r]of Object.entries(B)){const hash=p==="gate_pins.json"?fingerprint(body("prior/bypassed_simp_preparation/gate_pins.json")).sha256:oldPins.files[p];check(safe(p)&&r.mode==="100644"&&/^[0-9a-f]{64}$/.test(hash),"baseline exact pin "+p);if(catalog[r.sha])check(catalog[r.sha].sha256===hash,"baseline hash alias "+p);catalog[r.sha]={bytes:r.size,sha256:hash,git_blob_sha1:r.sha,mode:r.mode,origin:"previous complete authenticated body read and actual baseline Git identity"};}
 for(const[p,r]of Object.entries(S))check(known[r.sha]?.bytes===r.size&&r.mode==="100644","whole genuine source body "+p);
 for(const[sha,r]of Object.entries(known))catalog[sha]={bytes:r.bytes,sha256:r.sha256,git_blob_sha1:sha,mode:"100644",origin:"independently fresh complete body, recomputed SHA256 and GitSHA1"};
 const rows=Object.entries(C).map(([p,r])=>{const d=catalog[r.sha];check(safe(p)&&r.mode==="100644"&&d?.bytes===r.size,"current provenance "+p);return{path:p,...d};});
 const current=Object.fromEntries(rows.map(x=>[x.path,x])),preserved=json("ORIGINAL968_BASELINE_PRESERVATION.json");
 check(preserved.files.length===968&&eq(preserved.files.map(x=>x.path).sort(),Object.keys(B).sort()),"exact968 preservation domain");
 for(const r of preserved.files){const b=B[r.path],c=C[r.current_preserved_path];check(!!c&&c.sha===b.sha&&c.mode===b.mode&&c.size===b.size&&r.git_blob_sha1===b.sha&&r.bytes===b.size&&r.mode===b.mode&&r.sha256===catalog[b.sha].sha256,"whole original preserved "+r.path);}
 const pinNames=Object.keys(C).filter(p=>p!=="gate_pins.json").sort();
 check(pinNames.length===1020&&eq(Object.keys(pins.files).sort(),pinNames),"all1020 pin domain");
 for(const p of pinNames)check(pins.files[p]===current[p]?.sha256,"current immutable pin "+p);
 check(A.r17_readback.all_actual_packet_blob_bindings.length===1021,"complete current readback domain");
 for(const r of A.r17_readback.all_actual_packet_blob_bindings){const c=current[r.path];check(!!c&&r.bytes===c.bytes&&r.sha256===c.sha256&&r.git_blob_sha1===c.git_blob_sha1&&r.mode===c.mode,"actual readback binding "+r.path);}
 for(const name of ["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]){const t=json(name);check(eq(Object.keys(t.files).sort(),Object.keys(C).filter(p=>!t.excluded_recursive_and_mutable_metadata.includes(p)).sort()),"complete metadata domain "+name);for(const[p,r]of Object.entries(t.files)){const c=current[p];check(!!c&&r.bytes===c.bytes&&r.sha256===c.sha256&&r.git_blob_sha1===c.git_blob_sha1&&r.mode===c.mode,"metadata exact body "+name+"/"+p);}}

 const count=(s,t)=>s.split(t).length-1;
 for(const[label,name,n]of [["controller","CONTROLLER_DELTA.json",4],["workflow","WORKFLOW_DELTA.json",3]]){
  const d=json(name),before=body(d.baseline_file),after=body(d.current_file);
  check(d.groups.length===n&&d.group_count===n,"exact "+label+" group count");
  let f=before;for(const g of d.groups){check(count(f,g.before)===g.count,label+" forward "+g.label);f=f.split(g.before).join(g.after);}check(f===after,label+" whole forward");
  let r=after;for(const g of [...d.groups].reverse()){check(count(r,g.after)===g.count,label+" inverse "+g.label);r=r.split(g.after).join(g.before);}check(r===before,label+" whole inverse");
  for(const[tag,spec,t]of [["before",d.before,before],["after",d.after,after]]){const h=fingerprint(t);check(spec.bytes===h.bytes&&spec.sha256===h.sha256&&spec.git_blob_sha1===h.git_blob_sha1,label+" exact "+tag);}
 }
 const canonical=x=>JSON.stringify(x,(k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const equal=(a,b)=>canonical(a)===canonical(b),strip=p=>Object.fromEntries(Object.entries(p).filter(([k])=>k!=="files"));
 const cfg=json("CONFIG_DELTA.json"),fwd=JSON.parse(JSON.stringify(strip(oldPins))),inv=JSON.parse(JSON.stringify(strip(pins)));
 check(cfg.changes.length===7&&cfg.group_count===7&&equal(cfg.old_non_files,fwd)&&equal(cfg.new_non_files,inv),"complete seven config differences");
 for(const c of cfg.changes){check(Object.hasOwn(fwd,c.key)===c.before_present&&equal(fwd[c.key],c.before),"config prior "+c.key);if(c.after_present)fwd[c.key]=c.after;else delete fwd[c.key];}
 for(const c of [...cfg.changes].reverse()){check(Object.hasOwn(inv,c.key)===c.after_present&&equal(inv[c.key],c.after),"config current "+c.key);if(c.before_present)inv[c.key]=c.before;else delete inv[c.key];}
 check(equal(fwd,strip(pins))&&equal(inv,strip(oldPins)),"whole configuration forward/inverse");
 const code=body("run_gate.py"),oldCode=body("prior/bypassed_simp_preparation/run_gate.py");
 const tail=code.slice(-15839),stageBegin=code.indexOf("        def stage"),stageEnd=code.indexOf('        need(len(record["targets"])',stageBegin),stage=code.slice(stageBegin,stageEnd);
 check(tail===oldCode.slice(-15839)&&fingerprint(tail).sha256==="dc63c2d831f8f9ef591272682b22963b443386980bbcc72a87cbb5520dbf953d","whole15839 restoration-through-main unchanged");
 const os=oldCode.indexOf("        def stage"),oe=oldCode.indexOf('        need(len(record["targets"])',os);
 check(stage.length===3921&&stage===oldCode.slice(os,oe)&&fingerprint(stage).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4","whole3921 native stage unchanged");
 const functions=t=>{const ms=[...t.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],t.slice(m.index,ms[i+1]?.index??t.length)]));};
 const fn=functions(code),oldfn=functions(oldCode);check(equal(Object.keys(fn),Object.keys(oldfn)),"same functions");
 for(const n of Object.keys(fn))if(n!=="preflight")check(fn[n]===oldfn[n],"whole non-preflight function "+n);
 const scope={accepted_inputs:42,new_modules:1,new_endpoints:1,native_stages:3},limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
 check(pins.enabled===false&&pins.activation_blockers.length===2&&equal(pins.new_scope,scope)&&equal(pins.limits,limits),"disabled bounded42/1/1/3");
 check(equal(pins.runtime,oldPins.runtime)&&pins.runtime.actual_runtime_entry_count===5151&&pins.runtime.hydrator_parent_count===6,"whole original5151 runtime guards");
 for(const p of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"])check(C[p].sha===B[p].sha&&current[p].sha256===json("CODE_REUSE.json").helpers[p].sha256,"whole unchanged executable helper "+p);
 check(Object.keys(req.approved_code_sha256).length===4&&Object.entries(req.approved_code_sha256).every(([p,h])=>current[p].sha256===h),"all four executable code approvals");
 check(pins.proposed_branch==="research/f86-eight17-explicit-carry-native-20261225"&&pins.proposed_workflow===".github/workflows/research-f86-eight17-explicit-carry-native-20261225.yml","exact prospective route");
 check(equal(Object.keys(pins.control_review).sort(),["file","sha256"])&&pins.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&pins.control_review.sha256===pins.files["INDEPENDENT_CONTROL_REVIEW.json"],"exact two-field operative review descriptor");
 const claim=json("ACTUAL_NATIVE_CLAIM.json").task;
 check(claim.taskId==="p196-r64-eight17-native-42-1-1"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===4&&claim.status==="active"&&claim.resultEventId===null&&claim.updatedAt===1798251593380&&claim.expiresAt===1798252493380&&claim.expiresAt-claim.updatedAt===900000&&pins.native_task_fence===4,"genuine historical fence4 issuance; no live TTL assertion");
 const review=A.r17_source_review,comp=json("explicit_carry_review/INDEPENDENT_BINDINGS.json"),delta=json("explicit_carry_source/PROOF_DELTA.json");
 const source=body("explicit_carry_source/draft/OuterElevenTenEightFourNineSeventeen.lean.txt"),audit=body("explicit_carry_source/draft/ImportedAudit.lean.txt"),oldSource=body("explicit_carry_source/prior_source/OuterElevenTenEightFourNineSeventeen.lean.txt");
 check(fingerprint(source).bytes===30283&&fingerprint(source).sha256==="c300ec07ffad83465fe320d03a35bb9432dea464323010478e777de3947cd6fb"&&fingerprint(audit).bytes===1775&&fingerprint(audit).sha256==="31bc34c3559bbe8aeee1f8a925f86cb71db6855a279cec148b9c1652a831a236","exact30283/1775 proof and audit");
 check(review.status==="PASS_UNCOMPILED"&&review.candidate.commit==="eb38b4d4a4a50863ce563904eb6011a57f6b4bb7"&&review.static_verification.check_count===244&&review.static_verification.failed.length===0&&review.static_verification.complete_current_body_reads===17&&review.static_verification.actual_prior46_git_identity_checks===46,"genuine current244 source review");
 check(comp.status==="PASS_DATA_ONLY"&&comp.check_count===244&&comp.failed.length===0&&comp.complete_current_body_bindings.length===17&&equal(comp.candidate,review.candidate)&&equal(comp.source_delta,delta),"whole genuine244 companion");
 check(fingerprint(body("explicit_carry_review/INDEPENDENT_BINDINGS.json")).sha256===review.bindings.sha256&&fingerprint(body("explicit_carry_review/INDEPENDENT_BINDINGS.json")).bytes===review.bindings.bytes,"genuine companion body bytes");
 check(delta.private_proof==="grand_ninth_from_nine"&&count(oldSource,delta.before)===1&&count(source,delta.after)===1&&oldSource.replace(delta.before,delta.after)===source&&source.replace(delta.after,delta.before)===oldSource,"one whole private proof inverse");
 const headers=t=>[...t.matchAll(/(?:private\s+)?theorem\s+[A-Za-z0-9_']+[\s\S]*?:=\s*by/g)].map(x=>x[0]);
 check(headers(source).length===20&&equal(headers(source),headers(oldSource)),"all20 unchanged theorem headers");
 check(equal(utf8(source).slice(-4514),utf8(oldSource).slice(-4514))&&sha256bytes(utf8(source).slice(-4514))==="5a4e7bcddf9f7a66b8da343e0b9df35a07dc2fdc2264941c7e65d8db57f3609f","whole4514 public suffix");

 const ep=json("ENDPOINTS.json").endpoints,marker="theorem "+ep[0].endpoint.split(".").at(-1);
 check(ep.length===1&&count(source,marker)===1&&count(audit,"\nexample\n")===1,"single complete original endpoint");
 const literal=source.split(marker)[1].split(" := by")[0],aliteral=audit.split("\nexample")[1].split(" :=")[0];
 check(literal===aliteral&&literal===ep[0].literal_type&&aliteral===ep[0].audit_literal_type&&literal===review.literal_full_type&&literal===comp.literal_full_type&&sha256bytes(utf8(literal))===ep[0].literal_type_sha256,"literal complete source/audit/review equality");
 const binders=[...literal.matchAll(/\(([A-Za-z][A-Za-z0-9_']*)\s*:/g)].map(x=>x[1]);
 check(binders.length===17&&binders.filter(x=>!["t","d","L"].includes(x)).length===14&&review.original_binders===17&&review.original_premises===14,"original17 binders14 premises");
 check(literal.includes("Q (columnSum d L) L 9 ≤ 4")&&literal.includes("1 ≤ Q (columnSum d L) L 9")&&!literal.includes("≠ 3"),"Q9=3 retained");
 check(!/\b(sorry|admit|native_decide|axiom)\b/.test(source.replace(/--[^\n]*/g,"")),"no proof placeholders or native_decide");
 const accepted=json("accepted_imports.json"),graph=json("EXACT_SOURCE_CLOSURE.json");
 check(accepted.imports.length===42&&accepted.pending_roots.length===0&&equal(accepted.imports,comp.accepted_input_records)&&equal(graph,comp.source_graph),"all42 complete input records and graph equal genuine source review");
 check(C["accepted_imports.json"].sha===B["accepted_imports.json"].sha&&pins.closure.expected_import_count===42&&pins.closure.sha256===current["accepted_imports.json"].sha256&&equal(pins.closure,req.operative_closure_spec),"whole original42 manifest and operative closure");
 check(graph.total_nodes===43&&graph.project_edges===79&&graph.standard_edges===5&&graph.pending_dependency_modules.length===0&&graph.all_nodes_reachable===true,"closed43 nodes79 project5 standard edges");
 for(const r of accepted.imports)check(r.source.bytes>0&&r.object.bytes>0&&/^[0-9a-f]{64}$/.test(r.source.sha256)&&/^[0-9a-f]{64}$/.test(r.object.sha256),"complete accepted source/object "+r.module);
 for(const[p,t]of Object.entries(C))if(p.startsWith("explicit_carry_source/")||p.startsWith("explicit_carry_review/"))check(!!known[t.sha],"all source/review aliases read "+p);
 const projection=json("ORIGINAL_BYTE_PROJECTION.json"),workflow=body("WORKFLOW.yml");
 check(projection.member_count===9&&projection.members.length===9&&new Set(projection.members).size===9&&projection.sealed_original_first&&projection.partial_objects_never_accepted&&projection.chunk_bytes===24576&&projection.per_file_and_total_bound===16777216,"nine sealed original members and unchanged bounds");
 check(workflow.includes("--check\n          mkdir")&&workflow.indexOf("--check\n          mkdir")<workflow.indexOf("- name: Restore the exact previously exported runtime")&&workflow.includes("ast.parse((packet/name).read_text()")&&workflow.includes("live.read_bytes()!=(packet/'WORKFLOW.yml').read_bytes()"),"mandatory bootstrap exact AST/hash/metadata check before runtime/proof");
 check(workflow.includes("cancel-in-progress: false")&&workflow.includes("timeout-minutes: 90")&&workflow.includes("persist-credentials: false")&&workflow.includes("contents: read")&&workflow.includes("actions: read")&&workflow.includes("github.run_attempt == 1")&&workflow.includes('exit "$P196_GLOBAL39_CONTROLLER_STATUS"'),"bounded first attempt and failure propagation");
 check(workflow.indexOf("# Read-only byte projection after the original archive has been sealed.")>workflow.indexOf("with zipfile.ZipFile(out,'w'"),"post-seal original byte projection");
 check(req.packet_file_count===1021&&req.approved_immutable_input_count===1019&&equal(req.approved_scope,scope)&&equal(req.approved_limits,limits)&&req.approved_workflow_sha256===current["WORKFLOW.yml"].sha256,"complete exact review requirements");
 const immutable=Object.fromEntries(Object.entries(pins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"));check(Object.keys(immutable).length===1019,"only current review omitted from1019 immutable approvals");
 return {schema:1,status:failed.length?"FAILED":"PASS_DATA_ONLY",check_count:checks.length,failed,checks,candidate:{commit:commit.sha,tree:commit.tree.sha,sole_parent:commit.parents[0].sha,root:"research/checkpoints/f86-eight17-explicit-carry-native-20261225",packet_tree:A.r17_packet.sha},all_current_body_bindings:rows,original968_preservation:preserved.files,complete_current_source_and_review_blobs:Object.entries(S).map(([p,r])=>({path:p,bytes:known[r.sha].bytes,sha256:known[r.sha].sha256,git_blob_sha1:r.sha,mode:r.mode})),approved_scope:scope,approved_limits:limits,approved_code_sha256:Object.fromEntries(Object.keys(req.approved_code_sha256).map(p=>[p,current[p].sha256])),approved_immutable_input_sha256:immutable,approved_workflow_sha256:current["WORKFLOW.yml"].sha256,approved_input_handoff_sha256:current["ACCEPTED42_HANDOFF.json"].sha256,source:fingerprint(source),audit:fingerprint(audit),literal_full_type:literal,exact_inverses:{controller_groups:4,workflow_groups:3,configuration_groups:7,private_proof_groups:1},whole_preserved_code:{restoration_through_main:{bytes:15839,sha256:fingerprint(tail).sha256},native_stage:{bytes:3921,sha256:fingerprint(stage).sha256}},disclosure:{native_processes:0,model_evaluations:0,controller_or_helper_imports_or_invocations:0,provider_acquisitions:0,ref_mutations:0,prior_local_checker_result:"unknown: executor offline; no success inferred",cloud_data_only_review:true,prior_body_reuse:"Previously authenticated whole-body reads, actual original968 Git identities and original frozen SHA256 map. Current controls/helpers/source/review bytes freshly read and recomputed."},P196_status:"UNDECIDED"};
}

if(typeof module!=="undefined"&&module.exports){module.exports={review};if(require.main===module){const fs=require("fs");const result=review(JSON.parse(fs.readFileSync(process.argv[2],"utf8")));fs.writeFileSync(process.argv[3]||"CONTROL_REVIEW_RESULT.json",JSON.stringify(result,null,2)+"\n");process.stdout.write(JSON.stringify({status:result.status,check_count:result.check_count,failed:result.failed})+"\n");process.exitCode=result.failed.length?1:0;}}
