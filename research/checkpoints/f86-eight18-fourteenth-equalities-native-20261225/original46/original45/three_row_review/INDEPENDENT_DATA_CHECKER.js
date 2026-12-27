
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

function verifyThreeRow(D) {
 const b=D.files, checks=[], ck=(label,pass)=>checks.push({label,passed:!!pass});
 const P=p=>JSON.parse(b[p]); const canonical=x=>Array.isArray(x)?x.map(canonical):(x&&typeof x==="object")?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x; const eq=(a,z)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(z));
 const pins=["bytes","sha256","git_blob_sha1"], root="research/checkpoints/f86-eight18-qtenfive-twelfth-source-20261225/";
 const manifest=P("SOURCE_MANIFEST.json"), binding=P("BODY_BINDINGS.json"), rows=Object.entries(b).map(([path,body])=>({path,...fingerprint(body)}));
 const byPath=new Map(rows.map(r=>[r.path,r])), gitRows=new Map(D.packet.tree.map(r=>[r.path,r]));
 ck("all74 complete bodies",rows.length===74);
 ck("all2523670 bytes",rows.reduce((a,r)=>a+r.bytes,0)===2523670);
 ck("manifest exact72 unique records",manifest.files.length===72&&new Set(manifest.files.map(r=>r.path)).size===72);
 ck("binding exact73 unique records",binding.files.length===73&&new Set(binding.files.map(r=>r.path)).size===73);
 for(const r of manifest.files){const f=byPath.get(r.path);ck("manifest present "+r.path,!!f);if(f){for(const k of pins)ck("manifest "+r.path+" "+k,f[k]===r[k]);ck("manifest mode "+r.path,r.mode==="100644");}}
 for(const r of binding.files){const f=byPath.get(r.path);ck("binding present "+r.path,!!f);if(f){for(const k of pins)ck("binding "+r.path+" "+k,f[k]===r[k]);ck("binding mode "+r.path,r.mode==="100644");}}
 ck("manifest exclusions exact",eq([...manifest.files.map(r=>r.path),"SOURCE_MANIFEST.json","BODY_BINDINGS.json"].sort(),Object.keys(b).sort()));
 ck("binding exclusion exact",eq([...binding.files.map(r=>r.path),"BODY_BINDINGS.json"].sort(),Object.keys(b).sort()));
 ck("raw packet nontruncated",D.packet.truncated===false&&D.packet.tree.length===88);
 ck("raw packet74 leaves",D.packet.tree.filter(r=>r.type==="blob").length===74);
 for(const r of rows){const g=gitRows.get(r.path);ck("actual Git body "+r.path,!!g&&g.type==="blob"&&g.mode==="100644"&&g.sha===r.git_blob_sha1&&g.size===r.bytes);}
 ck("packet recursive reconstruction",treeIdentity(rows)==="ff91095ed487853b36b4aa4404ad8f3effc12e9e"&&D.packet.sha==="ff91095ed487853b36b4aa4404ad8f3effc12e9e");
 for(const d of D.packet.tree.filter(r=>r.type==="tree")){const sub=rows.filter(r=>r.path.startsWith(d.path+"/")).map(r=>({...r,path:r.path.slice(d.path.length+1)}));ck("child tree "+d.path,sub.length>0&&treeIdentity(sub)===d.sha&&d.mode==="040000");}
 ck("actual source candidate",D.commit.sha==="a05050ead057ed240c3802e47e4394cafbc4168d");
 ck("actual whole tree",D.commit.tree.sha==="53fcf1e2c1c432f6d903af2b1feb261aab0eed20");
 ck("sole early parent",D.commit.parents.length===1&&D.commit.parents[0].sha==="17b7784eb2581539fe39141ed49263f6862c1539");
 ck("root research attachment",D.root_tree.tree.some(r=>r.path==="research"&&r.sha===D.research_tree.sha&&r.type==="tree"));
 ck("research checkpoints attachment",D.research_tree.tree.some(r=>r.path==="checkpoints"&&r.sha===D.checkpoints_tree.sha&&r.type==="tree"));
 ck("packet ancestor attachment",D.checkpoints_tree.tree.some(r=>r.path==="f86-eight18-qtenfive-twelfth-source-20261225"&&r.sha===D.packet.sha&&r.type==="tree"));
 ck("actual70 additive delta",D.delta.files.length===70&&D.delta.files.every(r=>r.status==="added"&&r.filename.startsWith(root)));
 const changed=new Set(D.delta.files.map(r=>r.filename.slice(root.length)));
 const early=rows.filter(r=>!changed.has(r.path)).map(r=>r.path).sort();
 ck("exact four unchanged early bodies",eq(early,["ROOT_SCOPE.json","SYMBOLIC_PROOF.md","draft/FullTypeAudit.lean.txt","draft/OuterElevenTenEightEighteenQTenFiveTwelfthSupport.lean.txt"].sort()));
 for(const r of D.delta.files){const x=byPath.get(r.filename.slice(root.length));ck("actual delta blob "+r.filename,!!x&&x.git_blob_sha1===r.sha);}
 const pt=P("PUBLIC_TYPES.json"), source=b[pt.source.file],audit=b[pt.audit.file],name=pt.endpoint.split(".").pop();
 for(const k of pins){ck("source explicit "+k,fingerprint(source)[k]===pt.source[k]);ck("audit explicit "+k,fingerprint(audit)[k]===pt.audit[k]);}
 ck("exact source31k",fingerprint(source).bytes===31146&&fingerprint(source).sha256==="a53a0b1b098855361392b6a5f3761a2023556a5b0f908235ca4b455afbc00863");
 ck("exact audit3359",fingerprint(audit).bytes===3359&&fingerprint(audit).sha256==="585bba7f81eb00f461b0ba51e359de5d69378b8e55dd335450f9fe67c3979ebb");
 const start=source.indexOf("theorem "+name),end=source.indexOf(" := by",start),fullDecl=source.slice(start,end),st=source.slice(start+8+name.length,end);
 const ast=audit.indexOf("\nexample")+8,aend=audit.indexOf(" := by",ast),at=audit.slice(ast,aend);
 ck("unique source endpoint",start>=0&&source.indexOf("theorem "+name,start+1)<0);
 ck("complete source declaration",fullDecl===pt.complete_source_declaration);
 ck("complete source type",st===pt.complete_source_type);
 ck("complete literal audit type",at===pt.complete_literal_audit_type);
 const cut=st.indexOf(" :\n    columnSum"),tele=st.slice(0,cut),acut=at.indexOf(" :\n    columnSum");
 ck("source and audit exact telescope",tele===pt.exact_public_telescope&&at.slice(0,acut)===tele);
 const bn=[...tele.matchAll(/\(([A-Za-z_]\w*) :/g)].map(x=>x[1]);
 ck("original17 binder order",eq(bn,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
 ck("original14 premise count",bn.filter(x=>x.startsWith("h")).length===14);
 ck("five unchanged conclusion implications",st.includes("columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →"));
 ck("conditional U10/Q9/Q10 guards",st.includes("(columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 9 →\n      Q (columnSum d L) L 10 = 5 →"));
 const sourceModule=pt.module,tenth="P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTenthSupport",oldpath="reference/accepted_sources/"+tenth.replaceAll(".","/")+".lean",old=b[oldpath],oa=b["reference/accepted_tenth/FullTypeAudit.lean.txt"];
 const oldName="actual196_0001000_ten_eight_eighteen_tenth_support",os=old.indexOf("theorem "+oldName)+8+oldName.length,oe=old.indexOf(" := by",os),ot=old.slice(os,oe);
 ck("accepted original telescope exact",ot.slice(0,ot.indexOf(" :\n    columnSum"))===tele);
 const strip=s=>s.replace(/\s+/g,"");
 ck("retained complete original33 literal conclusion",strip(oa).includes(strip(pt.retained_original33_literal_conclusion))&&strip(audit).includes(strip(pt.retained_original33_literal_conclusion)));
 ck("expanded new literal conclusion",strip(audit).includes(strip(pt.new_literal_conclusion)));
 ck("literal three correlated rows",source.includes("[(14, 18, 0, 1, 0), (15, 9, 1, 0, 1), (16, 18, 1, 1, 0)]")&&audit.includes("[(14, 18, 0, 1, 0), (15, 9, 1, 0, 1), (16, 18, 1, 1, 0)]"));
 ck("all33 old literal records retained",([...oa.matchAll(/\((\d+), (\d+), (\d+), (\d+)\)/g)]).every(m=>audit.includes(m[0]))&&[...oa.matchAll(/\((\d+), (\d+), (\d+), (\d+)\)/g)].length===33);
 ck("original support retained as first conjunct",st.includes("OuterElevenTenEightEighteenTenthSupport.EighteenTenthSupport")&&source.includes("refine ⟨hBase, ?_⟩"));
 ck("literal audit exact endpoint application",audit.includes("exact "+pt.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
 ck("both axiom print commands target same endpoint",source.includes("#print axioms "+name)&&audit.includes("#print axioms "+pt.endpoint));
 const declarations=[...source.matchAll(/^(private )?(theorem|def) ([A-Za-z_]\w*)/gm)].map(m=>({privacy:m[1]?"private":"public",kind:m[2],name:m[3],start:m.index}));
 ck("39 exact declarations",declarations.length===39);
 ck("37 theorems",declarations.filter(x=>x.kind==="theorem").length===37);
 ck("one public theorem",declarations.filter(x=>x.kind==="theorem"&&x.privacy==="public").length===1);
 ck("two definitions",declarations.filter(x=>x.kind==="def").length===2);
 const proofTypes=P("PROOF_TYPES.json");
 ck("proof-type count exact",proofTypes.declarations.length===39);
 for(const q of proofTypes.declarations){
  const d=declarations.find(x=>x.name===q.name);
  ck("declaration record "+q.name,!!d&&d.start===q.start_utf16&&d.kind===q.kind);
  ck("exact header "+q.name,source.slice(q.start_utf16,q.start_utf16+q.header.length)===q.header);
  ck("header digest "+q.name,fingerprint(q.header).sha256===q.header_sha256);
 }
 const composition=P("SOURCE_COMPOSITION.json");
 ck("22 copied private helpers",composition.copy_count===22&&composition.copied_private_helpers.length===22);
 for(const h of composition.copied_private_helpers){
  const prior=b[h.provider_source.file],now=source.slice(h.current_start_utf16,h.current_end_utf16),then=prior.slice(h.provider_start_utf16,h.provider_end_utf16);
  ck("complete exact copied helper "+h.name,now===h.exact_text&&then===h.exact_text);
  for(const k of pins)ck("copied helper "+h.name+" "+k,fingerprint(now)[k]===h[k]);
  ck("copied current UTF8 offsets "+h.name,utf8(source.slice(0,h.current_start_utf16)).length===h.current_start_utf8&&utf8(source.slice(0,h.current_end_utf16)).length===h.current_end_utf8);
  ck("copied old UTF8 offsets "+h.name,utf8(prior.slice(0,h.provider_start_utf16)).length===h.provider_start_utf8&&utf8(prior.slice(0,h.provider_end_utf16)).length===h.provider_end_utf8);
 }
 const newNames=declarations.filter(x=>x.kind==="theorem"&&!composition.copied_private_helpers.some(h=>h.name===x.name)).map(x=>x.name);
 ck("15 exact new theorem names",newNames.length===15&&eq(newNames,composition.new_theorem_names));
 const apis=P("API_BINDINGS.json").apis;ck("14 exact provider API bindings",apis.length===14);
 for(const a of apis){
  const t=b[a.provider_source.file];for(const k of pins)ck("API provider "+a.declaration_name+" "+k,fingerprint(t)[k]===a.provider_source[k]);
  ck("API literal complete header "+a.declaration_name,t.slice(a.start_utf16,a.start_utf16+a.header.length)===a.header&&a.header.includes("theorem "+a.declaration_name));
  ck("API byte offset "+a.declaration_name,utf8(t.slice(0,a.start_utf16)).length===a.start_utf8);
  ck("API header hash "+a.declaration_name,fingerprint(a.header).sha256===a.header_sha256);
 }
 const orig=P("authority/ORIGINAL_ACCEPTED_INPUTS44.json"),spec=P("INPUT_SPEC45.json"),ib=P("INPUT_BINDINGS.json"),cl=P("EXACT_SOURCE_CLOSURE.json"),authority=P("AUTHORITY_BINDINGS.json"),acceptance=P("authority/TENTH_ROOT_ACCEPTANCE.json");
 ck("original44 actual imports count",orig.imports.length===44&&orig.records.length===0);
 ck("source-only current45 imports",spec.imports.length===45&&spec.accepted_inputs===45&&spec.pending_inputs===0&&spec.enabled===false);
 for(let i=0;i<44;i++)ck("entire original44 authority record "+i,eq(spec.imports[i],orig.imports[i]));
 ck("entire original providers exact",eq(spec.providers,orig.providers));
 ck("original standard imports exact",eq(spec.standard_imports,orig.standard_imports));
 ck("original authority exact",eq(spec.original_authority,orig.authority));
 const origDir=D.original_native_dir.find(x=>x.name==="accepted_imports.json");
 ck("actual original native manifest row",!!origDir&&origDir.sha===fingerprint(b["authority/ORIGINAL_ACCEPTED_INPUTS44.json"]).git_blob_sha1&&origDir.size===fingerprint(b["authority/ORIGINAL_ACCEPTED_INPUTS44.json"]).bytes);
 ck("root acceptance exact direct authority body",D.root_acceptance_body===b["authority/TENTH_ROOT_ACCEPTANCE.json"]);
 for(const k of pins)ck("root acceptance direct authority pin "+k,fingerprint(D.root_acceptance_body)[k]===authority.root_acceptance[k]);
 ck("genuine root accepted original status",acceptance.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT");
 const last=spec.imports[44];ck("exact accepted supplement",eq(last,spec.supplemental_accepted_tenth)&&last.module===tenth);
 for(const k of ["bytes","sha256"]){ck("accepted Tenth source "+k,last.source[k]===acceptance.source[k]&&fingerprint(old)[k]===last.source[k]);ck("accepted Tenth object "+k,last.object[k]===acceptance.object[k]);}
 ck("accepted supplemental raw Git identities",last.source.git_blob===acceptance.source.git_blob_sha1&&last.object.git_blob===acceptance.object.git_blob_sha1);
 ck("source-only new target",spec.new_target.proof_status==="UNCOMPILED"&&spec.new_target.module===sourceModule);
 ck("null trace and key preserved",last.trace===null&&last.canonical_replay_key===null&&acceptance.trace_sha256===null&&acceptance.canonical_replay_key===null);
 ck("original supplemental modes420",last.source.original_mode===420&&last.object.original_mode===420);
 const normProvider=x=>{const y={...x};if(y.git_blob!==undefined){y.git_blob_sha1=y.git_blob;delete y.git_blob;}return y;};
 ck("45 source and object bindings",ib.source_rows.length===45&&ib.object_rows.length===45);
 for(const r of ib.source_rows){const imp=spec.imports.find(z=>z.module===r.module);for(const k of pins)ck("complete accepted source "+r.module+" "+k,fingerprint(b[r.file])[k]===r[k]);ck("accepted source provider same "+r.module,eq(normProvider(r.original_provider),normProvider(imp.source)));}
 for(const r of ib.object_rows){const imp=spec.imports.find(z=>z.module===r.module);ck("accepted object exact record "+r.module,eq(r.object,imp.object));ck("accepted source exact record "+r.module,eq(r.source,imp.source));}
 const run=P("authority/TENTH_ORIGINAL_RUN.json");
 ck("accepted previous stages exactly three",run.status==="passed"&&run.stages.length===3&&run.targets.length===1&&run.native_processes_started===3);
 for(const stg of run.stages){ck("accepted stage status "+stg.stage,stg.status==="passed"&&stg.returncode===0&&stg.module===tenth);ck("accepted stage preservation recorded "+stg.stage,stg.postcheck.status==="passed");}
 ck("accepted original target source/audit/object exact",run.targets[0].source_sha256===acceptance.source.sha256&&run.targets[0].audit_sha256===acceptance.audit.sha256&&run.targets[0].object_sha256===acceptance.object.sha256);
 ck("accepted original three axioms exact",eq(run.targets[0].endpoint_axioms[acceptance.accepted_endpoints[0]],["propext","Classical.choice","Quot.sound"]));
 ck("accepted source full statement bound",old.includes(acceptance.full_declaration));
 ck("accepted audit fully bound",fingerprint(oa).sha256===acceptance.audit.sha256);
 ck("closure45accepted0pending1new",cl.accepted_inputs===45&&cl.pending_inputs===0&&cl.new_modules===1&&cl.nodes===46&&cl.project_edges===82&&cl.standard_edges===5);
 const imports=t=>[...t.matchAll(/^import\s+([A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*)\s*$/gm)].map(x=>x[1]);
 const graph={};for(const [m,r]of Object.entries(cl.source_bindings)){graph[m]=imports(b[r.file]);for(const k of pins)ck("graph whole source "+m+" "+k,fingerprint(b[r.file])[k]===r[k]);}
 graph[sourceModule]=imports(source);
 ck("graph nodes exact",Object.keys(graph).length===46&&eq(Object.keys(graph).sort(),Object.keys(cl.graph).sort()));
 for(const [m,ds]of Object.entries(graph))ck("complete direct imports "+m,eq(ds,cl.graph[m]));
 const edges=[];for(const [from,ds]of Object.entries(graph))for(const to of ds)edges.push({from,to,kind:graph[to]?"project":"standard"});
 const edgeKey=x=>x.from+" -> "+x.to+" "+x.kind;
 ck("literal graph edges exact",eq(edges.map(edgeKey).sort(),cl.edges.map(edgeKey).sort()));
 ck("82 project edges actual",edges.filter(x=>x.kind==="project").length===82);
 ck("5 Std edges actual",edges.filter(x=>x.kind==="standard").length===5&&edges.filter(x=>x.kind==="standard").every(x=>x.to==="Std"));
 const seen=new Set(),active=new Set();let cycle=false;function walk(m){if(active.has(m)){cycle=true;return;}if(seen.has(m))return;active.add(m);seen.add(m);for(const v of graph[m]||[])if(graph[v])walk(v);active.delete(m);}walk(sourceModule);
 ck("all46 reachable without cycles",seen.size===46&&!cycle&&eq([...seen].sort(),cl.reachable_nodes));
 ck("only direct accepted Tenth import",eq(graph[sourceModule],[tenth])&&eq(cl.direct_target_imports,[tenth]));
 const clean=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no proof escape or evaluator",!/(^|\W)(sorry|admit|axiom|native_decide|unsafe)(\W|$)|#eval|implemented_by|\bextern\b/.test(clean));
 ck("original source options retained",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&source.includes("set_option maxRecDepth 1024")&&source.includes("set_option maxHeartbeats 8000000"));
 ck("SAME actual argument application",source.includes("t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n      hUfour hUfive hUseven hUeight hUnine"));
 ck("SAME canonical U derived",source.includes("NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan"));
 ck("existing width derived not new premise",source.includes("obtain ⟨hLseventeen, _hQsix, hQseven, hQeight, _hPaired, _history⟩ := hPrior")&&!tele.includes("17 ≤ L"));
 ck("SAME future small row used",source.includes("have hFuture := actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal")&&source.includes("hQseven hQeight hUten hQnine hQten hFuture.2"));
 ck("current no-stage no-model status",P("STATUS.json").native_stages_executed===0&&P("STATUS.json").numerical_models_executed===0);
 return {schema:1,status:checks.every(x=>x.passed)?"PASS_INDEPENDENT_SOURCE_DATA_UNCOMPILED":"FAIL",check_count:checks.length,checks,failed:checks.filter(x=>!x.passed),source:fingerprint(source),audit:fingerprint(audit),complete_source_type:st,complete_literal_audit_type:at,public_telescope:tele,declarations,packet_tree:treeIdentity(rows),current_operations:{Lean:0,model:0,controller:0,author_checker:0,original_endpoints:0,ref_changes:0}};
}
