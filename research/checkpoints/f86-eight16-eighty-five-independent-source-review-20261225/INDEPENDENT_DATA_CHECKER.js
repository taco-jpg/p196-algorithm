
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

function verifyEightyFiveSource(b,carrierRows){
 const checks=[]; const ck=(label,x)=>{checks.push({label,passed:!!x});if(!x)throw new Error(label);};
 const parse=n=>JSON.parse(b[n]), eq=(a,z)=>JSON.stringify(a)===JSON.stringify(z), fpk=["bytes","sha256","git_blob_sha1"];
 const files=parse("SOURCE_MANIFEST.json").files;
 ck("complete69 whole source bodies",Object.keys(b).length===69&&files.length===68&&new Set(files.map(r=>r.path)).size===68);
 for(const r of files){const p=fingerprint(b[r.path]);for(const k of fpk)ck("file "+r.path+" "+k,p[k]===r[k]);}
 ck("manifest self only excluded",eq([...files.map(r=>r.path),"SOURCE_MANIFEST.json"].sort(),Object.keys(b).sort()));
 const actual=new Map(carrierRows.map(r=>[r.path,r]));
 for(const [path,body] of Object.entries(b)){const r=actual.get(path),f=fingerprint(body);ck("current carrier "+path,!!r&&r.mode==="100644"&&r.sha===f.git_blob_sha1&&r.size===f.bytes);}
 const source=b["draft/OuterElevenTenEightSixteenEightyFiveSupport.lean.txt"],audit=b["draft/FullTypeAudit.lean.txt"],old=b["prior87/draft/OuterElevenTenEightFourNineSixteenEleventh.lean.txt"],oldAudit=b["prior87/draft/FullTypeAudit.lean.txt"];
 const pt=parse("PUBLIC_TYPES.json"),ep=pt.endpoint.split(".").pop(),oldEp="actual196_0001000_ten_eight_four_nine_sixteen_eleventh";
 function type(s,name){const marker="theorem "+name,index=s.indexOf(marker);ck("unique public declaration "+name,index>=0&&s.indexOf(marker,index+1)<0);const start=index+marker.length,end=s.indexOf(" := by",start);ck("public declaration has complete proof boundary "+name,end>start);return s.slice(start,end);}
 const st=type(source,ep),ot=type(old,oldEp),at=audit.slice(audit.indexOf("\nexample")+8,audit.indexOf(" := by",audit.indexOf("\nexample")));
 ck("complete current source type",st===pt.complete_source_type);
 ck("complete current literal audit type",at===pt.complete_literal_audit_type);
 const cut=t=>t.indexOf(" :\n    columnSum"),tele=st.slice(0,cut(st)),oldTele=ot.slice(0,cut(ot));
 ck("original telescope exact",tele===oldTele&&tele===pt.public_telescope&&at.slice(0,cut(at))===tele);
 const names=[...tele.matchAll(/\(([A-Za-z_][\w']*) :/g)].map(v=>v[1]);
 ck("exact17 binder sequence",eq(names,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));ck("exact14 premises",names.filter(n=>n.startsWith("h")).length===14);
 const implications=t=>t.slice(cut(t),t.indexOf("17 ≤ L"));ck("all five branch implications exact",implications(st)===implications(ot)&&implications(st).split("→").length===6);
 ck("entire SAME ancestor conclusion exact",st.slice(st.indexOf("(∃ (a p"))===ot.slice(ot.indexOf("(∃ (a p")));
 const d=parse("AUDIT_DELTA.json"),extra=d.extra_before_carry;
 const expectedType=ot.replace("SixteenEleventhSupport","SixteenEleventhEightyFiveSupport").replace("    SixteenEleventhCarrySupport",extra+"    SixteenEleventhCarrySupport");
 ck("whole source type only exact predicate refinement and two consequences",expectedType===st);
 const beforeCarry="    ((((columnSum d L 10) = 9 ∧ (Q (columnSum d L) L 9) = 10) →";
 ck("old literal audit change unique",oldAudit.split(d.old_chunk).length===2&&oldAudit.split(beforeCarry).length===2);
 let expectedAudit=oldAudit.split(d.module_before).join(d.module_after).split(d.endpoint_before).join(d.endpoint_after).replace(d.old_chunk,d.new_chunk).replace(beforeCarry,extra+beforeCarry);
 ck("whole literal audit exact forward",expectedAudit===audit);
 const reverse=audit.replace(extra+beforeCarry,beforeCarry).replace(d.new_chunk,d.old_chunk).split(d.endpoint_after).join(d.endpoint_before).split(d.module_after).join(d.module_before);
 ck("whole literal audit exact inverse",reverse===oldAudit);
 function defText(s,n){const start=s.indexOf("def "+n+" "),sep=s.indexOf(": Prop :=",start);ck("literal definition present "+n,start>=0&&sep>start);const end=s.indexOf("\n\n",sep);return s.slice(sep+9,end<0?s.length:end);}
 const support=defText(source,"SixteenEleventhEightyFiveSupport"),groups=[...support.matchAll(/w = (\d+) ∧ q = (\d+) ∧/g)],actualTuples=[];
 for(let i=0;i<groups.length;i++){const g=groups[i],seg=support.slice(g.index,(groups[i+1]?.index)||support.length);for(const m of seg.matchAll(/z = (\d+) ∧ s = (\d+)/g))actualTuples.push([+g[1],+g[2],+m[1],+m[2]]);}
 ck("literal source85 across12groups",groups.length===12&&actualTuples.length===85&&new Set(actualTuples.map(JSON.stringify)).size===85);
 const oldLiteral=[];
 for(const g of [...defText(old,"SixteenEleventhSupport").matchAll(/w = (\d+) ∧ q = (\d+) ∧ support_(\d+)_(\d+) z s/g)]){ck("prior group consistent "+g[1]+","+g[2],g[1]===g[3]&&g[2]===g[4]);for(const m of defText(old,"support_"+g[3]+"_"+g[4]).matchAll(/z = (\d+) ∧ s = (\d+)/g))oldLiteral.push([+g[1],+g[2],+m[1],+m[2]]);}
 ck("prior literal87 matches saved data only",oldLiteral.length===87&&eq(oldLiteral,parse("prior87/MODEL_INTERPRETATION.json").quadruples));
 const removed=[[17,16,15,8],[17,16,16,8]],filtered=oldLiteral.filter(t=>!removed.some(z=>eq(z,t)));
 ck("exact85 source set and order",eq(actualTuples,filtered)&&eq(actualTuples,pt.retained_quadruples)&&eq(removed,pt.removed_quadruples));
 for(const t of actualTuples)ck("retained tuple "+t.join(","),oldLiteral.some(z=>eq(z,t)));
 ck("U10=17 consequence visible in all retained literal rows",actualTuples.filter(t=>t[0]===17).length===3&&actualTuples.filter(t=>t[0]===17).every(t=>t[3]===9));
 const comp=parse("SOURCE_COMPOSITION.json");for(const h of comp.copied_private_helpers){ck("complete helper old and new "+h.name,old.includes(h.complete_text)&&source.includes(h.complete_text));const f=fingerprint(h.complete_text);for(const k of fpk)ck("helper "+h.name+" "+k,f[k]===h[k]);}
 const api=parse("API_BINDINGS.json");for(const a of api.headers){const body=b[a.source],f=fingerprint(body);for(const k of fpk)ck("API "+a.name+" whole "+k,f[k]===a.source_pin[k]);const idx=body.indexOf(a.exact_header);ck("API exact header "+a.name,idx>=0&&body.indexOf(a.exact_header,idx+1)<0&&a.exact_header.includes("theorem "+a.name));if(a.start_utf8_byte!==undefined)ck("API exact UTF8 offset "+a.name,utf8(body.slice(0,idx)).length===a.start_utf8_byte);}
 const pr=parse("prior87_review/INDEPENDENT_SOURCE_REVIEW.json");ck("prior genuine review exact actual source",pr.status==="PASS_UNCOMPILED"&&pr.candidate.commit==="aaa4b38b2f935675e8066b9e76fb43430039e86f"&&pr.source.sha256===fingerprint(old).sha256&&pr.audit.sha256===fingerprint(oldAudit).sha256);for(const k of fpk)ck("prior genuine review whole "+k,fingerprint(b["prior87_review/INDEPENDENT_SOURCE_REVIEW.json"])[k]===api.prior_review[k]);
 const cl=parse("EXACT_SOURCE_CLOSURE.json"),ocl=parse("prior87/EXACT_SOURCE_CLOSURE.json"),ib=parse("INPUT_BINDINGS.json"),oib=parse("prior87/INPUT_BINDINGS.json");
 ck("exact43 accepted2 pending1 new scope",cl.accepted_inputs===43&&cl.pending_inputs===2&&cl.new_modules===1&&cl.endpoints===1&&cl.nodes.length===46&&cl.project_edges.length===82&&cl.standard_edges.length===5);
 ck("accepted authority byte exact",b["authority/ACCEPTED_INPUTS43.json"]===b["prior87/authority/ACCEPTED_INPUTS43.json"]);
 for(let i=0;i<43;i++){ck("original accepted binding "+i,eq(ib.inputs[i],oib.inputs[i]));ck("original accepted closure node "+i,eq(cl.nodes[i],ocl.nodes[i]));}
 for(const k of ["providers","authority","accepted_roots"])ck("original43 authority field "+k,eq(ib[k],oib[k]));
 ck("old81 edges retained",eq(cl.project_edges.slice(0,-1),ocl.project_edges));ck("old5 Std edges retained",eq(cl.standard_edges,ocl.standard_edges));
 const nodes=new Map(cl.nodes.map(n=>[n.module,n])),topo=new Map(cl.topological_order.map((n,i)=>[n,i]));
 ck("unique46nodes and fulltopology",nodes.size===46&&topo.size===46&&cl.topological_order.length===46);
 for(const e of cl.project_edges)ck("dependency edge "+e.from+" -> "+e.to,nodes.has(e.from)&&nodes.has(e.to)&&topo.get(e.to)<topo.get(e.from)&&nodes.get(e.from).imports.includes(e.to));
 for(const n of cl.nodes.filter(n=>cl.pending_modules.includes(n.module)))ck("explicit uncompiled pending "+n.module,n.status==="PENDING_REVIEWED_SOURCE_NO_NATIVE_ADMISSION"&&n.native_acceptance===null);
 ck("new target not admitted",ib.new_target.native_acceptance===null&&ib.new_target.status==="NEW_SOURCE_ONLY_UNCOMPILED");
 const clean=source.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
 ck("no trust escape or external evaluation in new Lean",!/(^|\W)(sorry|admit|axiom|native_decide|unsafe)(\W|$)|#eval|implemented_by|\bextern\b/.test(clean));
 ck("same selected predecessor returned",source.includes("have hHistorySaved := hHistory")&&source.includes("obtain ⟨_a,p,_V,W,_ha,hp,_hRest⟩ := hHistory")&&source.includes("hCurrent,hIncoming,hEighteen,hSupport,hExcluded,hSeventeen,hCuts,hHistorySaved"));
 return {status:"PASS_INDEPENDENT_SOURCE_DATA_AND_TYPE_CHECKS_UNCOMPILED",checks,complete_source_type:st,complete_literal_audit_type:at,public_telescope:tele,literal_quadruples:actualTuples,removed_quadruples:removed,source:fingerprint(source),audit:fingerprint(audit),packet_tree:treeIdentity(Object.entries(b).map(([path,body])=>({path,...fingerprint(body)}))),model_executions:0,Lean_executions:0};
}
