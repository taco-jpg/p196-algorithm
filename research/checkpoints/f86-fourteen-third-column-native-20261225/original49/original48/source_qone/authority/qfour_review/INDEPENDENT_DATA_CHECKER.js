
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



function treeIdentity(entries){
 const out=[];const es=[...entries].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 for(const e of es){out.push(...utf8(parseInt(e.mode,8).toString(8)+" "+e.path+"\0"));for(let i=0;i<40;i+=2)out.push(parseInt(e.sha.slice(i,i+2),16));}
 return sha1bytes(utf8("tree "+out.length+"\0").concat(out));
}


/* Independent DATA-only review checker. No Lean, model, native, provider, filesystem, or controller execution.
   Input D contains complete already-read strings, exact Git responses and source origins. */
function reviewData(D) {
 const checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,ok,detail=null)=>{checks.push({id,passed:!!ok,...(detail===null?{}:{detail})});};
 const F=D.files, J=p=>JSON.parse(F[p]), H=fingerprint;
 const sourcePath="draft/OuterElevenTenEightSeventeenQFourTwelfthSupport.lean.txt";
 const auditPath="draft/FullTypeAudit.lean.txt";
 const source=F[sourcePath],audit=F[auditPath],types=J("PUBLIC_TYPES.json"),closure=J("EXACT_SOURCE_CLOSURE.json"),inputs=J("INPUT_BINDINGS.json"),prior=J("prior/NINETEEN_INPUT_BINDINGS.json");
 const endpoint=types.endpoint.split(".").at(-1);
 const module=types.module;
 const once=(s,a)=>s.split(a).length-1===1;
 const stripComments=s=>{
  let o="",d=0;
  for(let i=0;i<s.length;){if(s.slice(i,i+2)==="/-"){d++;i+=2;continue;}if(d&&s.slice(i,i+2)==="-/"){d--;i+=2;continue;}if(!d&&s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;continue;}if(!d)o+=s[i];else if(s[i]==="\n")o+="\n";i++;}return o;
 };
 const imports=s=>Array.from(stripComments(s).matchAll(/^import[ \t]+([^\n]+)/gm)).flatMap(x=>x[1].trim().split(/\s+/));
 const literal=(s,name)=>{const token="theorem "+name;const i=s.indexOf(token);if(i<0)throw new Error("missing theorem "+name);const j=s.indexOf(" := by",i);if(j<0)throw new Error("missing body "+name);return s.slice(i+token.length,j);};
 const auditLiteral=s=>{const i=s.indexOf("\nexample");const j=s.indexOf(" :=",i);if(i<0||j<0)throw new Error("audit syntax");return s.slice(i+"\nexample".length,j);};
 const binders=t=>{let depth=0,start=-1,out=[],end=-1;for(let i=0;i<t.length;i++){if(t[i]==="("){if(depth===0)start=i;depth++;}else if(t[i]===")"){depth--;if(depth===0)out.push(t.slice(start,i+1));}else if(t[i]===":"&&depth===0){end=i+1;break;}}return {rows:out,telescope:t.slice(0,end),rest:t.slice(end)};};
 const tuples=(s,n)=>Array.from(s.matchAll(new RegExp("\\(\\s*(\\d+(?:\\s*,\\s*\\d+){"+(n-1)+"})\\s*\\)","g"))).map(x=>x[1].split(",").map(y=>Number(y.trim())));
 const idFields=(prefix,actual,expected,fields=["bytes","sha256","git_blob_sha1"])=>{for(const k of fields)check(prefix+":"+k,actual[k]===expected[k],{actual:actual[k],expected:expected[k]});};
 check("SHA256:empty",sha256bytes([])==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
 check("SHA256:abc",sha256bytes(utf8("abc"))==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
 check("SHA1:empty",sha1bytes([])==="da39a3ee5e6b4b0d3255bfef95601890afd80709");
 check("SHA1:abc",sha1bytes(utf8("abc"))==="a9993e364706816aba3e25717850c26c9cd0d89d");
 check("candidate:commit",D.candidate.sha==="6c44fec9d1baad3df710c7dfd6630799070f1a36");
 check("candidate:tree",D.candidate.tree.sha==="849f68a415d48f369104521fd8b76155f02932b0");
 check("candidate:sole-parent",eq(D.candidate.parents.map(x=>x.sha),["62b914454b0831cd10775b345b1f4d93164d6099"]));
 check("candidate:packet-not-truncated",D.tree.truncated===false);
 const actualLeaves=D.tree.tree.filter(x=>x.type==="blob"),fileBindings=[];
 check("candidate:42-files",actualLeaves.length===42&&Object.keys(F).length===42);
 check("candidate:exact-file-set",eq(Object.keys(F).sort(),actualLeaves.map(x=>x.path).sort()));
 for(const row of actualLeaves){const h=H(F[row.path]);fileBindings.push({path:row.path,...h,actual_git:row});
  check("body:"+row.path+":mode",row.mode==="100644");check("body:"+row.path+":size",h.bytes===row.size);
  check("body:"+row.path+":Git",h.git_blob_sha1===row.sha);
 }
 check("candidate:complete-bytes",fileBindings.reduce((a,b)=>a+b.bytes,0)===2036172);
 const computedTrees={};
 function buildTree(prefix){
  const own=actualLeaves.filter(x=>x.path.startsWith(prefix)&&!x.path.slice(prefix.length).includes("/")).map(x=>({path:x.path.slice(prefix.length),mode:x.mode,type:x.type,sha:x.sha}));
  const dirs=[...new Set(actualLeaves.filter(x=>x.path.startsWith(prefix)&&x.path.slice(prefix.length).includes("/")).map(x=>x.path.slice(prefix.length).split("/")[0]))];
  for(const dir of dirs)own.push({path:dir,mode:"040000",type:"tree",sha:buildTree(prefix+dir+"/")});
  const id=treeIdentity(own);computedTrees[prefix.replace(/\/$/,"")]=id;return id;
 }
 const packet=buildTree("");
 check("tree:packet",packet===D.tree.sha&&packet==="91dba16a0a5e727d699b997e257d3e9b35eecb39");
 for(const row of D.tree.tree.filter(x=>x.type==="tree"))check("tree:nested:"+row.path,computedTrees[row.path]===row.sha);
 for(const a of D.ancestors){check("tree:ancestor:"+a.path,treeIdentity(a.body.tree)===a.body.sha);check("tree:ancestor-complete:"+a.path,a.body.truncated===false);}
 check("tree:research-link",D.ancestors[0].body.tree.find(x=>x.path==="research").sha===D.ancestors[1].body.sha);
 check("tree:checkpoints-link",D.ancestors[1].body.tree.find(x=>x.path==="checkpoints").sha===D.ancestors[2].body.sha);
 check("tree:packet-link",D.ancestors[2].body.tree.find(x=>x.path===D.root.split("/").at(-1)).sha===packet);
 const changes=D.delta.files;
 check("delta:38-current-paths",changes.length===38);
 check("delta:37-additions",changes.filter(x=>x.status==="added").length===37);
 check("delta:only-scope-modification",eq(changes.filter(x=>x.status!=="added").map(x=>({path:x.filename,status:x.status})),[{path:D.root+"/ROOT_SCOPE.json",status:"modified"}]));
 check("delta:all-under-packet",changes.every(x=>x.filename.startsWith(D.root+"/")));
 const unchanged=actualLeaves.filter(x=>!changes.some(y=>y.filename===D.root+"/"+x.path)).map(x=>x.path).sort();
 check("delta:four-early-bodies-unchanged",eq(unchanged,["AUTHORING_HISTORY.json","SYMBOLIC_PROOF.md",auditPath,sourcePath].sort()),unchanged);
 const oldscope=JSON.parse(D.early_scope),scope=J("ROOT_SCOPE.json");
 for(const k of Object.keys(oldscope).filter(x=>!["source_closure","status"].includes(x)))check("early-scope:unchanged:"+k,eq(oldscope[k],scope[k]));
 check("early-scope:exact-completion-fields",eq(Object.keys(oldscope).filter(k=>!eq(oldscope[k],scope[k])).sort(),["source_closure","status"]));
 check("early-scope:completion-status",oldscope.status==="SOURCE_ONLY_UNCOMPILED_CLOSURE_PREPARATION_PENDING"&&scope.status==="SOURCE_ONLY_UNCOMPILED");
 const manifest=J("SOURCE_MANIFEST.json");
 check("manifest:41-self-excluded",manifest.files.length===41&&eq(manifest.exclusions,["SOURCE_MANIFEST.json"]));
 check("manifest:path-set",eq(manifest.files.map(x=>x.path).sort(),Object.keys(F).filter(x=>x!=="SOURCE_MANIFEST.json").sort()));
 for(const row of manifest.files)idFields("manifest:"+row.path,H(F[row.path]),row,["bytes","sha256","git_blob_sha1","mode"]);
 idFields("source:exact",H(source),{bytes:41003,sha256:"dc116818a0b6c3b8343ef240fc5919b58aa80b4380049a098c610e7fba33c9f2",git_blob_sha1:"a1739fc77673d86ede97c77cfb0b68dc88405e64"});
 idFields("audit:exact",H(audit),{bytes:3477,sha256:"52751b18122bd244f29a8b5f8f1ea1cbd9eb70a05b94ffb848385ee039b54432",git_blob_sha1:"df7319b68a4671554078c06c82c7827c3e490a40"});
 const publicType=literal(source,endpoint),fullAuditType=auditLiteral(audit);
 check("type:source-exact",publicType===types.literal_type);
 check("type:audit-exact",fullAuditType===types.full_literal_type);
 check("type:full-declaration","theorem "+endpoint+publicType===types.full_declaration);
 check("type:source-hash",H(publicType).sha256===types.literal_type_sha256);
 check("type:audit-hash",H(fullAuditType).sha256===types.full_literal_type_sha256);
 const b=binders(publicType),ab=binders(fullAuditType);
 check("type:17-binders",b.rows.length===17);check("type:14-premises",b.rows.filter(x=>/^\((?!t :|d :|L :)/.test(x)).length===14);
 check("type:audit-telescope",ab.telescope===b.telescope);check("type:metadata-telescope",b.telescope===types.public_telescope);
 const args="t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree";
 check("type:all-17-arguments",audit.includes(types.endpoint+"\n    "+args));
 check("type:literal-axiom-print",audit.includes("#print axioms "+types.endpoint));
 const branchPrefix="\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →\n";
 check("type:five-conclusion-implications",b.rest.startsWith(branchPrefix)&&ab.rest.startsWith(branchPrefix));
 const td=J("TYPE_DELTA.json"),oldName="actual196_0001000_ten_eight_seventeen_nineteen_support";
 check("type:old-source",literal(F["reference/NINETEEN_SOURCE.lean.txt"],oldName)===td.old);
 check("type:old-audit",auditLiteral(F["reference/NINETEEN_FULL_TYPE_AUDIT.lean.txt"])===td.old_audit_literal);
 check("type:current-recorded-source",td.new===publicType);check("type:current-recorded-audit",td.new_audit_literal===fullAuditType);
 let forward=td.old;
 for(let i=0;i<td.source_span_replacements.length;i++){const x=td.source_span_replacements[i];check("type:forward-unique:"+i,once(forward,x.before));forward=forward.replace(x.before,x.after);}
 check("type:forward",forward===publicType);
 let inverse=publicType;
 for(let i=td.source_span_replacements.length-1;i>=0;i--){const x=td.source_span_replacements[i];check("type:inverse-unique:"+i,once(inverse,x.after));inverse=inverse.replace(x.after,x.before);}
 check("type:inverse",inverse===td.old);
 check("type:old-telescope-preserved",binders(td.old).telescope===b.telescope);
 idFields("type:old-binding",H(td.old),td.old_binding);idFields("type:new-binding",H(publicType),td.new_binding);
 const expectedRows=[[17,4,4,1,0,1],[17,5,9,0,1,0],[17,5,13,1,1,0],[17,6,9,1,0,0],[17,6,18,0,1,1],[18,7,4,0,0,1],[18,8,13,0,1,0],[18,8,18,1,1,1]];
 const listSection=source.slice(source.indexOf("def qFourTwelfthRows"),source.indexOf("def QFourTwelfthSupport"));
 const oldTextForRows=F["reference/NINETEEN_SOURCE.lean.txt"];
 const oldListSection=oldTextForRows.slice(oldTextForRows.indexOf("def nineteenRows"),oldTextForRows.indexOf("def NineteenSupport"));
 const rows=tuples(listSection,6),oldrows=tuples(oldListSection,4);
 check("rows:source-eight",eq(rows,expectedRows));check("rows:audit-eight",eq(tuples(fullAuditType,6),expectedRows));
 check("rows:metadata-eight",eq(types.literal_support,expectedRows));
 check("rows:old-nineteen-retained",oldrows.length===19&&eq(tuples(fullAuditType,4),oldrows));
 check("rows:metadata-nineteen",eq(types.retained_nineteen_rows,oldrows));
 check("rows:filter-only-two",eq(oldrows.filter(x=>x[1]===4),[[17,4,5,0],[18,4,14,1]]));
 check("rows:definition-membership",source.includes("def QFourTwelfthSupport (u x q a b c : Nat) : Prop :=\n  (u, x, q, a, b, c) ∈ qFourTwelfthRows"));
 const oldLit=td.old_audit_literal;
 const oldPrefix=oldLit.slice(0,oldLit.indexOf("    (Q (columnSum d L) L 9 = 4 →"));
 check("audit:old-nineteen-full-conjunct",fullAuditType.startsWith(oldPrefix));
 const plateauStart=oldLit.indexOf("      (nextColumns (Q (columnSum d L) L) L 10 = 9");
 const oldPlateau=oldLit.slice(plateauStart,-1);
 check("audit:entire-plateau-retained",fullAuditType.includes("      ("+oldPlateau.trimStart()+") ∧"));
 const noComments=stripComments(source);
 const decls=Array.from(noComments.matchAll(/^(?:(private|protected)\s+)?(theorem|def|abbrev|axiom|opaque|instance)\s+([A-Za-z_][A-Za-z0-9_'.]*)/gm)).map(x=>({visibility:x[1]||"public",kind:x[2],name:x[3]}));
 check("declarations:23-total",decls.length===23,decls);
 check("declarations:21-theorems",decls.filter(x=>x.kind==="theorem").length===21);
 check("declarations:one-public-theorem",eq(decls.filter(x=>x.kind==="theorem"&&x.visibility==="public").map(x=>x.name),[endpoint]));
 check("declarations:two-public-definitions",eq(decls.filter(x=>x.kind==="def").map(x=>x.name),["qFourTwelfthRows","QFourTwelfthSupport"]));
 for(const tok of ["sorry","admit","native_decide","unsafe","implemented_by","axiom","run_tac","run_meta"])check("source:no-"+tok,!new RegExp("\\b"+tok+"\\b").test(noComments));
 check("source:one-pending-import",eq(imports(source),["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenNineteenSupport"]));
 check("audit:one-current-import",eq(imports(audit),[module]));
 check("source:options",eq(Array.from(noComments.matchAll(/^set_option ([^\n]+)/gm)).map(x=>x[1]),["autoImplicit false","Elab.async false","maxRecDepth 1024","maxHeartbeats 8000000"]));
 const api=J("API_BINDINGS.json"),reuse=J("SOURCE_REUSE.json");
 const getProvider=x=>x.provider_file||x.provider_key.replace(/^source_twenty\//,"");
 for(const [i,row] of api.rows.entries()){const p=getProvider(row),text=F[p],hb=H(row.header),ix=text.indexOf(row.header);
  check("api:"+i+":provider-present",typeof text==="string");
  idFields("api:"+i+":provider",H(text),row.provider_identity);
  idFields("api:"+i+":header",hb,row);
  check("api:"+i+":unique-exact-header",once(text,row.header));
  check("api:"+i+":offset",ix>=0&&utf8(text.slice(0,ix)).length===row.utf8_offset);
  const name=row.name.split(".").at(-1);
  check("api:"+i+":header-name",new RegExp("\\b"+name.replace(/[.*+?^$()|[\]\\]/g,"\\$&")+"\\b").test(row.header));
 }
 check("api:21-bindings",api.rows.length===21);
 for(const [i,row] of api.definition_shapes.entries()){const p=getProvider(row),text=F[p],ix=text.indexOf(row.body);
  idFields("definition-api:"+i+":provider",H(text),row.provider_identity);idFields("definition-api:"+i+":body",H(row.body),row);
  check("definition-api:"+i+":unique",once(text,row.body));check("definition-api:"+i+":offset",ix>=0&&utf8(text.slice(0,ix)).length===row.utf8_offset);
 }
 check("api:seven-definitions",api.definition_shapes.length===7);
 for(const [i,row] of reuse.copied_declarations.entries()){
  const oldText=F["reference/TWENTY_SOURCE.lean.txt"],a=oldText.indexOf(row.body),z=source.indexOf(row.body);
  check("copy:"+i+":old-exact",a>=0&&once(oldText,row.body));check("copy:"+i+":current-exact",z>=0&&once(source,row.body));
  check("copy:"+i+":old-offset",a>=0&&utf8(oldText.slice(0,a)).length===row.old_utf8_offset);
  check("copy:"+i+":current-offset",z>=0&&utf8(source.slice(0,z)).length===row.current_utf8_offset);
  idFields("copy:"+i+":identity",H(row.body),row);
 }
 check("copy:only-two-recorded",reuse.copied_declarations.length===2);
 for(const k of ["accepted_input_count","accepted_roots","project_prefixes","standard_imports","providers","inputs","runtime","old_source_compilations","old_replays","canonical_key_updates"])check("accepted-authority:unchanged:"+k,eq(inputs[k],prior[k]));
 check("accepted:44-records",inputs.inputs.length===44&&inputs.accepted_input_count===44);
 check("pending:two-records",inputs.pending_dependencies.length===2&&inputs.pending_input_count===2);
 const allSources=D.all_sources,origins=D.all_source_origins;
 const graph={};
 for(const [name,body] of Object.entries(allSources)){const its=imports(body);graph[name]=its;const h=H(body),origin=origins[name];
  idFields("source-origin:"+name,h,origin);
  check("graph:exact-imports:"+name,eq(its,closure.graph[name]),{imports:its});
  if(inputs.inputs.some(x=>x.module===name)){const row=inputs.inputs.find(x=>x.module===name);check("accepted-source:"+name+":bytes",h.bytes===row.source.bytes);check("accepted-source:"+name+":sha256",h.sha256===row.source.sha256);check("accepted-source:"+name+":imports",eq(its,row.imports));}
 }
 check("graph:47-source-bodies",Object.keys(graph).length===47);
 check("graph:exact-nodes",eq(Object.keys(graph).sort(),Object.keys(closure.graph).sort()));
 const projects=Object.entries(graph).flatMap(([a,bs])=>bs.filter(b=>Object.hasOwn(graph,b)).map(b=>[a,b]));
 const stds=Object.entries(graph).flatMap(([a,bs])=>bs.filter(b=>!Object.hasOwn(graph,b)).map(b=>[a,b]));
 check("graph:83-project-edges",projects.length===83&&closure.project_edges===83);
 check("graph:five-Std-edges",stds.length===5&&stds.every(x=>x[1]==="Std")&&closure.standard_edges===5);
 const reach=new Set(),visiting=new Set();let acyclic=true;
 function visit(m){if(visiting.has(m)){acyclic=false;return;}if(reach.has(m))return;visiting.add(m);for(const b of graph[m]||[])if(Object.hasOwn(graph,b))visit(b);visiting.delete(m);reach.add(m);}
 visit(module);
 check("graph:all-reachable",reach.size===47);check("graph:acyclic",acyclic);
 check("graph:topological-order-set",eq([...closure.topological_order].sort(),Object.keys(graph).sort()));
 const rank=Object.fromEntries(closure.topological_order.map((m,i)=>[m,i]));
 for(const [a,b] of projects)check("graph:order:"+a+"->"+b,rank[b]<rank[a]);
 check("graph:counts",closure.accepted_inputs===44&&closure.pending_inputs===2&&closure.required_inputs===46&&closure.new_modules===1&&closure.endpoints===1&&closure.total_nodes===47);
 check("graph:target-type",closure.current_target.endpoint===types.endpoint);
 for(const [i,p] of closure.pending_dependencies.entries()){const s=allSources[p.module],basename=i===0?"TWENTY":"NINETEEN",ap="reference/"+basename+"_FULL_TYPE_AUDIT.lean.txt",sp="reference/"+basename+"_SOURCE.lean.txt";
  check("pending:"+i+":source-current-copy",s===F[sp]);idFields("pending:"+i+":source",H(s),p.source);
  idFields("pending:"+i+":audit",H(F[ap]),p.audit);
  for(const k of ["native_acceptance","object","trace","canonical_replay_key"])check("pending:"+i+":null-"+k,p[k]===null);
  const rr=p.genuine_source_review,review=J(rr.file);idFields("pending:"+i+":genuine-review",H(F[rr.file]),rr);
  check("pending:"+i+":review-status",review.status==="PASS_UNCOMPILED");
  check("pending:"+i+":review-source",review.source.sha256===p.source.sha256);
  check("pending:"+i+":review-audit",review.audit.sha256===p.audit.sha256);
  check("pending:"+i+":review-candidate",review.candidate.commit===p.source.commit);
  const oldEndpoint=p.endpoint.split(".").at(-1);
  check("pending:"+i+":literal-source",literal(s,oldEndpoint)===api.pending_public_api[i].literal_type);
  check("pending:"+i+":same-telescope",binders(literal(s,oldEndpoint)).telescope===b.telescope);
  check("pending:"+i+":recorded-type",review.complete_source_type===literal(s,oldEndpoint));
  check("pending:"+i+":recorded-literal-audit",review.complete_literal_audit_type===auditLiteral(F[ap]));
 }
 for(const k of ["native_acceptance","object","trace","canonical_replay_key"])check("target:null-"+k,closure.current_target[k]===null);
 check("target:uncompiled",closure.source_status==="SOURCE_ONLY_UNCOMPILED"||closure.source_status==="UNCOMPILED",closure.source_status);
 const acc=J("authority/ELEVENTH33_NATIVE_ACCEPTANCE.json"),eleventh=inputs.inputs.find(x=>x.module.endsWith(".OuterElevenTenEightSeventeenEleventhSupport"));
 check("accepted33:status",acc.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT");
 check("accepted33:source",eleventh.source.sha256===acc.source.sha256&&eleventh.source.bytes===acc.source.bytes);
 check("accepted33:object",eleventh.object.sha256===acc.object.sha256&&eleventh.object.bytes===acc.object.bytes);
 check("accepted33:receipt-identity",H(F["authority/ELEVENTH33_NATIVE_ACCEPTANCE.json"]).sha256==="814b91a08e8ad60507b6e6a6535f28ffec32803d9bd68eb2191cac00a0f35aad");
 check("public:same-history-call",source.includes(args+"\n      hUfour hUfive hUseven hUeight hUnine"));
 check("public:no-extra-width-premise",!b.telescope.includes("12 ≤ L")&&!b.telescope.includes("11 < L"));
 check("public:conditional-retains-prior",source.includes("refine ⟨hNineteen.1, ?_⟩")&&source.includes("refine ⟨hplateau, ?_⟩"));
 const readback=JSON.parse(D.author_readback);
 check("readback:exact-candidate",readback.candidate.commit===D.candidate.sha&&readback.candidate.packet_tree===packet);
 check("readback:full-byte-census",readback.candidate.files===42&&readback.candidate.bytes===2036172);
 check("readback:whole-body-hash",H(D.author_readback).sha256==="57ce80b4bf0774322a9cbf005b536537fb376a40c3d16041d08f760e4f622181");
 return {schema:1,status:checks.every(x=>x.passed)?"PASS":"FAIL",checks,check_count:checks.length,failed:checks.filter(x=>!x.passed),file_bindings:fileBindings,computed_trees:computedTrees,graph:{module:module,nodes:Object.keys(graph).length,project_edges:projects,standard_edges:stds,imports:graph,topological_order:closure.topological_order,reachable:reach.size,acyclic},declarations:decls,source_type:publicType,literal_audit_type:fullAuditType,telescope:b.telescope,literal_rows:rows,retained_nineteen_rows:oldrows,review_actions:{Lean:0,model:0,controller:0,helper:0,provider_original:0,ref:0}};
}
