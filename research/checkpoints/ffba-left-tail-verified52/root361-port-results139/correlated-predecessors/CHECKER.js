(function(I){
 const H=(function(){
const utf8=s=>{const a=[];for(const z of s){let c=z.codePointAt(0);if(c>=0xd800&&c<=0xdfff)c=0xfffd;if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>>6),128|(c&63));else if(c<65536)a.push(224|(c>>>12),128|((c>>>6)&63),128|(c&63));else a.push(240|(c>>>18),128|((c>>>12)&63),128|((c>>>6)&63),128|(c&63));}return new Uint8Array(a);};
const pad=a=>{const n=Math.ceil((a.length+9)/64)*64,b=new Uint8Array(n);b.set(a);b[a.length]=128;const bits=a.length*8,hi=Math.floor(bits/4294967296),lo=bits>>>0;for(let j=0;j<4;j++){b[n-8+j]=(hi>>>(24-8*j))&255;b[n-4+j]=(lo>>>(24-8*j))&255;}return b;};
const word=(b,j)=>((b[j]<<24)|(b[j+1]<<16)|(b[j+2]<<8)|b[j+3])>>>0;
const hex=a=>a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
const rol=(x,n)=>(x<<n)|(x>>>(32-n)),ror=(x,n)=>(x>>>n)|(x<<(32-n));
function sha1(a){const b=pad(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=word(b,p+4*j);for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1)>>>0;let[A,B,C,D,E]=h;for(let j=0;j<80;j++){let f,k;if(j<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(j<40){f=B^C^D;k=0x6ed9eba1;}else if(j<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[j])>>>0;E=D;D=C;C=rol(B,30)>>>0;B=A;A=t;}h[0]=(h[0]+A)>>>0;h[1]=(h[1]+B)>>>0;h[2]=(h[2]+C)>>>0;h[3]=(h[3]+D)>>>0;h[4]=(h[4]+E)>>>0;}return hex(h);}
const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
function sha256(a){const b=pad(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Uint32Array(64);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=word(b,p+4*j);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2],s0=ror(x,7)^ror(x,18)^(x>>>3),s1=ror(y,17)^ror(y,19)^(y>>>10);w[j]=(w[j-16]+s0+w[j-7]+s1)>>>0;}let[A,B,C,D,E,F,G,I]=h;for(let j=0;j<64;j++){const S1=ror(E,6)^ror(E,11)^ror(E,25),ch=(E&F)^(~E&G),t1=(I+S1+ch+K[j]+w[j])>>>0,S0=ror(A,2)^ror(A,13)^ror(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)>>>0;I=G;G=F;F=E;E=(D+t1)>>>0;D=C;C=B;B=A;A=(t1+t2)>>>0;}const v=[A,B,C,D,E,F,G,I];for(let j=0;j<8;j++)h[j]=(h[j]+v[j])>>>0;}return hex(h);}
const id=s=>{const b=utf8(s),pre=utf8("blob "+b.length+"\0"),g=new Uint8Array(pre.length+b.length);g.set(pre);g.set(b,pre.length);return{bytes:b.length,sha256:sha256(b),git_blob:sha1(g)};};
return{utf8,sha1,sha256,id};
})();
 const parse=(function(s){
 const re=/^(?:@\[[^\n]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(def|abbrev|theorem|lemma|inductive|structure)\s+([\p{L}\p{N}_'.?]+)/gmu;
 const ds=[...s.matchAll(re)].map(m=>({kind:m[1],name:m[2],start:m.index}));
 const boundaries=[...s.matchAll(/^(?:namespace\s|end(?:\s|$)|set_option\s|#print\s)/gm)].map(m=>m.index);
 return ds.map((d,i)=>{let end=i+1<ds.length?ds[i+1].start:s.length;for(const b of boundaries)if(b>d.start&&b<end)end=b;return {...d,end,text:s.slice(d.start,end).trimEnd()};});
});
 const header=(function(text){
 let p=0,b=0,c=0,block=0,str=false;
 for(let i=0;i<text.length;i++){
  if(block){if(text.slice(i,i+2)==="/-"){block++;i++;}else if(text.slice(i,i+2)==="-/"){block--;i++;}continue;}
  if(str){if(text[i]==="\\"){i++;continue;}if(text[i]==='"')str=false;continue;}
  if(text.slice(i,i+2)==="/-"){block=1;i++;continue;}
  if(text.slice(i,i+2)==="--"){const j=text.indexOf("\n",i);if(j<0)break;i=j;continue;}
  if(text[i]==='"'){str=true;continue;}
  if(text[i]==="(")p++;else if(text[i]===")")p--;
  if(text[i]==="[")b++;else if(text[i]==="]")b--;
  if(text[i]==="{")c++;else if(text[i]==="}")c--;
  if(p===0&&b===0&&c===0){
   if(text.slice(i,i+2)===":=")return text.slice(0,i).trimEnd();
   if(text.slice(i,i+5)==="where"&&!/[A-Za-z0-9_]/.test(text[i-1]||"")&&!/[A-Za-z0-9_]/.test(text[i+5]||""))return text.slice(0,i).trimEnd();
   if(text[i]==="\n"&&/^\s*\|/.test(text.slice(i+1)))return text.slice(0,i).trimEnd();
  }
 }
 return text.trimEnd();
});
 const checks=[];
 const add=(name,pass,evidence=null)=>checks.push({name,pass:!!pass,evidence});
 const same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const ident=(name,text,id)=>{const got=H.id(text);add(name,same(got,id),{expected:id,actual:got});};
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 ident("new source exact identity",I.subject.full_text,I.subject.source);
 add("single literal direct import",JSON.stringify(imports(I.subject.full_text))===JSON.stringify(I.subject.imports),I.subject.imports);
 add("new source is source-only",I.subject.status==="SOURCE_ONLY_UNCOMPILED_DISTINCT_PEER_PENDING");
 const ds=parse(I.subject.full_text);
 add("all declarations inventoried",ds.length===44&&ds.length===I.own_contracts.length,ds.length);
 add("all theorem bodies inventoried",ds.filter(x=>x.kind==="theorem").length===27,ds.filter(x=>x.kind==="theorem").length);
 for(const d of I.own_contracts){
  const x=ds.find(x=>x.name===d.name&&x.start===d.start_utf16);
  add("own complete declaration "+d.name,!!x&&x.text===d.full_declaration);
  ident("own declaration identity "+d.name,d.full_declaration,d.identity);
  add("own full header "+d.name,header(d.full_declaration)===d.full_header);
  ident("own header identity "+d.name,d.full_header,d.header_identity);
 }
 const audits=[...I.subject.full_text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 add("ten source audits exact order",audits.length===10&&JSON.stringify(audits)===JSON.stringify(I.ordered_audits),audits);
 const imported="import "+I.subject.module+"\n\n"+audits.map(n=>"#print axioms "+I.subject.module+"."+n+"\n").join("\n");
 add("literal imported audit",imported===I.imported_audit.full_text);
 ident("imported audit identity",I.imported_audit.full_text,I.imported_audit.identity);
 add("no incomplete or executable proof shortcuts",!/(\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\s|^\s*unsafe\s|#eval|#reduce|run_tac)/m.test(I.subject.full_text));
 const byMod=new Map(I.full_project_owners.map(o=>[o.module,o]));
 add("twelve distinct complete project owners",byMod.size===12&&I.full_project_owners.length===12);
 for(const o of I.full_project_owners){
  ident("complete project owner "+o.module,o.source_text,o.source);
  add("literal imports "+o.module,JSON.stringify(imports(o.source_text))===JSON.stringify(o.imports),o.imports);
  add("object identity retained "+o.module,!!o.object&&/^[a-f0-9]{40}$/.test(o.object.git_blob)&&o.object.bytes>0);
  add("binary acquisition not inferred "+o.module,o.raw_object_acquired_in_this_lane===false);
 }
 for(const c of I.project_contracts){
  const o=byMod.get(c.module);
  add("project capture owner "+c.name,!!o&&same(o.source,c.owner));
  add("project complete literal capture "+c.name,!!o&&o.source_text.slice(c.start_utf16,c.end_utf16).trimEnd()===c.full_declaration);
  ident("project capture identity "+c.name,c.full_declaration,c.identity);
  add("project header literal "+c.name,header(c.full_declaration)===c.full_header);
 }
 add("all sixty-two project contracts captured",I.project_contracts.length===62);
 for(const[path,o]of Object.entries(I.full_standard_owners))ident("complete standard owner "+path,o.full_text,o.identity);
 add("sixteen complete standard owners",Object.keys(I.full_standard_owners).length===16);
 for(const c of I.standard_contracts){
  const o=I.full_standard_owners[c.path];
  add("standard capture owner "+c.name,!!o&&same(o.identity,c.owner));
  add("standard literal capture "+c.name,!!o&&o.full_text.slice(c.start_utf16,c.end_utf16).trimEnd()===c.full_declaration);
  ident("standard capture identity "+c.name,c.full_declaration,c.identity);
 }
 add("all thirty-one standard captures",I.standard_contracts.length===31);
 add("generated Prod.ext has exact standard generator",I.full_standard_owners["Init/Ext.lean"].full_text.includes(I.generated_standard_contracts[0].literal_generator));
 add("generated Prod.ext retains defining Prod",I.standard_contracts.some(c=>c.name==="Prod"&&c.path==="Init/Prelude.lean"));
 const nodes=I.complete_import_closure.nodes;
 const bm=new Map(nodes.map(n=>[n.module,n]));
 add("thirteen distinct closure nodes",nodes.length===13&&bm.size===13);
 const missing=[];for(const n of nodes)for(const imp of n.imports)if(!bm.has(imp)&&!I.complete_import_closure.standard_imports.includes(imp))missing.push([n.module,imp]);
 add("complete literal closure has no unresolved edge",missing.length===0,missing);
 const seen=new Set(),active=new Set();let cycle=false;
 function visit(n){if(active.has(n)){cycle=true;return;}if(seen.has(n))return;active.add(n);for(const x of bm.get(n).imports)if(bm.has(x))visit(x);active.delete(n);seen.add(n);}
 visit(I.subject.module);
 add("closure acyclic",!cycle);
 add("all twelve suppliers are actual dependencies",seen.size===13,[...seen]);
 const consumed=["70f9791df463a7b9dbf9f6eb8dcea8c7e1a0ff88","4781afbd97123d261a64232d446b8469f3aea63a","c50505b3738346117f33ea9eb035706a3d328bbe"];
 add("consumed historical sources excluded",nodes.every(n=>!consumed.includes(n.source.git_blob)));
 for(const e of I.exact_supplier_original_receipts){ident("original qualification carrier "+e.identity.git_blob,e.full_text,e.identity);const q=JSON.parse(e.full_text);add("original qualification literal PASS "+e.identity.git_blob,q.status==="PASS");}
 const finite=JSON.parse(I.exact_supplier_original_receipts[0].full_text);
 add("FiniteNFA current source exact",same(finite.source,byMod.get("P196.OriginalForwardImage.FiniteNFA").source));
 add("FiniteNFA corrected type audit PASS",finite.corrected_imported_type_audit.status==="PASS"&&finite.corrected_imported_type_audit.exit_code===0);
 add("FiniteNFA original failed type audit preserved",finite.original_qualified_receipt.status==="IMPORT_TYPE_AUDIT_REJECTED");
 add("FiniteNFA original proof retained",finite.original_qualified_receipt.original.status==="PASS"&&finite.original_proof_recompilations===0);
 add("FiniteNFA no separate checker credit",finite.corrected_imported_type_audit.separate_official_object_checker===false);
 for(let i=1;i<I.exact_supplier_original_receipts.length;i++){
  const q=JSON.parse(I.exact_supplier_original_receipts[i].full_text),o=byMod.get(q.module);
  add("qualified source exact "+q.module,same(q.source,o.source));
  add("qualified object exact "+q.module,same(q.original.candidate_object,o.object));
  add("source and imported-type success "+q.module,q.original.exit_code===0&&q.imported_type_audit.exit_code===0&&q.usable_fresh_object===true);
  add("separate checker qualification literal "+q.module,q.imported_type_audit.separate_official_object_checker===false);
 }
 const get=n=>I.own_contracts.find(d=>d.name===n).full_declaration;
 add("terminal source tag finite",get("Center").includes("Option (Fin 10)")&&get("centerValue").includes("2 * d.val"));
 add("echo and live start both retained",get("start").includes(".echo a => a = A.start")&&get("start").includes("s.decode = initial b"));
 add("input state update uses SAME input coefficient",get("edge").includes("Transition s.decode q t.decode")&&get("edge").includes("b = M.step a q"));
 add("done edge consumes terminal extra",get("edge").includes("terminalExtra s.decode (centerValue c) = some o")&&get("edge").includes("| _, _, _ => False"));
 add("zero/one count tag is literal",get("endTag").includes("d = 0")&&get("endTag").includes("d = 1")&&get("endTag").includes("oc = none"));
 add("exact predecessor retains original Ready and step",get("readsPredecessor_iff").includes("Ready p ∧ w = stepWord p"));
 add("exact predecessor retains additive pair count",get("readsPredecessor_iff").includes("p.pairs.length + d = w.pairs.length"));
 add("exact predecessor retains SAME source state and center",get("readsPredecessor_iff").includes("M.run M.start p.pairs = a ∧ p.center = c"));
 add("actual original attachment has sole admissibility guard",get("original_step_read").includes("(ha : Admissible L q)")&&!/\(h\w* :/.test(I.own_contracts.find(d=>d.name==="original_step_read").full_header.replace("(ha : Admissible L q)","")));
 add("same-count matching preserves source count",get("observer_matches_same_count_predecessor").includes("q.pairs.length = p.pairs.length"));
 add("nested signature retains SAME full predecessor",get("signature").includes("p.pairs.length + z.1 = w.pairs.length ∧ signature M k p = z.2"));
 add("recursive lift echoes original base",get("exists_signature_observer").includes("observer M A")&&get("observer_refines_successor").includes("signature A (k+1)"));
 add("all-depth conclusion has no width or reachability guard",get("exists_signature_observer").includes("(M : DFA N) (k : Nat)")&&!/(Ready|Admissible|Closed|Safe|CountEscape)/.test(I.own_contracts.find(d=>d.name==="exists_signature_observer").full_header));
 add("depth-two conclusion is refinement only",I.own_contracts.find(d=>d.name==="exists_depth_two_observer").full_header.includes("signature M 2 v = signature M 2 w"));
 add("exact original DFA owner is selected",byMod.get("P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA").source.git_blob==="7754304e87fa3d9c6741827abca2c1e10de7c838");
 add("graph-free DFA import owner literal",!byMod.get("P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA").imports.some(s=>s.endsWith("Graph")));
 add("sixteen semantic review topics",I.semantic_review_topics.length===16);
 const names=new Set(I.own_contracts.map(d=>d.name));for(const t of I.semantic_review_topics)add("topic declaration links "+t.topic,t.declarations.every(n=>names.has(n)));
 add("no native subject or provider execution",I.qualifications.native_subject_invocations===0&&I.qualifications.source_or_provider_execution===false&&I.qualifications.subject_object===null);
 add("no binary endpoint or ref action",I.qualifications.original_endpoint_requests===0&&I.qualifications.raw_binary_acquisition===false&&I.qualifications.refs_activation_or_entry_actions===false);
 add("no finite table expansion or safety claim",I.qualifications.table_expansion===false&&I.qualifications.concrete_CountEscape===false&&I.qualifications.concrete_Safe===false);
 return {schema:"P196_ORIGINAL_CORRELATED_PREDECESSOR_STATIC_CHECKS_V1",subject:I.subject.source,scope:"Exact textual and identity comparisons only; not Lean execution or an independent proof certificate.",comparison_count:checks.length,failed:checks.filter(x=>!x.pass),semantic_topic_count:I.semantic_review_topics.length,checks};
})
