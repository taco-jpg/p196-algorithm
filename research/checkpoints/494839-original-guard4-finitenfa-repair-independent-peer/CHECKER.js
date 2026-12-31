function runFiniteNFARepairPeer(P){
function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

  function leanMask(raw){
    let out="",mode="",depth=0;
    for(let i=0;i<raw.length;i++){
      const c=raw[i],d=raw[i+1];
      if(mode==="line"){out+=c==="\n"?"\n":" ";if(c==="\n")mode="";continue;}
      if(mode==="str"){if(c==="\\"){out+=" ";if(i+1<raw.length){i++;out+=raw[i]==="\n"?"\n":" ";}}else{out+=c==="\n"?"\n":" ";if(c==='"')mode="";}continue;}
      if(depth){if(c==="/"&&d==="-"){out+="  ";i++;depth++;}else if(c==="-"&&d==="/"){out+="  ";i++;depth--;}else out+=c==="\n"?"\n":" ";continue;}
      if(c==="-"&&d==="-"){mode="line";out+="  ";i++;}
      else if(c==="/"&&d==="-"){depth=1;out+="  ";i++;}
      else if(c==='"'){mode="str";out+=" ";}
      else out+=c;
    }
    if(depth||mode==="str")throw Error("Unclosed Lean lexical mask");
    return out;
  }
  const allLeanDeclarations=new Map();
  function leanAudits(raw,module){
    const ls=leanMask(raw).split("\n"),stack=[],decl=new Map(),printed=[];let ns="";
    for(const l of ls){
      let t=l.match(/^\s*namespace\s+(\S+)\s*$/);
      if(t){stack.push(ns);ns=t[1].startsWith("_root_.")?t[1].slice(7):(ns?ns+".":"")+t[1];continue;}
      if(/^\s*section(?:\s+\S+)?\s*$/.test(l)){stack.push(ns);continue;}
      if(/^\s*end(?:\s+\S+)?\s*$/.test(l)){if(!stack.length)throw Error("Unmatched end "+module);ns=stack.pop();continue;}
      t=l.match(/^\s*(?:@\[[^\n]*\]\s*)?((?:(?:private|protected|noncomputable)\s+)*)(?:def|abbrev|theorem|lemma|structure|inductive|class|opaque)\s+([^\s(:{]+)/);
      if(t)decl.set((ns?ns+".":"")+t[2],/\bprivate\b/.test(t[1]));
      t=l.match(/^\s*#print axioms\s+(\S+)\s*$/);
      if(t)printed.push({literal:t[1],ns});
    }
    if(stack.length)throw Error("Unclosed scope "+module);
    for(const [name,isPrivate] of decl)allLeanDeclarations.set(name,isPrivate);
    return printed.map(p=>{
      let ns=p.ns,candidates=[];while(ns){candidates.push(ns+"."+p.literal);ns=ns.includes(".")?ns.slice(0,ns.lastIndexOf(".")):"";}
      candidates.push(p.literal.replace(/^_root_\./,""));const found=candidates.find(x=>allLeanDeclarations.has(x));
      if(!found)throw Error("Audit declaration unresolved "+module+" "+p.literal);
      return allLeanDeclarations.get(found)?"_private."+module+".0."+found:found;
    });
  }
  function topToken(raw,token){
    const masked=leanMask(raw);let d=0;
    for(let i=0;i<masked.length;i++){
      if(!d&&masked.startsWith(token,i))return i;
      if("({[".includes(masked[i]))d++;else if(")}]".includes(masked[i]))d--;
    }return -1;
  }
  function header(raw,row){
    let chunk=raw.slice(row.source_start_utf16);
    let ends=[topToken(chunk,":="),topToken(chunk," where"),topToken(chunk,"\n  |")].filter(x=>x>=0);
    if(!ends.length)throw Error("Missing declaration delimiter "+row.name);
    return chunk.slice(0,Math.min(...ends)).trimEnd().replace(/^@\[[^\n]*\]\s*/,"");
  }
  function expectedExample(full,row){
    if(row.name==="P196.OriginalArithmeticGuard.Word")return "example : Type := @"+row.name;
    let tail=full.replace(/^(?:(?:noncomputable|protected)\s+)?(?:def|abbrev|theorem|lemma|structure|inductive)\s+[^\s(:{]+\s*/,"");
    let p=topToken(tail,":");if(p<0)throw Error("Missing result type "+row.name);
    let bs=tail.slice(0,p).trim(),res=tail.slice(p+1).trim();
    return "example : "+(bs?"∀ "+bs+", ":"")+res+" := @"+row.name;
  }

function checkFiniteNFARepair(P,H,L){
  const checks=[], findings=[];
  function ok(name,value){checks.push({name,pass:!!value});if(!value)findings.push(name);}
  const inv=JSON.parse(P.inverse), receipt=JSON.parse(P.receipt),batch=JSON.parse(P.batch),cache=JSON.parse(P.cache);
  const row=batch.results.find(x=>x.module===P.module);
  const eq=(a,b)=>H.equal(a,b);
  function pin(raw,p,label){const v=H.textPin(raw);for(const k of ["git_blob","bytes","sha256"])ok(label+"."+k,v[k]===p[k]);}
  pin(P.old,inv.original,"original source");
  pin(P.current,inv.current,"fresh source");
  pin(P.stdout,inv.measured_evidence.stdout,"published stdout");
  pin(P.receipt,inv.measured_evidence.receipt,"published receipt");
  pin(P.batch,inv.measured_evidence.batch,"published batch");
  pin(P.cache,inv.measured_evidence.cache,"published cache");
  ok("whole embedded old source",P.old===inv.complete_before);
  ok("whole embedded fresh source",P.current===inv.complete_after);
  ok("old source exactly original Guard4 subject",eq(inv.original,P.original_contracts.source));
  ok("fresh identity distinct",inv.current.git_blob!==inv.original.git_blob);
  ok("three exact regions",inv.sequential_operations.length===3);
  let fw=P.old;
  for(const [i,o] of inv.sequential_operations.entries()){
    ok("operation "+i+" preimage at exact sequential offset",fw.slice(o.offset,o.offset+o.before.length)===o.before);
    ok("operation "+i+" preimage unique",fw.split(o.before).length===2);
    fw=fw.slice(0,o.offset)+o.after+fw.slice(o.offset+o.before.length);
  }
  ok("whole forward equality",fw===P.current);
  let rv=P.current;
  for(const [i,o] of [...inv.sequential_operations.entries()].reverse()){
    ok("operation "+i+" reverse image exact",rv.slice(o.offset,o.offset+o.after.length)===o.after);
    rv=rv.slice(0,o.offset)+o.before+rv.slice(o.offset+o.after.length);
  }
  ok("whole inverse equality",rv===P.old);
  const scan=raw=>{
    const mask=L.leanMask(raw),rows=[];
    const rx=/^(?:(?:noncomputable|private|protected)\s+)*(abbrev|def|theorem|lemma|structure|inductive|class|opaque)\s+([^\s(:{]+)/gm;
    for(const m of mask.matchAll(rx))rows.push({name:m[2],kind:m[1],source_start_utf16:m.index});
    return rows.map((r,i)=>({...r,full_type:L.header(raw,r),full_body:raw.slice(r.source_start_utf16,i+1<rows.length?rows[i+1].source_start_utf16:raw.indexOf("\nend NFA",r.source_start_utf16)).trimEnd()}));
  };
  const oldRows=scan(P.old),newRows=scan(P.current);
  ok("27 old declaration extents",oldRows.length===27);
  ok("27 current declaration extents",newRows.length===27);
  const edited=new Set(["startMask_saturated","move_saturated","exists_dfa"]);
  for(let i=0;i<oldRows.length;i++){
    const a=oldRows[i],b=newRows[i],e=P.original_contracts.public_types[i];
    ok("declaration name "+i,a.name===b.name&&a.name===e.name);
    ok("declaration kind "+i,a.kind===b.kind&&a.kind===e.kind);
    ok("independent old complete header "+a.name,a.full_type===e.full_type);
    if(a.name==="exists_dfa"){
      ok("only typed Nat existential binder",b.full_type===a.full_type.replace("∃ K (B : DFA K)","∃ (K : Nat) (B : DFA K)"));
      ok("constructor proof literal",a.full_body.slice(a.full_type.length)===b.full_body.slice(b.full_type.length));
    }else ok("literal existing header "+a.name,a.full_type===b.full_type);
    if(!edited.has(a.name))ok("literal other declaration "+a.name,a.full_body===b.full_body);
  }
  const lineSet=(r,re)=>L.leanMask(r).split("\n").filter(l=>re.test(l));
  ok("all import lines literal",eq(lineSet(P.old,/^import /),lineSet(P.current,/^import /)));
  ok("sole Core import",eq(lineSet(P.current,/^import /),["import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]));
  ok("all option lines literal",eq(lineSet(P.old,/^set_option /),lineSet(P.current,/^set_option /)));
  ok("all scope/open/variable lines literal",eq(lineSet(P.old,/^(namespace |end(?: |$)|open |variable )/),lineSet(P.current,/^(namespace |end(?: |$)|open |variable )/)));
  const oa=L.leanAudits(P.old,P.module),na=L.leanAudits(P.current,P.module);
  ok("seven printed audits",na.length===7);
  for(let i=0;i<7;i++)ok("ordered audit "+i,na[i]===oa[i]&&na[i]===P.original_contracts.audits[i]);
  ok("no placeholder/fake acceptance additions",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(L.leanMask(P.current).replace(/#print axioms[^\n]*/g,"")));
  ok("same implicit state type",P.current.includes("namespace NFA\nvariable {S : Type}"));
  ok("start mask target congruence exact",newRows.find(x=>x.name==="startMask_saturated").full_body.endsWith("exact congrArg (fun s : S => decide (M.start s)) h"));
  ok("move target congruence exact",newRows.find(x=>x.name==="move_saturated").full_body.endsWith("exact congrArg (fun t : S => decide (∃ k, u k = true ∧\n    M.step (M.stateAt k) a t)) h"));
  ok("published stdout whole embedded",P.stdout===inv.measured_evidence.complete_stdout);
  ok("published receipt whole embedded",eq(receipt,inv.measured_evidence.complete_receipt));
  ok("original run exact",batch.run_id===52943525384&&batch.attempt===1);
  ok("batch original failing subject position",row.index===3&&row.module===P.module);
  ok("batch original source pin",eq(row.source,inv.original));
  ok("batch complete original receipt",eq(row.original,receipt));
  ok("original rejected one invocation",receipt.status==="REJECTED"&&receipt.exit_code===1&&receipt.original_invocations===1);
  ok("no original usable object",row.usable_fresh_object===false&&receipt.adoptable_object===false);
  ok("original limits unchanged",eq(receipt.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200}));
  ok("original empty stderr",receipt.stderr.bytes===0&&receipt.stderr.sha256==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
  ok("no provider/compiler replay in receipt",receipt.dependency_cache_compiler_invocations===0&&receipt.historical_registry_or_ledger_writes===0);
  ok("fresh identity not among original entries",[...batch.results,...batch.uninvoked].every(x=>x.source.git_blob!==inv.current.git_blob));
  ok("failed original absent actual object cache",cache.verified_new_guard_objects.every(x=>x.module!==P.module&&x.fresh.source.git_blob!==inv.original.git_blob));
  ok("retains diagnostic first equality",P.stdout.includes("FiniteNFA.lean:119:69: error: unsolved goals"));
  ok("retains diagnostic second equality",P.stdout.includes("FiniteNFA.lean:124:44: error: unsolved goals"));
  ok("retains diagnostic malformed binder",P.stdout.includes("FiniteNFA.lean:225:7: error: unexpected token '('"));
  ok("retains unknown constant consequence",P.stdout.includes("error: unknown constant 'NFA.exists_dfa'"));
  ok("old elaborated type explicitly not claimed",inv.semantic_qualification.includes("no original elaborated constant/type is claimed"));
  ok("source only status",inv.status==="SOURCE_ONLY_UNCOMPILED"&&inv.source_execution===0);
  return {schema:"P196_GUARD4_FINITENFA_INDEPENDENT_REPAIR_CHECKS_V1",comparisons:checks.length,checks,findings,
    source_invocations:0,provider_invocations:0,controller_invocations:0,
    declarations:newRows.map(r=>({name:r.name,kind:r.kind,source_start_utf16:r.source_start_utf16,full_type:r.full_type,full_body:r.full_body})),
    audits:na};
}
function checkFiniteNFAApi(P,H,L){
  const a=JSON.parse(P.api),idx=JSON.parse(P.author_index),map=JSON.parse(P.author_map),inv=JSON.parse(P.inverse),cache=JSON.parse(P.cache);
  const checks=[], findings=[];function ok(n,v){checks.push({name:n,pass:!!v});if(!v)findings.push(n);}
  const eq=H.equal, pin=(raw,p,n)=>{const h=H.textPin(raw);for(const k of ["git_blob","bytes","sha256"])ok(n+" "+k,h[k]===p[k]);};
  pin(P.api,idx.api,"author API");
  ok("API exact module",a.module===P.module&&a.subject.module===P.module);
  ok("API full subject body",a.subject.source_text===P.current&&eq(a.subject.source,inv.current));
  ok("API whole inverse pin",eq(a.whole_inverse,H.textPin(P.inverse)));
  ok("API imports exact",eq(a.subject.imports,P.original_contracts.imports));
  ok("27 API own declarations",a.own_declarations.length===27);
  for(let i=0;i<a.own_declarations.length;i++){
    const r=a.own_declarations[i],prior=P.original_contracts.public_types[i];
    ok("API own name "+i,r.name===prior.name&&r.qualified_name===prior.qualified_name);
    ok("API own source "+i,eq(r.source,inv.current)&&r.module===P.module);
    ok("API own exact header "+i,r.full_header===L.header(P.current,r));
    ok("API own complete text extent "+i,r.full_declaration===P.current.slice(r.source_start_utf16,r.source_end_utf16));
    pin(r.full_header,r.header_identity,"API own header identity "+i);
    pin(r.full_declaration,r.declaration_identity,"API own declaration identity "+i);
  }
  ok("complete endpoint equals own declaration",eq(a.endpoint,a.own_declarations.at(-1)));
  ok("API audit length",a.subject.audits.length===7);
  for(let i=0;i<7;i++){
    const r=a.subject.audits[i];
    ok("API ordered audit "+i,r.expected_stdout_name===P.original_contracts.audits[i]&&P.current.includes(r.command));
    ok("API audit source "+i,eq(r.source,inv.current)&&r.module===P.module);
  }
  ok("seven actual provider source bodies",a.whole_provider_sources.length===7);
  const sources=new Map([[P.module,P.current]]),nodes=new Map(a.graph.nodes.map(x=>[x.module,x]));
  for(const p of a.whole_provider_sources){
    sources.set(p.module,p.source_text);
    pin(p.source_text,p.source,"provider body "+p.module);
    ok("provider independent retained body "+p.module,p.source_text===P.available[p.source.git_blob]);
    ok("provider literal imports "+p.module,eq(p.imports,[...p.source_text.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1])));
    const row=cache.restored_rows.find(x=>x.module===p.module),e=p.exact_current_evidence;
    ok("provider exact published cache row "+p.module,eq(row,p.current_evidence.restored_row));
    ok("provider restored source/object "+p.module,eq(row.source,p.source)&&eq(row.object,p.object));
    const qraw=P.available[row.member_pins.qualified_receipt.git_blob];
    pin(qraw,row.member_pins.qualified_receipt,"provider original qualified receipt "+p.module);
    const qualified=JSON.parse(qraw);
    const expectedEvidence=row.original_run.run_id===52932851288?row:qualified;
    ok("provider exact authentic evidence form "+p.module,eq(e,expectedEvidence));
    ok("provider authentic original pass "+p.module,qualified.status==="PASS"&&qualified.original.status==="PASS"&&qualified.original.exit_code===0&&qualified.usable_fresh_object===true&&eq(qualified.original.candidate_object,p.object)&&eq(qualified.source,p.source));
    ok("provider graph node "+p.module,eq(nodes.get(p.module),{module:p.module,source:p.source,object:p.object,status:p.status,imports:p.imports}));
  }
  ok("eight graph nodes",nodes.size===8&&a.graph.nodes.length===8);
  const derivedEdges=[];
  for(const [module,raw] of sources)for(const m of raw.matchAll(/^import\s+(\S+)/gm))derivedEdges.push({from:module,to:m[1],kind:m[1]==="Std"?"official_sdk":"project"});
  ok("exact import graph edges",eq(a.graph.edges,derivedEdges.sort((x,y)=>a.graph.nodes.findIndex(n=>n.module===x.from)-a.graph.nodes.findIndex(n=>n.module===y.from))));
  ok("only fresh repaired subject",nodes.get(P.module).status==="FRESH_MEASURED_REPAIR_UNCOMPILED"&&!nodes.get(P.module).object);
  const visit=new Set();for(const node of a.graph.nodes){ok("topological dependencies "+node.module,node.imports.every(x=>x==="Std"||visit.has(x)));visit.add(node.module);}
  ok("six direct definitions",a.direct_defining_contracts.length===6);
  for(const r of a.direct_defining_contracts){
    const raw=sources.get(r.module);
    ok("direct exact full declaration "+r.qualified_name,raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
    ok("direct exact header "+r.qualified_name,L.header(raw,r)===r.full_header.replace(/^@\[[^\n]*\]\s*/,""));
    pin(r.full_declaration,r.declaration_identity,"direct declaration identity "+r.qualified_name);
  }
  ok("syntax exception declared",a.qualifications.some(x=>x.includes("necessary typed-binder syntax correction")));
  ok("complete rejection stdout",a.measured_evidence.stdout_text===P.stdout);
  ok("whole rejection batch row",eq(a.measured_evidence.original_batch_row,JSON.parse(P.batch).results.find(x=>x.index===3)));
  ok("typed driver current pin",a.runtime_driver.source.git_blob===H.textPin(P.driver).git_blob&&a.runtime_driver.inverse.git_blob===H.textPin(P.driver_inverse).git_blob);
  ok("driver counts retained",a.runtime_driver.public_types===27&&a.runtime_driver.ordered_audits===7);
  ok("11 author map paths",map.entries.length===11&&new Set(map.entries.map(x=>x.path)).size===11);
  for(const e of map.entries)pin(P.available[e.pin.git_blob],e.pin,"author map "+e.path.split("/").at(-1));
  return {schema:"P196_GUARD4_FINITENFA_INDEPENDENT_API_BINDING_CHECKS_V1",comparisons:checks.length,checks,findings,source_invocations:0};
}
function checkFiniteNFADriver(P,H){
  const d=JSON.parse(P.driver_inverse),cur=P.driver,old=d.complete_before,cat=P.original_contracts,checks=[];
  function ok(name,value){checks.push({name,pass:!!value});}
  for(const [k,pin,raw] of [["old",d.original,old],["current",d.current,cur]])for(const part of ["git_blob","bytes","sha256"])ok(k+" driver "+part,H.textPin(raw)[part]===pin[part]);
  ok("driver old complete",old===d.complete_before);ok("driver current complete",cur===d.complete_after);
  const o=d.operation;
  ok("driver exact preimage",old.slice(o.offset,o.offset+o.before.length)===o.before);
  ok("driver whole forward",old.slice(0,o.offset)+o.after+old.slice(o.offset+o.before.length)===cur);
  ok("driver whole reverse",cur.slice(0,o.offset)+o.before+cur.slice(o.offset+o.after.length)===old);
  ok("driver only typed Nat binder",o.before==="∃ K (B : DFA K), ∀ w, B.accepts w ↔ M.accepts w"&&o.after==="∃ (K : Nat) (B : DFA K), ∀ w, B.accepts w ↔ M.accepts w");
  ok("driver new source match",H.equal(d.subject_source,H.textPin(P.current)));
  ok("driver exact source inverse",H.equal(d.subject_inverse,H.textPin(P.inverse)));
  const targets=[...cur.matchAll(/:= @([^\n]+)/g)].map(x=>x[1]);
  ok("27 driver assignments",targets.length===27);
  for(let i=0;i<27;i++)ok("driver complete declaration "+i,targets[i]===cat.public_types[i].qualified_name);
  const audits=[...cur.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  ok("seven full audit names",H.equal(audits,cat.audits));
  ok("driver originally uninvoked",d.old_driver_was_not_invoked===true&&d.source_compiler_calls===0);
  return {schema:"P196_GUARD5_NFA_TYPED_DRIVER_INDEPENDENT_DELTA_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.pass).map(x=>x.name),source_invocations:0};
}
const H={textPin,equal},L={leanMask,header,leanAudits,topToken,expectedExample};
const source=checkFiniteNFARepair(P,H,L),api=checkFiniteNFAApi(P,H,L),driver=checkFiniteNFADriver(P,H);
return {schema:"P196_GUARD4_FINITENFA_COMPLETE_INDEPENDENT_CHECKS_V1",
 comparisons:source.comparisons+api.comparisons+driver.comparisons,
 findings:[...source.findings,...api.findings,...driver.findings],source,api,driver,
 source_invocations:0,provider_invocations:0,controller_invocations:0};
}
