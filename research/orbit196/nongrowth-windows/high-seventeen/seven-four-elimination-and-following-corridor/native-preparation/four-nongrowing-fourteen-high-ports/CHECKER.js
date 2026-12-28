const U=(function(){const sha256=function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }
return {declarations,pin,args};})();

function signature(source,name,example=false){
 const marker=example?"example":"theorem "+name,re=new RegExp("^"+marker+"\\b","m"),m=re.exec(source);if(!m)throw Error("Missing declaration "+marker);
 const start=m.index,after=start+m[0].length,stack=[],close={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
 for(let p=after;p<source.length;p++){const c=source[p];if(!stack.length&&source.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Header delimiter "+marker+" at "+p);}
 if(colon<0||end<0)throw Error("Incomplete header "+marker);
 return{header:source.slice(start,end),binders:source.slice(after,colon),type:source.slice(after,end).trim(),result:source.slice(colon+1,end).trim()};
}
function strip(x){x=x.trim();while(x.startsWith("(")){let d=0,end=-1;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;if(x[i]===")"&&--d===0){end=i;break;}}if(end!==x.length-1)break;x=x.slice(1,-1).trim();}return x;}
function split(x,op){x=strip(x);const stack=[],close={")":"(","]":"[","}":"{"};for(let p=0;p<x.length;p++){const c=x[p];if(!stack.length&&x.startsWith(op,p))return[x.slice(0,p).trim(),x.slice(p+op.length).trim()];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Expression delimiter");}throw Error("Missing top-level "+op);}
function project(x,path){for(const i of path)x=split(x,"∧")[i-1];return strip(x);}
function parseLiteral(s,name){let p=s.indexOf(":=",s.indexOf("def "+name));p=s.indexOf("[",p);function ws(){while(p<s.length&&/\s/.test(s[p]))p++;}function read(){ws();const c=s[p];if(c==="["||c==="("){const e=c==="["?"]":")";p++;const a=[];ws();while(s[p]!==e){a.push(read());ws();if(s[p]===",")p++;else if(s[p]!==e)throw Error("Literal separator");ws();}p++;return a;}const m=/^\d+/.exec(s.slice(p));if(!m)throw Error("Nonliteral table");p+=m[0].length;return +m[0];}return read();}
function subst(s,map){return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,k=>Object.prototype.hasOwnProperty.call(map,k)?map[k]:k);}

const X={signature,strip,split,project,parseLiteral,subst};

  function block(src,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(src);if(!m)throw Error("Missing "+name);const tail=src.slice(m.index),next=/\n(?:private )?(?:theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
  function signature(src,name,example=false){
    const marker=example?"example":"theorem "+name,m=new RegExp("^"+marker+"\\b","m").exec(src);
    if(!m)throw Error("Missing "+marker);
    const start=m.index,after=start+m[0].length,stack=[],C={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
    for(let p=after;p<src.length;p++){
      const c=src[p];
      if(!stack.length&&/^:=\s*by\b/.test(src.slice(p))){end=p;break;}
      if(!stack.length&&colon<0&&c===":")colon=p;
      if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Header delimiter "+marker);
    }
    if(colon<0||end<0)throw Error("Incomplete "+marker);
    return{header:src.slice(start,end),binders:src.slice(after,colon),result:src.slice(colon+1,end).trim(),type:src.slice(after,end).trim()};
  }
  function binders(h,name){const sig=h.slice(h.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const st=p,stack=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Binder delimiter");}while(stack.length);const inner=sig.slice(st+1,p-1),at=inner.indexOf(":");for(const n of inner.slice(0,at).trim().split(/\s+/))out.push({name:n,type:inner.slice(at+1).trim()});}return out;}
  function chain(s){const out=[];for(;;){let p;try{p=X.split(s,"∧");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}out.push(X.strip(p[0]));s=p[1];}}
  function words(s){let start=-1,stack=[],out=[];const C={")":"(","]":"[","}":"{"};for(let p=0;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Call delimiter");if(/\s/.test(c)&&!stack.length&&start>=0){out.push(s.slice(start,p));start=-1;}}if(stack.length)throw Error("Unclosed call");return out;}

const H={signature,block,binders,chain,words};

function checkInactiveFourteenHighPortsHandoff(I){
 const checks=[],F={};function ck(id,ok,evidence){if(!ok){const e=Error("CHECK FAILED "+id);e.evidence=evidence;throw e;}checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
 function stable(x){if(Array.isArray(x))return x.map(stable);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]));return x;}
 function eq(id,a,b){ck(id,JSON.stringify(stable(a))===JSON.stringify(stable(b)),{actual:a,expected:b});}
 function norm(x){return X.strip(x).replace(/\s+/g,"");}
 function same(id,a,b){eq(id,norm(a),norm(b));}
 function pinfields(x){return{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob};}
 for(const[k,v]of Object.entries(I.files)){eq("input."+k,U.pin(v.raw),v.pin);F[k]=v.raw;}
 const h=JSON.parse(F.handoff),old=JSON.parse(F.pattern),authority=JSON.parse(F.copyAuthority),meta=JSON.parse(F.metadata),author=JSON.parse(F.authorReproduction),ar=JSON.parse(F.authorReport),peer=JSON.parse(F.peerReproduction),pr=JSON.parse(F.peerReport);
 const module="P196.Direct196Nongrowth.FourNongrowingFourteenHighPorts",name="four_nongrowing_fourteen_high_ports";
 eq("inactive",h.status,"INACTIVE_SOURCE_REVIEWED_NATIVE_PENDING");eq("owner",h.proposed_owner,365);
 eq("repo",h.repository,"taco-jpg/p196-algorithm");eq("unbound_commit",h.research_commit,"UNBOUND");
 eq("scope",h.scope,{fresh_modules:1,public_endpoints:1,explicit_arguments:23,arities:[23],maximum_compile_replay_audit_stages:3,accepted_dependency_recompiles:0,accepted_dependency_replays:0,old_source_suites_replayed:0});
 eq("one_target",h.modules.length,1);const m=h.modules[0];
 eq("module",m.module,module);eq("source_path",m.source_path,"lean/P196/Direct196Nongrowth/FourNongrowingFourteenHighPorts.lean");
 eq("audit_path",m.audit_path,"lean/FourNongrowingFourteenHighPortsAudit.lean");
 eq("source_raw",U.pin(m.source.raw),pinfields(m.source));eq("audit_raw",U.pin(m.audit.raw),pinfields(m.audit));
 eq("source_selected",m.source.git_blob,"ae3bbe3c570f6b2c5625418b2872b420cf492835");
 eq("audit_selected",m.audit.git_blob,"ee9b261dad7d32f5ebe623cbb874206642a07431");
 eq("source_imports",[...m.source.raw.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]);
 eq("audit_imports",[...m.audit.raw.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[module]);
 eq("public_inventory",[...m.source.raw.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[name]);
 eq("audit_count",[...m.audit.raw.matchAll(/^example\b/gm)].length,1);
 const sig=H.signature(m.source.raw,name),bs=H.binders(sig.header,name),end=m.public_endpoints[0];
 eq("public_count",m.public_endpoints.length,1);eq("arity",bs.length,23);eq("public_name",end.name,name);eq("metadata_module",meta.module,module);
 eq("metadata_publics",m.public_endpoints,meta.publics);eq("metadata_source",pinfields(m.source),meta.source);eq("metadata_audit",pinfields(m.audit),meta.audit);
 eq("argument_names",end.arguments,bs.map(x=>x.name));same("complete_public_header",end.header,sig.header);same("complete_public_return",end.returnType,sig.result);
 const ex=m.audit.raw.slice(m.audit.raw.indexOf("example")).split("\n#print axioms")[0].trim(),as=H.signature(ex,"",true);
 same("audit_complete_domain",as.binders,sig.binders);same("audit_complete_result",as.result,sig.result);
 same("audit_all23_applied",ex.slice(as.header.length),":= by exact "+module+"."+name+" "+bs.map(x=>x.name).join(" "));
 ck("qualified_audit_axioms",m.audit.raw.includes("#print axioms "+module+"."+name));
 eq("three_stages",h.plan.length,3);eq("stage_order",h.plan.map(x=>x.kind),["compile-selected-source","replay-same-emitted-object","compile-complete-imported-audit"]);
 eq("stage_subjects",h.plan.map(x=>x.module),[module,module,module]);
 eq("compile_input",h.plan[0].input,m.source_path);eq("audit_input",h.plan[2].input,m.audit_path);
 ck("same_emitted_object",h.plan[1].same_emitted_object_required===true);
 ck("complete_audit_stage",h.plan[2].all_public_endpoints===true&&h.plan[2].explicit_arguments===23);
 eq("copy_context_same_as57",h.context,old.context);eq("one_context",h.context.length,1);
 const c=h.context[0];eq("Foundation_source",c.selected_source,"8a865176625283648a8a20dd2411ed77670eb0a2");
 eq("Foundation_object",c.accepted_object,"63f80c5d3211e3835241337b7622593246519fb3");
 eq("copy_authority",c.copy_authority,"13e2d761d4eebec5942198e0fe67983e635ff06e");
 eq("authority_raw",c.copy_authority_record,U.pin(F.copyAuthority));
 eq("accepted_source_record",c.source_record,authority.source);eq("accepted_object_record",c.object_record,authority.object);
 ck("copy_only",c.copy_only&&c.accepted_dependency_compiles===0&&c.accepted_dependency_replays===0&&!c.current_object_acquired);
 eq("copy_receipt",c.current_copy_receipt,"UNBOUND");
 eq("compiler_same_as57",h.compiler,old.compiler);eq("compiler_version",h.compiler.required_version,"Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)");
 ck("ordinary_kernel",h.compiler.ordinary_kernel_proofs&&!h.compiler.native_decide);
 for(const k of ["active_seconds","cleanup_seconds","rss_limit_bytes","activated","preserve_other_reservations"])eq("proposal."+k,h.resource_proposal[k],old.resource_proposal[k]);
 ck("proposal_inactive",h.resource_proposal.activated===false);
 eq("execution_slots",Object.keys(h.execution_bindings),Object.keys(old.execution_bindings));
 for(const[k,v]of Object.entries(h.execution_bindings))eq("unbound."+k,v,"UNBOUND");
 eq("source_native_attempts",h.source_native_attempts,0);eq("source_corrections",h.source_corrections_after_peer,0);
 eq("author_reproduction",h.reviews.author.reproduction,U.pin(F.authorReproduction));
 eq("author_report",h.reviews.author.report,U.pin(F.authorReport));
 eq("author_source",author.source,pinfields(m.source));eq("author_audit",author.audit,pinfields(m.audit));
 eq("author_report_source",ar.source,pinfields(m.source));eq("author_report_audit",ar.audit,pinfields(m.audit));
 eq("author_counts",[h.reviews.author.checks,author.author_checks,ar.check_count],[102,102,102]);
 eq("author_projections",[h.reviews.author.projection_records,author.projection_records,ar.projections.length],[36,36,36]);
 eq("author_linear_counts",[h.reviews.author.linear_checks,h.reviews.author.linear_implications,h.reviews.author.linear_clauses],[247,5,240]);
 eq("author_linear_bound",h.reviews.author.linear_report,author.files.find(x=>x.path==="LINEAR_REPORT.json"));
 eq("peer_agent",h.reviews.independent.agent,386);eq("peer_reproduction",h.reviews.independent.reproduction,U.pin(F.peerReproduction));
 eq("peer_report",pinfields(h.reviews.independent.report),U.pin(F.peerReport));
 eq("peer_repro_report",h.reviews.independent.report,peer.report);
 eq("peer_status",pr.status,"PASS_SOURCE_ONLY_UNCOMPILED");
 eq("peer_source",pr.source,pinfields(m.source));eq("peer_audit",pr.audit,pinfields(m.audit));
 eq("peer_checks",[h.reviews.independent.checks,peer.counts.checks,pr.check_count],[151,151,151]);
 eq("peer_findings",[h.reviews.independent.findings,peer.counts.findings,pr.findings_count],[16,16,16]);
 eq("template_identity",h.template.handoff,U.pin(F.pattern));
 eq("operations",h.operations,{host:0,native:0,provider_intake:0,activation:0,refs:0,old_suites:0});
 eq("no_global_claim",h.original_entry_or_global_claim,false);eq("P196",h.P196,"UNDECIDED");
 return{schema:"p196-inactive-fourteen-high-ports23-handoff-check-v1",status:"PASS_INACTIVE_SOURCE_HANDOFF",checks:checks.length,scope:h.scope,identities:{handoff:U.pin(F.handoff),source:pinfields(m.source),audit:pinfields(m.audit),copy_authority:U.pin(F.copyAuthority),author:U.pin(F.authorReproduction),peer:U.pin(F.peerReproduction)},endpoints:[{name,arity:23,arguments:bs,header:sig.header,result:sig.result}],checks_complete:checks,qualification:"Static validation of the frozen inactive handoff only. Direct386 source/math review151 is reused, not rerun. Current runtime, carrier, copy receipt and execution are UNBOUND. No native action is performed."};
}
