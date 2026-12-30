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

function checkInactiveSevenFourHandoff(I){
 const checks=[];function ck(id,ok,evidence){if(!ok)throw Error("Handoff check failed "+id);checks.push({id,status:"PASS",evidence});}
 function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});}
 function norm(s){return X.strip(s).replace(/\s+/g,"");}
 function pinCheck(k,raw,p){eq(k,U.pin(raw),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});}
 for(const[k,v]of Object.entries(I.files))pinCheck("input."+k,v.raw,v.pin);
 const h=JSON.parse(I.files.handoff.raw),authority=JSON.parse(I.files.copyAuthority.raw),pattern=JSON.parse(I.files.pattern.raw),author=JSON.parse(I.files.authorReproduction.raw),ar=JSON.parse(I.files.authorReport.raw),peer=JSON.parse(I.files.peerReproduction.raw);
 eq("inactive",h.status,"INACTIVE_SOURCE_REVIEWED_NATIVE_PENDING");eq("owner",h.proposed_owner,365);eq("repository",h.repository,"taco-jpg/p196-algorithm");
 eq("scope",h.scope,{fresh_modules:1,public_endpoints:3,explicit_arguments:57,arities:[21,23,13],maximum_compile_replay_audit_stages:3,accepted_dependency_recompiles:0,accepted_dependency_replays:0,old_source_suites_replayed:0});
 eq("one_module",h.modules.length,1);const m=h.modules[0],prefix="P196.Direct196Nongrowth.SevenFourInverseProfiles";
 eq("module",m.module,prefix);eq("source.path",m.source_path,"lean/P196/Direct196Nongrowth/SevenFourInverseProfiles.lean");eq("audit.path",m.audit_path,"lean/SevenFourInverseProfilesAudit.lean");
 pinCheck("source.bytes",m.source.raw,m.source);pinCheck("audit.bytes",m.audit.raw,m.audit);
 eq("source.selected",m.source.git_blob,"035d3d8a9a994f91c35cfea5433b5abda34e8faa");eq("audit.selected",m.audit.git_blob,"55c52bd1e5f8a71972017d0ee4b9611123e522f7");
 eq("source.imports",[...m.source.raw.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]);
 eq("audit.imports",[...m.audit.raw.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[prefix]);
 const names=["three_growing_seven_nine_inverse","four_nongrowing_seven_inverse","eighteen_thirteen_matched_predecessor"];
 eq("public.inventory",[...m.source.raw.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names);
 const starts=[...m.audit.raw.matchAll(/^example\b/gm)].map(x=>x.index);eq("audit.count",starts.length,3);
 const endpoints=[];
 names.forEach((n,j)=>{
  const s=H.signature(m.source.raw,n),bs=H.binders(s.header,n),e=m.public_endpoints[j];
  eq(n+".arity",bs.length,[21,23,13][j]);eq(n+".name",e.name,n);eq(n+".args",e.arguments,bs.map(x=>x.name));eq(n+".header",norm(e.header),norm(s.header));eq(n+".result",norm(e.returnType),norm(s.result));
  const ex=m.audit.raw.slice(starts[j],starts[j+1]??m.audit.raw.length).split("\n#print axioms")[0].trim(),a=H.signature(ex,"",true);
  eq(n+".audit_type",norm(a.header),norm(s.header.replace(/^theorem\s+\w+/,"example")));
  eq(n+".full_application",norm(ex.slice(a.header.length)),norm(":= by exact "+prefix+"."+n+" "+bs.map(x=>x.name).join(" ")));
  ck(n+".axioms",m.audit.raw.includes("#print axioms "+prefix+"."+n)&&m.source.raw.includes("#print axioms "+n));
  endpoints.push({name:n,arity:bs.length,header:s.header,result:s.result});
 });

 eq("source.native_attempts",h.source_native_attempts,0);eq("source.no_mutation_after_peer",h.source_corrections_after_peer,0);
 eq("stages",h.plan.map(x=>x.kind),["compile-selected-source","replay-same-emitted-object","compile-complete-imported-audit"]);
 eq("stage.subjects",h.plan.map(x=>x.module),[prefix,prefix,prefix]);eq("stage.count",h.plan.length,3);
 ck("same_object",h.plan[1].same_emitted_object_required===true);
 ck("complete_audit",h.plan[2].all_public_endpoints===true&&h.plan[2].explicit_arguments===57);
 eq("context.count",h.context.length,1);const d=h.context[0];
 eq("dependency.module",d.module,"P196.Foundations.LychrelDigitSums");
 eq("dependency.source",d.source_record,authority.source);eq("dependency.object",d.object_record,authority.object);
 eq("dependency.source.fixed",d.selected_source,"8a865176625283648a8a20dd2411ed77670eb0a2");
 eq("dependency.object.fixed",d.accepted_object,"63f80c5d3211e3835241337b7622593246519fb3");
 eq("dependency.authority.fixed",d.copy_authority,"13e2d761d4eebec5942198e0fe67983e635ff06e");
 pinCheck("dependency.authority.bytes",I.files.copyAuthority.raw,d.copy_authority_record);
 eq("dependency.pattern",pattern.context[0],{module:d.module,selected_source:d.selected_source,accepted_object:d.accepted_object,copy_authority:d.copy_authority});
 ck("dependency.copy_only",d.copy_only===true&&d.accepted_dependency_compiles===0&&d.accepted_dependency_replays===0&&d.current_object_acquired===false);
 eq("dependency.current_copy",d.current_copy_receipt,"UNBOUND");
 eq("compiler.version",h.compiler.required_version,authority.runtime.expected_version);ck("compiler.4_19",h.compiler.required_version.includes("version 4.19.0,"));
 ck("ordinary_kernel",h.compiler.ordinary_kernel_proofs===true&&h.compiler.native_decide===false);
 for(const k of ["active_seconds","cleanup_seconds","rss_limit_bytes"])eq("resource."+k,h.resource_proposal[k],pattern.resource_proposal[k]);
 ck("resource.inactive",h.resource_proposal.activated===false&&h.resource_proposal.preserve_other_reservations===true);
 ck("bindings.unbound",Object.values(h.execution_bindings).every(x=>x==="UNBOUND"));
 eq("author.repro",h.reviews.author.reproduction,I.files.authorReproduction.pin);eq("peer.repro",h.reviews.independent.reproduction,I.files.peerReproduction.pin);
 eq("author.source",author.source.git_blob,m.source.git_blob);eq("author.audit",author.audit.git_blob,m.audit.git_blob);
 eq("author.checks",h.reviews.author.checks,174);eq("author.report.checks",ar.check_count,174);
 pinCheck("author.report",I.files.authorReport.raw,h.reviews.author.report);
 eq("author.report.record",author.files.find(x=>x.path==="AUTHOR_REPORT.json").git_blob,h.reviews.author.report.git_blob);
 eq("author.large_report.bound",h.reviews.author.linear_report.git_blob,"bc8d40e9fa86304b63de8c87597bee434d521ccc");
 eq("author.parts.bound",h.reviews.author.linear_parts.git_blob,"3b2cfb688c3b68c3be061116dc9d3484a627d93c");
 eq("peer.checks",peer.metrics.checks,594);eq("peer.findings",peer.metrics.findings,24);
 eq("peer.target_source",peer.target.source.git_blob,m.source.git_blob);eq("peer.target_audit",peer.target.audit.git_blob,m.audit.git_blob);
 eq("peer.report",h.reviews.independent.report,peer.files.find(x=>x.path==="REPORT.json"));
 eq("no_global_claim",h.original_entry_or_global_claim,false);eq("P196",h.P196,"UNDECIDED");
 eq("operations",h.operations,{host:0,native:0,provider_intake:0,activation:0,refs:0,old_suites:0});
 return{schema:"p196-inactive-seven-four57-handoff-check-v1",status:"PASS_INACTIVE_SOURCE_HANDOFF",checks:checks.length,endpoints,identities:{handoff:U.pin(I.files.handoff.raw),source:U.pin(m.source.raw),audit:U.pin(m.audit.raw),copy_authority:U.pin(I.files.copyAuthority.raw),author:U.pin(I.files.authorReproduction.raw),peer:U.pin(I.files.peerReproduction.raw)},scope:h.scope,checks_complete:checks,qualification:"Validation of the frozen inactive source handoff only. No compiler, checker binary, host, provider original, runtime object copy, reservation or native activation is performed."};
}
