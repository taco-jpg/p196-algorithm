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



function checkMatchedEightInactive(I){
 const checks=[],F={};const pkeys=["bytes","sha256","git_blob"];
 function stable(v){if(Array.isArray(v))return v.map(stable);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])]));return v;}
 function eq(id,a,b){if(JSON.stringify(stable(a))!==JSON.stringify(stable(b)))throw Object.assign(Error("CHECK FAILED "+id),{evidence:{actual:a,expected:b}});checks.push({id,status:"PASS"});}
 function ok(id,v){if(!v)throw Error("CHECK FAILED "+id);checks.push({id,status:"PASS"});}
 function pinOnly(p){return Object.fromEntries(pkeys.map(k=>[k,p[k]]));}
 function norm(s){return X.strip(s).replace(/\s+/g,"");}
 for(const[k,v]of Object.entries(I.files)){eq("input."+k,U.pin(v.raw),v.pin);F[k]=v.raw;}
 const t=JSON.parse(F.template),h=JSON.parse(F.handoff),e=JSON.parse(F.endpoints),m=JSON.parse(F.metadata),a=JSON.parse(F.authorReproduction),pr=JSON.parse(F.peerReproduction),p=JSON.parse(F.peerReport),ar=JSON.parse(F.authorReport),ca=JSON.parse(F.copyAuthority),rd=JSON.parse(F.runtimeDescriptor);
 const name="matched_eight_current_ports",module="P196.Direct196Nongrowth.MatchedEightCurrentPorts",sig=H.signature(F.source,name),bs=H.binders(sig.header,name);
 eq("source.selected",U.pin(F.source).git_blob,"292f578b3b64a7a825f45ca85ba78b4a588f4b6e");
 eq("audit.selected",U.pin(F.audit).git_blob,"c822f2e41fdfda238c3001d1a184a13baf6079e5");
 eq("source.only_foundation_import",[...F.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]);
 eq("source.one_public",[...F.source.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),[name]);
 eq("source.full32",bs.length,32);
 eq("handoff.status",h.status,"INACTIVE_SOURCE_ONLY_NO_NEW_EXECUTION_AUTHORITY");
 eq("handoff.owner",h.proposed_owner,365);eq("handoff.preparer",h.preparer,387);eq("handoff.requester",h.requested_by,370);
 eq("handoff.module",h.module.module,module);
 eq("handoff.raw_source",h.module.source.raw,F.source);eq("handoff.raw_audit",h.module.audit.raw,F.audit);
 eq("handoff.source_pin",pinOnly(h.module.source),U.pin(F.source));eq("handoff.audit_pin",pinOnly(h.module.audit),U.pin(F.audit));
 eq("handoff.raw_endpoints",h.module.endpoint_metadata.raw,F.endpoints);eq("handoff.endpoint_pin",pinOnly(h.module.endpoint_metadata),U.pin(F.endpoints));
 eq("handoff.source_packet",h.module.source_packet,U.pin(F.authorPacket));eq("handoff.author_metadata",h.module.author_metadata,U.pin(F.metadata));
 eq("handoff.author_reproduction",h.module.author_reproduction,U.pin(F.authorReproduction));
 eq("handoff.full_publics",h.module.full_publics,e.publics);eq("handoff.proposed_path_policy",h.module.path_status,t.module.path_status);


 eq("scope.modules",h.scope.new_modules,1);eq("scope.endpoints",h.scope.public_endpoints,1);
 eq("scope.arguments",h.scope.full_arguments,[32]);eq("scope.total",h.scope.explicit_arguments,32);
 eq("scope.maximum_stages",h.scope.maximum_fresh_stages,3);eq("scope.existing_stage_policy",h.scope.stage_policy,t.scope.stage_policy);
 eq("scope.expected_queries",h.module.axiom_reports,{compile:1,audit:1});
 eq("scope.literal_preservation",h.module.preservation,{source_byte_identical:true,audit_byte_identical:true,source_edits:0,audit_edits:0});
 eq("endpoint.module",e.module,module);eq("endpoint.one_public",e.publics.length,1);
 eq("endpoint.complete_statement",e.publics[0].statement,sig.type);eq("endpoint.complete_header",e.publics[0].header,sig.header);
 eq("endpoint.arguments",e.publics[0].arguments,bs.map(x=>x.name));eq("endpoint.arity",e.publics[0].argument_count,32);
 eq("endpoint.author_header",m.publics[0].header,sig.header);
 eq("endpoint.source_query",(F.source.match(/^#print axioms /gm)||[]).length,1);
 ok("endpoint.source_query_exact",F.source.includes("#print axioms "+name));
 eq("endpoint.audit_query",(F.audit.match(/^#print axioms /gm)||[]).length,1);
 ok("endpoint.audit_query_exact",F.audit.includes("#print axioms "+module+"."+name));
 const example=F.audit.slice(F.audit.indexOf("example"),F.audit.indexOf("\n#print axioms ")).trimEnd()+"\n",as=H.signature(example,"",true);
 eq("endpoint.literal_example",e.publics[0].literal_example,example);
 eq("endpoint.audit_domain",norm(as.binders),norm(sig.binders));eq("endpoint.audit_result",norm(as.result),norm(sig.result));
 eq("endpoint.all32_applied",norm(example.slice(as.header.length)),norm(":= by exact "+module+"."+name+" "+bs.map(x=>x.name).join(" ")));
 eq("author.report",h.author.report,U.pin(F.authorReport));eq("author.reproduction",h.author.reproduction,U.pin(F.authorReproduction));
 eq("author.checks",ar.checks,186);eq("author.findings",ar.findings,18);
 eq("author.source",pinOnly(ar.source),U.pin(F.source));eq("author.audit",pinOnly(ar.audit),U.pin(F.audit));
 eq("author.repro_source",a.source,U.pin(F.source));eq("author.repro_audit",a.audit,U.pin(F.audit));eq("author.no_replay",h.author.author_replayed_here,false);
 eq("peer.report",h.independent.report,U.pin(F.peerReport));eq("peer.reproduction",h.independent.reproduction,U.pin(F.peerReproduction));
 eq("peer.source",pinOnly(p.source),U.pin(F.source));eq("peer.audit",pinOnly(p.audit),U.pin(F.audit));
 eq("peer.checks",p.metrics.checks,597);eq("peer.findings",p.metrics.findings,20);
 eq("peer.full32",p.metrics.public_arities,[32]);eq("peer.return_fields",p.metrics.return_fields,11);
 eq("peer.repro_checks",pr.checks,597);eq("peer.repro_findings",pr.findings,20);eq("peer.no_replay",h.independent.peer_replayed_here,false);
 eq("history.selected",h.preserved_source_history.selected,U.pin(F.source));eq("history.rejected_pin",h.preserved_source_history.rejected,U.pin(F.rejectedSource).git_blob);
 eq("history.record",h.preserved_source_history.history,U.pin(F.authorHistory).git_blob);eq("history.failure",h.preserved_source_history.failure,U.pin(F.authorFailure).git_blob);
 eq("history.exact_public_preservation",h.preserved_source_history.public_type_unchanged,true);eq("history.exact_audit_preservation",h.preserved_source_history.audit_unchanged,true);
 eq("history.two_edits",h.preserved_source_history.exact_source_edits,2);eq("history.eleven_bytes",h.preserved_source_history.bytes_removed,11);
 eq("history.raw_metadata",h.preserved_source_history.raw_history,m.source_history);


 eq("foundation.one_context",h.context.length,1);eq("foundation.context_literal",h.context,t.context);
 eq("foundation.module",h.context[0].module,"P196.Foundations.LychrelDigitSums");eq("foundation.source",h.context[0].source,U.pin(F.foundation));
 eq("foundation.copy_source",ca.source,h.context[0].source);eq("foundation.copy_object",ca.object,h.context[0].accepted_object);
 eq("foundation.exact_object",ca.object.git_blob,"63f80c5d3211e3835241337b7622593246519fb3");eq("foundation.copy_authority",h.context[0].copy_authority,U.pin(F.copyAuthority));
 eq("foundation.admitted_parent_literal",h.context[0].admitted_parent,ca.admitted_parent);eq("foundation.copy_only",ca.installed_context_policy.copy_only,true);
 eq("foundation.no_dependency_compile",ca.installed_context_policy.accepted_dependency_compiles,0);eq("foundation.no_dependency_replay",ca.installed_context_policy.accepted_dependency_replays,0);
 eq("foundation.only_two_project_files",ca.installed_context_policy.project_files,2);
 eq("runtime.identity_literal",h.runtime_identity,t.runtime_identity);eq("runtime.copy_authority_identity",h.runtime_identity,ca.runtime);
 eq("runtime.descriptor",h.runtime_identity.source_descriptor_git,U.pin(F.runtimeDescriptor).git_blob);
 eq("runtime.manifest",h.runtime_identity.manifest_sha256,rd.runtime.manifest_sha256);eq("runtime.checker_commit",h.runtime_identity.checker_commit,rd.runtime.checker_commit);
 eq("runtime.lean_hash",h.runtime_identity.lean_sha256,rd.toolchain.lean.sha256);eq("runtime.checker_hash",h.runtime_identity.checker_sha256,rd.toolchain.checker.sha256);
 eq("runtime.version",h.runtime_identity.expected_version,"Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)");
 eq("runtime.no_provider_request",h.runtime_identity.current_runtime_provider_requests,0);eq("runtime.no_installation",h.runtime_identity.elan_installations,0);eq("runtime.no_tool_build",h.runtime_identity.tool_builds,0);
 eq("native.bindings_exact_template",h.native_bindings,t.native_bindings);ok("native.all_execution_bindings_null",Object.values(h.native_bindings).every(v=>v===null));
 eq("queue.exact_preservation",h.existing_queue,t.existing_queue);eq("accounting.exact_preservation",h.accounting,t.accounting);
 eq("accounting.no_new_authority",h.accounting.new_execution_authority,false);eq("accounting.no_new_identity",h.accounting.new_execution_identity,false);
 eq("accounting.no_preparer_native",h.accounting.preparer_native,0);eq("accounting.no_dependency_native",h.accounting.accepted_dependency_native,0);
 eq("route.exact_template",h.previous_copy_only_route.handoff,U.pin(F.template));eq("route.exact_template_repro",h.previous_copy_only_route.reproduction,U.pin(F.templateRepro));
 eq("owner_checkpoint.exact",h.source_owner_commit,"898daf67b916862c2ed028614e4ffb583f19f7de");eq("whole_P196.unchanged",h.whole_P196,t.whole_P196);
 return{schema:"p196-matched-eight-inactive-native-check-report-v1",status:"PASS_INACTIVE_HANDOFF_ONLY",
  checks:checks.length,check_results:checks,scope:h.scope,source:U.pin(F.source),audit:U.pin(F.audit),handoff:U.pin(F.handoff),
  endpoints:U.pin(F.endpoints),author:h.author,independent:h.independent,
  preserved_history:h.preserved_source_history,foundation_copy_authority:U.pin(F.copyAuthority),
  runtime_descriptor:U.pin(F.runtimeDescriptor),execution_bindings:"ALL_NULL_UNBOUND",
  source_edits:0,audit_edits:0,mathematical_suite_replays:0,native_calls:0,host_calls:0,activation:0,ref_actions:0,
  qualification:"Packaging and immutable identity checks only. Actual compilation/replay/imported audit remain solely with owner365 after separate selection and queue reconciliation. Prior costs and failures are not reset."};
}
