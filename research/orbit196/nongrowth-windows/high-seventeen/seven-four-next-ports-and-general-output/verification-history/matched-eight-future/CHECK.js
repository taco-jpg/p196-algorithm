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



function checkInactiveFuture88(buildInputRaw,K) {
  const canonical=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canonical):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]))):x;
  const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const checks=[];
  function check(group,label,actual,expected){checks.push({group,label,ok:same(actual,expected),actual,expected});}
  const I=JSON.parse(buildInputRaw),f=I.files,t=I.target;
  check("saved-input","complete saved build input identity",U.pin(buildInputRaw),K.build_input);
  for(const[k,v]of Object.entries(f))check("saved-input","full input identity "+k,U.pin(v.raw),v.pin);
  for(const[k,v]of Object.entries(K.products))check("saved-output","whole product identity "+k,U.pin(v.raw),v.pin);
  const A=JSON.parse(K.products.archive.raw),E=JSON.parse(K.products.endpoints.raw),G=JSON.parse(K.products.imports.raw),N=JSON.parse(K.products.handoff.raw);
  const P=JSON.parse(f.peer_report.raw),PR=JSON.parse(f.peer_repro.raw),AR=JSON.parse(f.author_report.raw),T=JSON.parse(f.template35_handoff.raw);
  const notice=JSON.parse(f.rootNotice.raw),copy=JSON.parse(f.foundationCopyAuthority.raw),runtime=JSON.parse(f.runtimeDescriptor.raw);
  const source=f.author_source.raw,audit=f.author_audit.raw;
  check("target-scope","owner365",N.proposed_owner,365);
  check("target-scope","preparer387",N.preparer,387);
  check("target-scope","Root relay",N.delivery.relay_owner,370);
  check("target-scope","one target module",N.modules.length,1);
  check("target-scope","exact target name",N.modules[0].module,t.module);
  check("target-scope","same public arities",N.scope.full_arities,[20,21,47]);
  check("target-scope","three public declarations",N.scope.public_endpoints,3);
  check("target-scope","all88 arguments",N.scope.explicit_arguments,88);
  check("target-scope","no new public result",N.new_public_results,0);
  check("target-scope","candidate not selected",N.candidate_selected,false);
  check("target-scope","source-only preparation status",N.status,"INACTIVE_SOURCE_ONLY_REPAIR_READY_FOR_EXISTING_OWNER365_RECONCILIATION");
  check("archive","archive hash bound by handoff",N.source_archive,K.products.archive.pin);
  check("archive","endpoint hash bound by handoff",N.endpoint_metadata,K.products.endpoints.pin);
  check("archive","import hash bound by handoff",N.import_metadata,K.products.imports.pin);
  check("archive","two candidate source/audit files",A.candidate_files.length,2);
  const expectedArchive=[[t.source_path,f.author_source],[t.audit_path,f.author_audit]];
  expectedArchive.forEach(([path,v],i)=>{
    check("archive","candidate path "+i,A.candidate_files[i].path,path);
    check("archive","candidate full identity "+i,U.pin(A.candidate_files[i].raw),v.pin);
    check("archive","candidate raw bytes unchanged "+i,A.candidate_files[i].raw===v.raw,true);
  });
  check("archive","three accepted source references only",A.context_source_references.length,3);
  const expectedContextSources=[f.foundationSource,f.root54Source,f.current32Source];
  expectedContextSources.forEach((v,i)=>{
    check("archive","accepted source reference identity "+i,U.pin(A.context_source_references[i].raw),v.pin);
    check("archive","accepted source reference role "+i,A.context_source_references[i].role,"ACCEPTED_COPY_REFERENCE_ONLY");
    check("archive","accepted source reference outside work tree "+i,A.context_source_references[i].path.startsWith("context-sources/"),true);
  });
  [f.oldSource,f.oldAudit].forEach((v,i)=>{
    check("historical-preservation","old whole source/audit "+i,U.pin(A.historical_sources_outside_candidate_work_tree[i].raw),v.pin);
    check("historical-preservation","old source outside candidate work tree "+i,A.historical_sources_outside_candidate_work_tree[i].path.startsWith("history/original/"),true);
  });
  for(const k of ["binary_bodies_acquired"])check("archive",k,A[k],false);
  for(const k of ["compiled_objects","native","activation"])check("archive","unbound "+k,A[k],null);
  check("historical-preservation","frozen source reproduction untouched",N.preserved_history.frozen_candidate_reproduction,f.author_repro.pin);
  check("historical-preservation","whole inverse retained",N.preserved_history.exact_whole_inverse,f.author_inverse.pin);
  check("historical-preservation","exact edit ledger retained",N.preserved_history.edit_ledger,f.author_ledger.pin);
  check("historical-preservation","bounded ten-record report retained",N.preserved_history.bounded_context_search,f.author_contextSearch.pin);
  check("historical-preservation","source author execution history retained",N.preserved_history.source_author_execution,f.author_execution.pin);
  check("historical-preservation","original source remains historical",N.preserved_history.original_source,f.oldSource.pin);
  check("historical-preservation","original audit remains historical",N.preserved_history.original_audit,f.oldAudit.pin);
  check("historical-preservation","no preparation source/audit mutation",N.preserved_history.all_source_and_audit_bytes_unchanged_by_preparation,true);
  check("historical-preservation","later historical-carrier note remains separate",N.preserved_history.later_carrier_note,notice.historical_carrier_note);
  check("historical-preservation","carrier report only",notice.historical_carrier_note.observation_kind,"PARENT_REPORTED_NOT_INDEPENDENTLY_READ_BY387");
  check("historical-preservation","carrier event13239",notice.historical_carrier_note.event,13239);
  check("historical-preservation","carrier manager463",notice.historical_carrier_note.manager,463);
  check("historical-preservation","current join owner460",notice.historical_carrier_note.current_object_join_owner,460);
  check("historical-preservation","current Double object join not asserted",notice.historical_carrier_note.current_object_join,"SEPARATE_UNTESTED_BY_THIS_PREPARATION");
  check("historical-preservation","historical locator not invented",notice.historical_carrier_note.exact_locator_received_by_preparer,null);
  const sourcePublics=(source.match(/^theorem\s+[A-Za-z0-9_']+/gm)||[]).map(x=>x.replace(/^theorem\s+/,""));
  check("full-callers","exact public names",sourcePublics,t.public_endpoints.map(x=>x.name));
  const auditPublics=(audit.match(/^theorem\s+[A-Za-z0-9_']+/gm)||[]).map(x=>x.replace(/^theorem\s+/,""));
  check("full-callers","exact audit names",auditPublics,t.public_endpoints.map(x=>"audit_"+x.name));
  let fullArgs=0;
  t.public_endpoints.forEach((p,i)=>{
    const S=H.signature(source,p.name),B=H.binders(S.header,p.name),Q=H.signature(audit,"audit_"+p.name),QB=H.binders(Q.header,"audit_"+p.name);
    const X=E.publics[i],Z=N.modules[0].full_publics[i],args=B.map(x=>x.name),fq=t.module+"."+p.name;
    fullArgs+=B.length;
    check("full-callers","full arity "+p.name,B.length,p.arity);
    check("full-callers","complete audit arity "+p.name,QB.length,p.arity);
    check("full-callers","literal imported full type "+p.name,Q.type,S.type);
    check("full-callers","metadata exact type "+p.name,X.complete_type,S.type);
    check("full-callers","metadata source header "+p.name,X.source_header,S.header);
    check("full-callers","metadata audit header "+p.name,X.imported_audit_header,Q.header);
    check("full-callers","handoff/metadata endpoint equality "+p.name,Z,X);
    check("full-callers","fully qualified endpoint "+p.name,X.qualified_name,fq);
    check("full-callers","argument sequence "+p.name,X.arguments,args);
    B.forEach((b,j)=>{
      check("full-callers",p.name+" binder "+(j+1),X.binders[j],b);
      check("full-callers",p.name+" imported binder "+(j+1),QB[j],b);
    });
    const exactLine="  exact "+fq+" "+args.join(" ");
    check("full-callers","exact imported application "+p.name,X.complete_imported_application,exactLine);
    check("full-callers","one complete audit application "+p.name,audit.split("\n").filter(x=>x===exactLine).length,1);
    check("full-callers","exact axiom query "+p.name,X.axiom_query,"#print axioms "+fq);
    check("full-callers","one imported axiom query "+p.name,audit.split("\n").filter(x=>x==="#print axioms "+fq).length,1);
  });
  check("full-callers","counted full88",fullArgs,88);
  check("full-callers","source zero queries preserved",(source.match(/^#print axioms /gm)||[]).length,0);
  check("full-callers","audit three queries preserved",(audit.match(/^#print axioms /gm)||[]).length,3);
  check("full-callers","handoff full query inventory",N.modules[0].axiom_queries,E.imported_axiom_queries);
  check("imports","candidate exact imports",(source.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),t.imports);
  check("imports","audit imports target only",(audit.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),[t.module]);
  check("imports","graph nodes4",G.project_module_count,4);
  check("imports","graph edges4",G.project_edge_count,4);
  check("imports","graph exact node set",G.nodes.map(x=>x.module),[t.module,...t.imports,"P196.Foundations.LychrelDigitSums"]);
  check("imports","graph exact edge list",G.project_edges,[
    ...t.imports.map(to=>({from:t.module,to})),
    ...t.imports.map(from=>({from,to:"P196.Foundations.LychrelDigitSums"}))
  ]);
  check("imports","graph/context equality",G.accepted_context,N.accepted_context);
  check("imports","only3 accepted context modules",N.accepted_context.length,3);
  check("imports","no D12/Double/Scalar compile node",G.nodes.some(x=>/SevenFourTwelveObstruction|Double|Scalar/.test(x.module)),false);
  const F=N.accepted_context[0],TF=T.accepted_transitive_context.find(x=>x.module==="P196.Foundations.LychrelDigitSums");
  check("accepted-context","exact Foundation source",F.source,f.foundationSource.pin);
  check("accepted-context","exact Foundation object",F.accepted_object,TF.accepted_object);
  check("accepted-context","exact Foundation copy authority",F.copy_authority,f.foundationCopyAuthority.pin);
  check("accepted-context","copy document source",copy.source,F.source);
  check("accepted-context","copy document object",copy.object,F.accepted_object);
  check("accepted-context","Foundation native admission provenance retained",F.admitted_parent,TF.admitted_parent);
  for(const k of ["current_carrier","current_copy_receipt","current_object_path"])check("accepted-context","Foundation unbound "+k,F[k],null);
  [["root54Source","root54Admission","ADMITTED_EXACT_CONDITIONAL_THREE_PUBLICS_FULL54"],["current32Source","current32Admission","ADMITTED_EXACT_CONDITIONAL_FULL32_ELEVEN_FIELDS"]].forEach(([sk,ak,status],i)=>{
    const C=N.accepted_context[i+1],D=JSON.parse(f[ak].raw);
    check("accepted-context","accepted module "+i,C.module,t.imports[i]);
    check("accepted-context","accepted source "+i,C.source,f[sk].pin);
    check("accepted-context","admission pin "+i,C.admission,f[ak].pin);
    check("accepted-context","admission status "+i,C.admission_status,status);
    check("accepted-context","admission native exact status "+i,D.status,status);
    check("accepted-context","Foundation-only accepted import "+i,(f[sk].raw.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),[F.module]);
    const admittedSource=typeof D.source==="string"?U.pin(D.source):{bytes:D.source.bytes,sha256:D.source.sha256,git_blob:D.source.git_blob};
    check("accepted-context","admission binds exact raw source "+i,admittedSource,f[sk].pin);
    check("accepted-context","admitted pair count "+i,C.admitted_object_pair.length,2);
    D.source_pair.forEach((v,j)=>check("accepted-context","exact admitted object identity "+i+"/"+j,C.admitted_object_pair[j],{historical_path:v.path,...v.identity}));
    check("accepted-context","native independent receipt "+i,C.independent_native_receipt,D.independent.receipt);
    check("accepted-context","transitive Foundation source "+i,C.admitted_foundation_source,F.source.git_blob);
    check("accepted-context","transitive Foundation object "+i,C.admitted_foundation_object,F.accepted_object.git_blob);
    for(const k of ["current_carrier","current_copy_receipt","current_object_paths"])check("accepted-context","context "+i+" unbound "+k,C[k],null);
  });
  check("runtime","existing runtime whole identity",N.runtime_identity,copy.runtime);
  check("runtime","import runtime whole identity",G.runtime_identity,N.runtime_identity);
  check("runtime","runtime exact descriptor",N.runtime_identity.source_descriptor_git,f.runtimeDescriptor.pin.git_blob);
  check("runtime","runtime manifest",N.runtime_identity.manifest_sha256,runtime.runtime.manifest_sha256);
  check("runtime","Lean executable hash",N.runtime_identity.lean_sha256,runtime.toolchain.lean.sha256);
  check("runtime","kernel checker hash",N.runtime_identity.checker_sha256,runtime.toolchain.checker.sha256);
  check("runtime","existing checker commit",N.runtime_identity.checker_commit,runtime.runtime.checker_commit);
  check("runtime","existing runtime file count",N.runtime_identity.regular_file_count,runtime.runtime.regular_file_count);
  check("runtime","no provider request",N.runtime_identity.current_runtime_provider_requests,0);
  check("runtime","no elan installation",N.runtime_identity.elan_installations,0);
  runtime.standard_imports.forEach((s,i)=>{
    check("runtime","standard module "+i,N.runtime_identity.standard_imports[i].module,s.module);
    check("runtime","standard object hash "+i,N.runtime_identity.standard_imports[i].sha256,s.sha256);
  });
  check("peer-binding","Root exact report",N.independent.report,f.peer_report.pin);
  check("peer-binding","Root exact reproduction",N.independent.reproduction,f.peer_repro.pin);
  check("peer-binding","Root exact checker",N.independent.checker,I.peer_support.checker);
  check("peer-binding","Root exact input",N.independent.input,I.peer_support.input);
  check("peer-binding","Root report source",P.source,f.author_source.pin);
  check("peer-binding","Root report audit",P.audit,f.author_audit.pin);
  check("peer-binding","Root report status",P.status,"PASS_SOURCE_ONLY_EXACT_DEPENDENCY_TRANSPORT");
  check("peer-binding","Root counts",[N.independent.checks,N.independent.findings],[451,11]);
  check("peer-binding","Root invocation history",[N.independent.successful_invocations,N.independent.failed_invocations],[1,1]);
  check("peer-binding","Root correction history preserved",N.independent.reviewer_only_history,PR.independent_execution.history);
  check("peer-binding","no Root review replay",N.independent.new_invocations_by_preparer,0);
  check("peer-binding","author original report",N.author.report,f.author_report.pin);
  check("peer-binding","author original reproduction",N.author.reproduction,f.author_repro.pin);
  check("peer-binding","author count preserved",[N.author.checks,N.author.findings],[AR.check_count,AR.finding_count]);
  check("peer-binding","author231/14",[N.author.checks,N.author.findings],[231,14]);
  check("peer-binding","author evidence not rerun",N.author.preserved_unreplayed,true);
  const Q=N.existing_queue;
  check("queue-gate","mandatory same-scope reconciliation",Q.status,"MANDATORY_OLD_FUTURE88_SCOPE_RECONCILIATION_UNBOUND");
  check("queue-gate","only365 authority",Q.owner,365);
  check("queue-gate","old b5d source",Q.old_source,f.oldSource.pin);
  check("queue-gate","old e37 audit",Q.old_audit,f.oldAudit.pin);
  check("queue-gate","same88 theorem names",Q.same_public_names,E.publics.map(x=>x.qualified_name));
  check("queue-gate","same88 theorem arities",Q.same_full_arities,[20,21,47]);
  for(const k of ["existing_queue_entry","existing_attempts","charged_active_seconds","charged_cleanup_seconds","remaining_active_seconds","remaining_cleanup_seconds","reconciliation_receipt","candidate_selection_receipt","new_budget"])check("queue-gate","unknown or unbound "+k,Q[k],null);
  check("queue-gate","original history selection unchanged",Q.original_history_selection_unchanged,true);
  check("queue-gate","five reconciliation requirements",Q.required_before_candidate_selection.length,5);
  check("queue-gate","preserve historical charges requirement",Q.required_before_candidate_selection.some(x=>x.includes("Preserve every historical charge")),true);
  check("queue-gate","do not infer zero attempts requirement",Q.required_before_candidate_selection.some(x=>x.includes("do not infer zero attempts")),true);
  check("queue-gate","no new quota requirement",Q.required_before_candidate_selection.some(x=>x.includes("fresh quota")),true);
  const expectedNulls=["activation","execution","task","claim","run","job","attempt","control","selected_cpu","current_source_paths","current_audit_paths","installed_context_copy_receipts","installed_runtime_receipt","target_objects","original_results","current_costs","remaining_budgets"];
  check("native-inactive","complete native binding keys",Object.keys(N.native_bindings),expectedNulls);
  for(const k of expectedNulls)check("native-inactive","unbound "+k,N.native_bindings[k],null);
  check("native-inactive","top activation null",N.activation,null);
  check("native-inactive","source-owner checkpoint not invented",N.source_owner_commit,null);
  check("native-inactive","three proposed stages only",N.scope.proposed_stages.length,3);
  check("native-inactive","proposed stage types",N.scope.proposed_stages.map(x=>x.kind),[
    "PROPOSED_SAME_SCOPE_REPAIR_SOURCE_COMPILE","PROPOSED_SAME_RESULTING_OBJECT_KERNEL_REPLAY","PROPOSED_COMPLETE_IMPORTED_TYPE_AND_AXIOM_AUDIT"
  ]);
  N.scope.proposed_stages.forEach((s,i)=>{
    check("native-inactive","stage ordinal "+i,s.ordinal,i+1);
    check("native-inactive","stage exact target "+i,s.module,t.module);
    for(const k of ["object","execution","claim","run","cost","activation"])check("native-inactive","stage "+i+" unbound "+k,s[k],null);
  });
  check("native-inactive","compile exact source",N.scope.proposed_stages[0].input_source,f.author_source.pin);
  check("native-inactive","compile object null",N.scope.proposed_stages[0].result_object,null);
  check("native-inactive","replay same result",N.scope.proposed_stages[1].input_object_from_stage,1);
  check("native-inactive","audit exact source",N.scope.proposed_stages[2].input_audit,f.author_audit.pin);
  check("native-inactive","audit exact88",N.scope.proposed_stages[2].full_arguments,88);
  check("native-inactive","audit all3 queries",N.scope.proposed_stages[2].axiom_queries,E.imported_axiom_queries);
  for(const k of ["this_preparation_native_calls","this_preparation_host_calls","this_preparation_compiler_calls","old_mathematical_suite_replays","old_author_builder_replays","old_peer_replays","accepted_dependency_replays"])check("native-inactive",k,N.accounting[k],0);
  check("native-inactive","new quota null",N.accounting.new_quota,null);
  check("native-inactive","new execution identity null",N.accounting.new_execution_identity,null);
  check("native-inactive","lost387 remains unavailable",N.delivery.preparer_serotine_session,"UNAVAILABLE_NOT_REJOINED");
  check("native-inactive","no new session",N.delivery.new_session,null);
  check("native-inactive","no preparer posting with lost identity",N.delivery.message_posted_by_preparer,false);
  check("native-inactive","overall196 undecided",N.whole_P196,"UNDECIDED");
  check("native-inactive","no actual196 occurrence claim",N.actual196_occurrence,false);
  check("template-scope","template handoff exact",N.previous_inactive_template.handoff,f.template35_handoff.pin);
  check("template-scope","template reproduction exact",N.previous_inactive_template.reproduction,f.template35_repro.pin);
  check("template-scope","no pending ray context inherited",N.accepted_context.some(x=>/Ray|OneBack|OneEleven|OutputObstructions/.test(x.module)),false);
  check("template-scope","no foreign target module inherited",N.modules.some(x=>x.module!==t.module),false);
  const failures=checks.filter(x=>!x.ok),findings=[
    "Exact source-only Future88 candidate and complete20/21/47 imported audit preserved byte for byte.",
    "All88 parameter identities, types and argument positions agree with the exact imported audit.",
    "All three fully qualified axiom queries are present; no source-side queries were invented.",
    "The project closure is exactly candidate plus admitted Root54, Current32 and Foundation.",
    "Accepted source/object identities are bound by exact receipts; no binary copy or replay is claimed.",
    "The existing runtime and Foundation copy authority are preserved without acquisition.",
    "Root451/11 and author231/14 are bound as existing source reviews, without re-execution.",
    "Original b5d/e37 and frozen repair91fe23 history remain immutable and outside candidate installation paths.",
    "Historical Double/Scalar carrier discovery is recorded as parent-reported evidence; current join460 remains separate and untested.",
    "All native execution, selection, claim, run, cost, object and activation slots remain null.",
    "Owner365 must reconcile the original same-theorem queue, attempts, charges and remaining budget before candidate selection.",
    "No fresh budget, route, session, native task or accepted dependency execution is authorized.",
    "The prior35 template contributes only format, runtime and Foundation provenance.",
    "These are bounded packaging and caller-metadata checks; no old proof, scalar, author or peer suite was rerun."
  ];
  return {
    schema:"p196-future88-inactive-packaging-report-v1",
    status:failures.length?"FAIL_PACKAGING":"PASS_INACTIVE_PACKAGING_ONLY",
    check_count:checks.length,finding_count:findings.length,groups:[...new Set(checks.map(x=>x.group))],
    failed_count:failures.length,failures,findings,checks,
    candidate_source:f.author_source.pin,candidate_audit:f.author_audit.pin,
    handoff:K.products.handoff.pin,build_input:K.build_input,
    root_peer:{report:f.peer_report.pin,reproduction:f.peer_repro.pin,checks:451,findings:11},
    scope:{native:0,host:0,compiler:0,old_mathematical_replay:0,old_peer_replay:0,old_author_replay:0,registry_mutation:0,ref_mutation:0},
    source_only:true,activation:null,selection:null,execution:null,new_budget:null,
    qualification:"This report checks preparation integrity and metadata. It does not admit the candidate or authorize runtime selection. Existing owner365 must reconcile the old same-scope queue."
  };
}
