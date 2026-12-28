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



function buildInactiveFuture88(I) {
  const canonical=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canonical):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]))):x;
  const eq=(a,b,m)=>{if(JSON.stringify(canonical(a))!==JSON.stringify(canonical(b)))throw Error(m);};
  const f=I.files,T=JSON.parse(f.template35_handoff.raw),notice=JSON.parse(f.rootNotice.raw);
  for(const [k,v] of Object.entries(f)) eq(U.pin(v.raw),v.pin,"Input pin "+k);
  const source=f.author_source.raw,audit=f.author_audit.raw,t=I.target;
  eq((source.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),t.imports,"Exact two direct imports");
  const foundation=JSON.parse(JSON.stringify(T.accepted_transitive_context.find(x=>x.module==="P196.Foundations.LychrelDigitSums")));
  if(!foundation)throw Error("Foundation copy record missing");
  eq(foundation.source,f.foundationSource.pin,"Foundation source");
  eq(foundation.copy_authority,f.foundationCopyAuthority.pin,"Foundation copy authority");
  const copy=JSON.parse(f.foundationCopyAuthority.raw),runtimeDescriptor=JSON.parse(f.runtimeDescriptor.raw);
  eq(T.runtime_identity,copy.runtime,"Exact existing runtime identity");
  eq(T.runtime_identity.source_descriptor_git,f.runtimeDescriptor.pin.git_blob,"Runtime descriptor");
  eq(T.runtime_identity.manifest_sha256,runtimeDescriptor.runtime.manifest_sha256,"Runtime manifest");
  eq(T.runtime_identity.lean_sha256,runtimeDescriptor.toolchain.lean.sha256,"Lean executable identity");
  eq(T.runtime_identity.checker_sha256,runtimeDescriptor.toolchain.checker.sha256,"Kernel checker identity");
  foundation.source_reference_file="foundationSource";
  foundation.current_carrier=null;foundation.current_copy_receipt=null;foundation.current_object_path=null;
  const contextSpecs=[
    ["root54Source","root54Admission",t.imports[0],"ADMITTED_EXACT_CONDITIONAL_THREE_PUBLICS_FULL54"],
    ["current32Source","current32Admission",t.imports[1],"ADMITTED_EXACT_CONDITIONAL_FULL32_ELEVEN_FIELDS"]
  ];
  const contexts=contextSpecs.map(([sk,ak,module,status])=>{
    const A=JSON.parse(f[ak].raw);eq(A.status,status,"Exact admission status "+module);
    if(typeof A.source==="string")eq(U.pin(A.source),f[sk].pin,"Admission literal source "+module);
    else for(const k of ["git_blob","bytes","sha256"])eq(A.source[k],f[sk].pin[k],"Admission source "+module+" "+k);
    eq((f[sk].raw.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),[foundation.module],"Foundation-only accepted source "+module);
    eq(A.accepted_context.admitted_source,foundation.source.git_blob,"Accepted Foundation source "+module);
    eq(A.accepted_context.admitted_object,foundation.accepted_object.git_blob,"Accepted Foundation object "+module);
    if(A.source_pair.length!==2)throw Error("Exact accepted object pair "+module);
    return {
      module,status:"ACCEPTED_EXACT_CONTEXT_COPY_ONLY",source:f[sk].pin,source_reference_file:sk,
      admission:f[ak].pin,admission_status:A.status,
      admitted_object_pair:A.source_pair.map(x=>({historical_path:x.path,...x.identity})),
      independent_native_receipt:A.independent.receipt,
      admitted_foundation_source:A.accepted_context.admitted_source,
      admitted_foundation_object:A.accepted_context.admitted_object,
      copy_authority:"EXACT_365_ADMISSION_AND_ORIGINAL_OWNER_AUTHENTICATED_OBJECTS",
      current_carrier:null,current_copy_receipt:null,current_object_paths:null,
      policy:"Only owner365 may authenticate and copy the exact admitted source/object pair. No accepted proof compile, replay or audit is proposed."
    };
  });
  const publics=t.public_endpoints.map(e=>{
    const s=H.signature(source,e.name),a=H.signature(audit,"audit_"+e.name),binders=H.binders(s.header,e.name);
    eq(binders.length,e.arity,"Full arity "+e.name);eq(a.type,s.type,"Complete imported type "+e.name);
    const args=binders.map(x=>x.name),fq=t.module+"."+e.name,application="  exact "+fq+" "+args.join(" ");
    if(!audit.split("\n").includes(application))throw Error("Fully applied audit "+e.name);
    const query="#print axioms "+fq;
    if(audit.split("\n").filter(x=>x===query).length!==1)throw Error("Exact imported axiom query "+e.name);
    return {
      name:e.name,qualified_name:fq,arity:e.arity,arguments:args,
      binders,complete_type:s.type,source_header:s.header,
      imported_audit_name:"audit_"+e.name,imported_audit_header:a.header,
      complete_imported_application:application,axiom_query:query
    };
  });
  eq(publics.map(x=>x.arity),[20,21,47],"Full88 arities");
  const peer=JSON.parse(f.peer_report.raw),peerRepro=JSON.parse(f.peer_repro.raw),author=JSON.parse(f.author_report.raw);
  eq(peer.status,"PASS_SOURCE_ONLY_EXACT_DEPENDENCY_TRANSPORT","Root peer PASS");
  eq(peer.source,f.author_source.pin,"Root peer exact source");eq(peer.audit,f.author_audit.pin,"Root peer exact audit");
  eq(peer.checks,451,"Root peer checks");eq(peer.findings,11,"Root peer findings");
  eq(peerRepro.source,peer.source,"Root repro source");eq(peerRepro.audit,peer.audit,"Root repro audit");
  const independent={
    reviewer:370,status:peer.status,report:f.peer_report.pin,reproduction:f.peer_repro.pin,
    checker:I.peer_support.checker,input:I.peer_support.input,checks:peer.checks,findings:peer.findings,
    successful_invocations:peerRepro.independent_execution.successful_invocations,
    failed_invocations:peerRepro.independent_execution.failed_invocations,
    reviewer_only_history:peerRepro.independent_execution.history,
    report_and_reproduction_whole_read:true,new_invocations_by_preparer:0,
    scope:"Exact definition-expansion, whole inverses, copied proof, complete types and88 caller arguments. Source-only, no native."
  };
  const authorEvidence={
    owner:387,report:f.author_report.pin,reproduction:f.author_repro.pin,packet:f.author_packet.pin,
    execution:f.author_execution.pin,checks:author.check_count,findings:author.finding_count,
    preserved_unreplayed:true,source_corrections:0,audit_corrections:0,new_mathematical_suites:0
  };
  const archive={
    schema:"p196-future88-inactive-source-archive-v1",status:"EXACT_SOURCE_ONLY_CANDIDATE_NOT_SELECTED",
    candidate_files:[
      {path:t.source_path,role:"ONLY_NEW_TARGET_SOURCE",pin:f.author_source.pin,raw:source},
      {path:t.audit_path,role:"COMPLETE_FULL20_21_47_IMPORTED_AUDIT",pin:f.author_audit.pin,raw:audit}
    ],
    context_source_references:[
      {path:"context-sources/P196/Foundations/LychrelDigitSums.lean",role:"ACCEPTED_COPY_REFERENCE_ONLY",pin:f.foundationSource.pin,raw:f.foundationSource.raw},
      ...contextSpecs.map(([sk,,module])=>({path:"context-sources/"+module.replace(/\./g,"/")+".lean",role:"ACCEPTED_COPY_REFERENCE_ONLY",pin:f[sk].pin,raw:f[sk].raw}))
    ],
    historical_sources_outside_candidate_work_tree:[
      {path:"history/original/MatchedEightFutureObstruction.lean",pin:f.oldSource.pin,raw:f.oldSource.raw},
      {path:"history/original/ImportedAudit.lean",pin:f.oldAudit.pin,raw:f.oldAudit.raw}
    ],
    frozen_candidate_history:{metadata:f.author_metadata.pin,endpoints:f.author_endpoints.pin,edit_ledger:f.author_ledger.pin,inverse:f.author_inverse.pin,reproduction:f.author_repro.pin,unchanged:true},
    historical_carrier_note:notice.historical_carrier_note,
    binary_bodies_acquired:false,compiled_objects:null,native:null,activation:null
  };
  const endpoints={
    schema:"p196-future88-complete-imported-caller-metadata-v1",module:t.module,
    source:f.author_source.pin,audit:f.author_audit.pin,public_count:3,
    full_arities:[20,21,47],full_arguments:88,publics,
    source_side_axiom_queries:(source.match(/^#print axioms /gm)||[]).length,
    imported_axiom_queries:publics.map(p=>p.axiom_query),
    candidate_status:"SOURCE_ONLY_NOT_SELECTED",independent
  };
  const imports={
    schema:"p196-future88-exact-proposed-import-context-v1",
    nodes:[{module:t.module,role:"SOURCE_ONLY_NEW_CANDIDATE",source:f.author_source.pin},
      ...contexts.map(x=>({module:x.module,role:"ACCEPTED_CONTEXT_COPY_ONLY",source:x.source,admission:x.admission})),
      {module:foundation.module,role:"ACCEPTED_FOUNDATION_COPY_ONLY",source:foundation.source,copy_authority:foundation.copy_authority}],
    project_edges:[...t.imports.map(to=>({from:t.module,to})),...contexts.map(x=>({from:x.module,to:foundation.module}))],
    project_module_count:4,project_edge_count:4,standard_imports:T.runtime_identity.standard_imports,
    accepted_context:[foundation,...contexts],runtime_identity:T.runtime_identity,
    excluded_context:["P196.Direct196Nongrowth.SevenFourTwelveObstruction","Double","Scalar","all other rays","all giant actual24 adapters","unrelated original13 extraction433"],
    dependency_policy:"Only target compilation is proposed. The three accepted context modules must be authenticated and copied by original owner365; no dependency proof execution.",
    current_installed_copy_receipts:null,current_runtime_receipt:null,historical_carrier_note:notice.historical_carrier_note
  };
  const encode=x=>JSON.stringify(x,null,2)+"\n",archiveRaw=encode(archive),endpointsRaw=encode(endpoints),importsRaw=encode(imports);
  const baseStage={object:null,execution:null,claim:null,run:null,cost:null,activation:null};
  const stages=[
    {...baseStage,ordinal:1,id:"01-candidate-compile",kind:"PROPOSED_SAME_SCOPE_REPAIR_SOURCE_COMPILE",module:t.module,input_source:f.author_source.pin,source_path:t.source_path,result_object:null},
    {...baseStage,ordinal:2,id:"02-candidate-replay",kind:"PROPOSED_SAME_RESULTING_OBJECT_KERNEL_REPLAY",module:t.module,input_object_from_stage:1},
    {...baseStage,ordinal:3,id:"03-complete-imported-audit",kind:"PROPOSED_COMPLETE_IMPORTED_TYPE_AND_AXIOM_AUDIT",module:t.module,input_audit:f.author_audit.pin,audit_path:t.audit_path,full_arities:[20,21,47],full_arguments:88,axiom_queries:publics.map(p=>p.axiom_query),source_object_from_stage:1}
  ];
  const nativeBindings=Object.fromEntries(["activation","execution","task","claim","run","job","attempt","control","selected_cpu","current_source_paths","current_audit_paths","installed_context_copy_receipts","installed_runtime_receipt","target_objects","original_results","current_costs","remaining_budgets"].map(k=>[k,null]));
  const handoff={
    schema:"p196-future88-inactive-same-scope-native-repair-handoff-v1",
    status:"INACTIVE_SOURCE_ONLY_REPAIR_READY_FOR_EXISTING_OWNER365_RECONCILIATION",
    repository:I.repository,preparer:I.preparer,requested_by:I.requested_by,proposed_owner:I.proposed_owner,
    candidate_selected:false,activation:null,
    modules:[{id:t.id,module:t.module,source:f.author_source.pin,audit:f.author_audit.pin,
      source_file:t.source_path,audit_file:t.audit_path,path_status:t.path_status,
      imports:t.imports,full_publics:publics,axiom_queries:publics.map(x=>x.axiom_query)}],
    source_archive:U.pin(archiveRaw),endpoint_metadata:U.pin(endpointsRaw),import_metadata:U.pin(importsRaw),
    scope:{target_modules:1,public_endpoints:3,full_arities:[20,21,47],explicit_arguments:88,proposed_stages:stages,
      proposed_stage_count:3,stage_policy:"No stage is selected or authorized here. Only existing owner365 may bind same-scope repair execution after reconciliation.",
      source_side_axiom_queries:endpoints.source_side_axiom_queries,complete_imported_axiom_queries:3,
      excluded:["accepted dependency recompilation/replay/audit","D12/Double/Scalar object joins","unrelated extraction433","all actual24 adapters","old scalar/author/peer suite replay"]},
    independent,author:authorEvidence,accepted_context:[foundation,...contexts],
    runtime_identity:T.runtime_identity,source_owner_commit:null,source_owner_notice:f.rootNotice.pin,
    native_bindings:nativeBindings,
    existing_queue:{
      status:"MANDATORY_OLD_FUTURE88_SCOPE_RECONCILIATION_UNBOUND",
      owner:365,old_source:f.oldSource.pin,old_audit:f.oldAudit.pin,
      same_public_names:publics.map(x=>x.qualified_name),same_full_arities:[20,21,47],
      existing_queue_entry:null,existing_attempts:null,charged_active_seconds:null,charged_cleanup_seconds:null,
      remaining_active_seconds:null,remaining_cleanup_seconds:null,
      required_before_candidate_selection:[
        "Locate and reconcile original b5d927/e37 queue, attempts, failures, objects, debits and remaining budgets for these same three theorems.",
        "Record whether the original candidate was ever selected or attempted; do not infer zero attempts or zero charges from unavailable records.",
        "Preserve every historical charge and original remaining budget. Do not create a fresh quota or duplicate task.",
        "Authenticate exact accepted Root54/Current32/Foundation source-object copies and the existing runtime identity.",
        "Use only original owner365 current authority to select or decline this repaired candidate."
      ],
      reconciliation_receipt:null,candidate_selection_receipt:null,
      original_history_selection_unchanged:true,new_budget:null
    },
    accounting:{
      this_preparation_native_calls:0,this_preparation_host_calls:0,this_preparation_compiler_calls:0,
      old_mathematical_suite_replays:0,old_author_builder_replays:0,old_peer_replays:0,
      accepted_dependency_replays:0,new_quota:null,new_execution_identity:null,
      historical_debits:"UNBOUND_NOT_ZERO; owner365 must preserve actual history and remaining scope."
    },
    preserved_history:{
      original_source:f.oldSource.pin,original_audit:f.oldAudit.pin,
      frozen_candidate_reproduction:f.author_repro.pin,edit_ledger:f.author_ledger.pin,
      exact_whole_inverse:f.author_inverse.pin,source_author_execution:f.author_execution.pin,
      source_author_report:f.author_report.pin,root_peer_reproduction:f.peer_repro.pin,
      bounded_context_search:f.author_contextSearch.pin,later_carrier_note:notice.historical_carrier_note,
      all_source_and_audit_bytes_unchanged_by_preparation:true
    },
    authority_files:{
      root54_admission:f.root54Admission.pin,current32_admission:f.current32Admission.pin,
      foundation_copy_authority:f.foundationCopyAuthority.pin,runtime_descriptor:f.runtimeDescriptor.pin
    },
    previous_inactive_template:{
      handoff:f.template35_handoff.pin,reproduction:f.template35_repro.pin,
      reused_scope:"Format, Foundation copy authority and exact runtime identity only. No pending ray context, execution identity, stage selection, budget or costs transferred."
    },
    delivery:{relay_owner:370,execution_owner:365,preparer_serotine_session:"UNAVAILABLE_NOT_REJOINED",new_session:null,message_posted_by_preparer:false},
    whole_P196:"UNDECIDED",actual196_occurrence:false,new_public_results:0,
    qualification:"This executable packaging preparation preserves the independently reviewed source-only repair. It is not a native admission, queue selection, object join, retry authorization or cost reset."
  };
  return {archive:archiveRaw,endpoints:endpointsRaw,imports:importsRaw,handoff:encode(handoff)};
}
