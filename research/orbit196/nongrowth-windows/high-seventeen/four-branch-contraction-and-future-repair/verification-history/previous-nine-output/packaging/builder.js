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


function buildNative35(I){
 const P=id=>I.files[id].pin, R=id=>I.files[id].raw;
 const T=JSON.parse(R("template50"));
 const module={...I.target,source:{...P("source"),raw:R("source")},audit:{...P("audit"),raw:R("audit")}};
 const selectedPending=[["shift13","shiftSource","shiftAudit"],["strong28","strongSource","strongAudit"]];
 const pending=selectedPending.map(([id,s,a])=>{
   const old=T.modules.find(x=>x.source.git_blob===P(s).git_blob);
   if(!old)throw Error("Missing exact pending dependency "+id);
   return {id,module:old.module,status:"NATIVE_PENDING_NOT_ADMITTED",source:P(s),audit:P(a),
     source_reference_file:s,audit_reference_file:a,
     selected_public_arities:old.full_publics.map(x=>x.argument_count),
     prerequisite_handoff:P("template50"),prerequisite_reproduction:P("template50Repro"),
     independent_source_review:T.independent.find(x=>x.module===old.module),
     admission:null,actual_execution_receipt:null,object:null,object_receipt:null,
     current_carrier:null,current_copy_receipt:null,current_object_path:null,
     policy:"Owner365 must obtain and validate the exact actual50 receipt and object before this module can be selected. This package neither admits nor recompiles this dependency and does not manufacture an object."};
 });
 const accepted=T.context.map(x=>JSON.parse(JSON.stringify(x)));
 const targetFiles=[
   {path:module.source_path,role:"PROPOSED_TARGET_SOURCE",pin:P("source"),raw:R("source")},
   {path:module.audit_path,role:"COMPLETE_TARGET_IMPORTED_AUDIT",pin:P("audit"),raw:R("audit")}
 ];
 const archive={
   schema:"p196-previous-nine-output-native35-source-archive-v1",
   status:"INACTIVE_BLOCKED_ON_EXACT_PENDING13_28_NATIVE_RECEIPTS",
   format:"Exact UTF8 target source/audit plus clearly separated source-only context references; no binary object bodies.",
   files:targetFiles,
   pending_context_source_references:pending.map(p=>({module:p.module,status:p.status,source:{pin:p.source,raw:R(p.source_reference_file)},audit:{pin:p.audit,raw:R(p.audit_reference_file)},object:null,admission:null})),
   accepted_context_source_references:accepted.map(p=>({module:p.module,role:"ACCEPTED_CONTEXT_SOURCE_REFERENCE_COPY_ONLY",pin:p.source,raw:R(p.source_reference_file),accepted_object:p.accepted_object})),
   binary_objects_embedded:false,native:0
 };
 const endpoints={
   schema:"p196-previous-nine-output-native35-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",
   module_count:1,public_count:2,full_arities:[18,17],full_argument_total:35,
   modules:[{module:module.module,source:P("source"),audit:P("audit"),full_publics:module.full_publics,axiom_queries:module.axiom_queries}]
 };
 const archiveRaw=JSON.stringify(archive,null,2)+"\n", endpointsRaw=JSON.stringify(endpoints,null,2)+"\n";
 const stages=[
   {ordinal:1,id:"01-compile",module:module.module,kind:"FRESH_SOURCE_COMPILE",input_source:P("source").git_blob,source_path:module.source_path,result_object:null,execution:null},
   {ordinal:2,id:"02-replay",module:module.module,kind:"SAME_NEW_OBJECT_KERNEL_REPLAY",input_object_from_stage:1,object:null,execution:null},
   {ordinal:3,id:"03-audit",module:module.module,kind:"COMPLETE_IMPORTED_TYPE_AND_AXIOM_AUDIT",input_audit:P("audit").git_blob,audit_path:module.audit_path,full_arguments:[18,17],source_object_from_stage:1,execution:null}
 ];
 const handoff={
   schema:"p196-inactive-previous-nine-output-native35-handoff-v1",
   status:"INACTIVE_SOURCE_PACKAGING_COMPLETE_DEPENDENCY_NATIVE_RECEIPTS_PENDING",
   repository:"taco-jpg/p196-algorithm",preparer:387,requested_by:370,proposed_owner:365,
   modules:[module],source_archive:U.pin(archiveRaw),endpoint_metadata:U.pin(endpointsRaw),
   scope:{new_modules:1,public_endpoints:2,full_arguments:[18,17],explicit_arguments:35,maximum_fresh_stages:3,
     stage_policy:"Only the existing owner may authorize one fresh source compile, same resulting object kernel replay, and complete imported audit after validating exact pending13/28 native receipts and objects. This handoff does not activate, queue, rerun, or authorize any stage.",
     proposed_stages:stages,
     excluded:["GrowingMatchedOneEleven/full9","SevenFourForwardContinuation/Support240","all giant actual24 adapters","subsumed Root45","all pending-dependency recompiles","all accepted-context proof reruns"],
     source_side_axiom_queries:2,complete_imported_axiom_queries:2},
   independent:{reviewer:370,checks:242,findings:12,report:P("peerReport"),reproduction:P("peerRepro"),execution:P("peerExecution"),status:"INDEPENDENT_PASS_SOURCE_ONLY_UNCOMPILED",peer_replayed_here:false},
   author:{checks:278,findings:16,report:P("authorReport"),reproduction:P("authorRepro"),build_receipt:P("authorBuildReceipt"),execution:P("authorExecution"),author_replayed_here:false},
   pending_context:pending,accepted_transitive_context:accepted,
   import_policy:{direct_imports:module.imports,accepted_context_copy_only:true,pending13_28_objects_required:true,pending_dependency_native_receipts_bound:false,new_target_only:module.module,project_module_closure_count:6,selected_native_stages:3},
   runtime_identity:T.runtime_identity,source_owner_commit:I.source_owner_commit,
   source_owner_notice:"Root370/owner365 must bind the current source checkpoint and existing execution authority. Exact source/audit bytes are frozen; no earlier checkpoint or execution is retargeted.",
   native_bindings:JSON.parse(JSON.stringify(T.native_bindings)),
   existing_queue:{status:"UNBOUND_REQUIRES_EXISTING_OWNER365_REGISTRY_RECONCILIATION",
     coordination_notice:I.coordination_notice,
     prerequisite_handoff:P("template50"),
     prerequisite_status:"INACTIVE50_SELECTED_SOURCES_ONLY_NATIVE_ADMISSION_NOT_HELD",
     owner_must_first:["Bind actual50 native receipts and exact selected13/28 objects.","Reconcile exact source/audit identities with queued, active and completed owner365 scopes.","Preserve every original failure, debit, cleanup cost and remaining budget."],
     collision_policy:"No duplicate activation, retry authority, ledger reset or additional budget is granted."},
   accounting:{preparer_native:0,accepted_dependency_native:0,pending_dependency_native:0,new_execution_authority:false,new_execution_identity:false,old_mathematical_suites_replayed:0,author_builders_replayed:0,
     prior_attempts_and_costs:"UNBOUND: preserve every existing365 queue record, failed attempt, debit and actual remaining scope. No cost or quota reset is granted."},
   previous_inactive_template:{handoff:P("template50"),reproduction:P("template50Repro"),scope:"Exact packaging format, runtime and accepted copy authority only. The inactive50 stages, execution identities and costs are not copied into a new execution."},
   preserved_history:{author_invocation_failure:P("authorInvocationFailure"),author_packaging_history:P("authorPackageHistory"),root_peer_failure:P("peerFailure"),root_peer_correction:P("peerHistory"),
     source_edits:0,audit_edits:0,
     custody_qualification:"The original Root peer manifest retains historical CREATE_CONFIRMED_GET_PENDING labels. Required held source/audit/report/reproduction/history files have fresh exact whole readbacks in this package; no old manifest is rewritten and no unperformed original checker/input GET is claimed."},
   authority_files:T.authority_files,delivery:{route:"Root370 relay to existing owner365",preparer_session:"LOST_NOT_REJOINED",new_session_created:false,current_execution_selected:false},
   whole_P196:"UNDECIDED",actual196_occurrence:false
 };
 return {archive:archiveRaw,endpoints:endpointsRaw,handoff:JSON.stringify(handoff,null,2)+"\n"};
}
