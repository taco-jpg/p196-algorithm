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

  const checks=[], findings=[];
  const json=x=>JSON.stringify(x,null,2)+"\n";
  const norm=x=>x.replace(/\s+/g,"");
  function check(name,pass,evidence=null){if(!pass)throw Error(name);checks.push({name,pass:true,evidence});}
  function equal(name,a,b){check(name,a===b,{actual:typeof a==="string"&&a.length>350?U.pin(a):a,expected:typeof b==="string"&&b.length>350?U.pin(b):b});}
  function same(name,a,b){equal(name,norm(a),norm(b));}
  function contains(name,s,t){check(name,s.includes(t),t.length<300?t:U.pin(t));}
  function one(s,a,b,name){check(name+" occurrence",s.split(a).length===2,U.pin(a));return s.replace(a,b);}
  function mul(a,b){return a.reduce((s,v,k)=>s+v*b[k],0);}
  function words(s){const out=[];let start=-1,st=[];const C={")":"(","]":"[","}":"{"};for(let p=0;p<=s.length;p++){let c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Argument delimiter");if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;}}if(st.length)throw Error("Argument unclosed");return out;}
  function ex(s){s=X.strip(s);if(!s.startsWith("∃ "))throw Error("Expected existential");let st=[],C={")":"(","]":"[","}":"{"};for(let p=2;p<s.length;p++){const c=s[p];if(!st.length&&c===",")return {binders:s.slice(2,p).trim(),body:s.slice(p+1).trim()};if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Existential delimiter");}throw Error("Existential end");}
  function chain(s){const out=[];for(;;){const term=X.strip(s);if(/^(?:∀|∃)\s/.test(term)){out.push(term);return out;}let p;try{p=X.split(term,"∧");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(term);return out;}let arrow=null;try{arrow=X.split(term,"→");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;}if(arrow&&arrow[0].length<p[0].length){out.push(term);return out;}out.push(X.strip(p[0]));s=p[1];}}
  function theoremBlock(src,name){const re=new RegExp("^(?:private )?theorem "+name+"\\b","m"),m=re.exec(src);if(!m)throw Error("Theorem "+name);const tail=src.slice(m.index),next=/\n(?:private theorem|theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
  function binders(header,name){const sig=header.slice(header.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const start=p,st=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Binder");}while(st.length&&p<sig.length);const inner=sig.slice(start+1,p-1),ix=inner.indexOf(":");for(const n of inner.slice(0,ix).trim().split(/\s+/))out.push({name:n,type:inner.slice(ix+1).trim()});}return out;}



const B=input.bodies;
const fixed={leafSource:"17ffb87940bc18a94b701ea7510a773697ebfcb3",leafAudit:"b4ee9880701e2aff1b80f0fa559a06c0ad572f80",extensionSource:"7c91cfbd91388dde28679914622f9a5b4261129a",extensionAudit:"a6abfa7ca50892034af5992103c702711c47873a",authorReproduction:"c3b95317a553bf3390bec233006b8853ffebb538",peerReport:"c478fdbb4d32cde7b8852cf3529b254c17305400",peerReproduction:"33e254f77d296b3e89aaad42e1bc0024d7cc69ff"};
for(const [k,id]of Object.entries(fixed)){equal("genuine whole body "+k,U.pin(B[k]).git_blob,id);equal("full body pin "+k,json(U.pin(B[k])),json(input.pins[k]));}
const peer=JSON.parse(B.peerReport),repro=JSON.parse(B.peerReproduction),author=JSON.parse(B.authorReproduction);
equal("peer source verdict",peer.status,"PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING");
equal("peer686",peer.checks_passed,686);equal("peer24 findings",peer.findings_count,24);
equal("peer reproduction binds whole report",repro.report.git_blob,fixed.peerReport);
equal("original author record exact",repro.original,fixed.authorReproduction);
equal("required compiler",input.required_compiler_version,"4.19.0");
const definitions=[
 {key:"leaf",module:"P196.Direct196Nongrowth.GroupThreeUpperNineLocalCycle",short:"GroupThreeUpperNineLocalCycle",sourceKey:"leafSource",auditKey:"leafAudit",sourcePath:"P196/Direct196Nongrowth/GroupThreeUpperNineLocalCycle.lean",auditPath:"audits/GroupThreeUpperNineLocalCycle.lean",imports:["Std"],endpoints:["cycle_valid","periodic_step","seed_path_valid","seed_has_infinite_local_run","arbitrarily_long_seeded_run"],arities:[0,1,0,0,1]},
 {key:"extension",module:"P196.Direct196Nongrowth.GroupThreeFullNineLocalCycle",short:"GroupThreeFullNineLocalCycle",sourceKey:"extensionSource",auditKey:"extensionAudit",sourcePath:"P196/Direct196Nongrowth/GroupThreeFullNineLocalCycle.lean",auditPath:"audits/GroupThreeFullNineLocalCycle.lean",imports:["P196.Direct196Nongrowth.GroupThreeUpperNineLocalCycle"],endpoints:["full_lift_step","full_seed6_to_seed7","full_seed7_has_infinite_local_run","full_seed6_has_infinite_local_run"],arities:[4,0,0,0]}
];
const table=[],modules=[],rawFiles={};let peerIndex=0;
for(const d of definitions){
 const src=B[d.sourceKey],aud=B[d.auditKey];
 rawFiles[d.sourcePath]=src;rawFiles[d.auditPath]=aud;
 const imports=[...src.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
 equal(d.short+" exact imports",json(imports),json(d.imports));
 equal(d.short+" namespace",(/^namespace (.+)$/m.exec(src)||[])[1],d.module);
 const pub=[...src.matchAll(/^theorem (\w+)\b/gm)].map(x=>x[1]);
 equal(d.short+" complete public theorem membership",json(pub),json(d.endpoints));
 const audited=[...aud.matchAll(/^#print axioms (\S+)\s*$/gm)].map(x=>x[1]);
 equal(d.short+" every endpoint axiom audit",json(audited),json(d.endpoints));
 equal(d.short+" audit only imports own current module",json([...aud.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1])),json([d.module]));
 const starts=[...aud.matchAll(/^example\b/gm)].map(x=>x.index);
 equal(d.short+" complete example count",starts.length,d.endpoints.length);
 const endTable=[];
 for(let i=0;i<d.endpoints.length;i++){
   const name=d.endpoints[i],sig=X.signature(src,name);
   const nextExample=i+1<starts.length?starts[i+1]:aud.indexOf("#print axioms",starts[i]);
   const example=aud.slice(starts[i],nextExample<0?aud.length:nextExample).trimEnd()+"\n";
   const asig=X.signature(example,"example",true),bs=binders(sig.header,name),a=binders(asig.header,"example");
   equal(name+" explicit argument count",bs.length,d.arities[i]);
   equal(name+" audit explicit arguments",a.length,d.arities[i]);
   same(name+" complete literal domain",sig.binders,asig.binders);
   same(name+" complete literal result",sig.result,asig.result);
   const p=peer.full_types[peerIndex++];
   equal(name+" exact peer endpoint",p.name,name);
   equal(name+" exact peer module",p.module,d.short);
   equal(name+" exact peer arity",p.arity,bs.length);
   same(name+" exact peer full domain",p.domain,sig.binders);
   same(name+" exact peer full result",p.result,sig.result);
   const call=example.slice(example.indexOf(":=")+2).trim();
   equal(name+" imported audit invocation",json(words(call)),json([name,...bs.map(x=>x.name)]));
   const e={module:d.module,fully_qualified_name:d.module+"."+name,name,arity:bs.length,complete_public_header:sig.header,complete_domain:sig.binders,complete_result:sig.result,complete_literal_example:example,axiom_query:"#print axioms "+name};
   table.push(e);endTable.push(e);
 }
 check(d.short+" no native_decide",!/\bnative_decide\b/.test(src+aud));
 check(d.short+" no custom axiom or unsafe proof escape",!/^\s*(?:axiom|unsafe|opaque)\b/m.test(src)&&!/\b(?:sorry|admit)\b/.test(src+aud));
 check(d.short+" no skipKernel or custom evaluator",!/(skipKernelTC|ofReduceBool|trustLevel|implemented_by|extern|compiler\.extract_closed)/.test(src+aud));
 check(d.short+" ordinary decide present",/\bdecide\b/.test(src));
 contains(d.short+" implicit variables disabled",src,"set_option autoImplicit false");
 contains(d.short+" async disabled",src,"set_option Elab.async false");
 contains(d.short+" finite/actual limitation retained",src,"SOURCE_ONLY_UNCOMPILED.");
 const psrc=peer.source_pins[d.key==="leaf"?"upper":"full"],paud=peer.source_pins[d.key==="leaf"?"upper_audit":"full_audit"];
 equal(d.short+" peer exact source pin",json(psrc),json(U.pin(src)));
 equal(d.short+" peer exact audit pin",json(paud),json(U.pin(aud)));
 modules.push({order:modules.length+1,module:d.module,source:{path:d.sourcePath,...U.pin(src)},audit:{path:d.auditPath,...U.pin(aud)},imports:d.imports,nonstandard_dependencies:d.key==="leaf"?[]:[definitions[0].module],full_endpoints:endTable,expected_object_status:"ABSENT_UNTIL_ORIGINAL_COMPILE",compile_once:true,official_replay_same_object:true,full_imported_type_and_axiom_audit:true});
}
equal("two new modules",modules.length,2);equal("nine complete public endpoints",table.length,9);
equal("six explicit theorem arguments total",table.reduce((s,e)=>s+e.arity,0),6);
equal("four raw native payload members",Object.keys(rawFiles).length,4);
check("no Foundation source restoration",Object.keys(rawFiles).every(p=>!p.includes("Foundation")));
equal("peer mathematical scope",peer.scope.finite_symmetric_realization,false);
equal("peer no actual196 occurrence",peer.scope.actual196_occurrence,false);
equal("peer no P196 cycle",peer.scope.p196_return_cycle,false);
const stages=modules.flatMap((m,i)=>[
 {order:3*i+1,module:m.module,stage:"compile",source:m.source.path,rule:"Compile this exact source once with the verified Lean4.19.0 runtime; record the actual generated object pin and full command."},
 {order:3*i+2,module:m.module,stage:"official_same_object_replay",rule:"Run native179's established official replay on that exact compiled object; compare its complete bytes before and after. No new source compilation."},
 {order:3*i+3,module:m.module,stage:"imported_full_type_axiom_audit",audit:m.audit.path,rule:"Run this exact full imported audit against the same object and current same-batch dependencies; record every endpoint and its actual axiom set."}
]);
equal("at most six native stages",stages.length,6);
findings.push("Only the four exact source/audit files form the native source payload.","The leaf imports Std alone; the extension imports only the leaf.","Nine complete endpoint types are present, with arities0/1/0/0/1 and4/0/0/0; the total explicit argument count is six.","Each imported audit preserves its complete public type and includes its own axiom query.","Peer686/24 is bound without rerunning its selected certificate, partial graph or old census.","The handoff requires Lean4.19.0 and ordinary kernel decide; no native_decide or proof trust escape is introduced.","There are no old project modules, Foundation objects or old31 providers to restore or rerun.","Native179 must bind its actual verified runtime, candidate identity and standard replay driver before execution; none is invented here.","Each new module requires at most compile, same-object replay and complete imported audit, for six total stages.","Both source comments retain the distinction between local infinite runs and finite symmetric/actual196 realization.","This manifest creates no activation, object, stage receipt or native acceptance claim.");
const handoff={schema:"p196-local-cycle-two-minimal-native-source-handoff-v1",status:"READY_SOURCE_ONLY_NATIVE_OWNER_BINDING_REQUIRED",sole_native_owner:"179",source_checkpoint:null,compiler:{required_version:"4.19.0",stdlib:"the same verified runtime Std",proof_evaluation:"ordinary kernel decide",native_decide_allowed:false,verified_runtime_receipt:null,qualification:"Runtime receipt and executable identity must be supplied by native179; this source handoff does not invent their pins."},scope:{new_project_modules:2,full_endpoints:9,total_explicit_arguments:6,max_native_stages:6,old_project_modules:0,old_native_stages:0,project_import_closure:2,Foundation_restoration:0,old31_restoration:0,stdlib_and_runtime_reused:true},modules,stage_order:stages,execution_requirements:{one_fresh_scoped_attempt:true,stop_on_failure:true,exact_source_and_audit_bytes:true,warningAsError:true,jobs:1,per_stage_memory_bytes:8589934592,per_stage_cpu_seconds:1200,per_stage_wall_seconds:1200,per_module_native_wall_budget_seconds:3600,max_total_native_wall_seconds:7200,cleanup_allowance:"Use the separately reviewed native179 carrier allowance; this is not a new controller.",allowed_axioms:["propext","Classical.choice","Quot.sound"],actual_axioms:null},required_original_evidence:["actual candidate/runtime/compiler identities","all exact staged source and audit pins","six-or-fewer full command/exit/timing receipts","complete stdout/stderr for every attempted stage","both generated objects with whole-byte pins","before/after same-object replay hashes","all nine full-type and actual axiom records","explicit absence/unattempted records after any failure"],peer_review:{...U.pin(B.peerReport),checks:686,findings:24,reproduction:U.pin(B.peerReproduction),author_history:U.pin(B.authorReproduction),reexecuted_here:false},claim_boundary:peer.scope,dispatch_authority:false,native_acceptance:null};
const report={schema:"p196-local-cycle-native-source-handoff-data-check-v1",status:"PASS_SOURCE_HANDOFF_ONLY",passed:checks.length,findings,checks,full_types:table,payload:Object.fromEntries(Object.entries(rawFiles).map(([p,s])=>[p,U.pin(s)])),qualification:"Source identity, dependency and full-type inventory only. Existing686/24 mathematics was reused. No host/native/provider-original/ref operation; no accepted object/runtime receipt is manufactured."};
return {files:{"NATIVE_SOURCE_HANDOFF.json":json(handoff),"FULL_ENDPOINTS.json":json(table),"HANDOFF_DATA_CHECK.json":json(report),"SOURCE_PAYLOAD.json":json({schema:"p196-four-file-local-cycle-native-source-payload-v1",files:Object.entries(rawFiles).map(([path,content])=>({path,content,...U.pin(content)}))})},report};
