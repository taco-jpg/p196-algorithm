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

function checkNativeSourceHandoff(h) {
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


 const P=(b,s,g)=>({bytes:b,sha256:s,git_blob:g});
 const expected=[
  {module:"P196.Direct196Nongrowth.GroupThreeModNinetyNineFiniteCenterWitness",source:P(42199,"ff205d59871a4912f5a099de37cb1b6bf4593e179b7321841a1a513a64b6b124","bf3b7bb391e4293f2223af0a4dc50c61a03200dc"),audit:P(12424,"f1f67fb04e47f422f243ff7eb7418a411a785439816343f54ca5e76278b047f9","ce91777cc94a97b610642a9ecb5f08d402cfeaa4"),arities:[0,0,0],author:172,peer:586},
  {module:"P196.Direct196Nongrowth.Actual196ModularPhase",source:P(6762,"dd8763aebeb5dd2f2f814c1b14309660b642794e4b820db7ed7d41e27f9e52b5","de1bae29c81fced45bc1463b696117d272c589f4"),audit:P(4066,"add562187c098949531d981a3399422cc3ab1bf545d3b06cb8e40c2259558e60","4b94dfdbb2a7f312f852623a80df4806fe3d42ac"),arities:[1,2,5,3,0],author:181,peer:282}
 ];
 const foundation=P(218799,"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","8a865176625283648a8a20dd2411ed77670eb0a2");
 equal("source-only inactive status",h.status,"SOURCE_HANDOFF_ONLY_RUNTIME_AND_FOUNDATION_OBJECT_UNBOUND");
 equal("sole intended owner",h.intended_native_owner,"Native179");
 equal("activation remains unauthorized",h.authorization.activation_authorized,false);
 equal("dispatch remains unauthorized",h.authorization.dispatch_authorized,false);
 equal("ref mutation remains unauthorized",h.authorization.ref_mutation_authorized,false);
 equal("owner control still required",h.authorization.owner_bound_control_required,true);
 equal("two modules",h.modules.length,2);
 equal("eight complete endpoints",h.scope.full_endpoints,8);
 equal("eleven explicit inputs",h.scope.explicit_argument_total,11);
 equal("exact endpoint arities",json(h.scope.arities_by_module),json([[0,0,0],[1,2,5,3,0]]));
 equal("six stages maximum",h.scope.maximum_compile_replay_audit_stages,6);
 equal("one copied semantic old Foundation",h.scope.semantic_old_modules,1);
 equal("zero old native stages",h.scope.old_native_stages,0);
 equal("three semantic modules total",h.scope.semantic_module_closure,3);
 for(const field of ["old31_restoration","graph_or_candidate_replay","source_producer_execution","author_or_peer_reexecution_required_for_native"])equal("no scope extension "+field,h.scope[field],false);
 equal("exact Foundation source",json(h.foundation.source),json(foundation));
 equal("Foundation object unbound",h.foundation.object_binding,"UNBOUND_PENDING_NATIVE179");
 for(const f of ["object","original_provider","copy_receipt","admission"])equal("Foundation "+f+" absent",h.foundation[f],null);
 equal("runtime unbound",h.runtime.binding,"UNBOUND_PENDING_NATIVE179");
 equal("requested compiler version",h.runtime.requested_lean_version,"4.19.0");
 for(const f of ["compiler","official_checker","stdlib","owner_control","environment"])equal("runtime "+f+" absent",h.runtime[f],null);
 const allEndpoints=[];
 for(let i=0;i<2;i++){
  const m=h.modules[i],e=expected[i];
  equal("ordered module "+i,m.module,e.module);
  equal(m.id+" source raw complete identity",json(U.pin(m.source.raw)),json(e.source));
  equal(m.id+" source declared pin",json(m.source.pin),json(e.source));
  equal(m.id+" audit raw complete identity",json(U.pin(m.imported_audit.raw)),json(e.audit));
  equal(m.id+" audit declared pin",json(m.imported_audit.pin),json(e.audit));
  equal(m.id+" import-compatible path",m.source.path,m.module.replace(/\./g,"/")+".lean");
  equal(m.id+" separate audit path",m.imported_audit.path,"audits/"+m.id+"/ImportedAudit.lean");
  const imports=[...m.source.raw.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
  equal(m.id+" Foundation-only imports",json(imports),json(["P196.Foundations.LychrelDigitSums"]));
  equal(m.id+" semantic dependencies exact",json(m.semantic_dependencies),json(imports));
  equal(m.id+" audit imports target only",json([...m.imported_audit.raw.matchAll(/^import (.+)$/gm)].map(x=>x[1])),json([m.module]));
  equal(m.id+" full endpoints preserved",m.full_endpoint_count,e.arities.length);
  equal(m.id+" exact arities",json(m.endpoints.map(x=>x.explicit_arguments)),json(e.arities));
  equal(m.id+" public argument total",m.explicit_argument_total,e.arities.reduce((a,b)=>a+b,0));
  equal(m.id+" native not executed",m.native_status,"NOT_EXECUTED");
  equal(m.id+" fresh object not invented",m.fresh_object_pin,null);
  equal(m.id+" author check binding",m.source_authority.author.checks,e.author);
  equal(m.id+" independent peer check binding",m.source_authority.independent_peer.checks,e.peer);
  const cleaned=m.source.raw.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check(m.id+" ordinary checking source",!/\b(?:native_decide|sorry|admit|unsafe)\b|^\s*axiom\b/m.test(cleaned));
  equal(m.id+" public theorem inventory",json([...cleaned.matchAll(/^theorem (\w+)/gm)].map(x=>m.module+"."+x[1])),json(m.endpoints.map(x=>x.name)));
  for(const ep of m.endpoints){
   const name=ep.name.split(".").pop(),start=m.source.raw.indexOf("theorem "+name),end=m.source.raw.indexOf(" := by",start);
   check(ep.name+" complete proof delimiter",start>=0&&end>start);
   equal(ep.name+" complete public statement",m.source.raw.slice(start,end).trimEnd(),ep.complete_public_header);
   equal(ep.name+" argument count",binders(ep.complete_public_header,name).length,ep.explicit_arguments);
   contains(ep.name+" full axiom query",m.imported_audit.raw,"#print axioms "+ep.name);
   if(ep.literal_imported_example)contains(ep.name+" whole imported example",m.imported_audit.raw,ep.literal_imported_example);
   else {
    const exact="example"+norm(ep.literal_imported_type)+":=byexact"+ep.name+(ep.arguments||[]).join("");
    check(ep.name+" complete imported type and application",norm(m.imported_audit.raw).includes(exact));
   }
   allEndpoints.push({module:m.module,name:ep.name,explicit_arguments:ep.explicit_arguments,complete_public_header:ep.complete_public_header});
  }
 }
 equal("complete raw Lean payload bytes",h.modules.reduce((n,m)=>n+m.source.pin.bytes+m.imported_audit.pin.bytes,0),65451);
 equal("complete endpoint table total",allEndpoints.length,8);
 equal("complete endpoint table arity sum",allEndpoints.reduce((n,x)=>n+x.explicit_arguments,0),11);
 equal("actual plan stage count",h.stage_plan.length,6);
 for(let i=0;i<2;i++){
  const m=h.modules[i],st=h.stage_plan.slice(3*i,3*i+3);
  equal(m.id+" exact stage kinds",json(st.map(x=>x.operation)),json(["strict_source_compile_once","official_same_object_kernel_replay","complete_imported_type_and_axiom_audit"]));
  equal(m.id+" serial stage ordinals",json(st.map(x=>x.ordinal)),json([3*i+1,3*i+2,3*i+3]));
  check(m.id+" all stage modules exact",st.every(x=>x.module===m.module));
  equal(m.id+" compile exact input",json(st[0].input_source),json(m.source.pin));
  equal(m.id+" replay follows same compile",st[1].required_predecessor_stage,st[0].ordinal);
  equal(m.id+" audit follows exact compile/replay",json(st[2].required_predecessor_stages),json([st[0].ordinal,st[1].ordinal]));
  equal(m.id+" audit exact input",json(st[2].audit),json(m.imported_audit.pin));
  equal(m.id+" same object required",st[2].same_object_required,true);
  equal(m.id+" audit full endpoint inventory",json(st[2].expected_endpoints),json(m.endpoints.map(x=>({name:x.name,explicit_arguments:x.explicit_arguments}))));
  for(const stage of st){
   equal(m.id+" command absent stage"+stage.ordinal,stage.command,null);
   equal(m.id+" owner command binding pending stage"+stage.ordinal,stage.command_binding,"UNBOUND_OWNER_CONTROL_REQUIRED");
  }
  equal(m.id+" compile actual object absent",st[0].actual_fresh_object_pin,null);
  equal(m.id+" replay actual object absent",st[1].actual_object_pin,null);
 }
 const authorities={};
 for(const [name,a] of Object.entries(h.authority_reproductions)){
  equal(name+" whole raw reproduction identity",json(U.pin(a.raw)),json(a.pin));authorities[name]=JSON.parse(a.raw);
 }
 equal("four preserved author/peer reproductions",Object.keys(authorities).length,4);
 for(const [i,an,pn] of [[0,"finite_author","finite_peer"],[1,"phase_author","phase_peer"]]){
  equal(an+" reference exact",json(h.modules[i].source_authority.author.reproduction),json(h.authority_reproductions[an].pin));
  equal(pn+" reference exact",json(h.modules[i].source_authority.independent_peer.reproduction),json(h.authority_reproductions[pn].pin));
 }
 equal("finite author source",json(authorities.finite_author.outputs["GroupThreeModNinetyNineFiniteCenterWitness.lean"]),json(expected[0].source));
 equal("finite author audit",json(authorities.finite_author.outputs["ImportedAudit.lean"]),json(expected[0].audit));
 equal("finite author report",json(authorities.finite_author.outputs["AUTHOR_REVIEW.json"]),json(h.modules[0].source_authority.author.report));
 equal("finite peer source",json(authorities.finite_peer.source),json(expected[0].source));
 equal("finite peer audit",json(authorities.finite_peer.audit),json(expected[0].audit));
 equal("finite peer report",json(authorities.finite_peer.files["REPORT.json"]),json(h.modules[0].source_authority.independent_peer.report));
 equal("phase author source",json(authorities.phase_author.artifacts.find(x=>x.name==="Actual196ModularPhase.lean.txt").pin),json(expected[1].source));
 equal("phase author audit",json(authorities.phase_author.artifacts.find(x=>x.name==="ImportedAudit.lean.txt").pin),json(expected[1].audit));
 equal("phase author report",json(authorities.phase_author.artifacts.find(x=>x.name==="AUTHOR_REPORT.json").pin),json(h.modules[1].source_authority.author.report));
 equal("phase peer source",json(authorities.phase_peer.candidate_source),json(expected[1].source));
 equal("phase peer audit",json(authorities.phase_peer.candidate_audit),json(expected[1].audit));
 equal("phase peer report",json(authorities.phase_peer.expected_report),json(h.modules[1].source_authority.independent_peer.report));
 equal("finite source packet exact authority",h.modules[0].source_authority.packet.git_blob,"7dab163de2a539bdb98dec0f63c8779a5e324184");
 equal("phase source packet exact authority",h.modules[1].source_authority.packet.git_blob,"65d38fcf67cc2a0e83c2df87b7780f26ee3e6e17");
 check("original evidence preservation",h.evidence_requirements.preserve_complete_original_sources_and_audits===true);
 contains("copy-only Foundation requirement",h.foundation.requirement,"without native proof rerun");
 contains("no automatic retries",h.evidence_requirements.failure_policy,"No automatic retry");
 contains("separate actual admission",h.evidence_requirements.final_admission,"Separate Native179/Root record");
 findings.push(
  {id:"scope",finding:"The handoff contains exactly two independent new Foundation-only modules, eight full endpoints, eleven explicit arguments and six compile/replay/audit stages maximum."},
  {id:"raw_files",finding:"All four Lean files are complete, byte-exact copies of the reviewed sources/audits, totaling65451 bytes. All eight complete public statements are retained."},
  {id:"authority",finding:"Both genuine author and independent peer reproduction records bind the same unchanged sources/audits. Historical source-packet pending labels remain unmodified."},
  {id:"foundation",finding:"Foundation source8a865176 is exact. Its current accepted object, provider, admission and copy receipt are explicitly UNBOUND; a matching module name does not supply these identities."},
  {id:"runtime",finding:"Lean4.19.0 is the requested version. Exact compiler, official checker, stdlib, environment and controller identities remain UNBOUND for Native179."},
  {id:"serial_stages",finding:"Each module receives one strict compile, official replay of that same actual object and the complete separate imported audit. No retry or old provider reproof is part of the handoff."},
  {id:"source_only",finding:"This is an inactive source handoff with no commands, activation, dispatch or ref authority. Actual object hashes and original receipts can only be supplied after owner-bound execution."},
  {id:"math_scope",finding:"Finite realization and actual196 modular necessities remain separate endpoints. Neither the finite witness nor residue compatibility asserts reachability."},
  {id:"reuse",finding:"The handoff checker validates source identity, full contracts, stage scope and binding honesty only. It reruns no author/source proof suite, graph, candidate search or numeric history."}
 );
 return {report:json({schema:"p196-mod99-native-source-handoff-check-v1",status:"PASS_INACTIVE_SOURCE_HANDOFF",handoff:U.pin(JSON.stringify(h,null,2)+"\n"),checks_passed:checks.length,findings_count:findings.length,checks,findings,full_endpoint_table:allEndpoints,unbound:["current accepted Foundation object/provider/admission/copy receipt","compiler/checker/stdlib/environment/controller","actual activation and output object identities"],operations:{native:0,host:0,ref:0,activation:0,dispatch:0,source_producer:0,graph_search:0,author_replay:0,peer_math_replay:0}})};
}
