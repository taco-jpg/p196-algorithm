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

function checkNineChainHandoff(h){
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


  const expected=[{"id":"first_six","module":"P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor","source":{"bytes":14133,"sha256":"ed8818c322888b4957b026e923853e247a62e1d496f0ed2da6b494829face30a","git_blob":"e5731216bd821564a1c704d19e0362e6a25922c5"},"audit":{"bytes":1795,"sha256":"e238e1bf1abfc54e3e70f229c0a4847355e8023988566ac411bde73ca6c4969a","git_blob":"6b2ed1b2d33c7bc79eb0ec06e1021a803f1b80b0"},"names":["P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor.nongrowing_predecessor_prefix","P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor.growing_predecessor_prefix"],"arities":[6,6]},{"id":"generic_nine","module":"P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction","source":{"bytes":14134,"sha256":"cd74b690d514a256ecebc49e2b86e6b08de9fdf19293dd48e0c83ebacb5af5f0","git_blob":"0d7de2c1a20d5954dca44f97fa33f4044b2cbe5a"},"audit":{"bytes":1719,"sha256":"0b9733d07d984122e28540c7cd1f145e62dc1ec71c5470858e3ada0de797d617","git_blob":"0fcd49d085605f731d8e74ec02538bedc2262489"},"names":["P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction.nine_column_prefix_impossible","P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction.whole_x_word_no_folded_predecessor","P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction.whole_x_word_no_numeric_predecessor"],"arities":[5,5,0]},{"id":"actual196","module":"P196.Direct196Nongrowth.Actual196NineColumnImageExclusion","source":{"bytes":3619,"sha256":"e20cc77f5f0dfae14c95f90cfbc11e85c0348838471aee9db6f2bd4b5723a859","git_blob":"3f403e842587902872ffb61583aad0b5845b1b0e"},"audit":{"bytes":679,"sha256":"ca7e8f6987bd004c7c54c7dad7b2ba6198b61919f61e92fc6990f84606cbcd80","git_blob":"7bce6088a565365d6685945c2973455cf070bc16"},"names":["P196.Direct196Nongrowth.Actual196NineColumnImageExclusion.actual196_nine_prefix_excluded"],"arities":[5]}];
  const pinFields=(p)=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
  function jEqual(name,a,b){equal(name,JSON.stringify(a),JSON.stringify(b));}
  function pinCheck(name,raw,pin){const got=U.pin(raw);for(const k of ["bytes","sha256","git_blob"])equal(name+" "+k,got[k],pin[k]);return got;}
  function publicHeader(src,name){const b=theoremBlock(src,name),i=b.indexOf(" := by");check("complete public proof delimiter "+name,i>=0);return b.slice(0,i).trimEnd();}
  function importedType(example){
    check("literal example prefix",example.startsWith("example"));
    const tail=example.slice(7),stack=[],close={")":"(","]":"[","}":"{"};
    for(let i=0;i<tail.length;i++){
      if(!stack.length&&tail.slice(i,i+2)===":=")return tail.slice(0,i).trim();
      const c=tail[i];if("([{".includes(c))stack.push(c);
      else if(")]}".includes(c)){check("audit type delimiter balanced",stack.pop()===close[c]);}
    }
    throw Error("No complete example proof delimiter");
  }
  equal("handoff schema",h.schema,"p196-nine-column-critical-three-module-native-source-handoff-v1");
  equal("inactive source-only status",h.status,"INACTIVE_SOURCE_HANDOFF_RUNTIME_OBJECT_CONTROL_UNBOUND");
  equal("repository",h.repository,"taco-jpg/p196-algorithm");
  equal("sole intended native owner",h.intended_native_owner,"Native179");
  for(const k of ["activation_authorized","dispatch_authorized","ref_mutation_authorized","queue_mutation_authorized"])equal("no "+k,h.authorization[k],false);
  equal("reviewed owner control required",h.authorization.owner_bound_control_required,true);
  jEqual("exact scope counts",[h.scope.new_modules,h.scope.full_endpoints,h.scope.explicit_argument_total,h.scope.maximum_compile_replay_audit_stages,h.scope.semantic_old_modules,h.scope.old_native_stages,h.scope.semantic_module_closure],[3,6,27,9,1,0,4]);
  jEqual("exact full arities",h.scope.arities_by_module,[[6,6],[5,5,0],[5]]);
  for(const k of ["old31_restoration","graph_or_candidate_replay","source_producer_execution","author_or_peer_reexecution_required_for_native"])equal("excluded scope "+k,h.scope[k],false);
  equal("Foundation exact module",h.foundation.module,"P196.Foundations.LychrelDigitSums");
  jEqual("Foundation exact source",pinFields(h.foundation.source),{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"});
  equal("Foundation source pin is genuine",h.foundation.source_binding,"EXACT_GENUINE_SOURCE");
  equal("Foundation current object explicitly unbound",h.foundation.object_binding,"UNBOUND_PENDING_NATIVE179");
  for(const k of ["object","original_provider","copy_receipt","admission"])equal("Foundation "+k+" not invented",h.foundation[k],null);
  contains("copy-only Foundation requirement",h.foundation.requirement,"without native proof rerun");
  equal("runtime explicitly unbound",h.runtime.binding,"UNBOUND_PENDING_NATIVE179");
  equal("requested established Lean version",h.runtime.requested_lean_version,"4.19.0");
  for(const k of ["compiler","official_checker","stdlib","owner_control","environment"])equal("runtime "+k+" not invented",h.runtime[k],null);
  equal("controller explicitly unbound",h.controller.binding,"UNBOUND_PENDING_NATIVE179");
  for(const k of ["immutable_control","activation","ref","candidate","resource_limits","owner_receipt"])equal("controller "+k+" not invented",h.controller[k],null);
  equal("exact module count",h.modules.length,3);
  jEqual("exact topological chain",h.exact_chain,["P196.Foundations.LychrelDigitSums",...expected.map(e=>e.module)]);
  const allEndpoints=[];
  for(let i=0;i<3;i++){
    const m=h.modules[i],e=expected[i],dependency=i?expected[i-1].module:"P196.Foundations.LychrelDigitSums";
    equal("module id "+i,m.id,e.id);equal("module name "+i,m.module,e.module);equal("topological order "+i,m.order,i+1);
    jEqual(m.id+" expected source pin",pinFields(m.source.pin),e.source);
    jEqual(m.id+" expected audit pin",pinFields(m.imported_audit.pin),e.audit);
    pinCheck(m.id+" entire raw source",m.source.raw,e.source);
    pinCheck(m.id+" entire raw imported audit",m.imported_audit.raw,e.audit);
    equal(m.id+" actual module source path",m.source.path,m.module.replace(/\./g,"/")+".lean");
    equal(m.id+" separate imported audit path",m.imported_audit.path,"audits/"+m.id+"/ImportedAudit.lean");
    jEqual(m.id+" source direct import",[...m.source.raw.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[dependency]);
    jEqual(m.id+" recorded direct import",m.literal_imports,[dependency]);
    jEqual(m.id+" exact dependency record",m.dependencies.direct,[dependency]);
    equal(m.id+" fresh dependency objects unbound",m.dependencies.current_new_objects,"UNBOUND_PENDING_SUCCESSFUL_PRECEDING_STAGES");
    equal(m.id+" zero old native stages",m.dependencies.old_native_stages,0);
    jEqual(m.id+" imported audit direct module",[...m.imported_audit.raw.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[m.module]);
    equal(m.id+" full endpoint count",m.full_endpoint_count,e.arities.length);
    equal(m.id+" explicit argument total",m.explicit_argument_total,e.arities.reduce((a,b)=>a+b,0));
    jEqual(m.id+" public theorem names",[...m.source.raw.matchAll(/^theorem (\w+)/gm)].map(x=>m.module+"."+x[1]),e.names);
    equal(m.id+" complete source axiom requests",[...m.source.raw.matchAll(/^#print axioms /gm)].length,e.names.length);
    equal(m.id+" complete audit axiom requests",[...m.imported_audit.raw.matchAll(/^#print axioms /gm)].length,e.names.length);
    equal(m.id+" audit examples",[...m.imported_audit.raw.matchAll(/^example\b/gm)].length,e.names.length);
    const clean=m.source.raw.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
    check(m.id+" ordinary source has no holes/custom axiom/native_decide",!/\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(clean));
    contains(m.id+" exact typechecking option",m.source.raw,"set_option autoImplicit false");
    contains(m.id+" synchronous source option",m.source.raw,"set_option Elab.async false");
    for(let j=0;j<m.endpoints.length;j++){
      const ep=m.endpoints[j],short=ep.name.split(".").pop(),hdr=publicHeader(m.source.raw,short);
      equal(ep.name+" exact endpoint order",ep.name,e.names[j]);
      equal(ep.name+" whole public header",ep.complete_public_header,hdr);
      equal(ep.name+" exact arity",ep.explicit_arguments,e.arities[j]);
      const args=binders(hdr,short);jEqual(ep.name+" all typed callers",ep.arguments,args);
      equal(ep.name+" computed arity",args.length,e.arities[j]);
      contains(ep.name+" complete imported example retained",m.imported_audit.raw,ep.literal_imported_example);
      same(ep.name+" complete imported type equals public type",importedType(ep.literal_imported_example),hdr.slice(("theorem "+short).length).trim());
      contains(ep.name+" full imported axiom query",m.imported_audit.raw,"#print axioms "+ep.name);
      const literal=norm(ep.literal_imported_example),argSuffix=args.map(x=>x.name).join("");
      check(ep.name+" exact complete theorem application",
        literal.endsWith(":=byexact"+ep.name+argSuffix)||
        literal.endsWith(":=@"+ep.name+argSuffix));
      allEndpoints.push({module:m.module,name:ep.name,explicit_arguments:ep.explicit_arguments,arguments:args,complete_public_header:hdr,complete_imported_example:ep.literal_imported_example});
    }
  }
  equal("six raw Lean files exact total bytes",h.modules.reduce((n,m)=>n+m.source.pin.bytes+m.imported_audit.pin.bytes,0),36079);
  equal("all six complete endpoints",allEndpoints.length,6);
  equal("all27 explicit arguments",allEndpoints.reduce((n,e)=>n+e.explicit_arguments,0),27);
  equal("nine serial stages maximum",h.stage_plan.length,9);
  for(let i=0;i<3;i++){
    const m=h.modules[i],st=h.stage_plan.slice(3*i,3*i+3);
    jEqual(m.id+" stage kinds",st.map(x=>x.operation),["strict_source_compile_once","official_same_object_kernel_replay","complete_imported_type_and_axiom_audit"]);
    jEqual(m.id+" stage numbers",st.map(x=>x.ordinal),[3*i+1,3*i+2,3*i+3]);
    check(m.id+" stage module identity",st.every(x=>x.module===m.module));
    jEqual(m.id+" compile same source",st[0].input_source,m.source.pin);
    equal(m.id+" compile exact source path",st[0].source_path,m.source.path);
    equal(m.id+" expected object path only",st[0].expected_fresh_object_path,m.source.path.replace(/\.lean$/,".olean"));
    equal(m.id+" actual compiled object not fabricated",st[0].actual_fresh_object_pin,null);
    jEqual(m.id+" all preceding new module stages required",st[0].required_preceding_module_stages,Array.from({length:3*i},(_,k)=>k+1));
    equal(m.id+" replay same new compile",st[1].required_predecessor_stage,st[0].ordinal);
    equal(m.id+" actual replay object not fabricated",st[1].actual_object_pin,null);
    jEqual(m.id+" audit after same compile/replay",st[2].required_predecessor_stages,[st[0].ordinal,st[1].ordinal]);
    jEqual(m.id+" whole audit identity",st[2].audit,m.imported_audit.pin);
    equal(m.id+" whole audit path",st[2].audit_path,m.imported_audit.path);
    equal(m.id+" audit same object required",st[2].same_object_required,true);
    jEqual(m.id+" audit exact full endpoint list",st[2].expected_endpoints,m.endpoints.map(x=>({name:x.name,explicit_arguments:x.explicit_arguments})));
    for(const s of st){
      equal("no executable command in source handoff stage"+s.ordinal,s.command,null);
      equal("owner-reviewed command still unbound stage"+s.ordinal,s.command_binding,"UNBOUND_OWNER_CONTROL_REQUIRED");
    }
  }
  const authorities={};
  for(const [name,r] of Object.entries(h.authority_reproductions)){
    pinCheck("whole genuine reproduction "+name,r.raw,r.pin);
    authorities[name]=JSON.parse(r.raw);
  }
  jEqual("all six separate source/peer reproduction documents",Object.keys(authorities),
    ["first6_author","first6_peer","generic_author","generic_peer","actual_author","actual_peer"]);
  const expectedRepros={
    first6_author:"f5dd459872e12969b5dc5f0988265c9e6677fb1a",first6_peer:"e28b62d64322d94cc80603e41efbcfaee54ce456",
    generic_author:"950506129a5f81c0ad789976465868bb1d3b2710",generic_peer:"5740d1db2d12e7cc9b7a9bca9c8c2bc2597a8281",
    actual_author:"6405526cb3134d74b7dbc375c42aba078cf94c75",actual_peer:"66702600d8a684ab311b9501fa0d9e9d696edd9f"
  };
  for(const [name,id] of Object.entries(expectedRepros))equal("exact source reproduction authority "+name,h.authority_reproductions[name].pin.git_blob,id);
  const A=authorities;
  const pairs=[
    [0,"first6_author","first6_peer",123,5,233,14],
    [1,"generic_author","generic_peer",205,16,479,19],
    [2,"actual_author","actual_peer",50,4,127,13]
  ];
  for(const [i,an,pn,ac,af,pc,pf] of pairs){
    const m=h.modules[i],sa=m.source_authority;
    jEqual(an+" bound complete reproduction",sa.author.reproduction,h.authority_reproductions[an].pin);
    jEqual(pn+" bound complete reproduction",sa.independent_peer.reproduction,h.authority_reproductions[pn].pin);
    jEqual(m.id+" exact author and independent check/findings",[sa.author.checks,sa.author.findings,sa.independent_peer.checks,sa.independent_peer.findings],[ac,af,pc,pf]);
    contains(m.id+" historical status preserved",sa.original_status_preserved,"Historical author/packet peer-pending labels are retained");
  }
  const docPins=[
    [0,A.first6_author.files["GroupThreeXPrefixPredecessor.lean"],A.first6_author.files["ImportedAudit.lean"],A.first6_author.files["AUTHOR_REPORT.json"],A.first6_peer.subject.source,A.first6_peer.subject.audit,A.first6_peer.files["REPORT.json"]],
    [1,A.generic_author.expected_outputs.find(x=>x.path==="GroupThreeXWholeWordPredecessorObstruction.lean"),A.generic_author.expected_outputs.find(x=>x.path==="ImportedAudit.lean"),A.generic_author.expected_outputs.find(x=>x.path==="AUTHOR_REVIEW.json"),A.generic_peer.source,A.generic_peer.audit,A.generic_peer.files["REPORT.json"]],
    [2,A.actual_author.files["Actual196NineColumnImageExclusion.lean"],A.actual_author.files["ImportedAudit.lean"],A.actual_author.files["AUTHOR_REPORT.json"],A.actual_peer.subject.source,A.actual_peer.subject.audit,A.actual_peer.files["REPORT.json"]]
  ];
  for(const [i,as,aa,ar,ps,pa,pr] of docPins){
    const m=h.modules[i];
    jEqual(m.id+" author source binding",pinFields(as),m.source.pin);
    jEqual(m.id+" author audit binding",pinFields(aa),m.imported_audit.pin);
    jEqual(m.id+" author report binding",pinFields(ar),m.source_authority.author.report);
    jEqual(m.id+" peer source binding",pinFields(ps),m.source.pin);
    jEqual(m.id+" peer audit binding",pinFields(pa),m.imported_audit.pin);
    jEqual(m.id+" peer report binding",pinFields(pr),m.source_authority.independent_peer.report);
  }
  equal("first-six author123 authority",A.first6_author.author_checks,123);
  equal("first-six peer233 authority",A.first6_peer.executed.passed,233);
  equal("generic author205 authority",A.generic_author.source_checks,205);
  equal("generic peer479 authority",A.generic_peer.checks,479);
  equal("actual author50 authority",A.actual_author.checks,50);
  equal("actual peer127 authority",A.actual_peer.executed.passed,127);
  jEqual("actual reviewed generic source binding",pinFields(A.actual_peer.supplier.source),expected[1].source);
  jEqual("actual reviewed generic audit binding",pinFields(A.actual_peer.supplier.audit),expected[1].audit);
  equal("actual peer preserves first-six peer binding",A.actual_peer.reused_first_six_reproduction.git_blob,expectedRepros.first6_peer);
  equal("full original evidence required",h.evidence_requirements.preserve_complete_original_sources_and_audits,true);
  contains("no automatic retry",h.evidence_requirements.failure_policy,"No automatic retry");
  contains("separate later admission",h.evidence_requirements.final_admission,"Separate Native179/Root record");
  contains("same-chain fresh predecessor evidence",h.evidence_requirements.transitive_new_dependency,"completed compile/replay/audit receipts");
  jEqual("all complete contract/axiom evidence",h.evidence_requirements.endpoint_checks,["all six complete imported types","all six complete axiom-query results","ordinary official kernel checking; no native_decide/sorry/admit"]);
  equal("Root future priority requester",h.priority_request.requested_by,"Root");
  equal("optional cohort remains separate",h.priority_request.relative_to_optional_handoff,"8863bc4b11c8aa626bc4528a8498c984dff12c80");
  for(const k of ["queue_change_performed","active_full93_changed","active_Std9_changed"])equal("no live execution-scope mutation "+k,h.priority_request[k],false);
  for(const [k,v] of Object.entries(h.operations))equal("handoff operation "+k,v,0);
  findings.push(
    {id:"scope",finding:"Exactly three new modules, six full endpoints,27 explicit arguments and at most nine compile/replay/audit stages; one semantic old Foundation dependency, old-native0, closure4."},
    {id:"raw_files",finding:"The six complete Lean files are the reviewed immutable bodies, totaling36079 bytes. No source producer is needed."},
    {id:"chain",finding:"The only direct dependency chain is exact Foundation8a865 -> FirstSix e573 -> generic9 0d7d -> actual5 3f40. No optional finite-history module or broad old31 restoration is imported."},
    {id:"contracts",finding:"Every public header, typed caller, whole imported example and axiom query is retained. The six arities are6,6,5,5,0,5."},
    {id:"authority",finding:"All six genuine author/peer reproduction documents are embedded whole; their exact source/audit/report pins match. Earlier pending labels remain historical."},
    {id:"foundation",finding:"The Foundation source is fixed. Its current accepted object, provider, admission and actual copy receipt remain UNBOUND and may not be inferred from a module name."},
    {id:"runtime",finding:"Lean4.19.0 is requested, while exact compiler/checker/stdlib/environment/control/resource/activation identities remain UNBOUND for Native179."},
    {id:"same_objects",finding:"Each source compiles once, the official checker replays that same actual object, and its full imported audit uses the same object. New dependencies become consumable only after their preceding stages succeed."},
    {id:"inactive",finding:"No executable stage argv, candidate, ref, activation, dispatch or queue mutation is supplied. Activefull93 and Std9 remain outside this handoff."},
    {id:"evidence",finding:"Exact source/audit/runtime/control/object identities and complete original logs/receipts are required. Failure custody is retained, with no automatic retry or inferred admission."},
    {id:"validation_scope",finding:"This pure DATA checker validates handoff identities/contracts/order/binding honesty only. It reexecutes no mathematical source review, author builder, inverse census or finite-history search."}
  );
  return {report:json({schema:"p196-nine-column-three-module-handoff-data-review-v1",status:"PASS_INACTIVE_SOURCE_HANDOFF",handoff:U.pin(JSON.stringify(h,null,2)+"\n"),
    checks_passed:checks.length,findings_count:findings.length,checks,findings,full_endpoint_table:allEndpoints,raw_lean_bytes:36079,
    unbound:["accepted Foundation object/provider/admission/copy receipt","exact compiler/official checker/stdlib/environment","immutable controller/resources/activation/candidate/ref/owner receipt","all actual fresh output objects and original receipts"],
    source_changes:[],operations:h.operations})};

}
