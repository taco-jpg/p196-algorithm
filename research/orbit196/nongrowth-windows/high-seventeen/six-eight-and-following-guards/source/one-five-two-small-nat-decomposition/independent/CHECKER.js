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

function reviewSmall60Decomposition(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function stable(v){if(Array.isArray(v))return v.map(stable);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])]));return v;}
  function eq(id,a,b){ck(id,JSON.stringify(stable(a))===JSON.stringify(stable(b)),typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
  function norm(s){return X.strip(s).replace(/\s+/g,"");}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,s.includes(t),{required:t});}
  function argsAt(s,n,num){let at=s.indexOf(n);while(at>=0&&at>0&&/[A-Za-z0-9_\x27.]/.test(s[at-1]))at=s.indexOf(n,at+1);if(at<0)throw Error("Missing call "+n);let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Call close "+n);}if(st.pop()!==C[c])throw Error("Call delimiters "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}throw Error("Incomplete call "+n);}
  function body(s,n){const b=H.block(s,n),h=H.signature(b,n).header;return b.slice(h.length);}
  function imports(s){return [...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);}
  function publics(s){return [...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function privates(s){return [...s.matchAll(/^private theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function auditExamples(s){const positions=[...s.matchAll(/^example\b/gm)].map(x=>x.index);return positions.map((a,j)=>s.slice(a,j+1<positions.length?positions[j+1]:s.length).split(/\n#print axioms /)[0].trim());}
  function typecheck(id,src,name,expected,result){
    const sig=H.signature(src,name),bs=H.binders(sig.header,name);
    eq(id+".arity",bs.length,expected.length);eq(id+".names",bs.map(b=>b.name),expected.map(b=>b[0]));
    bs.forEach((b,i)=>same(id+".binder."+b.name,b.type,expected[i][1]));
    same(id+".return",sig.result,result);return{sig,binders:bs};
  }
  function application(id,src,name,signature,expected){
    const got=argsAt(src,name,expected.length),decl=signature.header.match(/^theorem\s+(\w+)/)[1],bs=H.binders(signature.header,decl);
    eq(id+".arity",bs.length,expected.length);got.forEach((v,i)=>same(id+".arg."+(i+1),v,expected[i]));
    return{call:name,arguments:bs.map((b,i)=>({position:i+1,name:b.name,type:b.type,argument:got[i]})),return_type_pin:U.pin(signature.result)};
  }

  function seq(s,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(s,"∧");out.push(X.strip(p[0]));s=p[1];}out.push(X.strip(s));return out;}
  function peelLets(s){const lets=[];s=s.trim();while(s.startsWith("let ")){const end=s.indexOf("\n");if(end<0)throw Error("Unterminated let");lets.push(s.slice(0,end).trim());s=s.slice(end+1).trim();}return{lets,rest:s};}
  function implications(s,n){const guards=[];for(let i=0;i<n;i++){const z=X.split(s,"→");guards.push(X.strip(z[0]));s=z[1];}return{guards,result:X.strip(s)};}
  function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
  function span(s,a,b){const x=s.indexOf(a),y=s.indexOf(b,x);if(x<0||y<x)throw Error("Missing span");return s.slice(x,y);}
  function specialized(s,i){s=X.subst(s,{i:String(i)});for(let j=0;j<3;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,op,b)=>String(op==="+"?Number(a)+Number(b):Math.max(Number(a)-Number(b),0)));return s;}





  const apps=[],contracts=[],projections=[],mathChecks=[],newScalarProofs=[];
  for(const[k,v]of Object.entries(I.files)){eq("input."+k,U.pin(v.raw),v.pin);F[k]=v.raw;}
  const delta=JSON.parse(F.delta),meta=JSON.parse(F.metadata),bi=JSON.parse(F.build_input),fail=JSON.parse(F.failure),author=JSON.parse(F.authorRepro);
  eq("current.source_pin",U.pin(F.current).git_blob,"c9de104c76b5b0e798628fd8b1e8f73e79bdfdc0");
  eq("parent.source_pin",U.pin(F.parent).git_blob,"d26c9b718e88313e44b407abf085648b88000d15");
  eq("audit.pin",U.pin(F.audit).git_blob,"c49a303dc139b2ff6a21f9d72e82a8d90316f7bc");
  eq("metadata.source",meta.source,U.pin(F.current));eq("metadata.audit",meta.audit,U.pin(F.audit));
  eq("build_input.parent",bi.source,F.parent);eq("build_input.audit",bi.audit,F.audit);
  eq("delta.failed_source",delta.failed_source,U.pin(F.parent));
  eq("delta.failed_actual",delta.failed_actual,U.pin(F.failure));
  const coreName="high_seventeen_one_five_two_small_core";
  function pSig(s,n){let z=H.block(s,n).replace(/^private /,"");if(!z.includes(":= by"))z=z.replace(":=",":= by\n  exact ");return H.signature(z,n);}
  const coreOld=H.block(F.parent,coreName),coreNow=H.block(F.current,coreName),cs=pSig(F.current,coreName),cp=coreNow.slice(coreNow.indexOf(":= by"));
  eq("delta.old_core",delta.old_core.trim(),coreOld.trim());eq("delta.new_core",delta.new_core.trim(),coreNow.trim());
  ck("delta.helpers_unique",F.current.split(delta.inserted_helpers).length===2);
  const reversed=F.current.replace(delta.new_core,delta.old_core).replace(delta.inserted_helpers+"\n","").replace(delta.new_note,delta.old_note);
  eq("delta.whole_inverse",reversed,F.parent);
  eq("core.complete_header_literal",cs.header,pSig(F.parent,coreName).header);
  ck("core.no_omega",!/\bomega\b/.test(cp));
  eq("imports.literal",imports(F.current),imports(F.parent));
  eq("imports.exact",imports(F.current),[
    "P196.Direct196Nongrowth.OlderHighAdjacentBounds",
    "P196.Direct196Nongrowth.ThreeNongrowingHighZeroZeroBound",
    "P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay"
  ]);
  eq("options.literal",F.current.match(/^set_option.*$/gm),F.parent.match(/^set_option.*$/gm));
  ck("no_holes_or_native",!/\b(sorry|admit|axiom|native_decide)\b/.test(F.current));
  const oldPrivate=["back_bit","growing_balance","nongrowing_balance","column_constraints","narrow_matched_ten","narrow_nine_map"];
  const fresh=["small_room_indices","narrow_five_current_ports","narrow_four_thirteen_matched","narrow_two_next_ports","narrow_following_matched_zero","narrow_last_bound","narrow_previous_zero","narrow_bounded_nonzero_one","narrow_ten_one_back","narrow_nine_from_one_back","narrow_zero_output","narrow_one_output","narrow_four_output"];
  eq("private_inventory",privates(F.current),[...oldPrivate,...fresh,coreName]);
  eq("old_private_inventory",privates(F.parent),[...oldPrivate,coreName]);
  oldPrivate.forEach(n=>eq("literal.old_private."+n,H.block(F.current,n),H.block(F.parent,n)));
  eq("delta.old_private_list",delta.old_private_declarations_literal,oldPrivate);
  const names=["high_seventeen_one_five_two_small","high_seventeen_one_five_two_small_ports"];
  eq("public_inventory",publics(F.current),names);
  const exs=auditExamples(F.audit);eq("audit.count",exs.length,2);
  const coreBs=H.binders(cs.header,coreName),callerNames=coreBs.map(v=>v.name);
  eq("core.arity",coreBs.length,30);
  names.forEach((n,j)=>{
    eq("public.literal."+n,H.block(F.current,n),H.block(F.parent,n));
    const s=H.signature(F.current,n),a=H.signature(exs[j],"",true),bs=H.binders(s.header,n);
    eq(n+".arity",bs.length,30);same(n+".domain",s.binders,cs.binders);
    same(n+".audit_domain",a.binders,s.binders);same(n+".audit_result",a.result,s.result);
    same(n+".core_projection",s.result,X.project(cs.result,[j+1]));
    same(n+".public_body",body(F.current,n),":= by exact ("+coreName+" "+callerNames.join(" ")+")."+(j+1));
    const fq="P196.Direct196Nongrowth.HighSeventeenOneFiveTwoSmall."+n;
    same(n+".audit_full_application",exs[j].slice(a.header.length),":= by exact "+fq+" "+callerNames.join(" "));
    has(n+".audit_axioms",F.audit,"#print axioms "+fq);
    contracts.push({name:n,arity:30,binders:bs,complete_type:s.type});
    eq(n+".metadata_arguments",meta.endpoints[j].arguments,callerNames);
    same(n+".metadata_result",meta.endpoints[j].return_type,s.result);
  });
  same("core.strict_room",coreBs.find(v=>v.name==="hRoom").type,"i+3<N");
  same("core.M_map_room",coreBs.find(v=>v.name==="hMK").type,"∀ r,r<N → nextColumns m N r=k r");
  eq("author.source_binding",author.source,U.pin(F.current));eq("author.audit_binding",author.audit,U.pin(F.audit));
  eq("author.old_review_reused",author.old_review_reused,[394,11]);
  eq("failure.source",fail.source.git_blob,U.pin(F.parent).git_blob);
  eq("failure.no_outputs",fail.retained_products,[]);
  eq("failure.reason",fail.results[0].limit_reason,"GROUP_RSS_LIMIT");
  eq("failure.empty_stdout",fail.results[0].stdout,"");eq("failure.empty_stderr",fail.results[0].stderr,"");
  eq("failure.active_charge",fail.active_seconds,41.66996917299912);
  eq("failure.cleanup_charge",fail.cleanup_seconds,0.017435351001040544);
  eq("failure.remaining_active",bi.scope.remaining_active,138.33003082700088);
  eq("failure.remaining_cleanup",bi.scope.remaining_cleanup,4.982564648998959);
  ck("failure.no_stalled_declaration_identified",fail.results[0].stdout===""&&fail.results[0].stderr==="");
  const scalarSigs={};
  for(const n of fresh){
    const s=pSig(F.current,n),bs=H.binders(s.header,n);scalarSigs[n]=s;
    ck(n+".pure_nat_contract",bs.every(v=>v.type==="Nat"||!/(Admissible|carry|backCarry|nextColumns|Nat → Nat)/.test(v.type)));
    ck(n+".private_scoped",H.block(F.current,n).startsWith("private theorem "+n));
    ck(n+".only_arithmetic_tactics",!/\b(native_decide|decide|sorry|admit)\b/.test(H.block(F.current,n)));
    contracts.push({private_name:n,arity:bs.length,binders:bs,complete_type:s.type});
  }
  const env=Object.fromEntries(coreBs.map(v=>[v.name,v.type]));
  function typed(src,n){const at=src.indexOf("have "+n+" :");if(at<0)throw Error("Missing typed fact "+n);const c=src.indexOf(":",at),e=src.indexOf(":=",c);return src.slice(c+1,e).trim();}
  function factRegion(src,n){const at=src.indexOf("  have "+n);if(at<0)throw Error("Missing fact "+n);const end=src.indexOf("\n  have ",at+5);return src.slice(at,end<0?src.length:end);}
  function ic(s){let v=norm(s);for(let z=0;z<3;z++){v=v.replace(/\(\((i|N)\+(\d+)\)\)/g,"($1+$2)");for(let j=1;j<=3;j++)v=v.split("((i+"+j+")+1)").join("(i+"+(j+1)+")").split("(i+"+j+"+1)").join("(i+"+(j+1)+")");v=v.split("((i-1)+1)").join("i").split("(i-1+1)").join("i").split("(i-1)+1").join("i");}for(let z=0;z<3;z++)v=v.replace(/\(([A-Za-z_][A-Za-z0-9_]*)\)/g,"$1").replace(/\(([A-Za-z_][A-Za-z0-9_]*(?:\([^()]*\))+)\)/g,"$1");return v;}
  function sameI(id,a,b){eq(id,ic(a),ic(b));}
  function proj(expr){const m=expr.match(/^([A-Za-z_][A-Za-z0-9_]*)(\.[12])+$/);if(m){const name=expr.split(".")[0];if(!env[name])throw Error("Unknown projection base "+name);const path=expr.split(".").slice(1).map(Number),type=X.project(env[name],path);projections.push({expression:expr,type});return type;}if(env[expr])return env[expr];throw Error("Unknown local term "+expr);}
  function inst(s,args){const n=s.header.match(/^theorem\s+(\w+)/)[1],bs=H.binders(s.header,n);return X.subst(s.result,Object.fromEntries(bs.slice(0,args.length).map((b,j)=>[b.name,args[j]])));}
  function prefixCall(id,src,n,sig,args){const got=argsAt(src,n,args.length),name=sig.header.match(/^theorem\s+(\w+)/)[1],bs=H.binders(sig.header,name);got.forEach((v,j)=>same(id+".arg"+(j+1),v,args[j]));apps.push({call:n,explicit_prefix:args.length,total_arguments:bs.length,arguments:bs.slice(0,args.length).map((b,j)=>({position:j+1,name:b.name,type:b.type,argument:got[j]})),remaining_obligations:bs.slice(args.length)});return inst(sig,args);}


  const column=(q,n,b,lo,ba)=>[q+"≤18",n+"≤1",b+"≤1","10*"+n+"≤"+q+(lo?"+1":""),q+(lo?"+1":"")+"≤10*"+n+"+9",(ba?"10":"0")+"≤"+q+"+"+b,q+"+"+b+"≤"+(ba?"19":"9")].join(" ∧ ");
  const V=["k","j","c","b","kn","jn","cn","bn","kb","jb","cb","bb"];
  const specifications={
    small_room_indices:{vars:["N","i"],hyp:["0<i","i+3<N"],result:"i-1+1=i ∧ i<N ∧ i-1<N ∧ i+1<N ∧ i+2<N ∧ i<N+1 ∧ i+1<N+1 ∧ i+2<N+1 ∧ i+3<N+1 ∧ 0<i+1 ∧ 0<i+2 ∧ 0<i+3 ∧ (i+1)-1=i ∧ (i+2)-1=i+1 ∧ (i+3)-1=i+2"},
    narrow_five_current_ports:{vars:V,hyp:[column("k","kn","kb",1,0),column("j","jn","jb",0,1),column("c","cn","cb",1,1),column("b","bn","bb",0,0),"j+10*kn=2*k+1+kb","c+10*(jn+1)=2*j+jb","b+10*(cn+1)=2*c+1+cb","5+10*bn=2*b+bb"],result:"k=7 ∧ j=15 ∧ c=10 ∧ b=2 ∧ kn=0 ∧ jn=1 ∧ cn=1 ∧ bn=0 ∧ kb=0 ∧ jb=0 ∧ cb=1 ∧ bb=1"},
    narrow_four_thirteen_matched:{vars:["p","pl","l","pb","m","n","b","bn"],hyp:["p=4 ∨ p=13","pl≤1 ∧ l≤1 ∧ pb≤1 ∧ b≤1 ∧ 10*l≤p+pl ∧ p+pl≤10*l+9 ∧ 10*pb≤p+b ∧ p+b≤10*pb+9","m≤18 ∧ n≤1 ∧ b≤1 ∧ bn≤1 ∧ 10*b≤m+bn ∧ m+bn≤10*b+9","7+10*(n+pb)=m+p+l+b"],result:"m=3+9*b ∧ n=b"},
    narrow_two_next_ports:{vars:V,hyp:[column("k","kn","kb",0,0),column("j","jn","jb",1,0),column("c","cn","cb",1,1),column("b","bn","bb",0,1),"j+10*kn=2*k+kb","c+10*jn=2*j+1+jb","b+10*(cn+1)=2*c+1+cb","2+10*(bn+1)=2*b+bb"],result:"k=3 ∧ j=7 ∧ c=15 ∧ b=11 ∧ kn=0 ∧ jn=0 ∧ cn=1 ∧ bn=1 ∧ kb=1 ∧ jb=0 ∧ cb=0 ∧ bb=0"},
    narrow_following_matched_zero:{vars:["p","pl","pb","m","n","b","bn"],hyp:["p=3+9*pb ∧ pl=pb","n≤1 ∧ b≤1 ∧ bn≤1 ∧ 10*b≤m+bn ∧ m+bn≤10*b+9","3+10*(n+pb)=m+p+pl+b"],result:"m=9*b ∧ n=b"},
    narrow_last_bound:{vars:["k","b"],hyp:["k+b≤10"],result:"k≤10"},
    narrow_previous_zero:{vars:["k","m","b"],hyp:["k=10","k+b≤10","m=9*b"],result:"m=0 ∧ b=0"},
    narrow_bounded_nonzero_one:{vars:["j"],hyp:["j≤1","j≠0"],result:"j=1"},
    narrow_ten_one_back:{vars:["n","b"],hyp:["b≤1","1+10*(n+1)=20+b"],result:"b=1"},
    narrow_nine_from_one_back:{vars:["k","mb","bn"],hyp:["mb=1","k+mb≤10","bn≤1","10≤k+bn"],result:"k=9"},
    narrow_zero_output:{vars:["c","n","b"],hyp:["b≤1","c+10*n=b"],result:"c≤1"},
    narrow_one_output:{vars:["c","b","n","cb"],hyp:["c≤1","cb≤1","10*n≤c+1","b+10*n=2*c+1+cb"],result:"1≤b ∧ b≤4"},
    narrow_four_output:{vars:["b","f","n","bb"],hyp:["1≤b ∧ b≤4","bb≤1","10*n≤b+1","f+10*n=2*b+1+bb"],result:"3≤f ∧ f≤10"}
  };
  for(const[n,e]of Object.entries(specifications)){
    const sg=scalarSigs[n],bs=H.binders(sg.header,n);
    eq(n+".full_arity",bs.length,e.vars.length+e.hyp.length);
    eq(n+".Nat_variables",bs.slice(0,e.vars.length).map(v=>[v.name,v.type]),e.vars.map(v=>[v,"Nat"]));
    e.hyp.forEach((h,j)=>same(n+".hypothesis."+j,bs[e.vars.length+j].type,h));
    same(n+".complete_result",sg.result,e.result);
    ck(n+".private_prop_labels",bs.slice(e.vars.length).every(v=>v.name.startsWith("_")));
  }
  for(const n of ["narrow_five_current_ports","narrow_two_next_ports"]){
    const b=H.block(F.current,n);
    for(const[q,label]of[["kn","hKn"],["jn","hJn"],["cn","hCn"],["bn","hBn"]]){
      has(n+".bit_derivation."+q,b,"have "+label+" : "+q+"=0 ∨ "+q+"=1 := by omega");
      has(n+".bit_split."+q,b,"rcases "+label+" with "+label+"Zero | "+label+"One");
    }
    eq(n+".case_count",16,2**4);
  }
  const pm=H.block(F.current,"narrow_four_thirteen_matched");
  has("matched.complete_predecessor_split",pm,"rcases _hP with hFour | hThirteen");
  for(const[n,b]of[["hL","l"],["hPB","pb"],["hN","n"]])has("matched.bit_derivation."+b,pm,"have "+n+" : "+b+"=0 ∨ "+b+"=1 := by omega");
  const pz=H.block(F.current,"narrow_following_matched_zero");
  has("zero_phase.n_split",pz,"rcases hN with hZero | hOne");
  has("zero_phase.b_split",pz,"rcases hB with hBZero | hBOne");
  const roomNames=["hPred","hI","hIPrev","hINext","hILast","hIK","hINK","hILK","hIAK","hNextPos","hLastPos","hAfterPos","hPredNext","hPredTwo","hPredThree"];
  const roomParts=seq(scalarSigs.small_room_indices.result,15);
  same("room.destructure",cp.slice(cp.indexOf("rcases small_room_indices"),cp.indexOf("  have hM :=")),"rcases small_room_indices N i hi hRoom with ⟨"+roomNames.join(",")+"⟩");
  roomNames.forEach((n,j)=>env[n]=roomParts[j]);
  const colSig=pSig(F.current,"column_constraints"),ngSig=pSig(F.current,"nongrowing_balance"),growSig=pSig(F.current,"growing_balance");
  const colRows=[
    ["hM","m","N","i","hm","hI"],["hMPrevious","m","N","(i-1)","hm","hIPrev"],
    ["hK","k","(N+1)","i","hk","hIK"],["hJ","j","(N+1)","i","hj","hIK"],["hC","c","(N+1)","i","hc","hIK"],["hB","b","(N+1)","i","hb","hIK"],
    ["hMNext","m","N","(i+1)","hm","hINext"],["hKNext","k","(N+1)","(i+1)","hk","hINK"],["hJNext","j","(N+1)","(i+1)","hj","hINK"],["hCNext","c","(N+1)","(i+1)","hc","hINK"],["hBNext","b","(N+1)","(i+1)","hb","hINK"],
    ["hMAtLast","m","N","(i+2)","hm","hILast"],["hKAtLast","k","(N+1)","(i+2)","hk","hILK"],["hKAfter","k","(N+1)","(i+3)","hk","hIAK"],["hMAfter","m","N","(i+3)","hm","hRoom"],
    ["hJAtLast","j","(N+1)","(i+2)","hj","hILK"],["hCAtLast","c","(N+1)","(i+2)","hc","hILK"],["hBAtLast","b","(N+1)","(i+2)","hb","hILK"]
  ];
  for(const[n,...args]of colRows){apps.push(application("column."+n,factRegion(cp,n),"column_constraints",colSig,args));env[n]=inst(colSig,args);}
  has("column.previous_rewrite",factRegion(cp,"hMPrevious"),"rw [hPred] at hMPrevious");
  const growRows=[
    ["hMMap","i","hi","hI","hMK i hI",null],
    ["hMGNext","(i+1)","hNextPos","hINext","hMK (i+1) hINext","hPredNext"],
    ["hMGLast","(i+2)","hLastPos","hILast","hMK (i+2) hILast","hPredTwo"],
    ["hMGAfter","(i+3)","hAfterPos","hRoom","hMK (i+3) hRoom","hPredThree"]
  ];
  for(const[n,idx,pos,room,map,pred]of growRows){const fr=factRegion(cp,n);apps.push(application("grow."+n,fr,"growing_balance",growSig,["m","N",idx,"hm",pos,room,"hMG"]));has("grow."+n+".map",fr,"rw ["+map+(pred?","+pred:"")+"] at "+n);}
  for(const[q,adm,ng,map,L]of[["k","hk","hKNG","hKJ","K"],["j","hj","hJNG","hJC","J"],["c","hc","hCNG","hCB","C"],["b","hb","hBNG","hBF","B"]]){
    for(const[n,idx,room]of[["h"+L+"Map","i","hIK"],["h"+L+"GNext","(i+1)","hINK"],["h"+L+"GLast","(i+2)","hILK"]]){
      const fr=factRegion(cp,n);apps.push(application("nongrow."+n,fr,"nongrowing_balance",ngSig,[q,"(N+1)",idx,adm,room,ng]));
      has("nongrow."+n+".map",fr,"rw ["+map+" "+idx+" "+room+"] at "+n);
    }
  }


  const typedNames=["hCurrentPorts","hMMatched","hNextPorts","hMNextMatched","hMNextBound","hKLastBound","hLowLast","hBackLast","hMLowLast","hMGLastSmall","hJZero","hKBackAfter","hMAtLastBound","hKAfterBound","hKAfterNine","hMGAfterSmall","hCOne","hBBounds","hFBounds"];
  typedNames.forEach(n=>env[n]=typed(cp,n));
  const dataArgs=(idx,next)=>[
    ...["k","j","c","b"].map(q=>"("+q+" "+idx+")"),
    ...["k","j","c","b"].map(q=>"(carry "+q+" "+next+")"),
    ...["k","j","c","b"].map(q=>"(backCarry "+q+" (N+1) "+next+")")
  ];
  const aCurrent=dataArgs("i","(i+1)"),aNext=dataArgs("(i+1)","(i+2)");
  sameI("current_ports.contract",env.hCurrentPorts,prefixCall("current_ports",factRegion(cp,"hCurrentPorts"),"narrow_five_current_ports",scalarSigs.narrow_five_current_ports,aCurrent));
  sameI("next_ports.contract",env.hNextPorts,prefixCall("next_ports",factRegion(cp,"hNextPorts"),"narrow_two_next_ports",scalarSigs.narrow_two_next_ports,aNext));
  const aMatched=["(m (i-1))","(carry m (i-1))","(carry m i)","(backCarry m N (i-1))","(m i)","(carry m (i+1))","(backCarry m N i)","(backCarry m N (i+1))","hMPrev"];
  sameI("matched.contract",env.hMMatched,prefixCall("matched",factRegion(cp,"hMMatched"),"narrow_four_thirteen_matched",scalarSigs.narrow_four_thirteen_matched,aMatched));
  const aZero=["(m i)","(carry m (i+1))","(backCarry m N i)","(m (i+1))","(carry m (i+2))","(backCarry m N (i+1))","(backCarry m N (i+2))","hMMatched"];
  sameI("next_matched.contract",env.hMNextMatched,prefixCall("next_matched",factRegion(cp,"hMNextMatched"),"narrow_following_matched_zero",scalarSigs.narrow_following_matched_zero,aZero));
  function projectVector(base,n){return Array.from({length:n},(_,j)=>proj(base+"."+Array(j).fill("2").concat(j<n-1?["1"]:[]).join(".")));}
  function flatParts(s){const p=splitMaybe(X.strip(s),"∧");return p?[...flatParts(p[0]),...flatParts(p[1])]:[X.strip(s)];}
  function sameLinear(id,a,b){const vars=[...new Set([a,b].flatMap(s=>norm(s).match(/[A-Za-z_][A-Za-z0-9_]*/g)||[]))].sort();const A=asDNF(formula(norm(a),vars),true),B=asDNF(formula(norm(b),vars),true);eq(id+".branches",A.length,B.length);eq(id,A.map(v=>canonicalPolys(v).map(p=>p.map(String))),B.map(v=>canonicalPolys(v).map(p=>p.map(String))));}
  function abstractColumn(raw,q,idx,nidx,lo,ba){
    let s=ic(raw);const pairs=[
      ["backCarry "+q+" (N+1) "+nidx,q+"b"],["backCarry "+q+" (N+1) "+idx,"inback"],
      ["carry "+q+" "+nidx,q+"n"],["carry "+q+" "+idx,"inlow"],[q+" "+idx,q]
    ].map(([a,b])=>[ic(a),b]).sort((a,b)=>b[0].length-a[0].length);
    for(const[a,b]of pairs)s=s.split(a).join(b);
    s=s.replace(/inlow/g,String(lo)).replace(/inback/g,String(ba));
    ck("column_abstraction."+q+"."+idx+"."+U.pin(raw).git_blob,!/carry|Carry|\bi\b|\bN\b/.test(s),{original:raw,abstracted:s});
    return s;
  }
  const projPath=j=>"."+Array(j).fill("2").concat(j<8?["1"]:[]).join(".");
  const lowP=["hLow.1","hLow.2.1","hLow.2.2.1","hLow.2.2.2"],backP=["hBack.1","hBack.2.1","hBack.2.2.1","hBack.2.2.2"];
  const curP=seq(env.hCurrentPorts,12),nextP=seq(env.hNextPorts,12);
  const currentLowPaths=Array.from({length:4},(_,j)=>"hCurrentPorts."+Array(j+4).fill("2").concat(["1"]).join("."));
  const currentBackPaths=Array.from({length:4},(_,j)=>"hCurrentPorts."+Array(j+8).fill("2").concat(j<3?["1"]:[]).join("."));
  const rowPhase=[
    ["current", "hCurrentPorts", "narrow_five_current_ports","i","(i+1)",["hK","hJ","hC","hB"],[1,0,1,0],[0,1,1,0],lowP,backP],
    ["next","hNextPorts","narrow_two_next_ports","(i+1)","(i+2)",["hKNext","hJNext","hCNext","hBNext"],[0,1,1,0],[0,0,1,1],currentLowPaths,currentBackPaths]
  ];
  for(const[phase,region,lemma,idx,nidx,bases,lows,backs,lpaths,bpaths]of rowPhase){
    const fr=factRegion(cp,region),sig=scalarSigs[lemma],bs=H.binders(sig.header,lemma);
    for(let j=0;j<4;j++){
      const q=["k","j","c","b"][j],base=bases[j],col=seq(env[base],9),targets=flatParts(bs[12+j].type);
      sameI(phase+"."+q+".incoming_low",proj(lpaths[j]),"carry "+q+" "+idx+"="+lows[j]);
      sameI(phase+"."+q+".incoming_back",proj(bpaths[j]),"backCarry "+q+" (N+1) "+idx+"="+backs[j]);
      const selected=[0,2,4,5,6,7,8];eq(phase+"."+q+".target_components",targets.length,7);
      selected.forEach((z,h)=>sameLinear(phase+"."+q+".constraint."+h,abstractColumn(col[z],q,idx,nidx,lows[j],backs[j]),targets[h]));
      has(phase+"."+q+".refine_projection",fr,"refine ⟨"+base+".1,"+base+".2.2.1,"+base+".2.2.2.2.1,?_,?_,?_,?_⟩");
      for(const[z,path]of[[5,lpaths[j]],[6,lpaths[j]],[7,bpaths[j]],[8,bpaths[j]]]){
        const proof="simpa only ["+path+",Nat.add_zero,Nat.zero_add,Nat.mul_zero,Nat.mul_one] using "+base+projPath(z);
        has(phase+"."+q+".constraint_proof."+z,fr,proof);
      }
    }
    const maps=phase==="current"?["hKMap","hJMap","hCMap","hBMap"]:["hKGNext","hJGNext","hCGNext","hBGNext"];
    for(let j=0;j<4;j++){
      const extra=j===3?(phase==="current"?",hF":",hNextF"):"";
      has(phase+".map_normalization."+j,fr,"simpa only ["+lpaths[j]+","+bpaths[j]+extra+",Nat.add_zero,Nat.zero_add] using "+maps[j]);
    }
  }
  const mPrevParts=flatParts(H.binders(scalarSigs.narrow_four_thirteen_matched.header,"narrow_four_thirteen_matched")[9].type);
  const mCurrParts=flatParts(H.binders(scalarSigs.narrow_four_thirteen_matched.header,"narrow_four_thirteen_matched")[10].type);
  const mPrevPaths=["hMPrevious.2.1","hMPrevious.2.2.1","hMPrevious.2.2.2.1","hMPrevious.2.2.2.2.1","hMPrevious.2.2.2.2.2.1","hMPrevious.2.2.2.2.2.2.1","hMPrevious.2.2.2.2.2.2.2.1","hMPrevious.2.2.2.2.2.2.2.2"];
  const mCurrPaths=["hM.1","hM.2.2.1","hM.2.2.2.1","hM.2.2.2.2.1","hM.2.2.2.2.2.2.2.1","hM.2.2.2.2.2.2.2.2"];
  const substM=Object.fromEntries(H.binders(scalarSigs.narrow_four_thirteen_matched.header,"narrow_four_thirteen_matched").slice(0,8).map((b,j)=>[b.name,aMatched[j]]));
  mPrevPaths.forEach((v,j)=>sameI("matched.previous_projection."+j,proj(v),X.subst(mPrevParts[j],substM)));
  mCurrPaths.forEach((v,j)=>sameI("matched.current_projection."+j,proj(v),X.subst(mCurrParts[j],substM)));
  has("matched.previous_tuple",factRegion(cp,"hMMatched"),"exact ⟨"+mPrevPaths.join(",")+"⟩");
  has("matched.current_tuple",factRegion(cp,"hMMatched"),"exact ⟨"+mCurrPaths.join(",")+"⟩");
  has("matched.map_normalization",factRegion(cp,"hMMatched"),"simpa only [hCurrentPorts.1] using hMMap");
  const zeroPaths=["hMNext.2.2.1","hMNext.2.2.2.1","hMNext.2.2.2.2.1","hMNext.2.2.2.2.2.2.2.1","hMNext.2.2.2.2.2.2.2.2"];
  const zbs=H.binders(scalarSigs.narrow_following_matched_zero.header,"narrow_following_matched_zero"),zmap=Object.fromEntries(zbs.slice(0,7).map((b,j)=>[b.name,aZero[j]])),zparts=flatParts(zbs[8].type);
  zeroPaths.forEach((v,j)=>sameI("zero_phase.current_projection."+j,proj(v),X.subst(zparts[j],zmap)));
  has("zero_phase.current_tuple",factRegion(cp,"hMNextMatched"),"exact ⟨"+zeroPaths.join(",")+"⟩");
  has("zero_phase.map_normalization",factRegion(cp,"hMNextMatched"),"simpa only [hNextPorts.1] using hMGNext");
  const boundsSig=H.signature(F.bounds,"growing_next_bound_of_matched_previous"),pointSig=H.signature(F.point19,"three_nongrowing_high_zero_zero_bound"),raySig=H.signature(F.ray,"growing_matched_nine_ray_impossible");
  for(const[n,args]of[
    ["hKLastBound",["m","k","N","(i+1)","0","hm","hMG","(hMK (i+1+1) hILast)","hILast","hMNextBound"]],
    ["hKAfterBound",["m","k","N","(i+2)","0","hm","hMG","(hMK (i+2+1) hRoom)","hRoom","hMAtLastBound"]]
  ]){apps.push(application("bounds10."+n,factRegion(cp,n),"OlderHighAdjacentBounds.growing_next_bound_of_matched_previous",boundsSig,args));}
  const argsLast=["k","j","c","b","(N+1)","(i+2)","hk","hj","hc","hILK","hKNG","hJNG","hCNG","(hKJ (i+2) hILK)","(hJC (i+2) hILK)","(hCB (i+2) hILK)","(narrow_last_bound (k (i+2)) (backCarry m N (i+1)) hKLastBound)","hLowLast","hBackLast"];
  apps.push(application("point19.call",factRegion(cp,"hLast"),"ThreeNongrowingHighZeroZeroBound.three_nongrowing_high_zero_zero_bound",pointSig,argsLast));env.hLast=inst(pointSig,argsLast);
  const rb=H.binders(raySig.header,"growing_matched_nine_ray_impossible");
  same("ray.strict_room",rb[8].type,"i<N");same("ray.map_scope",rb[7].type,"∀ r,r<N → nextColumns m N r=k r");
  apps.push(application("ray.full14",cp,"GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible",raySig,["m","k","N","(i+3)","hm","hk","hMG","hMK","hRoom","hMAfterNine.1","hKAfterNine","hMNine.2.1","hMAfterNine.2.2","hKBackAfter"]));


  function supplyFull(local,name,args,region=cp){
    const sig=pSig(F.current,name);
    apps.push(application("scalar_call."+local,region,name,sig,args));env[local]=inst(sig,args);return env[local];
  }
  supplyFull("hMPreviousZero","narrow_previous_zero",["(k (i+2))","(m (i+1))","(backCarry m N (i+1))","hLast.1","hKLastBound","hMNextMatched.1"]);
  supplyFull("hMNine","narrow_matched_ten",["(m (i+2))","(carry m (i+3))","(backCarry m N (i+2))","(backCarry m N (i+3))","hMAtLast.1","hMAtLast.2.2.2.1","hMGLastSmall","hMAtLast.2.2.2.2.2.2.2.2"],factRegion(cp,"hMNine"));
  supplyFull("hJOne","narrow_bounded_nonzero_one",["(j (i+2))","hLast.2.1","hNotZero"]);
  env.hNotZero="j (i+2)≠0";
  supplyFull("hMNormalized","narrow_nine_map",["(m (i+3))","(carry m (i+4))","(backCarry m N (i+3))","hMGAfterSmall"]);
  supplyFull("hMAfterNine","narrow_matched_ten",["(m (i+3))","(carry m (i+4))","(backCarry m N (i+3))","(backCarry m N (i+3+1))","hMAfter.1","hMAfter.2.2.2.1","hMNormalized","hMAfter.2.2.2.2.2.2.2.2"],factRegion(cp,"hMAfterNine"));
  prefixCall("last_bound_inline",factRegion(cp,"hLast"),"narrow_last_bound",scalarSigs.narrow_last_bound,["(k (i+2))","(backCarry m N (i+1))","hKLastBound"]);
  sameI("back_after.contract",env.hKBackAfter,prefixCall("back_after",factRegion(cp,"hKBackAfter"),"narrow_ten_one_back",scalarSigs.narrow_ten_one_back,["(carry k (i+3))","(backCarry k (N+1) (i+3))"]));
  sameI("Kafter9.contract",env.hKAfterNine,prefixCall("Kafter9",factRegion(cp,"hKAfterNine"),"narrow_nine_from_one_back",scalarSigs.narrow_nine_from_one_back,["(k (i+3))","(backCarry m N (i+2))","(backCarry k (N+1) (i+3+1))","hMNine.2.2","hKAfterBound","hKAfter.2.2.2.2.1"]));
  sameI("Cbound.contract",env.hCOne,prefixCall("Cbound",factRegion(cp,"hCOne"),"narrow_zero_output",scalarSigs.narrow_zero_output,["(c (i+2))","(carry j (i+3))","(backCarry j (N+1) (i+3))","hJAtLast.2.2.2.2.1"]));
  sameI("Bbound.contract",env.hBBounds,prefixCall("Bbound",factRegion(cp,"hBBounds"),"narrow_one_output",scalarSigs.narrow_one_output,["(c (i+2))","(b (i+2))","(carry c (i+3))","(backCarry c (N+1) (i+3))","hCOne","hCAtLast.2.2.2.2.1"]));
  sameI("Fbound.contract",env.hFBounds,prefixCall("Fbound",factRegion(cp,"hFBounds"),"narrow_four_output",scalarSigs.narrow_four_output,["(b (i+2))","(f (i+2))","(carry b (i+3))","(backCarry b (N+1) (i+3))","hBBounds","hBAtLast.2.2.2.2.1"]));
  const localCalls=[
    ["narrow_previous_zero",["(k (i+2))","(m (i+1))","(backCarry m N (i+1))","hLast.1","hKLastBound","hMNextMatched.1"],3],
    ["narrow_bounded_nonzero_one",["(j (i+2))","hLast.2.1","hNotZero"],1],
    ["narrow_nine_from_one_back",["(k (i+3))","(backCarry m N (i+2))","(backCarry k (N+1) (i+3+1))","hMNine.2.2","hKAfterBound","hKAfter.2.2.2.2.1"],3],
    ["narrow_zero_output",["(c (i+2))","(carry j (i+3))","(backCarry j (N+1) (i+3))","hJAtLast.2.2.2.2.1"],3],
    ["narrow_one_output",["(c (i+2))","(b (i+2))","(carry c (i+3))","(backCarry c (N+1) (i+3))","hCOne","hCAtLast.2.2.2.2.1"],4],
    ["narrow_four_output",["(b (i+2))","(f (i+2))","(carry b (i+3))","(backCarry b (N+1) (i+3))","hBBounds","hBAtLast.2.2.2.2.1"],4]
  ];
  for(const[n,args,vn]of localCalls){const sig=scalarSigs[n],bs=H.binders(sig.header,n),sub=Object.fromEntries(bs.slice(0,vn).map((b,j)=>[b.name,args[j]]));for(let j=vn;j<args.length;j++)sameI("local_hyp."+n+"."+j,proj(args[j]),X.subst(bs[j].type,sub));}
  const fixedProofs=[
    ["hMNextBound","simpa only [Nat.zero_add] using (Nat.le_of_eq hMNextMatched.1)"],
    ["hMLowLast","hMNextMatched.2.trans hMPreviousZero.2"],
    ["hMGLastSmall","simpa only [hLast.1,hMPreviousZero.1,hMPreviousZero.2,hMLowLast,Nat.add_zero] using hMGLast"],
    ["hKBackAfter","exact hKAtLast.2.2.2.2.1"],
    ["hKBackAfter","simpa only [hJOne,hLast.1,hLowLast.1,hBackLast.1,Nat.add_zero] using hKGLast"],
    ["hMAtLastBound","simpa only [hMNine.1,hMNine.2.2] using (Nat.le_refl 9)"],
    ["hKAfterNine","simpa only [hKBackAfter,Nat.mul_one] using hKAfter.2.2.2.2.2.2.2.1"],
    ["hMGAfterSmall","simpa only [hKAfterNine,hMNine.1,hMNine.2.1,hMNine.2.2,Nat.add_zero] using hMGAfter"],
    ["hCOne","simpa only [hJZero,hLowLast.2.1,hBackLast.2.1,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hJGLast"],
    ["hBBounds","simpa only [hLowLast.2.2] using hCAtLast.2.2.2.2.2.1"],
    ["hBBounds","simpa only [hLowLast.2.2,hBackLast.2.2,Nat.add_zero] using hCGLast"],
    ["hFBounds","simpa only [hNextPorts.2.2.2.2.2.2.2.1] using hBAtLast.2.2.2.2.2.1"],
    ["hFBounds","simpa only [hNextPorts.2.2.2.2.2.2.2.1,hNextPorts.2.2.2.2.2.2.2.2.2.2.2,Nat.add_zero] using hBGLast"]
  ];fixedProofs.forEach(([n,t],j)=>has("normalized_proof."+n+"."+j,factRegion(cp,n),t));
  has("Jzero.Classical_scope",factRegion(cp,"hJZero"),"apply Classical.byContradiction");
  has("Jzero.assumed_negation",factRegion(cp,"hJZero"),"intro hNotZero");
  const lowLastFields=["hNextPorts.2.2.2.2.1","hNextPorts.2.2.2.2.2.1","hNextPorts.2.2.2.2.2.2.1"];
  const backLastFields=["hNextPorts.2.2.2.2.2.2.2.2.1","hNextPorts.2.2.2.2.2.2.2.2.2.1","hNextPorts.2.2.2.2.2.2.2.2.2.2.1"];
  lowLastFields.forEach((x,j)=>sameI("last_low_projection."+j,proj(x),seq(env.hLowLast,3)[j]));
  backLastFields.forEach((x,j)=>sameI("last_back_projection."+j,proj(x),seq(env.hBackLast,3)[j]));
  const rayActual=["hMAfterNine.1","hKAfterNine","hMNine.2.1","hMAfterNine.2.2","hKBackAfter"];
  const rayVars={m:"m",k:"k",N:"N",i:"(i+3)"};
  rayActual.forEach((x,j)=>sameI("ray.hypothesis."+j,proj(x),X.subst(rb[9+j].type,rayVars)));
  sameI("ray.room_at_same_index",env.hRoom,X.subst(rb[8].type,{...rayVars,i:"i+3"}));
  const outFields=["hMPreviousZero.1","hMPreviousZero.2","hMLowLast","hMNine.1","hMNine.2.2","hLast.1","hJZero","hCOne","hBBounds.1","hBBounds.2","hFBounds.1","hFBounds.2"];
  const outTypes=seq(X.project(cs.result,[1]),12);
  outFields.forEach((x,j)=>sameI("core.final_field."+j,proj(x),outTypes[j]));
  sameI("core.eight_carry_projection",proj("hNextPorts.2.2.2.2"),X.project(cs.result,[2]));
  same("core.final_constructor",cp.slice(cp.lastIndexOf("  exact ⟨⟨")),"exact ⟨⟨"+outFields.join(",")+"⟩,hNextPorts.2.2.2.2⟩");
  sameI("matched_ten.first_type",env.hMNine,"m (i+2)=9 ∧ carry m (i+3)=0 ∧ backCarry m N (i+2)=1");
  sameI("matched_ten.second_type",env.hMAfterNine,"m (i+3)=9 ∧ carry m (i+4)=0 ∧ backCarry m N (i+3)=1");
  for(const e of [...cp.matchAll(/\b(h[A-Za-z0-9_]+)(\.[12])+/g)]){const v=e[0],base=e[1];ck("projection_base."+v,!!env[base],{base});proj(v);}

function gcdInt(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const r=a%b;a=b;b=r;}return a;}
  function floorDiv(a,b){if(b<=0n)throw Error("nonpositive divisor");return a>=0n?a/b:-((-a+b-1n)/b);}
  function addPoly(a,b){return a.map((v,i)=>v+b[i]);}
  function scalePoly(a,k){return a.map(v=>v*k);}
  function subPoly(a,b){return addPoly(a,scalePoly(b,-1n));}
  function constantPoly(vars,c){return [...vars.map(()=>0n),BigInt(c)];}
  function arith(raw,vars){
    const s=raw.replace(/\s+/g,""),tokens=s.match(/[A-Za-z_][A-Za-z0-9_]*|\d+|[()+*]/g)||[];
    if(tokens.join("")!==s)throw Error("Scalar arithmetic token "+raw);
    let at=0;
    function atom(){const t=tokens[at++];if(t==="("){const p=sum();if(tokens[at++]!==")")throw Error("arithmetic close");return p;}if(/^\d+$/.test(t||""))return constantPoly(vars,t);const j=vars.indexOf(t);if(j<0)throw Error("Unknown scalar variable "+t);const p=constantPoly(vars,0);p[j]=1n;return p;}
    function prod(){let p=atom();while(tokens[at]==="*"){at++;const q=atom(),pc=p.slice(0,-1).every(v=>v===0n),qc=q.slice(0,-1).every(v=>v===0n);if(!pc&&!qc)throw Error("Nonlinear scalar expression");p=pc?scalePoly(q,p[p.length-1]):scalePoly(p,q[q.length-1]);}return p;}
    function sum(){let p=prod();while(tokens[at]==="+"){at++;p=addPoly(p,prod());}return p;}
    const p=sum();if(at!==tokens.length)throw Error("Unused scalar tokens");return p;
  }
  function splitMaybe(s,op){try{return X.split(s,op);}catch(e){if(String(e).includes("Missing top-level"))return null;throw e;}}
  function formula(s,vars){
    s=X.strip(s);for(const op of["∨","∧"]){const p=splitMaybe(s,op);if(p)return{op,left:formula(p[0],vars),right:formula(p[1],vars)};}
    let depth=0;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;else if(depth===0&&["=","≤","<"].includes(s[i]))return{op:s[i],left:arith(s.slice(0,i),vars),right:arith(s.slice(i+1),vars),text:s};}
    throw Error("Unknown scalar proposition "+s);
  }
  function dnfJoin(a,b){const o=[];for(const x of a)for(const y of b)o.push([...x,...y]);return o;}
  function asDNF(p,truth){
    if(p.op==="∧"||p.op==="∨"){const and=truth?p.op==="∧":p.op==="∨";const a=asDNF(p.left,truth),b=asDNF(p.right,truth);return and?dnfJoin(a,b):[...a,...b];}
    const d=subPoly(p.right,p.left),one=constantPoly(p.left.slice(0,-1),-1);
    if(p.op==="=")return truth?[[d,scalePoly(d,-1n)]]:[[addPoly(d,one)],[addPoly(scalePoly(d,-1n),one)]];
    if(p.op==="≤")return truth?[[d]]:[[addPoly(scalePoly(d,-1n),one)]];
    if(p.op==="<")return truth?[[addPoly(d,one)]]:[[scalePoly(d,-1n)]];
    throw Error("Unknown relation");
  }
  function showPoly(p,vars){return{coefficients:Object.fromEntries(vars.map((v,i)=>[v,p[i].toString()]).filter(([,c])=>c!=="0")),constant:p[p.length-1].toString(),relation:">=0"};}
  function roundPoly(p){let g=0n;for(const c of p.slice(0,-1))g=gcdInt(g,c);return g>1n?[...p.slice(0,-1).map(c=>c/g),floorDiv(p[p.length-1],g)]:p;}
  function canonicalPolys(list){
    const m=new Map();
    for(const raw of list){
      const p=roundPoly(raw),allzero=p.slice(0,-1).every(c=>c===0n);
      if(allzero&&p[p.length-1]>=0n)continue;
      const key=p.slice(0,-1).join(","),old=m.get(key);
      if(!old||p[p.length-1]<old[old.length-1])m.set(key,p);
    }
    return [...m.entries()].sort((a,b)=>(a[0]<b[0]?-1:a[0]>b[0]?1:0)).map(x=>x[1]);
  }
  function proveInfeasible(raw,vars){
    let ps=canonicalPolys(raw),active=vars.map((_,i)=>i);const steps=[];
    for(;;){
      const contradiction=ps.find(p=>p.slice(0,-1).every(v=>v===0n)&&p[p.length-1]<0n);
      if(contradiction)return{proved:true,contradiction:showPoly(contradiction,vars),steps};
      if(active.length===0)return{proved:false,residual:ps.map(p=>showPoly(p,vars)),steps};
      const choices=active.map(i=>{
        const unary=ps.filter(p=>p.slice(0,-1).every((v,j)=>j===i||v===0n));
        const lows=unary.filter(p=>p[i]>0n).map(p=>-floorDiv(p[p.length-1],p[i]));
        const highs=unary.filter(p=>p[i]<0n).map(p=>floorDiv(p[p.length-1],-p[i]));
        const low=lows.length?lows.reduce((a,b)=>a>b?a:b):null,high=highs.length?highs.reduce((a,b)=>a<b?a:b):null;
        return{i,positive:ps.filter(p=>p[i]>0n).length,negative:ps.filter(p=>p[i]<0n).length,constant:low!==null&&high!==null&&low>=high};
      }).sort((a,b)=>Number(b.constant)-Number(a.constant)||a.i-b.i);
      const c=choices[0],pos=ps.filter(p=>p[c.i]>0n),neg=ps.filter(p=>p[c.i]<0n),zero=ps.filter(p=>p[c.i]===0n),next=zero.slice();
      for(const a of pos)for(const b of neg)next.push(addPoly(scalePoly(a,-b[c.i]),scalePoly(b,a[c.i])));
      const before=ps.length;ps=canonicalPolys(next);active=active.filter(i=>i!==c.i);
      steps.push({variable:vars[c.i],input_count:before,positive_count:pos.length,negative_count:neg.length,nonnegative_combinations:pos.length*neg.length,rounded_remaining:ps.map(p=>showPoly(p,vars))});
      if(ps.length>4000)throw Error("Independent elimination size limit");
    }
  }

  
  function abs(s){return norm(s);}
  function prove(id,positive,target,bits=[]){
    const es=[...positive,target].map(abs),vars=[...new Set(es.flatMap(s=>s.match(/[A-Za-z_][A-Za-z0-9_]*/g)||[]))].sort();
    let clauses=[[]];for(const h of positive)clauses=dnfJoin(clauses,asDNF(formula(abs(h),vars),true));clauses=dnfJoin(clauses,asDNF(formula(abs(target),vars),false));
    const actualBits=bits.map(abs);for(const b of actualBits)ck("math."+id+".binary_bound_"+b,positive.some(h=>abs(h)===b+"≤1"),{variable:b});
    let cases=[{}];for(const b of actualBits)cases=cases.flatMap(c=>[{...c,[b]:0},{...c,[b]:1}]);
    const naturals=vars.map((_,i)=>{const p=constantPoly(vars,0);p[i]=1n;return p;}),runs=[];
    for(const choice of cases)for(let ci=0;ci<clauses.length;ci++){
      const raw=[...naturals,...clauses[ci]].map(p=>{const r=p.slice();for(const[v,val]of Object.entries(choice)){const j=vars.indexOf(v);r[r.length-1]+=r[j]*BigInt(val);r[j]=0n;}return r;}),proof=proveInfeasible(raw,vars);
      ck("math."+id+"."+runs.length,proof.proved,{binary_case:choice,counterexample_clause:ci,contradiction:proof.contradiction,steps:proof.steps.length});
      runs.push({binary_case:choice,counterexample_clause:ci,initial:canonicalPolys(raw).map(p=>showPoly(p,vars)),...proof});
    }
    mathChecks.push({id,positive,target,complete_binary_partition:actualBits,variables:vars,runs});return target;
  }




  function logicNat(s){const z=splitMaybe(X.strip(s),"≠");return z?"("+z[0]+"<"+z[1]+" ∨ "+z[1]+"<"+z[0]+")":s;}
  function beginScalar(name){
    const spec=specifications[name],sig=scalarSigs[name],bs=H.binders(sig.header,name),initial=bs.slice(spec.vars.length).map(v=>v.type),known=new Map(),steps=[];
    function add(p,from){known.set(norm(p),{proposition:p,from});for(const q of flatParts(p))known.set(norm(q),{proposition:q,from});}
    initial.forEach((p,j)=>add(p,"hypothesis."+j));
    function derive(label,selected,target,bits=[]){
      const actual=selected.map(p=>{const f=known.get(norm(p));ck("scalar_registry."+name+"."+label+"."+norm(p),!!f,{required:p});return f.proposition;});
      prove(name+"."+label,actual.map(logicNat),logicNat(target),bits);
      steps.push({label,selected:actual,target,source_dependencies:selected.map(p=>known.get(norm(p)).from)});add(target,label);
    }
    function finish(){
      const pieces=flatParts(sig.result);
      pieces.forEach((p,j)=>ck("scalar_complete."+name+"."+j,known.has(norm(p)),{result:p,source:known.get(norm(p))?.from}));
      newScalarProofs.push({name,complete_contract:sig.type,initial_hypotheses:initial,steps,result:sig.result,all_return_fields_established:true});
    }
    return{derive,finish};
  }
  const roomTarget="p+1=i ∧ i<N ∧ p<N ∧ i+1<N ∧ i+2<N ∧ i<N+1 ∧ i+1<N+1 ∧ i+2<N+1 ∧ i+3<N+1 ∧ 0<i+1 ∧ 0<i+2 ∧ 0<i+3 ∧ i=i ∧ i+1=i+1 ∧ i+2=i+2";
  prove("small_room_indices.positive_predecessor",["i=p+1","i+3<N"],roomTarget);
  newScalarProofs.push({name:"small_room_indices",complete_contract:scalarSigs.small_room_indices.type,normalization:{positive_index:"0<i gives a unique Nat predecessor p with i=p+1",replacements:{"i-1":"p","(i+1)-1":"i","(i+2)-1":"i+1","(i+3)-1":"i+2"},normalized_target:roomTarget},all_return_fields_established:true});
  {
    const {derive:d,finish}=beginScalar("narrow_five_current_ports");
    d("B_low",["b+bb≤9","10*bn≤b"],"b≤9 ∧ bn=0");
    d("B_value",["5+10*bn=2*b+bb","bn=0","bb≤1"],"b=2 ∧ bb=1",["bb"]);
    d("C_affine",["b+10*(cn+1)=2*c+1+cb","b=2","cb≤1"],"cb=1 ∧ c=5+5*cn",["cb"]);
    d("C_low",["10≤c+cb","cb=1","c=5+5*cn","cn≤1"],"cn=1");
    d("C_value",["cn=1","c=5+5*cn"],"c=10");
    d("J_affine",["c+10*(jn+1)=2*j+jb","c=10","jb≤1"],"jb=0 ∧ j=10+5*jn",["jb"]);
    d("J_low",["j=10+5*jn","j≤10*jn+9","jn≤1"],"jn=1");
    d("J_value",["j=10+5*jn","jn=1"],"j=15");
    d("K_low",["j+10*kn=2*k+1+kb","j=15","k+kb≤9"],"kn=0");
    d("K_value",["j+10*kn=2*k+1+kb","j=15","kn=0","kb≤1"],"k=7 ∧ kb=0",["kb"]);
    finish();
  }
  {
    const {derive:d,finish}=beginScalar("narrow_four_thirteen_matched");
    d("previous_phase",["p=4 ∨ p=13","pl≤1","l≤1","pb≤1","b≤1","10*l≤p+pl","p+pl≤10*l+9","10*pb≤p+b","p+b≤10*pb+9"],"l=pb ∧ p=4+9*pb",["l","pb"]);
    d("balance",["7+10*(n+pb)=m+p+l+b","l=pb","p=4+9*pb"],"m+b=3+10*n");
    d("current_phase",["m+b=3+10*n","n≤1","b≤1","bn≤1","10*b≤m+bn","m+bn≤10*b+9"],"m=3+9*b ∧ n=b",["n","b"]);
    finish();
  }
  {
    const {derive:d,finish}=beginScalar("narrow_two_next_ports");
    d("B_affine",["2+10*(bn+1)=2*b+bb","bb≤1"],"bb=0 ∧ b=6+5*bn",["bb"]);
    d("B_low",["b=6+5*bn","bb=0","10≤b+bb","bn≤1"],"bn=1");
    d("B_value",["b=6+5*bn","bn=1"],"b=11");
    d("C_affine",["b+10*(cn+1)=2*c+1+cb","b=11","cb≤1"],"cb=0 ∧ c=10+5*cn",["cb"]);
    d("C_low",["c=10+5*cn","c+1≤10*cn+9","cn≤1"],"cn=1");
    d("C_value",["c=10+5*cn","cn=1"],"c=15");
    d("J_low",["c+10*jn=2*j+1+jb","c=15","j+jb≤9"],"jn=0");
    d("J_value",["c+10*jn=2*j+1+jb","c=15","jn=0","jb≤1"],"j=7 ∧ jb=0",["jb"]);
    d("K_low",["k+kb≤9","10*kn≤k"],"kn=0");
    d("K_value",["j+10*kn=2*k+kb","j=7","kn=0","kb≤1"],"k=3 ∧ kb=1",["kb"]);
    finish();
  }
  {
    const {derive:d,finish}=beginScalar("narrow_following_matched_zero");
    d("balance",["p=3+9*pb","pl=pb","3+10*(n+pb)=m+p+pl+b"],"m+b=10*n");
    d("phase",["m+b=10*n","n≤1","b≤1","bn≤1","10*b≤m+bn","m+bn≤10*b+9"],"m=9*b ∧ n=b",["n","b"]);
    finish();
  }
  for(const name of["narrow_last_bound","narrow_previous_zero","narrow_bounded_nonzero_one","narrow_ten_one_back","narrow_nine_from_one_back","narrow_zero_output","narrow_one_output","narrow_four_output"]){
    const {derive:d,finish}=beginScalar(name),spec=specifications[name],hyp=spec.hyp.flatMap(flatParts);
    d("complete_contract",hyp,spec.result,name==="narrow_ten_one_back"?["b"]:[]);finish();
  }
  eq("mathematical_new_helper_inventory",newScalarProofs.map(v=>v.name),fresh);


  const outcome=[
    ["selected_identity","Selected source c9de104c and unchanged audit c49a303d are bound to complete exact bytes. The reversible delta reconstructs the complete earlier d26c9b source."],
    ["public_interfaces","Both full30 public declarations, their bodies, all 60 explicit arguments, and the entire imported audit remain literal."],
    ["core_contract","The private core retains its complete original domain and paired result. The strict i+3<N room and the original M-map domain r<N are preserved."],
    ["unchanged_primitives","All six earlier private helper declarations remain byte-identical. Their prior source review is reused without executing an earlier suite."],
    ["thirteen_new_contracts","Every one of the thirteen added pure-Nat helper contracts is independently checked, including all hypotheses, complete results, and the stated case partitions."],
    ["current_ports","The current F=5 frame forces K/J/C/B=7/15/10/2 with next lows 0/1/1/0 and reflected carries 0/0/1/1. All twelve outputs are retained."],
    ["previous_matched_phase","The previous M=4 or13 alternatives both yield the same matched relation M_i=3+9*backM_i with the next low carry equal to that reflected carry."],
    ["following_ports","The F-next=2 frame forces K/J/C/B=3/7/15/11 with next lows 0/0/1/1 and reflected carries 1/0/0/0."],
    ["following_matched_zero","The following M relation remains M_next=9*backM_next with the next low carry equal to that bit. No free bit is silently assigned before the later bound is applied."],
    ["source_specializations","Current and next column constraints are checked field by field against the scalar contracts, with exact low/back substitutions and literal i+1/i+2 normalization."],
    ["source_projections","The complete previous/current M constraint tuples, all carry projections, every scalar call, and the final twelve-value/eight-carry assembly are checked."],
    ["room_transport","The new room helper supplies every positive-index and strict-width obligation through i+3. The predecessor rewrites use 0<i; no additional caller hypothesis is introduced."],
    ["imported_bounds","Both exact full10 adjacent-bound applications and the full19 nongrowing bound are checked against their complete source interfaces on the same M/K/J/C/B rows."],
    ["zero_predecessor","The full19 result K_last=10 and the matched-previous bound force the preceding M value and reflected carry to zero. The low-carry equality is transported by explicit transitivity."],
    ["matched_nines","Both later matched-nine facts use the unchanged narrow_matched_ten helper with the exact reflected inequalities and indices."],
    ["ray_application","The J_last=1 case constructs the same M=K=9 row with low carry zero and both reflected carries one. The existing full14 finite ray receives the original M map and the explicit strict room at i+3."],
    ["small_output_interval","After J_last=0, the new small output lemmas establish C_last<=1, B_last in1..4, and F_last in3..10 with all relevant next reflected bits bounded."],
    ["arithmetic_method","Independent exact integer-inequality certificates establish the new scalar implications. Each derived premise is linked to an original helper hypothesis or an earlier proved step."],
    ["historical_native_failure","The earlier d26c9b attempt failed its RSS limit with empty output streams. The stalled declaration is unknown. Its recorded charge and remaining budget are preserved without a new execution or custody verdict."],
    ["compilation_scope","The repaired core contains no omega call, while arithmetic remains in the narrow private helpers. This structural fact is not a compilation, runtime, or performance-success claim."],
    ["author_separation","No author builder/checker/scalar runner, historical suite, graph, or DATA producer is executed. The 14.71MB author report is neither fetched whole nor used as a proof oracle."],
    ["review_scope","This receipt covers the selected repair at source/API/math level. It does not change runtime objects, activate a retry, review a new actual24 consumer, or assert actual196 reachability."]
  ];
  outcome.forEach(([id,statement])=>findings.push({id,statement}));
  ck("all_checks_pass",checks.every(x=>x.status==="PASS"));
  return{
    schema:"p196-small60-decomposition-independent-review-v1",
    status:"PASS_SOURCE_ONLY_UNCOMPILED",
    scope:I.scope,
    exact_input_files:Object.fromEntries(Object.entries(I.files).map(([k,v])=>[k,v.pin])),
    metrics:{checks:checks.length,findings:findings.length,public_endpoints:2,arities:[30,30],explicit_arguments:60,new_scalar_contracts:newScalarProofs.length,unchanged_private_declarations:oldPrivate.length,source_applications:apps.length,projection_checks:projections.length,universal_implications:mathChecks.length,negated_clauses:mathChecks.reduce((n,x)=>n+x.runs.length,0),source_corrections:0,audit_corrections:0,author_program_executions:0,old_suite_executions:0,native_executions:0},
    contracts,source_applications:apps,projection_types:projections,
    new_scalar_contract_proofs:newScalarProofs,mathematical_implications:mathChecks,
    checks,findings,reused_scope:I.reuse,limits:I.limits,
    preserved_native_failure:{source:fail.source.git_blob,result:U.pin(F.failure),status:fail.status,limit_reason:fail.results[0].limit_reason,stalled_declaration:"UNKNOWN",charged_active:fail.active_seconds,charged_cleanup:fail.cleanup_seconds,remaining_active:bi.scope.remaining_active,remaining_cleanup:bi.scope.remaining_cleanup,new_native_execution:false},
    reviewer_history:I.reviewer_history
  };
}
