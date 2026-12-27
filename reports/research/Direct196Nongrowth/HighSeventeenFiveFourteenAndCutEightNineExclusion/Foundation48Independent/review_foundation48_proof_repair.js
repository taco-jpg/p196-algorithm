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


function reviewFoundation48ProofRepair(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
  function norm(s){return X.strip(s).replace(/\s+/g,"");}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,s.includes(t),{required:t});}
  function argsAt(s,n,num){let at=s.indexOf(n);if(at<0)throw Error("Missing call "+n);let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Call close "+n);}if(st.pop()!==C[c])throw Error("Call delimiters "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}throw Error("Incomplete call "+n);}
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
    return{call:name,arguments:bs.map((b,i)=>({position:i+1,name:b.name,type:b.type,argument:got[i]})),return_type:signature.result};
  }


  const pins={};
  for(const[k,e]of Object.entries(I.files)){ck("input."+k+".raw",typeof e.raw==="string");const p=U.pin(e.raw);for(const n of["bytes","sha256","git_blob"])eq("input."+k+"."+n,p[n],e[n]);F[k]=e.raw;pins[k]=p;}
  const fixed={source:"a6ec95bf3028cd7cd68dfe0cf1f006cb044ca32a",audit:"fd2ec9bd06d0a2c90f1867a4c518baf512ce1cd5",originalSource:"db6712efe403511e380765419467b6901d21a6b0",reproduction:"5b535931279d2d4194a61a4e653ba1c2d873ab3e",correction:"c4d188124fea1bcef11f7a17fd5755c332c1e1f5",metadata:"d20a1d28ddcb0245fdd018062a13630fe214be3b",buildInput:"c8559f005555d61bd8ddbaf19dd261f093eaaeba",authorReport:"c589410b802cbb65ec601d283f4bcd03b1d79909",nativeResult:"49ef7766cf905cfa7e696d0444535501b50a6a64",nativeEvidence:"6def391c387afcf9b26a20410749c5d45344ac73",prior781Reproduction:"3cca802d70a56a386b56924542f6daf92a2afb98",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",helperSource:"b8ee830629c99adb91e7859cc9284e8f2bbce729"};
  for(const[k,v]of Object.entries(fixed))eq("fixed."+k,pins[k].git_blob,v);
  const ns="P196.Direct196Nongrowth.HighSeventeenOneThreeLast",names=["after_fifteen_nine_small_d","three_growing_six_fifteen_lower"];
  eq("publics",publics(F.source),names);eq("imports",imports(F.source),["P196.Foundations.LychrelDigitSums"]);eq("old_imports_unchanged",imports(F.source),imports(F.originalSource));
  has("source.lexical_open",F.source,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
  for(const x of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])has("option."+x,F.source,x);
  ck("source.no_unchecked_proofs",!/\b(?:sorry|admit|native_decide|axiom|unsafe|by_contra)\b/.test(F.source));
  const helpers=["back_bit","growing_balance","nongrowing_balance","column_constraints"];
  for(const n of helpers){eq("original_helper."+n,H.block(F.source,n),H.block(F.originalSource,n));eq("held_helper."+n,H.block(F.source,n),H.block(F.helperSource,n));}
  const scalarNames=["narrow_zero_back_upper","narrow_sv_cases","narrow_fifteen_back","narrow_fifteen_lower","narrow_sv_exact","narrow_sv_finish","narrow_q_cases","narrow_r_3","narrow_r_12","narrow_u_11","narrow_u_15","narrow_d_5","narrow_d_7","narrow_previous_nine","narrow_column_upper","narrow_growing_lower","narrow_small_low","narrow_a_map","narrow_e_finish"];
  eq("private_inventory",privates(F.source),[...helpers,...scalarNames]);
  const correction=JSON.parse(F.correction);eq("correction.old",correction.old_source,pins.originalSource);eq("correction.current",correction.new_source,pins.source);eq("correction.audit",correction.audit_unchanged,pins.audit);
  eq("correction.span_count",correction.changes.length,2);
  let forward=F.originalSource;for(const[c,x]of correction.changes.entries()){eq("correction.forward_unique."+c,forward.split(x.before).length-1,1);forward=forward.replace(x.before,x.after);}
  eq("correction.whole_forward",forward,F.source);
  let inverse=F.source;for(const[c,x]of correction.changes.slice().reverse().entries()){eq("correction.inverse_unique."+c,inverse.split(x.after).length-1,1);inverse=inverse.replace(x.after,x.before);}
  eq("correction.whole_inverse",inverse,F.originalSource);
  const exs=auditExamples(F.audit),endpoints=[],applications=[];
  eq("audit.count",exs.length,2);eq("audit.import",imports(F.audit),[ns]);
  const arities=[29,19],sigs=names.map(n=>H.signature(F.source,n));
  names.forEach((n,i)=>{
    const sig=sigs[i],old=H.signature(F.originalSource,n),bs=H.binders(sig.header,n);
    eq("header.literal."+n,sig.header,old.header);eq("result.literal."+n,sig.result,old.result);eq("arity."+n,bs.length,arities[i]);
    const es=H.signature(exs[i],"",true);same("audit.type."+n,es.type,sig.type);
    applications.push(application("audit."+n,exs[i],ns+"."+n,sig,bs.map(b=>b.name)));
    eq("audit.applied_body."+n,exs[i].slice(es.header.length).trim(),":= by\n  exact "+ns+"."+n+" "+bs.map(b=>b.name).join(" "));
    has("audit.print."+n,F.audit,"#print axioms "+ns+"."+n);has("source.print."+n,F.source,"#print axioms "+n);
    endpoints.push({name:n,arity:bs.length,header:sig.header,result:sig.result,binders:bs});
  });
  const b29=body(F.source,names[0]),b19=body(F.source,names[1]);
  for(const[n,expr]of[["hiN","i<N"],["hiS","i<N+1"],["hiPrev","i-1<N"],["hPred","i-1+1=i"]]){
    has("cached29."+n,b29,"have "+n+" : "+expr+" := by omega");ck("cached29.before_context."+n,b29.indexOf("have "+n+" ")<b29.indexOf("have hDI "));
  }
  for(const[n,expr]of[["hiA","i<L+1"],["hiANext","i+1<L+1"],["hiENext","i+1<L+2"],["hiNextPos","0<i+1"],["hPred","(i+1)-1=i"]]){
    has("cached19."+n,b19,"have "+n+" : "+expr+" := by omega");ck("cached19.before_context."+n,b19.indexOf("have "+n+" ")<b19.indexOf("have hFNext "));
  }
  ck("public29.no_large_context_omega",!/\bomega\b/.test(b29.slice(b29.indexOf("have hDI "))));
  ck("public19.no_large_context_omega",!/\bomega\b/.test(b19.slice(b19.indexOf("have hFNext "))));
  const meta=JSON.parse(F.metadata),build=JSON.parse(F.buildInput),rep=JSON.parse(F.reproduction),prior=JSON.parse(F.prior781Reproduction);
  eq("metadata.current_source",meta.source,pins.source);eq("metadata.audit",meta.audit,pins.audit);eq("metadata.status",meta.status,"SOURCE_ONLY_UNCOMPILED");
  eq("metadata.arities",meta.endpoints.map(e=>e.arity),arities);eq("build.arities",build.endpoints.map(e=>e.arity),arities);
  for(let i=0;i<2;i++){
    eq("metadata.header."+i,meta.endpoints[i].header,sigs[i].header);eq("metadata.arguments."+i,meta.endpoints[i].arguments,endpoints[i].binders.map(x=>x.name));
    eq("build.public_literal."+i,H.block(build.endpoints[i].declaration,names[i]),H.block(F.source,names[i]));has("build.complete_declaration."+i,F.source,build.endpoints[i].declaration);
  }
  eq("reproduction.current_source",rep.source,pins.source);eq("reproduction.audit",rep.audit,pins.audit);eq("reproduction.native",rep.new_native_calls,0);
  eq("prior781.original_source",prior.current.last.source,pins.originalSource);eq("prior781.audit",prior.current.last.audit,pins.audit);eq("prior781.status",prior.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  const native=JSON.parse(F.nativeResult),evidence=JSON.parse(F.nativeEvidence);
  eq("historical.native_stage_count",native.results.length,1);eq("historical.native_kind",native.results[0].kind,"compile");eq("historical.native_limit",native.results[0].limit_reason,"MODULE_AGGREGATE_WALL_LIMIT");
  eq("historical.native_seconds",native.results[0].elapsed_seconds,179.86227541699918);eq("historical.native_no_object",native.objects,{});
  eq("historical.no_stdout",native.results[0].stdout,"");eq("historical.no_stderr",native.results[0].stderr,"");eq("historical.no_axiom_reports",native.results[0].axiom_reports,[]);
  eq("historical.evidence_filecount",Object.keys(evidence.files).length,16);
  for(const[path,e]of Object.entries(evidence.files)){
    ck("historical.raw."+path,typeof e.content==="string");
    const p=U.pin(e.content);for(const k of["bytes","sha256","git_blob"])eq("historical.pin."+path+"."+k,p[k],e[k]);
  }
  eq("historical.original_source_raw",evidence.files["sources/P196/Direct196Nongrowth/HighSeventeenOneThreeLast.lean"].content,F.originalSource);
  eq("historical.audit_raw",evidence.files["sources/ImportedAudits/HighSeventeenOneThreeLastAudit.lean"].content,F.audit);
  eq("historical.result_raw",evidence.files["NATIVE_RESULT.json"].content,F.nativeResult);
  const scalarSpecs=scalarNames.map(name=>{
    const block=H.block(F.source,name).replace(/^private /,""),sig=H.signature(block,name),binders=H.binders(sig.header,name);
    const variables=binders.filter(x=>x.type==="Nat").map(x=>x.name),hypotheses=binders.filter(x=>x.type!=="Nat");
    ck("scalar."+name+".private_closed",variables.length>0&&hypotheses.length>0);
    ck("scalar."+name+".omega_only",/omega/.test(block)&&!/native_decide|sorry|admit|axiom/.test(block));
    return{name,signature:sig,variables,hypotheses,result:sig.result,body:block.slice(sig.header.length)};
  });


  // Independent universal linear-implication checker for the 19 new scalar lemmas.
  // Fourier elimination uses nonnegative integer combinations. GCD division rounds
  // the constant downward, a sound cut because every remaining variable is integer.
  // Explicit <=1 natural variables are split into their two exact possible values.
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
      const choices=active.map(i=>({i,positive:ps.filter(p=>p[i]>0n).length,negative:ps.filter(p=>p[i]<0n).length})).sort((a,b)=>a.i-b.i);
      const c=choices[0],pos=ps.filter(p=>p[c.i]>0n),neg=ps.filter(p=>p[c.i]<0n),zero=ps.filter(p=>p[c.i]===0n),next=zero.slice();
      for(const a of pos)for(const b of neg)next.push(addPoly(scalePoly(a,-b[c.i]),scalePoly(b,a[c.i])));
      const before=ps.length;ps=canonicalPolys(next);active=active.filter(i=>i!==c.i);
      steps.push({variable:vars[c.i],input_count:before,positive_count:pos.length,negative_count:neg.length,nonnegative_combinations:pos.length*neg.length,rounded_remaining:ps.map(p=>showPoly(p,vars))});
      if(ps.length>4000)throw Error("Independent elimination size limit");
    }
  }
  const scalarProofs=[];
  for(const spec of scalarSpecs){
    const vars=spec.variables,hyps=spec.hypotheses.map(h=>({name:h.name,type:h.type,ast:formula(h.type,vars)})),goal=formula(spec.result,vars);
    const bitVars=vars.filter(v=>hyps.some(h=>norm(h.type)===v+"≤1"));
    let bitCases=[{}];for(const v of bitVars)bitCases=bitCases.flatMap(c=>[{...c,[v]:0},{...c,[v]:1}]);
    let counterexamples=[[]];for(const h of hyps)counterexamples=dnfJoin(counterexamples,asDNF(h.ast,true));counterexamples=dnfJoin(counterexamples,asDNF(goal,false));
    const natural=vars.map((v,i)=>{const p=constantPoly(vars,0);p[i]=1n;return p;}),runs=[];
    for(let bi=0;bi<bitCases.length;bi++)for(let ci=0;ci<counterexamples.length;ci++){
      const assignment=bitCases[bi];
      const substituted=[...natural,...counterexamples[ci]].map(raw=>{
        const p=raw.slice();for(const[v,k]of Object.entries(assignment)){const i=vars.indexOf(v);p[p.length-1]+=p[i]*BigInt(k);p[i]=0n;}return p;
      });
      const proof=proveInfeasible(substituted,vars);
      ck("scalar.universal."+spec.name+"."+bi+"."+ci,proof.proved,{bit_case:assignment,counterexample_clause:ci,contradiction:proof.contradiction,elimination_steps:proof.steps.length});
      runs.push({bit_case:assignment,counterexample_clause:ci,initial_constraints:canonicalPolys(substituted).map(p=>showPoly(p,vars)),...proof});
    }
    scalarProofs.push({name:spec.name,variables:vars,hypotheses:hyps.map(({name,type})=>({name,type})),result:spec.result,complete_natural_bit_partition:bitVars,counterexample_DNF_count:counterexamples.length,case_count:bitCases.length,runs});
  }
  eq("all_scalar_implications_proved",scalarProofs.map(x=>x.name),scalarNames);
  ck("unbounded_scalars_are_not_sampled",scalarProofs.every(x=>x.runs.every(r=>r.proved)));


  // Resolve every scalar application and every new conjunction projection on
  // the exact actual column expressions used by the two public proofs.
  function seq(x,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(x,"∧");out.push(X.strip(p[0]));x=p[1];}out.push(X.strip(x));return out;}
  function projection(env,ref){
    const m=ref.match(/^([A-Za-z_][A-Za-z0-9_]*)(\.[12])*$/);if(!m)throw Error("Unsupported proof reference "+ref);
    const parts=ref.split("."),base=env[parts[0]];if(!base)throw Error("Unknown proof reference "+ref);
    return parts.length===1?base:X.project(base,parts.slice(1).map(Number));
  }
  function cc(q,L,p,a){return q+" ("+p+")≤18 ∧ carry "+q+" ("+p+")≤1 ∧ carry "+q+" ("+a+")≤1 ∧ backCarry "+q+" "+L+" ("+p+")≤1 ∧ backCarry "+q+" "+L+" ("+a+")≤1 ∧ 10*carry "+q+" ("+a+")≤"+q+" ("+p+")+carry "+q+" ("+p+") ∧ "+q+" ("+p+")+carry "+q+" ("+p+")≤10*carry "+q+" ("+a+")+9 ∧ 10*backCarry "+q+" "+L+" ("+p+")≤"+q+" ("+p+")+backCarry "+q+" "+L+" ("+a+") ∧ "+q+" ("+p+")+backCarry "+q+" "+L+" ("+a+")≤10*backCarry "+q+" "+L+" ("+p+")+9";}
  function ng(q,t,L){return t+" i+10*(carry "+q+" (i+1)+backCarry "+q+" "+L+" i)=2*"+q+" i+carry "+q+" i+backCarry "+q+" "+L+" (i+1)";}
  function growNext(q,t,L){return t+" (i+1)+10*(carry "+q+" (i+2)+backCarry "+q+" "+L+" i)="+q+" (i+1)+"+q+" i+carry "+q+" (i+1)+backCarry "+q+" "+L+" (i+1)";}
  const applicationEvidence=[],simpaEvidence=[],projectionEvidence=[];
  function makeAtoms(rows){const atoms=[];for(const[q,L]of rows)for(const[tag,ix]of[["P","i-1"],["I","i"],["N","i+1"],["A","i+2"]]){
    const z=q.toUpperCase()+tag;
    atoms.push({term:q+" ("+ix+")",name:z},{term:"carry "+q+" ("+ix+")",name:"L"+z},{term:"backCarry "+q+" "+L+" ("+ix+")",name:"B"+z});
  }return atoms;}
  function abstract(raw,atoms){
    let s=raw.replace(/\s+/g,"");
    const replacements=atoms.flatMap(a=>{const t=a.term.replace(/\s+/g,"");const variants=[t];if(t.endsWith("(i)"))variants.push(t.slice(0,-3)+"i");return variants.map(term=>({term,name:a.name}));}).sort((a,b)=>b.term.length-a.term.length);
    for(const{term,name}of replacements)s=s.split(term).join(name);
    return s;
  }
  function formulaNormalized(raw,env,atoms,rewriteNames=[]){
    const vars=atoms.map(x=>x.name),assign={};
    for(const r of rewriteNames){
      if(["Nat.add_zero","Nat.mul_one","Nat.mul_zero","Nat.zero_add"].includes(r))continue;
      const prop=projection(env,r),ast=formula(abstract(prop,atoms),vars);
      if(ast.op!=="=")throw Error("Non-equality simp reference "+r);
      const left=ast.left,right=ast.right,idx=left.slice(0,-1).findIndex(x=>x===1n);
      if(idx<0||left[left.length-1]!==0n||left.slice(0,-1).some((x,i)=>i!==idx&&x!==0n)||!right.slice(0,-1).every(x=>x===0n))throw Error("Nonconstant simp substitution "+r);
      assign[idx]=right[right.length-1];
    }
    function poly(p){const q=p.slice();for(const[i,v]of Object.entries(assign)){q[q.length-1]+=q[+i]*v;q[+i]=0n;}return q.map(v=>v.toString());}
    function walk(p){return p.op==="∧"||p.op==="∨"?{op:p.op,left:walk(p.left),right:walk(p.right)}:{op:p.op,left:poly(p.left),right:poly(p.right)};}
    return walk(formula(abstract(raw,atoms),vars));
  }
  function premiseTerm(id,term,expected,env,atoms){
    const simple=term.trim();
    const sm=simple.match(/^\(by\s+simpa only \[([^\]]*)\]\s+using\s+([A-Za-z_][A-Za-z0-9_.]*)\)$/);
    if(sm){
      const rewrites=sm[1].split(",").map(x=>x.trim()).filter(Boolean),from=projection(env,sm[2]);
      eq(id+".simpa_equivalence",formulaNormalized(from,env,atoms,rewrites),formulaNormalized(expected,env,atoms));
      simpaEvidence.push({id,source_reference:sm[2],source_type:from,rewrites,target:expected});
    }else{
      const got=projection(env,simple);
      eq(id+".projection_equivalence",formulaNormalized(got,env,atoms),formulaNormalized(expected,env,atoms));
      projectionEvidence.push({id,reference:simple,actual_type:got,expected_type:expected});
    }
  }
  function scalarFact(id,chunk,fact,callee,values,env,atoms){
    const spec=scalarSpecs.find(x=>x.name===callee);if(!spec)throw Error(callee);
    const binders=H.binders(spec.signature.header,callee),at=chunk.indexOf("have "+fact+" ");
    ck(id+".present",at>=0);const args=argsAt(chunk.slice(at),callee,binders.length);
    eq(id+".explicit_argument_count",args.length,binders.length);
    const map={};values.forEach((v,j)=>{same(id+".value."+(j+1),args[j],v);map[spec.variables[j]]="("+v+")";});
    eq(id+".value_count",values.length,spec.variables.length);
    for(let j=values.length;j<binders.length;j++)premiseTerm(id+"."+binders[j].name,args[j],X.subst(binders[j].type,map),env,atoms);
    const result=X.subst(spec.result,map);env[fact]=result;
    applicationEvidence.push({id,fact,callee,arguments:args,result});
    return result;
  }
  function typedSimpa(id,chunk,fact,env,atoms){
    const m=chunk.match(new RegExp("have\\s+"+fact+"\\s*:\\s*([\\s\\S]*?)\\s*:= by\\s+simpa only \\[([^\\]]*)\\]\\s+using\\s+([A-Za-z_][A-Za-z0-9_.]*)"));
    ck(id+".present",!!m);
    premiseTerm(id,"(by simpa only ["+m[2]+"] using "+m[3]+")",m[1],env,atoms);
    env[fact]=m[1];return m[1];
  }
  function directCall(id,chunk,fact,callee,expected){
    const at=chunk.indexOf("have "+fact+" ");ck(id+".present",at>=0);
    const args=argsAt(chunk.slice(at),callee,expected.length);args.forEach((v,i)=>same(id+"."+i,v,expected[i]));
  }
  const env29=Object.fromEntries(endpoints[0].binders.map(x=>[x.name,x.type]));
  const atoms29=makeAtoms([["d","N"],["u","N"],["r","N"],["q","N"],["s","(N+1)"],["v","(N+1)"]]);
  for(const[q,adm,room]of[["d","hd","hiN"],["u","hu","hiN"],["r","hr","hiN"],["q","hq","hiN"],["s","hs","hiS"],["v","hv","hiS"]]){
    const L=["s","v"].includes(q)?"(N+1)":"N",fact="h"+q.toUpperCase()+"I";
    directCall("29.column."+q,b29,fact,"column_constraints",[q,L,"i",adm,room]);env29[fact]=cc(q,L,"i","i+1");
  }
  directCall("29.previous",b29,"hQPreviousBounds","column_constraints",["q","N","(i-1)","hq","hiPrev"]);
  env29.hQPreviousBounds=cc("q","N","i-1","i");has("29.previous_rewrite",b29,"rw [hPred] at hQPreviousBounds");
  for(const[q,t,adm,clock,map,room]of[["d","u","hd","hDNG","hDU","hiN"],["u","r","hu","hUNG","hUR","hiN"],["r","q","hr","hRNG","hRQ","hiN"],["s","v","hs","hSNG","hSV","hiS"]]){
    const L=q==="s"?"(N+1)":"N",fact="h"+q.toUpperCase()+"Map";
    directCall("29.map."+q,b29,fact,"nongrowing_balance",[q,L,"i",adm,room,clock]);
    has("29.map_rewrite."+q,b29,"rw ["+map+" i "+room+"] at "+fact);env29[fact]=ng(q,t,L);
  }
  directCall("29.Q_map",b29,"hQMap","growing_balance",["q","N","i","hq","hi","hiN","hQG"]);
  has("29.Q_map_rewrite",b29,"rw [hQS i hiN] at hQMap");
  env29.hQMap="s i+10*(carry q (i+1)+backCarry q N(i-1))=q i+q(i-1)+carry q i+backCarry q N i";
  has("29.rcases_low",b29,"rcases hLow with ⟨hLD,hLU,hLR,hLQ,hLS,hLV⟩");
  has("29.rcases_back",b29,"rcases hBack with ⟨hBD,hBU,hBR,hBS,hBV⟩");
  seq(env29.hLow,6).forEach((x,i)=>env29[["hLD","hLU","hLR","hLQ","hLS","hLV"][i]]=x);
  seq(env29.hBack,5).forEach((x,i)=>env29[["hBD","hBU","hBR","hBS","hBV"][i]]=x);
  for(const[q,L]of[["d","N"],["u","N"],["s","(N+1)"],["v","(N+1)"]])
    scalarFact("29.back_upper."+q,b29,"h"+q.toUpperCase()+"BackUpper","narrow_zero_back_upper",["("+q+" i)","(backCarry "+q+" "+L+" i)","(backCarry "+q+" "+L+" (i+1))"],env29,atoms29);
  for(const f of["hSLo","hSHi","hSMapSmall"])typedSimpa("29."+f,b29,f,env29,atoms29);
  scalarFact("29.S_local",b29,"hSLocal","narrow_sv_cases",["(s i)","(v i)","(carry s (i+1))","(backCarry s (N+1) (i+1))","(backCarry v (N+1) (i+1))"],env29,atoms29);
  scalarFact("29.Q_previous_back",b29,"hQPreviousBack","narrow_fifteen_back",["(backCarry q N (i-1))","(backCarry q N i)"],env29,atoms29);
  for(const f of["hQMapSmall","hQLo"])typedSimpa("29."+f,b29,f,env29,atoms29);
  scalarFact("29.S_lower",b29,"hSLower","narrow_fifteen_lower",["(s i)","(q i)","(carry q (i+1))","(backCarry q N i)"],env29,atoms29);
  scalarFact("29.S_exact",b29,"hSExact","narrow_sv_exact",["(s i)"],env29,atoms29);
  for(const f of["hVLo","hVHi"])typedSimpa("29."+f,b29,f,env29,atoms29);
  scalarFact("29.SV_finish",b29,"hSV","narrow_sv_finish",["(v i)","(carry s (i+1))","(carry v (i+1))","(backCarry s (N+1) (i+1))","(backCarry v (N+1) (i+1))"],env29,atoms29);
  scalarFact("29.Q_cases",b29,"hQCases","narrow_q_cases",["(q i)","(carry q (i+1))","(backCarry q N i)","(backCarry q N (i+1))"],env29,atoms29);
  for(const f of["hRBackLower","hRHi","hRMapSmall","hUMapSmall","hDLo","hDMapSmall"])typedSimpa("29."+f,b29,f,env29,atoms29);
  const branches=b29.split("\n  · ").slice(1);eq("29.branch_count",branches.length,2);
  const cases=X.split(env29.hQCases,"∨"),outer=seq(sigs[0].result,10),returns=X.split(outer[9],"∨");
  const finalMain=["hSExact","hSV.1","hSV.2.1","hSV.2.2.1","hD.2.1","hU.2.1","hR.2.1","hSV.2.2.2.1","hSV.2.2.2.2"];
  const branchAssemblies=[];
  for(let bi=0;bi<2;bi++){
    const e={...env29},caseName=bi===0?"hThree":"hTwelve";e[caseName]=cases[bi];
    scalarFact("29.branch"+bi+".R",branches[bi],"hR",bi===0?"narrow_r_3":"narrow_r_12",["(r i)","(carry r (i+1))","(backCarry r N (i+1))"],e,atoms29);
    scalarFact("29.branch"+bi+".U",branches[bi],"hU",bi===0?"narrow_u_11":"narrow_u_15",["(u i)","(carry u (i+1))","(backCarry u N (i+1))"],e,atoms29);
    scalarFact("29.branch"+bi+".D",branches[bi],"hD",bi===0?"narrow_d_5":"narrow_d_7",["(d i)","(carry d (i+1))","(backCarry d N (i+1))"],e,atoms29);
    const inner=["hD.1","hU.1","hR.1",caseName+".1","hD.2.2","hU.2.2","hR.2.2",caseName+".2.1",caseName+".2.2"],innerTypes=seq(returns[bi],9);
    finalMain.forEach((ref,i)=>premiseTerm("29.tuple."+bi+"."+i,ref,outer[i],e,atoms29));
    inner.forEach((ref,i)=>premiseTerm("29.case_tuple."+bi+"."+i,ref,innerTypes[i],e,atoms29));
    const term="exact ⟨"+finalMain.join(",")+",Or."+(bi===0?"inl":"inr")+" ⟨"+inner.join(",")+"⟩⟩";
    same("29.exact_tuple_text."+bi,branches[bi].slice(branches[bi].lastIndexOf("    exact ")).trim(),term);
    branchAssemblies.push({branch:bi,main:finalMain,inner,expected_result:returns[bi]});
  }


  const env19=Object.fromEntries(endpoints[1].binders.map(x=>[x.name,x.type]));
  const atoms19=makeAtoms([["f","L"],["a","(L+1)"],["e","(L+2)"],["d","(L+3)"]]);
  for(const[q,L,adm,room]of[["f","L","hf","hRoom"],["a","(L+1)","ha","hiANext"],["e","(L+2)","he","hiENext"]]){
    const fact="h"+q.toUpperCase()+"Next";
    directCall("19.next_column."+q,b19,fact,"column_constraints",[q,L,"(i+1)",adm,room]);env19[fact]=cc(q,L,"i+1","i+2");
  }
  directCall("19.current_A",b19,"hAI","column_constraints",["a","(L+1)","i","ha","hiA"]);env19.hAI=cc("a","(L+1)","i","i+1");
  for(const[q,t,L,adm,room,clock,map]of[["f","a","L","hf","hRoom","hFG","hFA"],["a","e","(L+1)","ha","hiANext","hAG","hAE"],["e","d","(L+2)","he","hiENext","hEG","hED"]]){
    const fact="h"+q.toUpperCase()+"Map";
    directCall("19.growing_map."+q,b19,fact,"growing_balance",[q,L,"(i+1)",adm,"hiNextPos",room,clock]);
    has("19.map_rewrite."+q,b19,"rw ["+map+",hPred] at "+fact);env19[fact]=growNext(q,t,L);
  }
  const changes19=[...b19.matchAll(/\bchange\s+([\s\S]*?)\s+at\s+(h\w+)/g)].map(x=>({fact:x[2],type:x[1]}));
  const oldChanges19=[...body(F.originalSource,names[1]).matchAll(/\bchange\s+([\s\S]*?)\s+at\s+(h\w+)/g)].map(x=>({fact:x[2],type:x[1]}));
  eq("19.change_count",changes19.length,6);eq("19.literal_normalizations_retained",changes19,oldChanges19);
  for(const c of changes19)same("19.normalization."+c.fact,c.type,env19[c.fact]);
  scalarFact("19.A_back_next",b19,"hABackNext","narrow_previous_nine",["(backCarry a (L+1) (i+1))"],env19,atoms19);
  scalarFact("19.A_upper",b19,"hAUpper","narrow_column_upper",["(a (i+1))","(backCarry a (L+1) (i+2))"],env19,atoms19);
  scalarFact("19.A_lower",b19,"hALower","narrow_growing_lower",["(f (i+1))","(a (i+1))","(carry f (i+2))","(backCarry f L (i+1))","(f i)","(carry f (i+1))","(backCarry f L i)"],env19,atoms19);
  scalarFact("19.A_low_next",b19,"hALowNext","narrow_small_low",["(a (i+1))","(carry a (i+2))"],env19,atoms19);
  scalarFact("19.E_exact",b19,"hEExact","narrow_a_map",["(a (i+1))","(e (i+1))","(carry a (i+2))","(backCarry a (L+1) i)","(a i)","(carry a (i+1))","(backCarry a (L+1) (i+1))"],env19,atoms19);
  scalarFact("19.finish",b19,"hFinish","narrow_e_finish",["(a (i+1))","(e (i+1))","(d (i+1))","(carry e (i+2))","(backCarry e (L+2) (i+1))","(backCarry e (L+2) (i+2))"],env19,atoms19);
  const result19=seq(sigs[1].result,9),refs19=["hFinish.1","hFinish.2.1","hALower","hAUpper","hEExact","hABackNext","hFinish.2.2.1","hALowNext","hFinish.2.2.2"];
  refs19.forEach((ref,i)=>premiseTerm("19.final_tuple."+i,ref,result19[i],env19,atoms19));
  const final19="exact ⟨"+refs19.join(",")+"⟩";
  same("19.final_tuple_text",b19.slice(b19.lastIndexOf("  exact ")).trim(),final19);
  const scalarUse=uniq(applicationEvidence.map(e=>e.callee));
  function uniq(xs){return [...new Set(xs)].sort();}
  eq("all_new_scalars_used",scalarUse,scalarNames.slice().sort());
  const findingsText=[
    "The exact repaired source a6ec95 retains both original full29/full19 public headers and complete return types byte-for-byte, and retains the exact imported audit fd2ec9.",
    "The source correction contains two exact replacements: documentation and the private/public proof region. Forward application reproduces the current whole source, and reverse application reconstructs the failed original db6712 exactly.",
    "The module still imports only the exact accepted Foundation module. Its four original column-interface helper bodies are literal copies with unchanged options and lexical namespaces.",
    "All19 new private scalar statements are universally checked over natural numbers by a separate exact linear-implication engine. The checker does not rely on the author's bounded samples.",
    "The scalar checker negates each conclusion, expands its complete logical cases, splits only explicitly bounded natural bits, and proves every counterexample clause infeasible by nonnegative linear combinations and sound integer GCD cuts.",
    "For full29, the S/V reflected upper bounds and nongrowing equation give S<=4 or S9. The previous Q15 growing relation gives S>=5, hence the exact S=V9 frame.",
    "The Q scalar cases preserve exactly Q3 with current reflected0/next low0 or Q12 with current reflected1/next low1. The next reflected Q port remains unassigned.",
    "Separate R/U/D scalar inversions produce the exact correlated rows D/U/R/Q=2/5/11/3 or3/7/15/12. Every returned lower and reflected carry is assembled from the corresponding result projection.",
    "All public29 scalar calls were checked against their complete private signatures. Every proof reference and conjunction projection was resolved to its actual column proposition.",
    "Every simpa in the public arithmetic compositions was checked with its actual equality substitutions, source projection and target proposition. Only the listed numeral/zero/one simplifications are used.",
    "The public29 branch tuples are explicitly constructed in the unchanged result order, including the selected disjunction arm and all nine branch fields.",
    "For full19, current A9 with reflected0 forces the next A reflected carry0 and A-next<=9. Both current F6/F15 correlated profiles remain available to prove A-next>=5.",
    "The exact growing A equation gives E-next=A-next+9. The bounded E carry equations force its next low/reflected bits1, and D-next=A-next+4>=9.",
    "The full19 final nine-field tuple is checked projection-by-projection against the unchanged public result. No extra current/tail guard or stronger caller premise is introduced.",
    "All six explicit i+2 normalizations in full19 are retained literally from the original source. The previous-index rewrites and SAME-map applications are checked separately.",
    "Both public proofs cache their elementary index bounds before constructing the larger column context. Their subsequent arithmetic tails contain no whole-context omega invocation.",
    "The prior781 source/math review is reused only as historical source authority; it is not rerun or promoted to native acceptance.",
    "The complete original16-file failure evidence is preserved and hash-checked. The sole original compile stage reached its recorded aggregate wall limit after179.86227541699918s, with no object, replay or imported-audit result.",
    "This source review gives no claim that the new proof fits the original time allowance. A distinct owner-controlled native attempt remains necessary before any compilation or admission credit.",
    "No author builder/checker, old review suite, DATA producer, census, model search, host runtime, Lean invocation, provider-original action, activation or ref mutation was executed."
  ];
  findingsText.forEach((text,i)=>findings.push({id:"finding."+String(i+1).padStart(2,"0"),status:"PASS",text}));
  return{
    schema:"p196-independent-foundation48-proof-repair-review-v1",
    status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},
    inputs:pins,current:{source:pins.source,audit:pins.audit,arities:[29,19]},complete_endpoints:endpoints,complete_audit_applications:applications,
    private_scalar_proofs:scalarProofs,private_scalar_applications:applicationEvidence,
    exact_projection_checks:projectionEvidence,simpa_checks:simpaEvidence,
    public29_branch_assemblies:branchAssemblies,public19_final_projections:refs19,
    full19_normalizations:changes19,source_correction:correction,
    native_history:{original_source:pins.originalSource,result:pins.nativeResult,evidence:pins.nativeEvidence,status:native.results[0].status,limit_reason:native.results[0].limit_reason,seconds:native.results[0].elapsed_seconds,verified_objects:0,replay_results:0,audit_results:0,new_native:0},
    reused_authorities:I.reused_authorities,reviewer_history:(I.review_history||[]).concat([{"schema":"p196-reviewer-correction-v1","kind":"INDEPENDENT_CHECKER_SEARCH_ORDER_ONLY","original_checker":{"bytes":45322,"sha256":"b6f87ce113b4ea4a66aad7e191d8316bfaf3448712435eb1ca01aaeb0f790185","git_blob":"95cb6b6621e6699b17b1a8cfde9cf3c6582cdb88","created":true,"whole_readback":true},"failure":{"bytes":1055,"sha256":"2af638371b332db8bc118acef8a56ae8c8cfa43897ea073ecfcfa30a911e7cb7","git_blob":"a92977a2950786cd98b18385232c13aceccfdc71","created":true,"whole_readback":true},"reason":"The initial Fourier elimination order projected away the unbounded n variable before deriving its integer upper bound in narrow_u_11. This left a feasible rational relaxation, not a counterexample to the scalar statement. Use declaration-order elimination, retaining the exact same sound nonnegative combinations and integer cuts.","exact_change":{"before":"(a.positive*a.negative-b.positive*b.negative)||(a.i-b.i)","after":"a.i-b.i"},"source_or_audit_changes":0,"native":0,"artifact":{"bytes":1080,"sha256":"ef4bbfd30d2809e75480e62359e113d8b844794f1428b6534bc9f2ebfa558088","git_blob":"32f4cd2c6f588e133f840ae63af389295a3d125e","created":true,"whole_readback":true}}]),checks,findings,
    performed:{independent_source_API_math:true,author_builder:0,author_checker:0,old_review_suite:0,DATA_producer:0,graph_or_word_search:0,Lean_elaboration:0,native:0,host:0,provider_original:0,activation:0,refs:0},
    qualification:"Independent proof-delta source/API/math review only. Original compile timeout remains historical failure. The repaired source has not been elaborated, kernel-replayed, timed or admitted by this review."
  };
}
