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

const PINNED_INPUTS={
  "source": {
    "bytes": 8549,
    "sha256": "55cd6ed9db8a87ae4f4a8474cb286da2fd8c1de8b3bed7179cc87a4330bc26e7",
    "git_blob": "e75725f07cbe5a42663a35193103e9647c3e1312"
  },
  "sourceR1": {
    "bytes": 10255,
    "sha256": "934d916ea4a5331c8a6e5514652f12325818d392b8f4f6fe89004de82c414e86",
    "git_blob": "86a84b6e0d525e907a506efa0d2fdac02905b0ba"
  },
  "audit": {
    "bytes": 2447,
    "sha256": "e6141c7b158956ddfc825dad219e8ad512f84d79118879b84b3c09906f78c34d",
    "git_blob": "365d5418957274e0456122638387a14ace11165f"
  },
  "metadata": {
    "bytes": 5604,
    "sha256": "52d1f9c532c58461b15350ac8bed492d0d850979991876dc53d053436e08f259",
    "git_blob": "d86991fd5dbdda2916ce9079d08a4208641be1c4"
  },
  "repair": {
    "bytes": 1678,
    "sha256": "61d6d347d944bbf73743181081dfa353341e8eefb83c1cf2b620e9291db5fea7",
    "git_blob": "099386aa02de87c4f7abf76e161fc0f057b84fa2"
  },
  "authorInput": {
    "bytes": 31257,
    "sha256": "537b74e31d6b907ae2515de59c42388f3767883c9a326e2da06a59fe1b686a54",
    "git_blob": "e58e70d670eaf8720934af47cc11bcfc502be4e9"
  },
  "authorInputR1": {
    "bytes": 32988,
    "sha256": "2ef0f89c8e4d4756562daf9cd447261b685572649ddc34f39df9ebfae243997e",
    "git_blob": "0c489d490ab2b5f8e39cffb2413938dc6ea273ba"
  },
  "helperSource": {
    "bytes": 13475,
    "sha256": "4eaa5f456df928e94dadbe2c10d37173bdc3c3d91e0388f4b0835093673c8e32",
    "git_blob": "76bd9e6b696aeaf0893bcd238a2dbde0058d1b63"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  }
};
function reviewHighSeventeenMatchedTwoColumn(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>450?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
  function norm(s){return X.strip(s).replace(/\s+/g,"");}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,s.includes(t),{required:t});}
  function count(s,t){return s.split(t).length-1;}
  function seq(t,op,n){const a=[];for(let i=0;i<n-1;i++){const p=X.split(t,op);a.push(X.strip(p[0]));t=p[1];}a.push(X.strip(t));return a;}
  function im(t,n){const guards=[];for(let i=0;i<n;i++){const p=X.split(t,"→");guards.push(X.strip(p[0]));t=p[1];}return{guards,result:X.strip(t)};}
  function ex(t){t=X.strip(t);if(!t.startsWith("∃"))throw Error("Expected existential");const st=[],C={")":"(","]":"[","}":"{"};for(let i=1;i<t.length;i++){const c=t[i];if(c===","&&!st.length)return{quantifier:t.slice(0,i+1),body:t.slice(i+1).trim()};if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Existential delimiters");}throw Error("Existential comma");}
  function actual(t){const top=X.split(t,"∧"),g=im(top[1],3),outer=ex(g.result),of=seq(outer.body,"∧",12),ig=im(of[11],3),cut=ex(ig.result),cf=seq(cut.body,"∧",8);return{old:top[0],guards:g.guards,outer,of,ig,cut,cf};}
  function argsAt(s,n,num,occ=0){let at=-1;for(let i=0;i<=occ;i++){at=s.indexOf(n,at+1);if(at<0)throw Error("Missing call "+n);}let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Call close "+n);}if(st.pop()!==C[c])throw Error("Call delimiters "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}throw Error("Incomplete call "+n);}
  function body(s,n){const b=H.block(s,n),h=H.signature(b,n).header;return b.slice(h.length);}
  function privateNames(s){return [...s.matchAll(/^private (?:theorem|def)\s+(\w+)/gm)].map(x=>x[1]);}
  function imports(s){return [...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);}
  function opens(s){return s.match(/^open .+$/gm)||[];}
  function auditSig(s){const a=H.signature(s,"",true);let t=a.result;if(!t.startsWith("∀"))throw Error("Expected full universal audit");t=t.slice(1).trim();const st=[],C={")":"(","]":"[","}":"{"};for(let i=0;i<t.length;i++){const c=t[i];if(c===","&&!st.length){const binder=t.slice(0,i);return H.signature("theorem audited "+binder+" : "+t.slice(i+1)+" := by\n  trivial","audited");}if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Audit universal delimiters");}throw Error("Audit comma");}
  function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
  function proofSpan(s,a,b){const i=s.indexOf(a),j=s.indexOf(b,i);if(i<0||j<i)throw Error("Missing proof span");return s.slice(i,j);}
  function application(id,src,call,signature,expected){const got=argsAt(src,call,expected.length),bs=H.binders(signature.header,signature.header.match(/^theorem\s+(\w+)/)[1]);eq(id+".arity",bs.length,expected.length);eq(id+".arguments",got,expected);return bs.map((b,i)=>({position:i+1,binder:b.name,type:b.type,argument:got[i]}));}

  const arithmetic=[],applications=[],specializations=[];
  for(const [key,pin]of Object.entries(PINNED_INPUTS)){
    const file=I.files[key];ck("input."+key+".exists",!!file&&typeof file.raw==="string");
    const got=U.pin(file.raw);for(const q of ["bytes","sha256","git_blob"])eq("input."+key+"."+q,got[q],pin[q]);
    F[key]=file.raw;
  }
  const source=F.sourceR1,audit=F.audit,metadata=JSON.parse(F.metadata),repair=JSON.parse(F.repair);
  const oldInput=JSON.parse(F.authorInput),newInput=JSON.parse(F.authorInputR1);
  const module="P196.Direct196Nongrowth.HighSeventeenDoubleZeroMatchedFollowing";
  const endpoint="high_seventeen_double_zero_matched_two_column";
  const signature=H.signature(source,endpoint),oldSig=H.signature(F.source,endpoint);
  const audited=H.signature(audit.replace(/^example/m,"theorem audited"),"audited");
  const bs=H.binders(signature.header,endpoint),ab=H.binders(audited.header,"audited");
  const proof=body(source,endpoint).trim();
  eq("scope.status",I.scope.source_only,true);
  eq("scope.public_count",I.scope.public_endpoints,1);
  eq("scope.arity",I.scope.arity,30);
  for(const k of ["author_builder","author_DATA","old_suites","word_search","native","host","provider_original","refs"])eq("scope."+k,I.scope[k],0);
  eq("source.imports",imports(source),["P196.Foundations.LychrelDigitSums"]);
  eq("audit.imports",imports(audit),[module]);
  eq("source.opens",opens(source),["open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"]);
  eq("audit.opens",opens(audit),opens(source));
  eq("source.public_names",[...source.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),[endpoint]);
  eq("source.private_names",privateNames(source),["back_bit","growing_balance","nongrowing_balance","column_constraints"]);
  for(const [option,value]of [["autoImplicit","false"],["Elab.async","false"],["maxRecDepth","100000"],["maxHeartbeats","4000000"]])has("option."+option,source,"set_option "+option+" "+value);
  ck("source.no_unproved_or_native_tokens",!/\b(?:sorry|admit|axiom|native_decide|by_contra)\b/.test(source));
  eq("source.axiom_audit",source.match(/^#print axioms .*$/gm),["#print axioms "+endpoint]);
  eq("audit.axiom_audit",audit.match(/^#print axioms .*$/gm),["#print axioms "+module+"."+endpoint]);
  eq("metadata.module",metadata.module,module);
  eq("metadata.status",metadata.status,"SOURCE_ONLY_UNCOMPILED");
  eq("metadata.historical_source",metadata.source,PINNED_INPUTS.source);
  eq("metadata.current_audit",metadata.audit,PINNED_INPUTS.audit);
  eq("metadata.endpoint_count",metadata.endpoints.length,1);
  const me=metadata.endpoints[0];
  eq("metadata.name",me.name,endpoint);eq("metadata.arity",me.arity,30);
  eq("metadata.complete_header",me.header,signature.header);
  same("metadata.complete_return",me.return_type,signature.result);
  eq("R1.complete_public_header",signature.header,oldSig.header);
  eq("audit.complete_binders",ab,bs);same("audit.complete_result",audited.result,signature.result);
  eq("endpoint.names",bs.map(x=>x.name),["m","k","j","c","b","f","N","i","hm","hk","hj","hc","hb","hi","hRoom","hMG","hKNG","hJNG","hCNG","hBNG","hMK","hKJ","hJC","hCB","hBF","hMPrev","hLow","hBack","hF","hNext"]);
  eq("metadata.arguments",me.arguments,bs.map(x=>x.name));
  applications.push({call:"imported example",arguments:application("audit.application",audit,module+"."+endpoint,signature,bs.map(x=>x.name))});
  const expectedTypes={
    m:"Nat → Nat",k:"Nat → Nat",j:"Nat → Nat",c:"Nat → Nat",b:"Nat → Nat",f:"Nat → Nat",N:"Nat",i:"Nat",
    hm:"Admissible N m",hk:"Admissible (N+1) k",hj:"Admissible (N+1) j",hc:"Admissible (N+1) c",hb:"Admissible (N+1) b",
    hi:"0<i",hRoom:"i+1<N",hMG:"carry m N=1",hKNG:"carry k (N+1)=0",hJNG:"carry j (N+1)=0",hCNG:"carry c (N+1)=0",hBNG:"carry b (N+1)=0",
    hMK:"∀ r, r<N → nextColumns m N r=k r",hKJ:"∀ r, r<N+1 → nextColumns k (N+1) r=j r",hJC:"∀ r, r<N+1 → nextColumns j (N+1) r=c r",hCB:"∀ r, r<N+1 → nextColumns c (N+1) r=b r",hBF:"∀ r, r<N+1 → nextColumns b (N+1) r=f r",
    hMPrev:"m (i-1)=6 ∨ m (i-1)=15",hLow:"carry k i=0 ∧ carry j i=1 ∧ carry c i=0 ∧ carry b i=1",
    hBack:"backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=0 ∧ backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=1",hF:"f i=0",hNext:"f (i+1)=9 ∨ f (i+1)=18"
  };
  for(const b of bs)same("binder."+b.name,b.type,expectedTypes[b.name]);
  const common=seq(signature.result,"∧",5),branches=X.split(common[4],"∨").map(x=>seq(x,"∧",19));
  const commonExpected=["f (i+1)=9","b i=9","b (i+1)=14","backCarry b (N+1) (i+2)=0"];
  commonExpected.forEach((x,i)=>same("result.common."+i,common[i],x));
  const branchExpected=[
    ["k i=13","j i=6","c i=14","m i=7 ∨ m i=16","k (i+1)=8","j (i+1)=18","c (i+1)=16","m (i+1)=1 ∨ m (i+1)=10",
     "carry k (i+1)=1","carry j (i+1)=0","carry c (i+1)=1","carry b (i+1)=1",
     "backCarry k (N+1) (i+1)=0","backCarry j (N+1) (i+1)=1","backCarry c (N+1) (i+1)=1","backCarry b (N+1) (i+1)=1",
     "backCarry k (N+1) (i+2)=1","backCarry j (N+1) (i+2)=0","backCarry c (N+1) (i+2)=1"],
    ["k i=14","j i=9","c i=9","m i=8 ∨ m i=17","k (i+1)=13","j (i+1)=8","c (i+1)=17","m (i+1)=5 ∨ m (i+1)=14",
     "carry k (i+1)=1","carry j (i+1)=1","carry c (i+1)=0","carry b (i+1)=1",
     "backCarry k (N+1) (i+1)=1","backCarry j (N+1) (i+1)=0","backCarry c (N+1) (i+1)=1","backCarry b (N+1) (i+1)=1",
     "backCarry k (N+1) (i+2)=1","backCarry j (N+1) (i+2)=0","backCarry c (N+1) (i+2)=0"]
  ];
  for(let j=0;j<2;j++)for(let q=0;q<19;q++)same("result.branch"+j+"."+q,branches[j][q],branchExpected[j][q]);
  eq("source.statement_arity",bs.length,30);
  eq("source.complete_current_declaration",H.block(source,endpoint).trim(),H.block(newInput.endpoints[0].declaration,endpoint).trim());
  eq("source.complete_new_helper",H.block(source,"column_constraints").trim(),H.block(newInput.endpoints[0].declaration,"column_constraints").trim());
  eq("old.complete_declaration",H.block(F.source,endpoint).trim(),H.block(oldInput.endpoints[0].declaration,endpoint).trim());
  for(const key of ["engine","parser","module","imports","opens","note","dependencies"])eq("author_input.unchanged."+key,newInput[key],oldInput[key]);
  eq("repair.old_source",repair.old.source,PINNED_INPUTS.source);
  eq("repair.current_source",repair.new_source,PINNED_INPUTS.sourceR1);
  eq("repair.current_input",repair.new_input,PINNED_INPUTS.authorInputR1);
  eq("repair.audit",repair.old.audit,PINNED_INPUTS.audit);
  eq("repair.changed_facts",repair.changed_facts,["hMNext","hKNext","hJNext","hCNext","hBNext"]);
  eq("repair.public_type_unchanged",repair.public_type_unchanged,true);
  eq("repair.audit_unchanged",repair.full30_applied_audit_unchanged,true);
  eq("repair.native",repair.native,0);


  function cleanBlock(s,n){return H.block(s,n).replace(/\n\/-[\s\S]*$/,"").trim();}
  for(const name of ["back_bit","growing_balance","nongrowing_balance"])
    eq("literal_helper."+name,cleanBlock(source,name),cleanBlock(F.helperSource,name));
  eq("helper_source.author_dependency",newInput.dependencies[0].raw,F.helperSource);
  eq("helper_source.pin",newInput.dependencies[0].pin,PINNED_INPUTS.helperSource);
  has("Foundation.Admissible",F.foundation,
    "def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧");
  has("Foundation.backCarry",F.foundation,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
  has("Foundation.backOutput",F.foundation,"def backOutput (q : Nat → Nat) (L i : Nat) : Nat := output q (L - 1 - i)");
  const apiTypes={
    carry_bounded:"∀ i, i ≤ L → carry q i ≤ 1",
    next_column_overflow_interior:"nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) = q i + q (i - 1) + carry q i + carry q (L - i)",
    next_column_no_overflow:"nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) = 2 * q i + carry q i + carry q (L - 1 - i)",
    column_equation:"output q i + 10 * carry q (i + 1) = q i + carry q i",
    output_bounded:"output q i ≤ 9",
    back_column_equation:"backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)"
  };
  const apis={};
  for(const [name,type]of Object.entries(apiTypes)){
    const sg=H.signature(F.foundation,name);same("Foundation."+name+".result",sg.result,type);apis[name]=sg;
  }
  const grow=psig(source,"growing_balance"),ng=psig(source,"nongrowing_balance"),bounds=psig(source,"column_constraints");
  same("helper.growing_balance.result",grow.result,
    "nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) = q i + q (i - 1) + carry q i + backCarry q L i");
  same("helper.nongrowing_balance.result",ng.result,
    "nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) = 2 * q i + carry q i + backCarry q L (i + 1)");
  const boundsExpected=[
    "q i≤18","carry q i≤1","carry q (i+1)≤1","backCarry q L i≤1","backCarry q L (i+1)≤1",
    "10*carry q (i+1)≤q i+carry q i","q i+carry q i≤10*carry q (i+1)+9",
    "10*backCarry q L i≤q i+backCarry q L (i+1)","q i+backCarry q L (i+1)≤10*backCarry q L i+9"
  ];
  const boundFields=seq(bounds.result,"∧",9);
  boundsExpected.forEach((x,i)=>same("helper.column_constraints.field"+i,boundFields[i],x));
  eq("helper.column_constraints.arguments",H.binders(bounds.header,"column_constraints"),
    [{name:"q",type:"Nat → Nat"},{name:"L",type:"Nat"},{name:"i",type:"Nat"},{name:"ha",type:"Admissible L q"},{name:"hi",type:"i<L"}]);
  function privateBody(s,n){const b=H.block(s,n).replace(/^private /,"");return b.slice(H.signature(b,n).header.length);}
  const gb=privateBody(source,"growing_balance"),nb=privateBody(source,"nongrowing_balance"),cb=privateBody(source,"column_constraints");
  applications.push({call:"growing_balance.Foundation",arguments:application("helper.growing.Foundation",gb,"next_column_overflow_interior",apis.next_column_overflow_interior,["q","L","i","hi0","hi","ha.2.2.2.1","hGrow"])});
  applications.push({call:"nongrowing_balance.Foundation",arguments:application("helper.nongrowing.Foundation",nb,"next_column_no_overflow",apis.next_column_no_overflow,["q","L","i","hi","ha.2.2.2.1","hGrow"])});
  has("helper.growing.reflected_index",gb,"have hind : L - i + 1 = L - (i - 1) := by omega");
  has("helper.nongrowing.reflected_index",nb,"have hind : L - 1 - i = L - (i + 1) := by omega");
  eq("helper.column_constraints.low",argsAt(cb,"column_equation",2),["q","i"]);
  eq("helper.column_constraints.output",argsAt(cb,"output_bounded",2),["q","i"]);
  eq("helper.column_constraints.back",argsAt(cb,"back_column_equation",5),["q","L","i","ha.2.2.2.1","hi"]);
  eq("helper.column_constraints.reflected_output",argsAt(cb,"output_bounded",2,1),["q","(L-1-i)"]);
  eq("helper.column_constraints.low_carry",argsAt(cb,"carry_bounded",5),["q","L","ha.2.2.1","i","(by omega)"]);
  eq("helper.column_constraints.next_carry",argsAt(cb,"carry_bounded",5,1),["q","L","ha.2.2.1","(i+1)","(by omega)"]);
  eq("helper.column_constraints.back_carry",argsAt(cb,"back_bit",4),["q","L","i","ha"]);
  eq("helper.column_constraints.next_back",argsAt(cb,"back_bit",4,1),["q","L","(i+1)","ha"]);
  has("helper.column_constraints.coefficient",cb,"have hBound := ha.2.2.1 i hi");
  has("helper.column_constraints.linear_conclusion",cb,"\n  omega");
  has("proof.predecessor_index",proof,"have hPred : i-1+1=i := by omega");
  has("proof.successor_predecessor",proof,"have hSuccPred : (i+1)-1=i := by omega");
  has("proof.predecessor_rewrite",proof,"rw [hPred] at hMPrevBounds");
  const boundsCalls=[
    ["m","N","(i-1)","hm","(by omega)"],["m","N","i","hm","(by omega)"],["m","N","(i+1)","hm","(by omega)"],
    ["k","(N+1)","i","hk","(by omega)"],["k","(N+1)","(i+1)","hk","(by omega)"],
    ["j","(N+1)","i","hj","(by omega)"],["j","(N+1)","(i+1)","hj","(by omega)"],
    ["c","(N+1)","i","hc","(by omega)"],["c","(N+1)","(i+1)","hc","(by omega)"],
    ["b","(N+1)","i","hb","(by omega)"],["b","(N+1)","(i+1)","hb","(by omega)"]
  ];
  boundsCalls.forEach((xs,i)=>{eq("column_constraints.application"+i,argsAt(proof,"column_constraints",5,i),xs);applications.push({call:"column_constraints",arguments:xs});});


  function normalizedNextType(q,L){
    return q+" (i+1)≤18 ∧ carry "+q+" (i+1)≤1 ∧ carry "+q+" (i+2)≤1 ∧ "+
      "backCarry "+q+" "+L+" (i+1)≤1 ∧ backCarry "+q+" "+L+" (i+2)≤1 ∧ "+
      "10*carry "+q+" (i+2)≤"+q+" (i+1)+carry "+q+" (i+1) ∧ "+
      q+" (i+1)+carry "+q+" (i+1)≤10*carry "+q+" (i+2)+9 ∧ "+
      "10*backCarry "+q+" "+L+" (i+1)≤"+q+" (i+1)+backCarry "+q+" "+L+" (i+2) ∧ "+
      q+" (i+1)+backCarry "+q+" "+L+" (i+2)≤10*backCarry "+q+" "+L+" (i+1)+9";
  }
  function changeAt(s,name){
    const end=s.indexOf(" at "+name+"\n");if(end<0)throw Error("Missing change "+name);
    const start=s.lastIndexOf("\n  change ",end);if(start<0)throw Error("Missing change start "+name);
    return {start:start+1,end:end+(" at "+name+"\n").length,text:s.slice(start+1,end+(" at "+name+"\n").length),type:s.slice(start+10,end)};
  }
  let inverse=source;
  for(const [q,L,name]of [["m","N","hMNext"],["k","(N+1)","hKNext"],["j","(N+1)","hJNext"],["c","(N+1)","hCNext"],["b","(N+1)","hBNext"]]){
    const z=changeAt(source,name);same("normalized_bounds."+name,z.type,normalizedNextType(q,L));
    ck("normalized_bounds."+name+".no_unreduced_atom",!z.type.includes("i+1+1")&&!z.type.includes("1+1"));
    inverse=inverse.replace(z.text,"  simp only [Nat.add_assoc] at "+name+"\n");
    specializations.push({name,actual_type:z.type,expected_type:normalizedNextType(q,L)});
  }
  eq("R1.whole_source_inverse",inverse,F.source);
  const growCalls=[["m","N","i","hm","hi","(by omega)","hMG"],["m","N","(i+1)","hm","(by omega)","hRoom","hMG"]];
  growCalls.forEach((xs,i)=>{eq("growing.application"+i,argsAt(proof,"growing_balance",7,i),xs);applications.push({call:"growing_balance",arguments:xs});});
  has("growing.map_current",proof,"rw [hMK i (by omega)] at hMGrowI");
  has("growing.map_next",proof,"rw [hMK (i+1) hRoom,hSuccPred] at hMGrowNext");
  same("growing.next_type",changeAt(proof,"hMGrowNext").type,
    "k (i+1)+10*(carry m (i+2)+backCarry m N i)=m (i+1)+m i+carry m (i+1)+backCarry m N (i+1)");
  for(const [idx,q,out,ha,clock,map,label]of [[0,"k","j","hk","hKNG","hKJ","K"],[1,"j","c","hj","hJNG","hJC","J"],[2,"c","b","hc","hCNG","hCB","C"],[3,"b","f","hb","hBNG","hBF","B"]]){
    for(const [off,index]of [[0,"i"],[1,"(i+1)"]]){
      const expected=[q,"(N+1)",index,ha,"(by omega)",clock];
      eq("nongrowing."+q+"."+off,argsAt(proof,"nongrowing_balance",6,2*idx+off),expected);
      applications.push({call:"nongrowing_balance",arguments:expected});
    }
    has("map."+q+".current",proof,"rw ["+map+" i (by omega)] at h"+label+"MapI");
    has("map."+q+".next",proof,"rw ["+map+" (i+1) (by omega)] at h"+label+"MapNext");
    const expected=out+" (i+1)+10*(carry "+q+" (i+2)+backCarry "+q+" (N+1) (i+1))=2*"+q+" (i+1)+carry "+q+" (i+1)+backCarry "+q+" (N+1) (i+2)";
    same("map."+q+".literal_next_type",changeAt(proof,"h"+label+"MapNext").type,expected);
    specializations.push({name:"h"+label+"MapNext",actual_type:changeAt(proof,"h"+label+"MapNext").type,expected_type:expected});
  }
  specializations.push({name:"hMGrowNext",actual_type:changeAt(proof,"hMGrowNext").type});
  eq("specializations.complete_count",specializations.length,10);


  const inverseCertificates=[];
  function inverseColumn(y,low,back,label){
    ck("inverse."+label+".inlet_bits",[0,1].includes(low)&&[0,1].includes(back));
    const cases=[],accepted=[];
    for(const [nextLow,nextBack]of [[0,0],[0,1],[1,0],[1,1]]){
      const numerator=y+10*(nextLow+back)-low-nextBack,q=numerator/2;
      const lowOutput=q+low-10*nextLow,backOutput=q+nextBack-10*back;
      const reasons=[];
      if(numerator%2!==0)reasons.push("2*q would be odd");
      if(q<0||q>18)reasons.push("coefficient outside0..18");
      if(lowOutput<0||lowOutput>9)reasons.push("low output outside0..9");
      if(backOutput<0||backOutput>9)reasons.push("reflected output outside0..9");
      const row={nextLow,nextBack,numerator,q,lowOutput,backOutput,accepted:reasons.length===0,reasons};
      cases.push(row);
      if(row.accepted){
        eq("inverse."+label+"."+nextLow+nextBack+".balance",y+10*(nextLow+back),2*q+low+nextBack);
        ck("inverse."+label+"."+nextLow+nextBack+".actual_quotients",
          Number.isInteger(q)&&q>=0&&q<=18&&Math.floor((q+low)/10)===nextLow&&Math.floor((q+nextBack)/10)===back);
        accepted.push({q,nextLow,nextBack});
      }else ck("inverse."+label+"."+nextLow+nextBack+".exact_obstruction",reasons.length>0);
    }
    eq("inverse."+label+".complete_bit_partition",cases.map(x=>[x.nextLow,x.nextBack]),[[0,0],[0,1],[1,0],[1,1]]);
    inverseCertificates.push({label,inlet:{output:y,low,back},equation:"2*q = output + 10*(nextLow+back) - low - nextBack",case_partition:"All four pairs of the actual binary adjacent carries",cases});
    return accepted;
  }
  function chainInverse(target,low,back,label){
    const order=["b","c","j","k"],index={k:0,j:1,c:2,b:3};
    let states=[{out:target,values:{},low:{},back:{}}];
    const layers=[];
    for(const q of order){
      const next=[];
      states.forEach((state,si)=>{
        const rows=inverseColumn(state.out,low[index[q]],back[index[q]],label+"."+q+"."+si);
        for(const z of rows)next.push({out:z.q,values:{...state.values,[q]:z.q},low:{...state.low,[q]:z.nextLow},back:{...state.back,[q]:z.nextBack}});
      });
      layers.push({source:q,target_count:states.length,remaining_count:next.length});
      states=next;
    }
    const rows=states.map(s=>({values:["k","j","c","b"].map(q=>s.values[q]),low:["k","j","c","b"].map(q=>s.low[q]),back:["k","j","c","b"].map(q=>s.back[q])})).sort((a,b)=>a.values[0]-b.values[0]);
    arithmetic.push({kind:"successive_exact_affine_inversion",label,target,currentLow:low,currentBack:back,layers,rows});
    return rows;
  }
  const currentProfiles=chainInverse(0,[0,1,0,1],[1,0,1,1],"column_i");
  const expectedCurrent=[
    {values:[9,9,9,9],low:[0,1,0,1],back:[1,0,1,1]},
    {values:[12,4,9,9],low:[1,0,0,1],back:[0,0,1,1]},
    {values:[13,6,14,9],low:[1,0,1,1],back:[0,1,1,1]},
    {values:[14,9,9,9],low:[1,1,0,1],back:[1,0,1,1]}
  ];
  eq("arithmetic.current_four_profiles",currentProfiles,expectedCurrent);
  const expectedNext={
    9:{values:[14,8,17,14],low:[1,0,1,1],back:[0,0,0,0]},
    12:{values:[3,8,17,14],low:[0,0,1,1],back:[1,1,0,0]},
    13:{values:[8,18,16,14],low:[0,1,1,1],back:[1,0,1,0]},
    14:{values:[13,8,17,14],low:[1,0,1,1],back:[1,0,0,0]}
  };
  const followingProfiles=[];
  for(const p of currentProfiles){
    const ki=p.values[0];
    const eighteen=chainInverse(18,p.low,p.back,"column_next_F18_K"+ki);
    eq("arithmetic.Fnext18_excluded.K"+ki,eighteen,[]);
    const nine=chainInverse(9,p.low,p.back,"column_next_F9_K"+ki);
    eq("arithmetic.Fnext9.K"+ki,nine,[expectedNext[ki]]);
    followingProfiles.push({current:p,following:nine[0]});
  }
  eq("arithmetic.common_Bnext",followingProfiles.map(x=>x.following.values[3]),[14,14,14,14]);
  eq("arithmetic.common_Bback_second",followingProfiles.map(x=>x.following.back[3]),[0,0,0,0]);


  for(const [name,text]of [
    ["hMPrevPorts","(m (i-1)=6 ∧ carry m i=0 ∧ backCarry m N (i-1)=0) ∨ (m (i-1)=15 ∧ carry m i=1 ∧ backCarry m N (i-1)=1)"],
    ["hCCases","c i=9 ∨ c i=14"],["hJCases","j i=4 ∨ j i=6 ∨ j i=9"],
    ["hKCases","k i=9 ∨ k i=12 ∨ k i=13 ∨ k i=14"],
    ["hMCases","(k i=9 → m i=3 ∨ m i=12) ∧ (k i=12 → m i=6 ∨ m i=15) ∧ (k i=13 → m i=7 ∨ m i=16) ∧ (k i=14 → m i=8 ∨ m i=17)"]
  ])has("proof.intermediate."+name,norm(proof),norm("have "+name+" : "+text+" := by omega"));
  has("proof.Fnext_branch_split",proof,"rcases hNext with hNine | hEighteen");
  has("proof.all_four_K_cases",proof,"rcases hKCases with hNine | hTwelve | hThirteen | hFourteen <;> omega");
  has("proof.exact_keep_cases",proof,"have hKeep : k i=13 ∨ k i=14 := by");
  has("proof.common_conjunction",proof,"refine ⟨hFNextNine,hBI,hBNextFourteen,hBBackSecond,?_⟩");
  has("proof.complete_final_split",proof,"rcases hKeep with hThirteen | hFourteen\n  · left\n    omega\n  · right\n    omega");
  const previousM=[];
  for(const [p,t]of [[6,0],[15,1]]){
    const sum=[p,p+1],quotient=[Math.floor(sum[0]/10),Math.floor(sum[1]/10)];
    eq("M.previous"+p+".both_actual_quotients",quotient,[t,t]);
    previousM.push({coefficient:p,either_incoming_carry:[0,1],sum_interval:sum,forced_low_i_and_back_previous:t});
  }
  arithmetic.push({kind:"previous_M_ports",cases:previousM,consequence:"Mprev=6+9*t, lowM_i=t, backM_(i-1)=t. The growing map cancels 10*t exactly."});
  const currentM=[];
  for(const row of followingProfiles){
    const ki=row.current.values[0],cases=[],accepted=[];
    for(const [u,v]of [[0,0],[0,1],[1,0],[1,1]]){
      const m=ki-6+10*u-v;
      const nextBackInterval=[Math.max(0,10*v-m),Math.min(1,10*v+9-m)];
      const previousLowInterval=[Math.max(0,10*u-m),Math.min(1,10*u+9-m)];
      const valid=m>=0&&m<=18&&nextBackInterval[0]<=nextBackInterval[1]&&previousLowInterval[0]<=previousLowInterval[1];
      eq("M.current.K"+ki+"."+u+v+".balance_identity",ki+10*u,m+6+v);
      eq("M.current.K"+ki+"."+u+v+".matched_carry_necessity",valid,u===v);
      if(valid){
        eq("M.current.K"+ki+"."+u+v+".previous_phase_free",previousLowInterval,[0,1]);
        eq("M.current.K"+ki+"."+u+v+".next_back_free",nextBackInterval,[0,1]);
        eq("M.current.K"+ki+"."+u+v+".closed_formula",m,ki-6+9*u);
        accepted.push({m,low_next:u,back_current:v});
      }
      cases.push({low_next:u,back_current:v,m,nextBackInterval,previousLowInterval,accepted:valid});
    }
    eq("M.current.K"+ki+".two_coefficients",accepted.map(x=>x.m),[ki-6,ki+3]);
    currentM.push({ki,cases,accepted});
  }
  arithmetic.push({kind:"current_M_affine_elimination",equation:"M_i=K_i-6+10*lowM_(i+1)-backM_i",complete_binary_cases:currentM});
  const retained=[],eliminated=[],nextM=[];
  for(const row of followingProfiles){
    const ki=row.current.values[0],knext=row.following.values[0],d=knext-ki+6;
    const lowOutputRange=[d-1,d+1];
    if(ki===9||ki===12){
      ck("M.next.K"+ki+".low_output_contradiction",lowOutputRange[1]<0||lowOutputRange[0]>9,{d,lowOutputRange});
      eq("M.next.K"+ki+".expected_constant",d,ki===9?11:-3);
      eliminated.push({ki,knext,d,lowOutputRange,reason:"Every possible actual low output is outside0..9."});
      continue;
    }
    eq("M.next.K"+ki+".retained_constant",d,ki===13?1:5);
    const cases=[],accepted=[];
    for(const [v,r]of [[0,0],[0,1],[1,0],[1,1]]){
      const mnext=d+10*v-r;
      const backSecondInterval=[Math.max(0,10*r-mnext),Math.min(1,10*r+9-mnext)];
      const currentLowInterval=[Math.max(0,10*v-mnext),Math.min(1,10*v+9-mnext)];
      const valid=mnext>=0&&mnext<=18&&backSecondInterval[0]<=backSecondInterval[1]&&currentLowInterval[0]<=currentLowInterval[1];
      eq("M.next.K"+ki+"."+v+r+".balance_identity",knext+10*v,mnext+ki-6+r);
      eq("M.next.K"+ki+"."+v+r+".matching_carries",valid,v===r);
      if(valid){
        eq("M.next.K"+ki+"."+v+r+".prior_M_phase_free",currentLowInterval,[0,1]);
        eq("M.next.K"+ki+"."+v+r+".following_back_free",backSecondInterval,[0,1]);
        eq("M.next.K"+ki+"."+v+r+".closed_formula",mnext,d+9*r);
        accepted.push(mnext);
      }
      cases.push({nextLow:v,currentBack:r,mnext,backSecondInterval,currentLowInterval,accepted:valid});
    }
    eq("M.next.K"+ki+".coefficient_set",accepted,ki===13?[1,10]:[5,14]);
    nextM.push({ki,knext,d,cases,accepted});
    retained.push(row);
  }
  eq("M.exact_eliminated_Ks",eliminated.map(x=>x.ki),[9,12]);
  eq("M.exact_retained_Ks",retained.map(x=>x.current.values[0]),[13,14]);
  arithmetic.push({kind:"next_M_growing_balance",equation:"M_(i+1)=K_(i+1)-K_i+6+10*lowM_(i+2)-backM_(i+1)",low_output_equation:"outputM_(i+1)=d-backM_(i+1)+lowM_(i+1)",eliminated,retained:nextM});
  for(let index=0;index<2;index++){
    const cur=retained[index].current,nxt=retained[index].following;
    const expected=expectedCurrent[index+2],expectedN=expectedNext[cur.values[0]];
    eq("result.derived.branch"+index+".current_complete_ports",cur,expected);
    eq("result.derived.branch"+index+".next_complete_ports",nxt,expectedN);
    eq("result.derived.branch"+index+".common_bi",cur.values[3],9);
    eq("result.derived.branch"+index+".common_bnext",nxt.values[3],14);
    eq("result.derived.branch"+index+".common_bback_second",nxt.back[3],0);
  }


  const roomParameters={i:[1,1,0],previous:[0,1,0],next:[2,1,0],second:[3,1,0],N:[3,1,1],NplusOne:[4,1,1]};
  function subPoly(a,b){return a.map((x,i)=>x-b[i]);}
  const roomProofs=[];
  for(const [index,name]of [["previous","i-1"],["i","i"],["next","i+1"]]){
    const diff=subPoly(roomParameters.N,roomParameters[index]);
    ck("room.M."+name+".strict",diff[0]>=1&&diff.slice(1).every(x=>x>=0));
    roomProofs.push({position:name,width:"N",difference:diff,strict:true});
  }
  const carryRoom=subPoly(roomParameters.N,roomParameters.second);
  eq("room.M.carry_i2",carryRoom,[0,0,1]);
  for(const [index,name]of [["i","i"],["next","i+1"],["second","i+2"]]){
    const diff=subPoly(roomParameters.NplusOne,roomParameters[index]);
    ck("room.KJCB."+name,diff[0]>=1&&diff.slice(1).every(x=>x>=0));
    roomProofs.push({position:name,width:"N+1",difference:diff,strict:true});
  }
  arithmetic.push({kind:"uniform_natural_index_room",parameters:"i=r+1, N=r+3+s, r,s arbitrary nonnegative integers",coefficient_order:["constant","r","s"],roomParameters,roomProofs,carryRoom,consequence:"All coefficient facts are interior and every adjacent low/reflected carry is valid. No fixed width or center hypothesis is added."});
  function fact(id,text){findings.push({id,text});}
  fact("scope","Complete independent source/API/mathematical review of one new Foundation-only full30 endpoint and its fully applied imported audit. The exact corrected source remains uncompiled.");
  fact("public_domain","All30 arguments are retained literally. There are five admissible SAME source rows, one growing M edge, four nongrowing edges, original room i+1<N, initial carry frame0101/1011, older Mprevious6/15, and actual F0/Fnext9or18. No admissibility premise for F is needed because the relevant F values are produced by the actual B map.");
  fact("room","Writing i=r+1,N=r+3+s establishes every interior and carry-bound use uniformly in width. Natural subtraction and the two growing indices refer to the same actual positions.");
  fact("Foundation","The three literal private helpers use only exact accepted Foundation low, reflected and nextColumns equations. The new column_constraints helper exposes all9 coefficient/carry/quotient bounds.");
  fact("normalization","Five adjacent constraint facts now state complete explicit types with every successor atom literally i+2. The complete source inverse equals the preserved R0; full30 public type and audit are unchanged. No native failure is claimed.");
  fact("current_profiles","Exact affine inversion of the current nongrowing equations gives four profiles K=9,12,13,14. The additional K14/J9/C9 case is retained; no prior column8 profile list is assumed to repeat.");
  fact("analytic_method","Each inverse certificate solves the linear coefficient equation under all four pairs of actual binary adjacent carries, then checks exact low/reflected output intervals. This is a proof-directed local coefficient inversion, with no word, width, history or candidate search and no author DATA replay.");
  fact("following_eighteen","For each of the four current profiles, the actual following nongrowing equations exclude Fnext18. This exclusion is obtained before using the older M continuation.");
  fact("following_nine","Fnext9 forces Bnext14 and its following reflected carry0. All correlated K/J/C values and both lower/reflected carry tuples are retained for each current profile.");
  fact("older_ports","Mprevious6 or15 forces its low and reflected carry pair to0 or1. The growing equation cancels that phase, giving M_i=K_i-6+9*z with z=lowM_(i+1)=backM_i; both previous phases remain available.");
  fact("K9_exclusion","The K_i9 nongrowing path requires Knext14. The same growing M equation would give a low output in10..12, contradicting the actual output bound9.");
  fact("K12_exclusion","The K_i12 nongrowing path requires Knext3. The same growing M equation would give a negative low output, contradicting natural nonnegativity.");
  fact("first_retained_branch","The K_i13 branch has J_i6,C_i14,M_i7or16 and next K8,J18,C16,Mnext1or10, together with every stated carry field.");
  fact("second_retained_branch","The K_i14 branch has J_i9,C_i9,M_i8or17 and next K13,J8,C17,Mnext5or14, together with every stated carry field.");
  fact("free_phases","The new result retains both older Mprevious phases and both allowed Mcurrent/Mnext values. It imposes no unproved identification between the free current and next M phases.");
  fact("audit","The complete imported example matches every binder and the entire two-branch result, and explicitly applies all30 original arguments. Private helpers are local literal copies; no unavailable imported private name is used.");
  fact("provenance","R0 source, R1 source, exact repair, frozen historical metadata, both author inputs, complete helper supplier and complete Foundation body are preserved in the independent input. Author construction/checker and earlier reviews are not executed.");
  fact("limits","This is a necessary local two-column relation under explicit actual maps and carries. It neither proves global realizability nor excludes all high17 branches, and it grants no native/kernel/admission credit.");
  return {
    schema:"p196-independent-high17-matched-two-column-r1-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},
    inputs:PINNED_INPUTS,current:{source:PINNED_INPUTS.sourceR1,audit:PINNED_INPUTS.audit},
    full_endpoint_table:[{module,name:endpoint,arity:30,complete_public_header:signature.header,complete_imported_example:audited.header,arguments:bs}],
    complete_proof:proof,Foundation_API_contracts:apis,local_helper_contracts:{growing:grow,nongrowing:ng,column_constraints:bounds},
    complete_applications:applications,explicit_index_specializations:specializations,
    independent_affine_and_interval_proofs:arithmetic,complete_coefficient_inverse_certificates:inverseCertificates,
    derived_current_profiles:currentProfiles,derived_following_profiles:followingProfiles,
    retained_profiles:retained,eliminated_profiles:eliminated,checks,findings,history:repair,performed:I.scope,
    qualification:"Source/type/API and local mathematical review only. No native or Lean elaboration/kernel invocation, provider-original intake, old suite/census replay or actual196 occurrence claim."
  };
}
