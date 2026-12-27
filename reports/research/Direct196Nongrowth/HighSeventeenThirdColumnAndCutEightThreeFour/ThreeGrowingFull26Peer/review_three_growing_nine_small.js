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
    "bytes": 7029,
    "sha256": "6f831d018a8c6b90b281371d20e1b2d28cb23ee56653090cc35a332c4a612c93",
    "git_blob": "feaef353b09b07877711520d4b27d54a990f86fe"
  },
  "audit": {
    "bytes": 1675,
    "sha256": "5300de57c12b386cc0af277a64682d4b45a74859aaea6a01bf6ed2473c299139",
    "git_blob": "eae7201cd7ddd54f5493890387b9ec1b7471dda1"
  },
  "metadata": {
    "bytes": 4074,
    "sha256": "6d3e0fe12e04ab3c3de2228d4651340fbca4df889170dc35ccc05a7eafb57a5a",
    "git_blob": "fb3e302a9fea1bfdb341a835d60e6a7a114c4466"
  },
  "authorInput": {
    "bytes": 26403,
    "sha256": "99eb9751f64b80b99e9f9477c6f9f3ee08d68d664cfdf4df47e39b03f5503ba1",
    "git_blob": "351899dbdfe1730204c806606d03444e65cbcb09"
  },
  "helperSource": {
    "bytes": 10255,
    "sha256": "934d916ea4a5331c8a6e5514652f12325818d392b8f4f6fe89004de82c414e86",
    "git_blob": "86a84b6e0d525e907a506efa0d2fdac02905b0ba"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "helperReview": {
    "bytes": 7495,
    "sha256": "9a06fcc0be3030f86fe10465ae1f4ce889f9ab94a0b2930c6dc294bd125daef3",
    "git_blob": "c90433232594955ccec4e0652f775ecd829a9356"
  }
};
function reviewThreeGrowingNineSmallFollowing(I){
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
  const source=F.source,audit=F.audit,metadata=JSON.parse(F.metadata),author=JSON.parse(F.authorInput);
  const module="P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing",endpoint="three_growing_nine_small_following";
  const signature=H.signature(source,endpoint),audited=H.signature(audit.replace(/^example/m,"theorem audited"),"audited");
  const bs=H.binders(signature.header,endpoint),ab=H.binders(audited.header,"audited"),proof=body(source,endpoint).trim();
  eq("scope.source_only",I.scope.source_only,true);eq("scope.endpoints",I.scope.endpoints,1);eq("scope.arity",I.scope.arity,26);
  for(const k of ["author_builder","author_DATA","old_suites","word_search","native","host","provider_original","refs"])eq("scope."+k,I.scope[k],0);
  eq("source.imports",imports(source),["P196.Foundations.LychrelDigitSums"]);
  eq("audit.imports",imports(audit),[module]);
  eq("source.opens",opens(source),["open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"]);
  eq("audit.opens",opens(audit),opens(source));
  eq("source.public_names",[...source.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),[endpoint]);
  eq("source.private_names",privateNames(source),["back_bit","growing_balance","column_constraints"]);
  for(const [option,value]of [["autoImplicit","false"],["Elab.async","false"],["maxRecDepth","100000"],["maxHeartbeats","4000000"]])has("option."+option,source,"set_option "+option+" "+value);
  ck("source.no_unproved_or_native_tokens",!/\b(?:sorry|admit|axiom|native_decide|by_contra)\b/.test(source));
  eq("source.axiom_audit",source.match(/^#print axioms .*$/gm),["#print axioms "+endpoint]);
  eq("audit.axiom_audit",audit.match(/^#print axioms .*$/gm),["#print axioms "+module+"."+endpoint]);
  eq("metadata.module",metadata.module,module);eq("metadata.status",metadata.status,"SOURCE_ONLY_UNCOMPILED");
  eq("metadata.source",metadata.source,PINNED_INPUTS.source);eq("metadata.audit",metadata.audit,PINNED_INPUTS.audit);
  eq("metadata.endpoint_count",metadata.endpoints.length,1);
  const me=metadata.endpoints[0];
  eq("metadata.name",me.name,endpoint);eq("metadata.arity",me.arity,26);
  eq("metadata.complete_header",me.header,signature.header);same("metadata.complete_return",me.return_type,signature.result);
  eq("audit.complete_binders",ab,bs);same("audit.complete_result",audited.result,signature.result);
  const names=["f","a","e","d","L","i","hf","ha","he","hi","hRoom","hFG","hAG","hEG","hFA","hAE","hED","hFPrev","hAPrev","hEPrev","hFLow","hALow","hELow","hFi","hDi","hSmall"];
  eq("endpoint.names",bs.map(x=>x.name),names);eq("metadata.arguments",me.arguments,names);
  applications.push({call:"imported example",arguments:application("audit.application",audit,module+"."+endpoint,signature,names)});
  const types={f:"Nat → Nat",a:"Nat → Nat",e:"Nat → Nat",d:"Nat → Nat",L:"Nat",i:"Nat",
    hf:"Admissible L f",ha:"Admissible (L+1) a",he:"Admissible (L+2) e",hi:"0<i",hRoom:"i+1<L",
    hFG:"carry f L=1",hAG:"carry a (L+1)=1",hEG:"carry e (L+2)=1",
    hFA:"∀ r, r<L → nextColumns f L r=a r",hAE:"∀ r, r<L+1 → nextColumns a (L+1) r=e r",hED:"∀ r, r<L+2 → nextColumns e (L+2) r=d r",
    hFPrev:"f (i-1)=0",hAPrev:"a (i-1)=0",hEPrev:"e (i-1)=8",
    hFLow:"carry f i=0",hALow:"carry a i=0",hELow:"carry e i=0",hFi:"f i=9",hDi:"d i=9",hSmall:"d (i+1)≤1"};
  for(const b of bs)same("binder."+b.name,b.type,types[b.name]);
  const fields=seq(signature.result,"∧",4);
  eq("result.following_disjunction",seq(fields[0],"∨",3).map(norm),["f (i+1)=0","f (i+1)=1","f (i+1)=9"].map(norm));
  const rows=[
    ["a i=9","e i=10","a (i+1)=9","e (i+1)=9","d (i+1)=backCarry e (L+2) (i+1)","backCarry f L i=0","backCarry a (L+1) i=1","backCarry a (L+1) (i+1)=1"],
    ["a i=9","e i=10","a (i+1)=10","e (i+1)=0","d (i+1)=1","backCarry f L i=0","backCarry a (L+1) i=1","backCarry a (L+1) (i+1)=1"],
    ["a i=10","e i=1","a (i+1)=9","e (i+1)=0","d (i+1)=1","backCarry f L i=1","backCarry a (L+1) i=1","backCarry a (L+1) (i+1)=0"]
  ];
  const following=[0,1,9];
  for(let n=0;n<3;n++){
    const r=im(fields[n+1],1);same("result.case"+following[n]+".guard",r.guards[0],"f (i+1)="+following[n]);
    const xs=seq(r.result,"∧",8);rows[n].forEach((x,j)=>same("result.case"+following[n]+".field"+j,xs[j],x));
  }
  eq("author.complete_public_declaration",H.block(source,endpoint).trim(),H.block(author.endpoints[0].declaration,endpoint).trim());
  const helperReview=JSON.parse(F.helperReview);
  eq("helper_review.status",helperReview.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  eq("helper_review.current_source",helperReview.current_source,PINNED_INPUTS.helperSource);
  eq("helper_review.not_replayed",I.scope.old_suites,0);
  function cleanBlock(s,n){return H.block(s,n).replace(/\n\/-[\s\S]*$/,"").trim();}
  for(const n of ["back_bit","growing_balance","column_constraints"]){
    eq("literal_helper."+n,cleanBlock(source,n),cleanBlock(F.helperSource,n));
    eq("author.literal_helper."+n,cleanBlock(source,n),cleanBlock(author.endpoints[0].declaration,n));
  }
  eq("author.dependency.pin",author.dependencies[0].pin,PINNED_INPUTS.helperSource);
  eq("author.dependency.raw",author.dependencies[0].raw,F.helperSource);


  const grow=psig(source,"growing_balance"),bounds=psig(source,"column_constraints");
  same("helper.growing_equation",grow.result,
    "nextColumns q L i+10*(carry q(i+1)+backCarry q L(i-1))=q i+q(i-1)+carry q i+backCarry q L i");
  const boundTypes=["q i≤18","carry q i≤1","carry q(i+1)≤1","backCarry q L i≤1","backCarry q L(i+1)≤1",
    "10*carry q(i+1)≤q i+carry q i","q i+carry q i≤10*carry q(i+1)+9",
    "10*backCarry q L i≤q i+backCarry q L(i+1)","q i+backCarry q L(i+1)≤10*backCarry q L i+9"];
  seq(bounds.result,"∧",9).forEach((x,j)=>same("helper.bounds."+j,x,boundTypes[j]));
  has("Foundation.actual_reflection",F.foundation,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
  same("Foundation.low_equation",H.signature(F.foundation,"column_equation").result,"output q i+10*carry q(i+1)=q i+carry q i");
  same("Foundation.back_equation",H.signature(F.foundation,"back_column_equation").result,"backOutput q L i+10*backCarry q L i=q i+backCarry q L(i+1)");
  same("Foundation.growing_equation",H.signature(F.foundation,"next_column_overflow_interior").result,
    "nextColumns q L i+10*(carry q(i+1)+carry q(L-i+1))=q i+q(i-1)+carry q i+carry q(L-i)");
  function changeAt(s,name){
    const a=[...s.matchAll(/\n  change ([\s\S]*?) at (\w+)\n/g)].filter(x=>x[2]===name);
    if(a.length!==1)throw Error("Missing unique change target "+name);return a[0][1];
  }
  function normalizedNextType(q,L){
    return q+" (i+1)≤18 ∧ carry "+q+" (i+1)≤1 ∧ carry "+q+" (i+2)≤1 ∧ "+
      "backCarry "+q+" "+L+" (i+1)≤1 ∧ backCarry "+q+" "+L+" (i+2)≤1 ∧ "+
      "10*carry "+q+" (i+2)≤"+q+" (i+1)+carry "+q+" (i+1) ∧ "+
      q+" (i+1)+carry "+q+" (i+1)≤10*carry "+q+" (i+2)+9 ∧ "+
      "10*backCarry "+q+" "+L+" (i+1)≤"+q+" (i+1)+backCarry "+q+" "+L+" (i+2) ∧ "+
      q+" (i+1)+backCarry "+q+" "+L+" (i+2)≤10*backCarry "+q+" "+L+" (i+1)+9";
  }
  has("indices.predecessor",proof,"have hPred : i-1+1=i := by omega");
  has("indices.successor_predecessor",proof,"have hSuccPred : (i+1)-1=i := by omega");
  for(const [index,q,L,ha,clock,map,out,label]of [[0,"f","L","hf","hFG","hFA","a","F"],[1,"a","(L+1)","ha","hAG","hAE","e","A"],[2,"e","(L+2)","he","hEG","hED","d","E"]]){
    const idxs=["(i-1)","i","(i+1)"];
    idxs.forEach((j,n)=>{
      const xs=[q,L,j,ha,"(by omega)"];
      eq("bounds."+q+"."+n,argsAt(proof,"column_constraints",5,3*index+n),xs);
      applications.push({call:"column_constraints",arguments:xs});
    });
    has("bounds."+q+".predecessor_rewrite",proof,"rw [hPred] at h"+label+"PrevBounds");
    const actual=changeAt(proof,"h"+label+"Next"),expected=normalizedNextType(q,L);
    same("bounds."+q+".explicit_complete_next_type",actual,expected);
    ck("bounds."+q+".literal_i2",!actual.includes("1+1")&&!actual.includes("i+1+1"));
    specializations.push({name:"h"+label+"Next",actual,expected});
    const current=[q,L,"i",ha,"hi","(by omega)",clock],next=[q,L,"(i+1)",ha,"(by omega)","(by omega)",clock];
    eq("growing."+q+".current_arguments",argsAt(proof,"growing_balance",7,2*index),current);
    eq("growing."+q+".next_arguments",argsAt(proof,"growing_balance",7,2*index+1),next);
    applications.push({call:"growing_balance",arguments:current},{call:"growing_balance",arguments:next});
    has("map."+q+".current",proof,"rw ["+map+" i (by omega)] at h"+label+"MapI");
    has("map."+q+".next",proof,"rw ["+map+" (i+1) (by omega),hSuccPred] at h"+label+"MapNext");
    const mapExpected=out+" (i+1)+10*(carry "+q+" (i+2)+backCarry "+q+" "+L+" i)="+
      q+" (i+1)+"+q+" i+carry "+q+" (i+1)+backCarry "+q+" "+L+" (i+1)";
    same("map."+q+".explicit_next_type",changeAt(proof,"h"+label+"MapNext"),mapExpected);
    specializations.push({name:"h"+label+"MapNext",actual:changeAt(proof,"h"+label+"MapNext"),expected:mapExpected});
  }
  eq("specializations.count",specializations.length,6);
  const currentExpected=[
    "a i=9 ∧ e i=10 ∧ backCarry f L i=0 ∧ backCarry a (L+1) i=1 ∧ backCarry e (L+2) i=1 ∧ carry f(i+1)=0 ∧ carry a(i+1)=0 ∧ carry e(i+1)=1",
    "a i=10 ∧ e i=1 ∧ backCarry f L i=1 ∧ backCarry a (L+1) i=1 ∧ backCarry e (L+2) i=0 ∧ carry f(i+1)=0 ∧ carry a(i+1)=1 ∧ carry e(i+1)=0"
  ];
  has("proof.current_complete_two_cases",norm(proof),norm("have hCurrent : ("+currentExpected[0]+") ∨ ("+currentExpected[1]+") := by omega"));
  has("proof.following_cases",norm(proof),norm("have hFollowing : f (i+1)=0 ∨ f (i+1)=1 ∨ f (i+1)=9 := by"));
  eq("proof.all_four_current_case_splits",count(proof,"rcases hCurrent with hNine | hTen <;> omega"),4);
  has("proof.full_result",proof,"refine ⟨hFollowing,?_,?_,?_⟩");
  for(const n of ["hZero","hOne","hNineFollowing"])has("proof.conditional."+n,proof,"intro "+n);

  function deriveIntervals(model){
    const b=JSON.parse(JSON.stringify(model.bounds)),trace=[];
    for(let pass=0;pass<256;pass++){
      let changed=false;
      for(let ci=0;ci<model.constraints.length;ci++){
        const c=model.constraints[ci],terms=Object.entries(c.terms);
        let min=0;
        for(const[n,a]of terms){if(!b[n])throw Error("Unknown model variable "+n);min+=a*(a>=0?b[n][0]:b[n][1]);}
        if(min>c.rhs)return{bounds:b,trace,contradiction:{constraint:ci,id:c.id,minimum:min,rhs:c.rhs},passes:pass+1};
        for(const[n,a]of terms){
          if(!a)continue;
          let other=0;for(const[m,z]of terms)if(m!==n)other+=z*(z>=0?b[m][0]:b[m][1]);
          const numerator=c.rhs-other,proposal=a>0?Math.floor(numerator/a):Math.ceil(numerator/a),before=b[n].slice(),after=before.slice();
          if(a>0)after[1]=Math.min(after[1],proposal);else after[0]=Math.max(after[0],proposal);
          if(after[0]!==before[0]||after[1]!==before[1]){
            trace.push({constraint:ci,id:c.id,variable:n,coefficient:a,minimum_other:other,numerator,denominator:a,proposal,before,after});
            b[n]=after;changed=true;
            if(after[0]>after[1])return{bounds:b,trace,contradiction:{constraint:ci,id:c.id,variable:n,empty_interval:after},passes:pass+1};
          }
        }
      }
      if(!changed)return{bounds:b,trace,contradiction:null,passes:pass+1};
    }throw Error("Interval fixed point limit");
  }
  function replayIntervals(model,result){
    const b=JSON.parse(JSON.stringify(model.bounds));
    for(let i=0;i<result.trace.length;i++){
      const t=result.trace[i],c=model.constraints[t.constraint],a=c.terms[t.variable];
      if(JSON.stringify(b[t.variable])!==JSON.stringify(t.before)||a!==t.coefficient||c.id!==t.id)return false;
      let other=0;for(const[n,z]of Object.entries(c.terms))if(n!==t.variable)other+=z*(z>=0?b[n][0]:b[n][1]);
      const v=a>0?Math.floor((c.rhs-other)/a):Math.ceil((c.rhs-other)/a);
      const after=b[t.variable].slice();if(a>0)after[1]=Math.min(after[1],v);else after[0]=Math.max(after[0],v);
      if(other!==t.minimum_other||v!==t.proposal||JSON.stringify(after)!==JSON.stringify(t.after))return false;
      b[t.variable]=after;
    }
    if(JSON.stringify(b)!==JSON.stringify(result.bounds))return false;
    if(result.contradiction){
      const q=result.contradiction;
      if(q.variable)return b[q.variable][0]>b[q.variable][1];
      const c=model.constraints[q.constraint];
      let min=0;for(const[n,a]of Object.entries(c.terms))min+=a*(a>=0?b[n][0]:b[n][1]);
      return min===q.minimum&&min>c.rhs;
    }
    return Object.values(b).every(([l,u])=>l<=u);
  }

  const previousBack=[];
  for(const [row,p]of [["F",0],["A",0],["E",8]]){
    const numerator=[p,p+1],quotient=numerator.map(x=>Math.floor(x/10));
    eq("arithmetic.previous."+row+".back",quotient,[0,0]);
    previousBack.push({row,coefficient:p,nextBackRange:[0,1],sumRange:numerator,forcedBack:0});
  }
  arithmetic.push({kind:"previous_reflected_ports",previousBack});
  function reflectedNextRange(q,b){return[Math.max(0,10*b-q),Math.min(1,10*b+9-q)];}
  const currentCases=[],validCurrent=[];
  for(const [bf,ba]of [[0,0],[0,1],[1,0],[1,1]]){
    const A=9+bf,al=Math.floor(A/10),E=A+ba-10*al,el=Math.floor(E/10),be=9-E-8+10*el;
    const fNextBack=reflectedNextRange(9,bf),aNextBack=reflectedNextRange(A,ba),eNextBack=reflectedNextRange(E,be);
    const bit=[0,1].includes(be),ranges=[fNextBack,aNextBack,eNextBack],valid=bit&&ranges.every(([l,h])=>l<=h)&&E>=0&&E<=18;
    eq("arithmetic.current."+bf+ba+".F_growing",A,9+bf);
    eq("arithmetic.current."+bf+ba+".A_growing",E+10*al,A+ba);
    eq("arithmetic.current."+bf+ba+".E_growing",9+10*el,E+8+be);
    eq("arithmetic.current."+bf+ba+".complete_bit_case",valid,ba===1);
    const record={backF:bf,backA:ba,backE:be,A,E,lowerNext:[0,al,el],fNextBack,aNextBack,eNextBack,accepted:valid};
    currentCases.push(record);
    if(valid)validCurrent.push(record);
  }
  eq("arithmetic.current.two_profiles",validCurrent.map(x=>({A:x.A,E:x.E,back:[x.backF,x.backA,x.backE],lowNext:x.lowerNext})),[
    {A:9,E:10,back:[0,1,1],lowNext:[0,0,1]},
    {A:10,E:1,back:[1,1,0],lowNext:[0,1,0]}
  ]);
  eq("arithmetic.current.first_F_next_back",validCurrent[0].fNextBack,[0,0]);
  eq("arithmetic.current.first_A_next_back",validCurrent[0].aNextBack,[1,1]);
  eq("arithmetic.current.second_F_next_back",validCurrent[1].fNextBack,[1,1]);
  arithmetic.push({kind:"complete_current_affine_cases",equations:["A_i=9+backF_i","E_i=A_i+backA_i-10*lowA_(i+1)","9=E_i+8+backE_i-10*lowE_(i+1)"],cases:currentCases});
  function equality(constraints,id,terms,rhs){
    constraints.push({id:id+".le",terms,rhs},{id:id+".ge",terms:Object.fromEntries(Object.entries(terms).map(([k,v])=>[k,-v])),rhs:-rhs});
  }
  function checkedInterval(label,model,expected,contradiction=false){
    const result=deriveIntervals(model);
    ck("interval."+label+".exact_trace",replayIntervals(model,result));
    eq("interval."+label+".contradiction",!!result.contradiction,contradiction);
    if(expected)for(const[k,v]of Object.entries(expected))eq("interval."+label+"."+k,result.bounds[k],v);
    arithmetic.push({kind:"independent_integer_interval_proof",label,model,result});
    return result;
  }
  const first=validCurrent[0],second=validCurrent[1];
  const firstFrame={
    followingFRange:[0,9],FnextBack:0,FnextLow:0,
    Aequation:"A_next=q+9",A_range:[9,18],AnextBack:1,
    Eequation:"E_next=A_next-10*lowA_second",
    D_equation:"D_next=E_next+1+backE_next-10*lowE_second"
  };
  eq("arithmetic.first.maximum_F",10*first.fNextBack[1]+9,9);
  eq("arithmetic.first.F_second_low",[Math.floor(0/10),Math.floor(9/10)],[0,0]);
  const zero={Fnext:0,Anext:9,Enext:9,FsecondLow:0,AsecondLow:0,EsecondLow:1};
  eq("arithmetic.zero.A",zero.Anext,zero.Fnext+9);
  eq("arithmetic.zero.E",zero.Enext,zero.Anext-10*zero.AsecondLow);
  eq("arithmetic.zero.E_second",Math.floor((zero.Enext+1)/10),zero.EsecondLow);
  eq("arithmetic.zero.D_constant",zero.Enext+1-10*zero.EsecondLow,0);
  arithmetic.push({kind:"first_profile_zero",frame:firstFrame,values:zero,Dnext:"backE_next",DnextRange:[0,1],qualification:"The actual reflected E bit remains in the public conclusion; it is not fixed to0 or1."});
  const positiveRange=[1,9],Apositive=positiveRange.map(q=>q+9),Epositive=positiveRange.map(q=>q-1);
  eq("arithmetic.first_positive.A_range",Apositive,[10,18]);
  eq("arithmetic.first_positive.A_second",Apositive.map(q=>Math.floor(q/10)),[1,1]);
  eq("arithmetic.first_positive.E_range",Epositive,[0,8]);
  eq("arithmetic.first_positive.E_second",Epositive.map(q=>Math.floor((q+1)/10)),[0,0]);
  const firstPositive={bounds:{q:[1,9],eBack:[0,1],D:[0,1]},constraints:[]};
  equality(firstPositive.constraints,"D_next=q+backE_next",{D:1,q:-1,eBack:-1},0);
  const firstPositiveResult=checkedInterval("first_profile_positive",firstPositive,{q:[1,1],eBack:[0,0],D:[1,1]});
  const secondFrame={
    followingFRange:[9,18],FnextBack:1,
    Aequation:"A_next=q-10*lowF_second",
    Eequation:"E_next=A_next+1+backA_next-10*lowA_second",
    D_equation:"D_next=E_next+1+backE_next-10*lowE_second"
  };
  eq("arithmetic.second.minimum_F",10*second.fNextBack[0]-1,9);
  const nine={Fnext:9,Anext:9,FsecondLow:0,AsecondLow:1};
  eq("arithmetic.nine.A",nine.Anext,nine.Fnext-10*nine.FsecondLow);
  eq("arithmetic.nine.A_second",Math.floor((nine.Anext+1)/10),nine.AsecondLow);
  eq("arithmetic.nine.E_constant",nine.Anext+1-10*nine.AsecondLow,0);
  const secondNine={bounds:{aBack:[0,1],eBack:[0,1],D:[0,1]},constraints:[]};
  equality(secondNine.constraints,"D_next=1+backA_next+backE_next",{D:1,aBack:-1,eBack:-1},1);
  const secondNineResult=checkedInterval("second_profile_nine",secondNine,{aBack:[0,0],eBack:[0,0],D:[1,1]});
  const qHigh=[10,18],aHigh=qHigh.map(q=>q-10),eHigh=[aHigh[0]+1,aHigh[1]+2];
  eq("arithmetic.second_high.F_second",qHigh.map(q=>Math.floor(q/10)),[1,1]);
  eq("arithmetic.second_high.A_range",aHigh,[0,8]);
  eq("arithmetic.second_high.A_second",aHigh.map(q=>Math.floor((q+1)/10)),[0,0]);
  eq("arithmetic.second_high.E_range",eHigh,[1,10]);
  const eSmall={bounds:{E:[1,9],eBack:[0,1],D:[0,1]},constraints:[]};
  equality(eSmall.constraints,"D_next=E_next+1+backE_next",{D:1,E:-1,eBack:-1},1);
  checkedInterval("second_profile_high_E1to9",eSmall,null,true);
  const eTen={bounds:{E:[10,10],eBack:[0,1],eBackSecond:[0,1],D:[0,1]},constraints:[]};
  equality(eTen.constraints,"D_next=1+backE_next",{D:1,eBack:-1},1);
  eTen.constraints.push({id:"actual_reflected_E_output_bound",terms:{E:1,eBackSecond:1,eBack:-10},rhs:9});
  checkedInterval("second_profile_high_E10",eTen,null,true);
  arithmetic.push({kind:"complete_following_partition",first:firstFrame,second:secondFrame,
    first_partition:[[0,0],[1,9]],second_partition:[[9,9],[10,18]],high_E_partition:[[1,9],[10,10]],
    surviving_F_values:[0,1,9],qualification:"Interval partitions cover the complete admissible coefficient ranges. No selected width, sampled word or candidate graph is used."});


  const derivedRows=[
    {Fnext:0,A:first.A,E:first.E,Anext:zero.Anext,Enext:zero.Enext,Dnext:"backE_next",backF:first.backF,backA:first.backA,backAnext:first.aNextBack[0]},
    {Fnext:firstPositiveResult.bounds.q[0],A:first.A,E:first.E,Anext:firstPositiveResult.bounds.q[0]+9,Enext:firstPositiveResult.bounds.q[0]-1,Dnext:firstPositiveResult.bounds.D[0],backF:first.backF,backA:first.backA,backAnext:first.aNextBack[0]},
    {Fnext:9,A:second.A,E:second.E,Anext:nine.Anext,Enext:secondNineResult.bounds.aBack[0],Dnext:secondNineResult.bounds.D[0],backF:second.backF,backA:second.backA,backAnext:secondNineResult.bounds.aBack[0]}
  ];
  eq("derived.all_public_correlations",derivedRows,[
    {Fnext:0,A:9,E:10,Anext:9,Enext:9,Dnext:"backE_next",backF:0,backA:1,backAnext:1},
    {Fnext:1,A:9,E:10,Anext:10,Enext:0,Dnext:1,backF:0,backA:1,backAnext:1},
    {Fnext:9,A:10,E:1,Anext:9,Enext:0,Dnext:1,backF:1,backA:1,backAnext:0}
  ]);
  const parameters={i:[1,1,0],previous:[0,1,0],next:[2,1,0],second:[3,1,0],L:[3,1,1],LplusOne:[4,1,1],LplusTwo:[5,1,1]},roomProofs=[];
  for(const [width,positions]of [["L",["previous","i","next"]],["LplusOne",["previous","i","next"]],["LplusTwo",["previous","i","next"]]]){
    for(const position of positions){
      const diff=parameters[width].map((x,j)=>x-parameters[position][j]);
      ck("room."+width+"."+position,diff[0]>=1&&diff.slice(1).every(x=>x>=0));
      roomProofs.push({width,position,difference:diff,strict:true});
    }
  }
  for(const width of ["L","LplusOne","LplusTwo"]){
    const diff=parameters[width].map((x,j)=>x-parameters.second[j]);
    ck("room."+width+".carry_i2",diff.every(x=>x>=0));
    roomProofs.push({width,position:"second",difference:diff,strict:false});
  }
  arithmetic.push({kind:"uniform_room_certificate",parameters:"i=r+1,L=r+3+s for arbitrary nonnegative r,s",coefficient_order:["constant","r","s"],parameters,roomProofs});
  function fact(id,text){findings.push({id,text});}
  fact("scope","One new Foundation-only full26 necessary point theorem and its fully applied imported example are independently reviewed. No actual canonical caller or global reverse-add assertion is introduced.");
  fact("domain","All26 inputs retain SAME F/A/E/D functions, exact adjacent growing maps, source widths L,L+1,L+2, previous coefficients0/0/8, three current lower carries0, currentF=D9 and nextD<=1.");
  fact("private_visibility","All three required private helpers are local literal copies from86a84. There is no imported private-name call or unbound alias module; only the exact accepted Foundation module is imported.");
  fact("helper_reuse","The completed621/18 helper supplier review is referenced without execution. Its current source and the complete Foundation body are included, and the exact copied helper contracts are checked.");
  fact("indices","All three next-column bounds and all three next growing equations explicitly use i+2. Natural subtraction at the previous index is justified by0<i, and all coefficient/carry room is derived uniformly from i+1<L.");
  fact("current_profiles","The actual previous reflected carries are0. Complete binary current reflected cases yield exactly A/E9/10 or10/1, with lower-next tuples001 or010 and the stated current reflected tuple.");
  fact("first_profile","In the A/E9/10 profile, the actual reflected F-next carry is0, so Fnext<=9. The growing equations split Fnext0 from the full interval1..9.");
  fact("zero_case","Fnext0 gives Anext9,Enext9 and Dnext=the actual reflected E-next bit. Both bit values remain in the conditional conclusion; no arbitrary choice is made.");
  fact("one_case","For Fnext>=1 in the first profile, Dnext=Fnext+backE_next<=1 forces Fnext1,backE_next0,Dnext1. The exact Anext10/Enext0 and reflected A ports follow.");
  fact("second_profile","In the A/E10/1 profile, reflected F-next is1 and forces Fnext>=9. The growing equations retain the boundaryFnext9 separately from the whole10..18 interval.");
  fact("large_interval_exclusion","For Fnext10..18, Enext lies in1..10. Enext1..9 gives Dnext>=2; Enext10 would require reflected E-next0 while its actual reflected quotient requires1. Both complete intervals are excluded.");
  fact("nine_case","The remaining Fnext9 case gives Anext9,Enext0,Dnext1, reflectedFcurrent1, reflectedAcurrent1 and reflectedAnext0.");
  fact("arithmetic_method","The independent argument uses complete affine carry-bit cases and explicit integer-interval proof traces. No word, width, graph, candidate or author DATA search is run.");
  fact("full_audit","Every binder, conditional branch, correlated field and all26 application arguments are identical between the complete source contract, metadata and imported audit.");
  fact("limits","The theorem states necessary local relations only. It does not assert any branch occurs in the actual196 orbit or provide native/elaboration/kernel acceptance.");
  return {schema:"p196-independent-three-growing-nine-small-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},
    inputs:PINNED_INPUTS,current:{source:PINNED_INPUTS.source,audit:PINNED_INPUTS.audit},
    full_endpoint_table:[{module,name:endpoint,arity:26,complete_public_header:signature.header,complete_imported_example:audited.header,arguments:bs}],
    complete_proof:proof,complete_applications:applications,explicit_index_specializations:specializations,
    local_helper_contracts:{growing:grow,bounds},independent_affine_interval_proofs:arithmetic,derived_correlations:derivedRows,
    checks,findings,performed:I.scope,
    qualification:"Independent source, type, API and local mathematical review only. No host/native, elaboration/kernel, old suite/DATA replay or actual196 occurrence claim."};
}
