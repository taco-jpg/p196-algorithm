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

function review219Through222(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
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





  const apps=[],contracts=[],projections=[],mathChecks=[],primitives=[];
  for(const[k,v]of Object.entries(I.files)){eq("input."+k,U.pin(v.raw),v.pin);F[k]=v.raw;}
  const fullSpec=[
    [219,"NongrowingFourTenSmallFuture",[["physical_four_ten_small_future",27],["nongrowing_two_zero_backs_small",12]],"5aba30f5cfb6f2203ce0943b2153fba67d1a6a50","4d008815d32b23ca9238d0ef9269dbe6d410c921"],
    [220,"ThreeGrowingEightNineTwelveFrame",[["three_growing_eight_nine_twelve_frame",22]],"f1b189dcef3d65b7ed2748166ec4f7c5dc10df1b","f1627a1425d64360f730a9499951c75650526b72"],
    [221,"NongrowingElevenBackOneZeroOne",[["nongrowing_eleven_back_one_zero_one_impossible",15]],"af43580fd48aa453128a5ab46288653cfda452f0","88e90af255d1c557bef934738c67c64b77775c95"],
    [222,"FourNongrowingOneTenFrame",[["four_nongrowing_one_ten_frame",23]],"1e06f9126cb2ffa59f3891c970259f9356c8678d","83721dd5cf378a826bc9582d7177b081f0b44453"]
  ],sigs={},proofs={},qualified={};
  function pSig(src,n){let z=H.block(src,n).replace(/^private /,"");if(!z.includes(":= by"))z=z.replace(":=",":= by\n  exact ");return H.signature(z,n);}
  function haveType(src,label){const at=src.indexOf("have "+label+" :");if(at<0)throw Error("Missing typed fact "+label);const colon=src.indexOf(":",at),end=src.indexOf(":=",colon);return src.slice(colon+1,end).trim();}
  function factRegion(src,label){const at=src.indexOf("  have "+label);if(at<0)throw Error("Missing fact "+label);const next=src.indexOf("\n  have ",at+5);return src.slice(at,next<0?src.length:next);}
  function substNat(s,M){return X.subst(s,M);}
  function scalar(s,pairs){let v=norm(s);for(const[from,to]of pairs.slice().sort((a,b)=>norm(b[0]).length-norm(a[0]).length)){v=v.split(norm(from)).join(to);}return v;}
  for(const[id,mod,ends,sp,ap]of fullSpec){
    const s=F["s"+id],a=F["a"+id],r=JSON.parse(F["r"+id]);eq(id+".source_pin",U.pin(s).git_blob,sp);eq(id+".audit_pin",U.pin(a).git_blob,ap);
    eq(id+".Foundation_only",imports(s),["P196.Foundations.LychrelDigitSums"]);
    eq(id+".audit_import",imports(a),["P196.Direct196Nongrowth."+mod]);
    has(id+".namespace",s,"namespace P196.Direct196Nongrowth."+mod);has(id+".namespace_close",s,"end P196.Direct196Nongrowth."+mod);
    has(id+".scope",s,"open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
    has(id+".audit_scope",a,"open P196.Direct196Nongrowth");
    eq(id+".public_inventory",publics(s),ends.map(e=>e[0]));
    eq(id+".options",s.match(/^set_option.*$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]);
    ck(id+".no_holes_or_native",!/\b(sorry|admit|axiom|native_decide|undefined)\b/.test(s));
    const exs=auditExamples(a);eq(id+".audit_count",exs.length,ends.length);
    ends.forEach(([n,arity],j)=>{
      const sig=H.signature(s,n),bs=H.binders(sig.header,n),ax=H.signature(exs[j],"",true),fq="P196.Direct196Nongrowth."+mod+"."+n;
      sigs[n]=sig;proofs[n]=body(s,n);qualified[n]=fq;
      eq(id+"."+n+".arity",bs.length,arity);same(id+"."+n+".audit_full_domain",ax.binders,sig.binders);same(id+"."+n+".audit_full_result",ax.result,sig.result);
      same(id+"."+n+".audit_all_arguments",exs[j].slice(ax.header.length),":= by exact @"+fq+" "+bs.map(v=>v.name).join(" "));
      has(id+"."+n+".axioms",a,"#print axioms "+fq);
      contracts.push({module:mod,name:n,arity,binders:bs,complete_type:sig.type,source:U.pin(s),audit:U.pin(a)});
    });
    for(const [path,raw]of[[mod+".lean.txt",s],["ImportedAudit.lean.txt",a]]){const e=r.files.find(v=>v.path===path);ck(id+".author_manifest."+path,!!e);for(const k of["git_blob","bytes","sha256"])eq(id+".author_manifest."+path+"."+k,e[k],U.pin(raw)[k]);}
  }
  eq("total_endpoints",contracts.length,5);eq("total_explicit_arguments",contracts.reduce((n,x)=>n+x.arity,0),99);
  const Q=[["q","Nat → Nat"],["L","Nat"],["i","Nat"]],
    expectedHelpers={
      ng_emission:{args:[...Q,["hng","carry q L=0"]],result:"nextColumns q L i=output q i+backOutput q L i"},
      ng_relation:{args:[...Q,["ha","Admissible L q"],["hi","i<L"],["hng","carry q L=0"]],result:"nextColumns q L i+10*(carry q (i+1)+backCarry q L i)=2*q i+carry q i+backCarry q L (i+1)"},
      low_bit:{args:[...Q,["hq","Admissible L q"],["hi","i≤L"]],result:"carry q i≤1"},
      low_bounds:{args:[["q","Nat → Nat"],["i","Nat"]],result:"10*carry q (i+1)≤q i+carry q i ∧ q i+carry q i≤10*carry q (i+1)+9"},
      back_bit:{args:[...Q,["hq","Admissible L q"]],result:"backCarry q L i≤1"},
      back_bounds:{args:[...Q,["ha","Admissible L q"],["hi","i<L"]],result:"10*backCarry q L i≤q i+backCarry q L (i+1) ∧ q i+backCarry q L (i+1)≤10*backCarry q L i+9"},
      growth_identity:{args:[["q","Nat → Nat"],["N","Nat"],["i","Nat"],["hq","Admissible N q"],["hg","carry q N=1"],["hi0","0<i"],["hi","i<N"]],result:"nextColumns q N i+10*carry q (N-(i-1))=output q i+q (i-1)+carry q (N-i)"}
    };
  for(const[n,e]of Object.entries(expectedHelpers)){
    const sg=pSig(F.s219,n),bs=H.binders(sg.header,n);
    eq("helper."+n+".arity",bs.length,e.args.length);bs.forEach((v,j)=>{eq("helper."+n+".name"+j,v.name,e.args[j][0]);same("helper."+n+".type"+j,v.type,e.args[j][1]);});
    same("helper."+n+".result",sg.result,e.result);primitives.push({name:n,header:sg.header});
  }
  for(const id of[220,221,222])for(const n of privates(F["s"+id]).filter(n=>expectedHelpers[n]))eq(id+".literal_primitive."+n,H.block(F["s"+id],n),H.block(F.s219,n));
  const fColumn=H.signature(F.foundation,"column_equation"),fBack=H.signature(F.foundation,"back_column_equation"),fOut=H.signature(F.foundation,"output_bounded"),fGrow=H.signature(F.foundation,"next_column_overflow_interior");
  same("Foundation.column_identity",fColumn.result,"output q i+10*carry q (i+1)=q i+carry q i");
  same("Foundation.back_identity",fBack.result,"backOutput q L i+10*backCarry q L i=q i+backCarry q L (i+1)");
  same("Foundation.output_digit",fOut.result,"output q i≤9");
  same("Foundation.growing_identity",fGrow.result,"nextColumns q L i+10*(carry q (i+1)+carry q (L-i+1))=q i+q (i-1)+carry q i+carry q (L-i)");
  same("Foundation.carry_bound",H.signature(F.foundation,"carry_bounded").result,"∀ i,i≤L → carry q i≤1");
  has("Foundation.backCarry_def",F.foundation,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
  has("Foundation.backOutput_def",F.foundation,"def backOutput (q : Nat → Nat) (L i : Nat) : Nat := output q (L - 1 - i)");
  has("Foundation.Admissible_symmetry",F.foundation,"(∀ i, i < L → q i = q (L - 1 - i))");
  const ng=H.block(F.s219,"ng_relation"),gr=H.block(F.s219,"growth_identity");
  apps.push(application("primitive.ng_column",ng,"column_equation",fColumn,["q","i"]));
  apps.push(application("primitive.ng_back",ng,"back_column_equation",fBack,["q","L","i","ha.2.2.2.1","hi"]));
  apps.push(application("primitive.ng_emission",ng,"ng_emission",pSig(F.s219,"ng_emission"),["q","L","i","hng"]));
  apps.push(application("primitive.grow_overflow",gr,"next_column_overflow_interior",fGrow,["q","N","i","hi0","hi","hq.2.2.2.1","hg"]));
  apps.push(application("primitive.grow_column",gr,"column_equation",fColumn,["q","i"]));
  has("primitive.growth_index",gr,"have hind : N-i+1 = N-(i-1) := by omega");
  has("primitive.growth_index_rewrite",gr,"rw [hind] at he");
  const emit=H.block(F.s219,"ng_emission");same("primitive.ng_unfold",emit.slice(emit.indexOf(":= by")),":= by simp only [nextColumns, hng, if_true, columnSum, reflected, backOutput]");
  const bb=H.block(F.s219,"back_bounds");has("primitive.back_output_definition",bb,"change backOutput q L i ≤ 9 at ho");
  for(const[n,args]of[["low_bit","carry_bounded q L hq.2.2.1 i hi"],["back_bit","carry_bounded q L hq.2.2.1 (L-i) (Nat.sub_le _ _)"]])has("primitive.bit_source."+n,H.block(F.s219,n),args);


  const commonN=[["N","Nat"],["i","Nat"]];
  function funs(ns){return ns.map(n=>[n,"Nat → Nat"]);}
  const e219=[...funs(["d","u","r","q","s"]),...commonN,["hd","Admissible N d"],["hu","Admissible N u"],["hr","Admissible N r"],["hq","Admissible N q"],["hi0","0<i"],["hi","i<N"],["hDNG","carry d N=0"],["hUNG","carry u N=0"],["hRNG","carry r N=0"],["hQGrow","carry q N=1"],["hDU","nextColumns d N i=u i"],["hUR","nextColumns u N i=r i"],["hRQ","nextColumns r N i=q i"],["hQS","nextColumns q N i=s i"],["hD","d i=4"],["hLow","carry d i=0 ∧ carry u i=1 ∧ carry r i=1 ∧ carry q i=1"],["hBack","backCarry d N i=0 ∧ backCarry u N i=0 ∧ backCarry r N i=1"],["hPrevious","q (i-1)=10"],["hPreviousBack","backCarry q N (i-1)=1"],["hSmall","s i≤4"]];
  const r219="u i=9 ∧ r i=9 ∧ q i=0 ∧ s i=1 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=0";
  typecheck("219.full27",F.s219,"physical_four_ten_small_future",e219,r219);
  typecheck("219.full12",F.s219,"nongrowing_two_zero_backs_small",[...funs(["s","v"]),...commonN,["hs","Admissible N s"],["hv","Admissible N v"],["hi","i<N"],["hNG","carry s N=0"],["hSV","nextColumns s N i=v i"],["hLow","carry s i=0"],["hSBack","backCarry s N i=0"],["hVBack","backCarry v N i=0"]],"s i≤4 ∧ carry s (i+1)=0 ∧ v i≤9 ∧ v i=2*s i+backCarry s N (i+1)");
  const e220=[...funs(["f","a","e","d"]),...commonN,["hf","Admissible N f"],["ha","Admissible (N+1) a"],["he","Admissible (N+2) e"],["hd","Admissible (N+3) d"],["hi0","0<i"],["hi","i<N"],["hFGrow","carry f N=1"],["hAGrow","carry a (N+1)=1"],["hEGrow","carry e (N+2)=1"],["hFA","nextColumns f N i=a i"],["hAE","nextColumns a (N+1) i=e i"],["hED","nextColumns e (N+2) i=d i"],["hPrevious","f (i-1)=8 ∧ a (i-1)=9 ∧ e (i-1)=12"],["hLow","carry f i=0 ∧ carry a i=0 ∧ carry e i=1"],["hPreviousBack","backCarry f N (i-1)=0 ∧ backCarry a (N+1) (i-1)=0 ∧ backCarry e (N+2) (i-1)=1"],["hDBack","backCarry d (N+3) i=1"]];
  const r220="((f i=0 ∧ a i=8 ∧ e i=17 ∧ d i=11 ∧ carry f (i+1)=0 ∧ backCarry f N i=0) ∨ (f i=1 ∧ a i=9 ∧ e i=18 ∧ d i=12 ∧ carry f (i+1)=0 ∧ backCarry f N i=0) ∨ (f i=10 ∧ a i=9 ∧ e i=18 ∧ d i=12 ∧ carry f (i+1)=1 ∧ backCarry f N i=1)) ∧ backCarry a (N+1) i=0 ∧ backCarry e (N+2) i=1 ∧ carry a (i+1)=0 ∧ carry e (i+1)=1";
  typecheck("220.full22",F.s220,"three_growing_eight_nine_twelve_frame",e220,r220);
  const e221=[...funs(["d","u","r"]),...commonN,["hd","Admissible N d"],["hu","Admissible N u"],["hr","Admissible N r"],["hi","i<N"],["hDNG","carry d N=0"],["hUNG","carry u N=0"],["hDU","nextColumns d N i=u i"],["hUR","nextColumns u N i=r i"],["hLow","carry d i=0 ∧ carry u i=1"],["hBack","backCarry d N i=1 ∧ backCarry u N i=0 ∧ backCarry r N i=1"]];
  typecheck("221.full15",F.s221,"nongrowing_eleven_back_one_zero_one_impossible",e221,"d i≠11");
  const e222=[...funs(["k","j","c","b","f"]),...commonN,["hk","Admissible N k"],["hj","Admissible N j"],["hc","Admissible N c"],["hb","Admissible N b"],["hi","i<N"],["hKNG","carry k N=0"],["hJNG","carry j N=0"],["hCNG","carry c N=0"],["hBNG","carry b N=0"],["hKJ","nextColumns k N i=j i"],["hJC","nextColumns j N i=c i"],["hCB","nextColumns c N i=b i"],["hBF","nextColumns b N i=f i"],["hLow","carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=1"],["hBack","backCarry k N i=1 ∧ backCarry j N i=1 ∧ backCarry c N i=0 ∧ backCarry b N i=0"],["hF","f i=1 ∨ f i=10"]];
  const r222="f i=10 ∧ k i=15 ∧ j i=10 ∧ c i=1 ∧ b i=4 ∧ carry k (i+1)=1 ∧ carry j (i+1)=1 ∧ carry c (i+1)=0 ∧ carry b (i+1)=0 ∧ backCarry k N (i+1)=0 ∧ backCarry j N (i+1)=0 ∧ backCarry c N (i+1)=1 ∧ backCarry b N (i+1)=1";
  typecheck("222.full23",F.s222,"four_nongrowing_one_ten_frame",e222,r222);
  const p219=proofs.physical_four_ten_small_future,p220=proofs.three_growing_eight_nine_twelve_frame,p221=proofs.nongrowing_eleven_back_one_zero_one_impossible,p222=proofs.four_nongrowing_one_ten_frame;


  const rows=[
    [219,"physical_four_ten_small_future",[["d","N","hd","hi"],["u","N","hu","hi"],["r","N","hr","hi"],["q","N","hq","hi"]]],
    [220,"three_growing_eight_nine_twelve_frame",[["f","N","hf","(by omega)"],["a","(N+1)","ha","(by omega)"],["e","(N+2)","he","(by omega)"]]],
    [221,"nongrowing_eleven_back_one_zero_one_impossible",[["d","N","hd","(by omega)"],["u","N","hu","(by omega)"],["r","N","hr","(by omega)"]]],
    [222,"four_nongrowing_one_ten_frame",[["k","N","hk","(by omega)"],["j","N","hj","(by omega)"],["c","N","hc","(by omega)"],["b","N","hb","(by omega)"]]]
  ];
  for(const[id,n,rs]of rows){
    const p=proofs[n],ss=F["s"+id];
    for(const[q,w,adm,room]of rs){
      const checksFor=[
        ["hBackBit_"+q+"_current","backCarry "+q+" "+w+" i≤1","back_bit",[q,w,"i",adm]],
        ["hLowBit_"+q+"_current","carry "+q+" i≤1","low_bit",[q,w,"i",adm,"(by omega)"]],
        ["hBackBit_"+q+"_next","backCarry "+q+" "+w+" (i+1)≤1","back_bit",[q,w,"(i+1)",adm]],
        ["hLowBit_"+q+"_next","carry "+q+" (i+1)≤1","low_bit",[q,w,"(i+1)",adm,"(by omega)"]],
        ["hOutput_"+q,"output "+q+" i≤9","output_bounded",[q,"i"]],
        ["hLow_"+q,"10*carry "+q+" (i+1)≤"+q+" i+carry "+q+" i ∧ "+q+" i+carry "+q+" i≤10*carry "+q+" (i+1)+9","low_bounds",[q,"i"]],
        ["hBack_"+q,"10*backCarry "+q+" "+w+" i≤"+q+" i+backCarry "+q+" "+w+" (i+1) ∧ "+q+" i+backCarry "+q+" "+w+" (i+1)≤10*backCarry "+q+" "+w+" i+9","back_bounds",[q,w,"i",adm,room]],
        ["hColumn_"+q,"output "+q+" i+10*carry "+q+" (i+1)="+q+" i+carry "+q+" i","column_equation",[q,"i"]]
      ];
      for(const[label,t,fn,args]of checksFor){
        same(id+"."+label+".type",haveType(p,label),t);
        apps.push(application(id+"."+label+".call",factRegion(p,label),fn,fn==="output_bounded"?fOut:fn==="column_equation"?fColumn:pSig(ss,fn),args));
      }
      same(id+".hCoeff_"+q+".type",haveType(p,"hCoeff_"+q),q+" i≤18");
      has(id+".hCoeff_"+q+".API",factRegion(p,"hCoeff_"+q),adm+".2.2.1 i "+room);
    }
  }
  for(const[id,n,rs]of[
    [219,"physical_four_ten_small_future",[["d","hd","hDNG","hDU"],["u","hu","hUNG","hUR"],["r","hr","hRNG","hRQ"]]],
    [221,"nongrowing_eleven_back_one_zero_one_impossible",[["d","hd","hDNG","hDU"],["u","hu","hUNG","hUR"]]],
    [222,"four_nongrowing_one_ten_frame",[["k","hk","hKNG","hKJ"],["j","hj","hJNG","hJC"],["c","hc","hCNG","hCB"],["b","hb","hBNG","hBF"]]]
  ])for(const[q,adm,ng,map]of rs){
    const p=proofs[n],frag=factRegion(p,"hStep_"+q);
    apps.push(application(id+".ng_relation."+q,frag,"ng_relation",pSig(F["s"+id],"ng_relation"),[q,"N","i",adm,id===219?"hi":"(by omega)",ng]));
    has(id+".ng_map_rewrite."+q,frag,"rw ["+map+"] at hStep_"+q);
  }
  apps.push(application("219.growing_Q",factRegion(p219,"hStep_q"),"growth_identity",pSig(F.s219,"growth_identity"),["q","N","i","hq","hQGrow","hi0","hi"]));
  has("219.growing_Q_literal_reflection",p219,"change nextColumns q N i+10*backCarry q N (i-1)=\n    output q i+q (i-1)+backCarry q N i at hStep_q");
  has("219.growing_Q_substitution",p219,"rw [hQS,hPrevious,hPreviousBack] at hStep_q");
  for(const[q,w,adm,grow,map]of[["f","N","hf","hFGrow","hFA"],["a","(N+1)","ha","hAGrow","hAE"],["e","(N+2)","he","hEGrow","hED"]]){
    const frag=factRegion(p220,"hStep_"+q);
    apps.push(application("220.growing_"+q,frag,"growth_identity",pSig(F.s220,"growth_identity"),[q,w,"i",adm,grow,"hi0","(by omega)"]));
    has("220.growing_"+q+".reflection",norm(frag),norm("change nextColumns "+q+" "+w+" i+10*backCarry "+q+" "+w+" (i-1)=output "+q+" i+"+q+" (i-1)+backCarry "+q+" "+w+" i at hStep_"+q));
    has("220.growing_"+q+".map",frag,"rw ["+map+"] at hStep_"+q);
  }
  apps.push(application("220.previous_A",factRegion(p220,"hPreviousA"),"back_bounds",pSig(F.s220,"back_bounds"),["a","(N+1)","(i-1)","ha","(by omega)"]));
  same("220.previous_index",haveType(p220,"hPreviousIndex"),"i-1+1=i");
  has("220.previous_index_rewrite",p220,"rw [hPreviousIndex] at hPreviousA");
  const p12=proofs.nongrowing_two_zero_backs_small;
  for(const[q,label,adm]of[["s","hBackS","hs"],["v","hBackV","hv"]])apps.push(application("219.small_"+label,factRegion(p12,label),"back_bounds",pSig(F.s219,"back_bounds"),[q,"N","i",adm,"hi"]));
  apps.push(application("219.small_ng",factRegion(p12,"hStep"),"ng_relation",pSig(F.s219,"ng_relation"),["s","N","i","hs","hi","hNG"]));
  has("219.small_ng_map",p12,"rw [hSV] at hStep");
  const smallFacts=[["hSUpper","s i≤9"],["hVUpper","v i≤9"],["hNextLow","carry s (i+1)=0"],["hValue","v i=2*s i+backCarry s N (i+1)"],["hSmall","s i≤4"]];
  smallFacts.forEach(([n,t])=>same("219.small_fact."+n,haveType(p12,n),t));
  const scalar220=pSig(F.s220,"three_growth_values"),scalar221=pSig(F.s221,"two_ng_eleven_values"),scalar222=pSig(F.s222,"four_ng_one_ten_values");
  contracts.push({private_name:"three_growth_values",complete_type:scalar220.type},{private_name:"two_ng_eleven_values",complete_type:scalar221.type},{private_name:"four_ng_one_ten_values",complete_type:scalar222.type});
  const c220=["(f i)","(a i)","(e i)","(d i)","(carry f (i+1))","(backCarry f N i)","(backCarry f N (i+1))","hLowBit_f_next","hBackBit_f_current","hBackBit_f_next","hFRange","hBack_f","hAUpper","hFAValue","hEValue","hDValue"];
  apps.push(application("220.scalar16",factRegion(p220,"hRows"),"three_growth_values",scalar220,c220));
  const c221=["(u i)","(r i)","(backCarry d N (i+1))","(backCarry u N (i+1))","(backCarry r N (i+1))","hBackBit_d_next","hBackBit_u_next","hBackBit_r_next","hUValue","hRValue","hRLower"];
  apps.push(application("221.scalar11",p221,"two_ng_eleven_values",scalar221,c221));
  const c222=["(k i)","(j i)","(c i)","(b i)","(f i)","(carry k (i+1))","(carry j (i+1))","(carry c (i+1))","(carry b (i+1))","(backCarry k N (i+1))","(backCarry j N (i+1))","(backCarry c N (i+1))","(backCarry b N (i+1))","⟨hLowBit_k_next,hLowBit_j_next,hLowBit_c_next,hLowBit_b_next, hBackBit_k_next,hBackBit_j_next,hBackBit_c_next,hBackBit_b_next⟩","hLowerK","hLowerJ","hLowerC","hLowerB","hReflectedK","hReflectedJ","hReflectedC","hReflectedB","hMapK","hMapJ","hMapC","hMapB","hF"];
  apps.push(application("222.scalar27",p222,"four_ng_one_ten_values",scalar222,c222));


  const t219=[
    ["hDLNext","carry d (i+1)=0"],["hUForm","u i=8+backCarry d N (i+1)"],["hULower","8≤u i"],["hUUpper","u i≤9"],
    ["hUNine","u i=9"],["hDBNext","backCarry d N (i+1)=1"],["hUBNext","backCarry u N (i+1)=0"],
    ["hULNext","carry u (i+1)=0"],["hRForm","r i=17+backCarry u N (i+1)"],["hRLower","17≤r i"],
    ["hRLNext","carry r (i+1)=1"],["hQLower","15≤q i"],["hQLNext","carry q (i+1)=1"],["hQOutputLower","6≤output q i"],
    ["hQB","backCarry q N i=1"]
  ];
  t219.forEach(([n,t])=>same("219.proof_fact."+n,haveType(p219,n),t));
  const tail219=p219.slice(p219.indexOf("  have hDBNext"));
  for(const[n,t]of[["hULNext","carry u (i+1)=1"],["hRNine","r i=9"],["hRBNext","backCarry r N (i+1)=1"],["hRLNext","carry r (i+1)=1"],["hQZero","q i=0"],["hQB","backCarry q N i=0"],["hQLNext","carry q (i+1)=0"],["hQOutput","output q i=1"],["hSOne","s i=1"]])same("219.final_fact."+n,haveType(tail219,n),t);
  has("219.complete_U_partition",p219,"by_cases hEight : u i=8");
  same("219.final_tuple",p219.slice(p219.lastIndexOf("  exact")), "exact ⟨hUNine,hRNine,hQZero,hSOne,hDLNext,hULNext,hRLNext,hQLNext,hDBNext,hUBNext,hRBNext,hQB⟩");
  same("219.small_final_tuple",p12.slice(p12.lastIndexOf("  exact")), "exact ⟨hSmall,hNextLow,hVUpper,hValue⟩");
  const t220=[["hAB","backCarry a (N+1) i=0"],["hAUpper","a i≤9"],["hALNext","carry a (i+1)=0"],["hAOutput","output a i=a i"],["hALower","8≤a i"],["hEValue","e i=a i+9"],["hELower","17≤e i"],["hEB","backCarry e (N+2) i=1"],["hELNext","carry e (i+1)=1"],["hDValue","d i+6=e i"],["hFRange","10*carry f (i+1)≤f i ∧ f i≤10*carry f (i+1)+9"],["hFAValue","a i+10*carry f (i+1)=f i+8+backCarry f N i"]];
  t220.forEach(([n,t])=>same("220.proof_fact."+n,haveType(p220,n),t));
  const v220=H.binders(scalar220.header,"three_growth_values");
  const exp220=[["f","Nat"],["a","Nat"],["e","Nat"],["d","Nat"],["lf","Nat"],["bf","Nat"],["bn","Nat"],["hLF","lf≤1"],["hBF","bf≤1"],["hBN","bn≤1"],["hLow","10*lf≤f ∧ f≤10*lf+9"],["hBack","10*bf≤f+bn ∧ f+bn≤10*bf+9"],["hA","a≤9"],["hFA","a+10*lf=f+8+bf"],["hAE","e=a+9"],["hED","d+6=e"]];
  eq("220.scalar_contract_arity",v220.length,16);v220.forEach((v,j)=>{eq("220.scalar_name"+j,v.name,exp220[j][0]);same("220.scalar_type"+j,v.type,exp220[j][1]);});
  const map220=[["f i","f"],["a i","a"],["e i","e"],["d i","d"],["carry f (i+1)","lf"],["backCarry f N i","bf"]];
  same("220.rows_match_scalar",scalar(X.project(sigs.three_growing_eight_nine_twelve_frame.result,[1]),map220),scalar220.result);
  same("220.final_tuple",p220.slice(p220.lastIndexOf("  exact")),"exact ⟨hRows,hAB,hEB,hALNext,hELNext⟩");
  const priv220=H.block(F.s220,"three_growth_values");
  has("220.scalar_bf_partition",priv220,"by_cases hBZero : bf=0");has("220.scalar_f_partition",priv220,"by_cases hFZero : f=0");has("220.scalar_lf_partition",priv220,"by_cases hLZero : lf=0");
  has("220.scalar_zero_constructor",priv220,"exact Or.inl ⟨hFZero,by omega,by omega,by omega,hLZero,hBZero⟩");
  has("220.scalar_one_constructor",priv220,"exact Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,hLZero,hBZero⟩)");
  has("220.scalar_ten_constructor",priv220,"exact Or.inr (Or.inr ⟨by omega,by omega,by omega,by omega,hLOne,hBOne⟩)");
  const t221=[["hDLNext","carry d (i+1)=1"],["hUValue","u i=2+backCarry d N (i+1)"],["hUUpper","u i≤3"],["hULNext","carry u (i+1)=0"],["hRValue","r i=2*u i+1+backCarry u N (i+1)"],["hRLower","10≤r i+backCarry r N (i+1)"]];
  t221.forEach(([n,t])=>same("221.proof_fact."+n,haveType(p221,n),t));same("221.scalar_result",scalar221.result,"False");
  const exp221=["Nat","Nat","Nat","Nat","Nat","db≤1","ub≤1","rb≤1","u=2+db","r=2*u+1+ub","10≤r+rb"],vb221=H.binders(scalar221.header,"two_ng_eleven_values");
  eq("221.scalar_contract_arity",vb221.length,11);vb221.forEach((v,j)=>same("221.scalar_type"+j,v.type,exp221[j]));
  has("221.same_assumed_D11",p221,"intro hEleven");
  const v222=H.binders(scalar222.header,"four_ng_one_ten_values"),hyp222=[
    "lk≤1 ∧ lj≤1 ∧ lc≤1 ∧ lb≤1 ∧ bk≤1 ∧ bj≤1 ∧ bc≤1 ∧ bb≤1",
    "10*lk≤k ∧ k≤10*lk+9","10*lj≤j+1 ∧ j+1≤10*lj+9","10*lc≤c+1 ∧ c+1≤10*lc+9","10*lb≤b+1 ∧ b+1≤10*lb+9",
    "10≤k+bk ∧ k+bk≤19","10≤j+bj ∧ j+bj≤19","c+bc≤9","b+bb≤9",
    "j+10*(lk+1)=2*k+bk","c+10*(lj+1)=2*j+1+bj","b+10*lc=2*c+1+bc","f+10*lb=2*b+1+bb","f=1 ∨ f=10"];
  eq("222.scalar_contract_arity",v222.length,27);
  v222.slice(0,13).forEach((v,j)=>same("222.scalar_variable"+j,v.type,"Nat"));hyp222.forEach((v,j)=>same("222.scalar_hypothesis"+j,v222[j+13].type,v));
  const map222=[["k i","k"],["j i","j"],["c i","c"],["b i","b"],["f i","f"],
    ...["k","j","c","b"].map(q=>["carry "+q+" (i+1)","l"+q]),
    ...["k","j","c","b"].map(q=>["backCarry "+q+" N (i+1)","b"+q])];
  same("222.public_return_from_private",scalar(sigs.four_nongrowing_one_ten_frame.result,map222),scalar222.result);
  for(const[n,j]of[["hLowerK",1],["hLowerJ",2],["hLowerC",3],["hLowerB",4],["hReflectedK",5],["hReflectedJ",6],["hReflectedC",7],["hReflectedB",8],["hMapK",9],["hMapJ",10],["hMapC",11],["hMapB",12]])same("222.scalar_actual_argument."+n,scalar(haveType(p222,n),map222),hyp222[j]);
  const priv222=H.block(F.s222,"four_ng_one_ten_values");
  same("222.private_final_tuple",priv222.slice(priv222.lastIndexOf("  exact")),"exact ⟨hFTen,hKFifteen,hJTen,hCOne,hBFour,hLKOne,hLJOne,hLCZero,hLBZero,hBKZero,hBJZero,hBCOne,hBBOne⟩");
  for(const[n,t]of[["hBUpper","b≤9"],["hCUpper","c≤9"],["hBNotNine","b≠9"],["hBStrict","b≤8"],["hLBZero","lb=0"],["hLCZero","lc=0"],["hBLower","1≤b"],["hFTen","f=10"],["hBBOne","bb=1"],["hBFour","b=4"],["hBCOne","bc=1"],["hCOne","c=1"],["hJLower","9≤j"],["hLJOne","lj=1"],["hBJZero","bj=0"],["hJTen","j=10"],["hLKOne","lk=1"],["hBKZero","bk=0"],["hKFifteen","k=15"]])same("222.private_fact."+n,haveType(priv222,n),t);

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




  prove("primitive.ng_balance",["out+10*lo=q+incoming","backout+10*back=q+afterback","next=out+backout"],"next+10*(lo+back)=2*q+incoming+afterback");
  prove("primitive.low_bounds",["out+10*lo=q+incoming","out≤9"],"10*lo≤q+incoming ∧ q+incoming≤10*lo+9");
  prove("primitive.back_bounds",["backout+10*back=q+afterback","backout≤9"],"10*back≤q+afterback ∧ q+afterback≤10*back+9");
  prove("primitive.growth_balance",["next+10*(lo+prevback)=q+prev+incoming+back","out+10*lo=q+incoming"],"next+10*prevback=out+prev+back");
  prove("primitive.predecessor_index",["i=p+1","n=i+r"],"n=p+(r+1)");
  prove("primitive.next_low_room",["i<n"],"i+1≤n");
  prove("primitive.widths_monotone",["i<n"],"i<n+1 ∧ i<n+2 ∧ i<n+3");
  prove("primitive.previous_room",["i=p+1","i<n"],"p<n ∧ p+1=i");

  prove("219.Dnext_low",["10*ld≤4"],"ld=0");
  prove("219.Uform",["u+10*ld=8+bd","ld=0"],"u=8+bd");
  prove("219.Urange",["u=8+bd","bd≤1"],"8≤u ∧ u≤9");
  prove("219.U8.next_low",["u=8","10*lu≤u+1"],"lu=0");
  prove("219.U8.Rform",["u=8","lu=0","r+10*lu=2*u+1+bu"],"r=17+bu");
  prove("219.U8.Rrange",["r=17+bu","bu≤1"],"17≤r ∧ r≤18");
  prove("219.U8.Rnext_low",["17≤r","r≤18","10*lr≤r+1","r+1≤10*lr+9"],"lr=1");
  prove("219.U8.Qlower",["17≤r","lr=1","q+10*(lr+1)=2*r+1+br"],"15≤q");
  prove("219.U8.Qnext_low",["15≤q","q≤18","10*lq≤q+1","q+1≤10*lq+9"],"lq=1");
  prove("219.U8.Qoutput",["15≤q","lq=1","oq+10*lq=q+1"],"6≤oq");
  prove("219.U8.Qback",["15≤q","bq≤1","bqn≤1","q+bqn≤10*bq+9"],"bq=1");
  prove("219.U8.small_contradiction",["6≤oq","s+10=oq+10+bq","s≤4"],"0=1");
  prove("219.U9.exhaustion",["8≤u","u≤9","u<8 ∨ 8<u"],"u=9");
  prove("219.U9.Dback_next",["u=9","u=8+bd"],"bd=1");
  prove("219.U9.Uback_next",["u=9","u+bu≤9"],"bu=0");
  prove("219.U9.Unext_low",["u=9","10*lu≤u+1","u+1≤10*lu+9"],"lu=1");
  prove("219.U9.Rnine",["u=9","bu=0","lu=1","r+10*lu=2*u+1+bu"],"r=9");
  prove("219.R9.Rback_next",["r=9","10≤r+br","br≤1"],"br=1");
  prove("219.R9.Rnext_low",["r=9","10*lr≤r+1","r+1≤10*lr+9"],"lr=1");
  prove("219.R9.Qzero",["r=9","br=1","lr=1","q+10*(lr+1)=2*r+1+br"],"q=0");
  prove("219.Q0.Qback",["q=0","bqn≤1","10*bq≤q+bqn"],"bq=0");
  prove("219.Q0.Qnext_low",["q=0","10*lq≤q+1"],"lq=0");
  prove("219.Q0.Qoutput",["q=0","lq=0","oq+10*lq=q+1"],"oq=1");
  prove("219.Q0.Sone",["oq=1","bq=0","s+10=oq+10+bq"],"s=1");
  prove("219.small.SVbounds",["s+sb≤9","v+vb≤9"],"s≤9 ∧ v≤9");
  prove("219.small.next_low",["s≤9","10*sn≤s"],"sn=0");
  prove("219.small.output",["sn=0","v+10*sn=2*s+sb"],"v=2*s+sb");
  prove("219.small.Sfour",["v≤9","v=2*s+sb"],"s≤4");


  prove("220.previous_A_current_back",["9+ba≤9"],"ba=0");
  prove("220.Aupper",["ba=0","a+ban≤10*ba+9"],"a≤9");
  prove("220.Anext_low",["a≤9","10*an≤a"],"an=0");
  prove("220.Aoutput",["an=0","oa+10*an=a"],"oa=a");
  prove("220.Alower",["a=of+8+bf"],"8≤a");
  prove("220.Evalue",["ba=0","oa=a","e=oa+9+ba"],"e=a+9");
  prove("220.Erange",["8≤a","a≤9","e=a+9"],"17≤e ∧ e≤18");
  prove("220.Eback",["17≤e","be≤1","e+ben≤10*be+9"],"be=1");
  prove("220.Enext_low",["17≤e","e≤18","10*en≤e+1","e+1≤10*en+9"],"en=1");
  prove("220.Dvalue",["en=1","be=1","oe+10*en=e+1","d+10=oe+12+be"],"d+6=e");
  prove("220.FAvalue",["a=of+8+bf","of+10*fn=f"],"a+10*fn=f+8+bf");
  const c220base=["lf≤1","bf≤1","bn≤1","10*lf≤f","f≤10*lf+9","10*bf≤f+bn","f+bn≤10*bf+9","a≤9","a+10*lf=f+8+bf","e=a+9","d+6=e"];
  prove("220.scalar.bf_partition",["bf≤1"],"bf=0 ∨ bf=1");
  prove("220.scalar.bf0.small",["bf=0","f+bn≤10*bf+9","10*lf≤f","a≤9","a+10*lf=f+8+bf"],"lf=0 ∧ f≤1");
  prove("220.scalar.bf0.f_partition",["f≤1"],"f=0 ∨ f=1");
  prove("220.scalar.zero_row",[...c220base,"bf=0","lf=0","f=0"],"f=0 ∧ a=8 ∧ e=17 ∧ d=11 ∧ lf=0 ∧ bf=0");
  prove("220.scalar.one_row",[...c220base,"bf=0","lf=0","f=1"],"f=1 ∧ a=9 ∧ e=18 ∧ d=12 ∧ lf=0 ∧ bf=0");
  prove("220.scalar.bf1.lf1",["bf=1","lf≤1","bn≤1","10*bf≤f+bn","a≤9","a+10*lf=f+8+bf"],"lf=1");
  prove("220.scalar.ten_row",[...c220base,"bf=1","lf=1"],"f=10 ∧ a=9 ∧ e=18 ∧ d=12 ∧ lf=1 ∧ bf=1");

  prove("221.D11.next_low",["10*dn≤11","11≤10*dn+9"],"dn=1");
  prove("221.D11.Uvalue",["dn=1","u+10*(dn+1)=22+db"],"u=2+db");
  prove("221.D11.Uupper",["u=2+db","db≤1"],"u≤3");
  prove("221.U_next_low",["u≤3","10*un≤u+1"],"un=0");
  prove("221.Rvalue",["un=0","r+10*un=2*u+1+ub"],"r=2*u+1+ub");
  prove("221.scalar.complete_impossible",["db≤1","ub≤1","rb≤1","u=2+db","r=2*u+1+ub","10≤r+rb"],"0=1");

  prove("222.BCupper",["b+bb≤9","c+bc≤9"],"b≤9 ∧ c≤9");
  prove("222.B9.Bback_zero",["b=9","b+bb≤9"],"bb=0");
  prove("222.B9.low_one",["b=9","10*lb≤b+1","b+1≤10*lb+9"],"lb=1");
  prove("222.B9.impossible",["b=9","bb=0","lb=1","f+10*lb=2*b+1+bb","f=1 ∨ f=10"],"0=1");
  prove("222.Bstrict",["b≤9","b<9 ∨ 9<b"],"b≤8");
  prove("222.Bnext_low",["b≤8","10*lb≤b+1"],"lb=0");
  prove("222.Cnext_nonzero_case",["lc≤1","0<lc"],"lc=1");
  prove("222.Cnext_one.Cnine",["lc=1","c≤9","10*lc≤c+1"],"c=9");
  prove("222.Cnine.back_zero",["c=9","c+bc≤9"],"bc=0");
  prove("222.Cnext_one.impossible",["lc=1","c=9","bc=0","b+10*lc=2*c+1+bc","b≤8"],"0=1");
  prove("222.Blower",["lc=0","b+10*lc=2*c+1+bc"],"1≤b");
  prove("222.Ften",["1≤b","lb=0","f+10*lb=2*b+1+bb","f=1 ∨ f=10"],"f=10");
  prove("222.Bback_one",["f=10","lb=0","bb≤1","f+10*lb=2*b+1+bb"],"bb=1");
  prove("222.Bfour",["f=10","lb=0","bb=1","f+10*lb=2*b+1+bb"],"b=4");
  prove("222.Cback_one",["b=4","lc=0","bc≤1","b+10*lc=2*c+1+bc"],"bc=1");
  prove("222.Cone",["b=4","lc=0","bc=1","b+10*lc=2*c+1+bc"],"c=1");
  prove("222.Jlower",["10≤j+bj","bj≤1"],"9≤j");
  prove("222.Jnext_low",["9≤j","lj≤1","j+1≤10*lj+9"],"lj=1");
  prove("222.Jback_zero",["c=1","lj=1","bj≤1","c+10*(lj+1)=2*j+1+bj"],"bj=0");
  prove("222.Jten",["c=1","lj=1","bj=0","c+10*(lj+1)=2*j+1+bj"],"j=10");
  prove("222.Knext_zero.Knine",["lk=0","10*lk≤k","k≤10*lk+9","10≤k+bk","bk≤1"],"k=9 ∧ bk=1");
  prove("222.Knext_zero.impossible",["lk=0","k=9","bk=1","j=10","j+10*(lk+1)=2*k+bk"],"0=1");
  prove("222.Knext_nonzero_one",["lk≤1","0<lk"],"lk=1");
  prove("222.Kback_zero",["j=10","lk=1","bk≤1","j+10*(lk+1)=2*k+bk"],"bk=0");
  prove("222.Kfifteen",["j=10","lk=1","bk=0","j+10*(lk+1)=2*k+bk"],"k=15");


  const findingData=[
    ["exact_sources","All four selected source blobs, four full applied audits, four author manifests, and the complete Foundation source are bound by whole-byte Git/SHA256 identities."],
    ["public_contracts","Five complete public declarations retain arities 27/12/22/15/23, totaling 99 explicit arguments. Every binder and complete result is checked against an independent literal contract."],
    ["fully_applied_audits","Every imported example repeats the full public type and explicitly supplies every argument to the fully qualified endpoint. Source review does not credit an unapplied constant as an audit."],
    ["import_identity","All four source modules import the bound P196.Foundations.LychrelDigitSums source. No unbound Foundation alias is used."],
    ["private_visibility","The needed carry helpers are declared locally in each module. Exact repeated helper bodies, public namespace scopes, and imported-audit scopes are checked."],
    ["foundation_semantics","Nongrowing balances and growing balances are linked to the exact Foundation column, reflected-column, output-bound, symmetry, and overflow-interior APIs."],
    ["natural_indices","The growing helper requires 0<i and i<N before rewriting N-i+1=N-(i-1). Previous-column and next-carry room obligations are checked over natural numbers."],
    ["literal_next_indices","Public low/back constraints explicitly expose i+1. The three growing rows use widths N, N+1, N+2 and preserve their distinct reflected carry indices."],
    ["219_small_upper","The full12 endpoint derives S<=4 from the two zero reflected carries and the SAME nongrowing S-to-V map. It requires no nongrowing assumption on V."],
    ["219_partition","The full27 endpoint exhausts U=8 or U=9 from its exact bounds. U=8 forces output Q>=6, contradicting the supplied S<=4 through the growing Q map."],
    ["219_correlated_return","The surviving full27 return is U/R/Q/S=9/9/0/1 with all twelve stated coefficient/carry fields. Q's reflected carry at i+1 remains unassigned."],
    ["220_previous_column","The previous A=9 and zero previous reflected carry force the current A reflected carry to zero before any three-growth classification."],
    ["220_three_rows","The private scalar contract has exactly the three stated rows F/A/E/D=0/8/17/11, 1/9/18/12, or 10/9/18/12 with their respective F carry pairs."],
    ["220_retained_domain","The full22 endpoint preserves every original caller, including D admissibility and its reflected-bit hypothesis. A proof using a stronger intermediate implication does not remove these public premises."],
    ["221_obstruction","Under D=11, the two nongrowing balances imply U<=3 and R<=8, whereas the required reflected R inlet gives R+nextbackR>=10 with nextbackR<=1. The exact contradiction is verified."],
    ["222_complete_scalar","The full23 endpoint checks the complete thirteen-field return F/K/J/C/B=10/15/10/1/4, next lows 1/1/0/0, and next reflected carries 0/0/1/1."],
    ["222_partitions","The private scalar proof retains all eight bounded carry variables. Its B=9, C-next=1, F=1, and K-next=0 rejections are checked as separate universal implications."],
    ["source_argument_alignment","Every primitive application, all public-to-private scalar arguments, explicit fact types, and final conjunction/disjunction assembly are checked against the exact source."],
    ["independent_arithmetic","New mathematical checks use exact integer inequalities, natural-number nonnegativity, and complete stated bit partitions. Recorded elimination certificates establish each implication; no sample-width inference is used."],
    ["provenance_scope","Author manifests are read for identity only. No author builder, author checker, earlier report, graph, census, or DATA producer is executed."],
    ["actual_attachment_separate","This receipt covers only these generic suppliers. It does not review the new actual24 consumer, claim an actual196 occurrence, or promote any parent consumer dependency."],
    ["execution_scope","The verdict is source/API/math review only. No Lean elaboration, kernel audit, compilation, native execution, host action, ref update, or activation is claimed."]
  ];
  findingData.forEach(([id,statement])=>findings.push({id,statement}));
  ck("report.all_checks_pass",checks.every(x=>x.status==="PASS"));
  return {
    schema:"p196-independent-suppliers-219-through-222-v1",
    status:"PASS_SOURCE_ONLY_UNCOMPILED",
    scope:I.scope,
    exact_input_files:Object.fromEntries(Object.entries(I.files).map(([k,v])=>[k,v.pin])),
    metrics:{
      checks:checks.length,findings:findings.length,modules:4,public_endpoints:5,explicit_arguments:99,
      private_scalar_contracts:3,complete_source_applications:apps.length,
      universal_implications:mathChecks.length,
      negated_clauses:mathChecks.reduce((n,x)=>n+x.runs.length,0),
      source_corrections:0,audit_corrections:0,
      author_program_replays:0,old_suite_replays:0,native_executions:0
    },
    public_and_private_contracts:contracts,
    local_primitives:primitives,
    source_applications:apps,
    checks,mathematical_implications:mathChecks,findings,
    scope_limits:I.scope_limits,
    reviewer_history:I.reviewer_history
  };
}
