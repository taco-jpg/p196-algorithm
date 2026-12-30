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

function reviewTwoThreeTenSmall(I){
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





  const apps=[],projections=[],mathChecks=[],Fcts={};
  function pSig(src,n){let z=H.block(src,n).replace(/^private /,"");if(!z.includes(":= by"))z=z.replace(":=",":= by\n  exact ");return H.signature(z,n);}
  function haveRegion(src,n){const at=src.indexOf("  have "+n);if(at<0)throw Error("Missing fact "+n);const end=src.indexOf("\n  have ",at+5);return src.slice(at,end<0?src.length:end);}
  function natNorm(s){s=norm(s);for(let j=0;j<4;j++){s=s.replace(/\(([A-Za-z_][A-Za-z0-9_]*|\d+)\)/g,"$1");s=s.replace(/10\*0/g,"0").replace(/10\*1\b/g,"10").replace(/\+0\b/g,"");s=s.replace(/\b(\d+)([+-])(\d+)\b/g,(_,a,o,b)=>String(o==="+"?+a + +b:Math.max(+a - +b,0)));}return s;}
  function dsame(id,a,b){eq(id,natNorm(a),natNorm(b));}
  function scalar(s,pairs){let v=norm(s);for(const[from,to]of pairs.slice().sort((a,b)=>norm(b[0]).length-norm(a[0]).length))v=v.split(norm(from)).join(to);return natNorm(v);}
  for(const[k,v]of Object.entries(I.files)){eq("input."+k+".identity",U.pin(v.raw),v.pin);F[k]=v.raw;}
  const s=F.source,a=F.audit,name="two_three_ten_small_future_ports",scalarName="narrow_two_three_ten_small_future",mod="P196.Direct196Nongrowth.NongrowingTwoThreeTenSmallFuture",
    sig=H.signature(s,name),sc=pSig(s,scalarName),b=body(s,name),
    bs=H.binders(sig.header,name),sbs=H.binders(sc.header,scalarName);
  eq("source.selected",U.pin(s).git_blob,"baebf67fd1ffeb4af679109341523654e4fd6817");
  eq("audit.selected",U.pin(a).git_blob,"5211ef431e13ab4fd8b8a98e02c8becee0d52f80");
  eq("Foundation.source",U.pin(F.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  eq("source.imports",imports(s),["P196.Foundations.LychrelDigitSums"]);eq("audit.import",imports(a),[mod]);
  eq("source.publics",publics(s),[name]);
  const helpers=["back_bit","growing_balance","nongrowing_balance","column_constraints"];
  eq("source.privates",privates(s),helpers.concat(scalarName));
  for(const n of helpers)eq("helper.literal_reuse."+n,H.block(s,n),H.block(F.reviewedHelpers,n));
  eq("helper.selected_parent",U.pin(F.reviewedHelpers).git_blob,"c9de104c76b5b0e798628fd8b1e8f73e79bdfdc0");
  eq("helper.peer",[JSON.parse(F.helpersPeer).metrics.checks,JSON.parse(F.helpersPeer).metrics.findings],[1518,22]);
  eq("helper.no_replay",I.reuse.helpers.replayed,false);
  has("source.namespace",s,"namespace "+mod);has("source.scope",s,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
  eq("source.options",s.match(/^set_option.*$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]);
  ck("source.no_holes_or_native",!/\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac)\b/.test(s));
  const expected=[
    ...["d","u","r","q","s"].map(n=>[n,"Nat → Nat"]),["N","Nat"],["i","Nat"],
    ...["d","u","r","q"].map(n=>["h"+n,"Admissible N "+n]),
    ["hi0","0<i"],["hi","i<N"],["hDNG","carry d N=0"],["hUNG","carry u N=0"],["hRNG","carry r N=0"],["hQG","carry q N=1"],
    ["hDU","nextColumns d N i=u i"],["hUR","nextColumns u N i=r i"],["hRQ","nextColumns r N i=q i"],["hQS","nextColumns q N i=s i"],
    ["hD","d i=2 ∨ d i=3"],["hLow","carry d i=0 ∧ carry u i=1 ∧ carry r i=1 ∧ carry q i=1"],
    ["hBack","backCarry d N i=0 ∧ backCarry u N i=0 ∧ backCarry r N i=1"],
    ["hQPrev","q (i-1)=10"],["hQBackPrev","backCarry q N (i-1)=1"],["hSmall","s i≤4"],["hNotThree","s i≠3"]
  ];
  eq("public.arity",bs.length,28);eq("public.names",bs.map(x=>x.name),expected.map(x=>x[0]));
  bs.forEach((v,j)=>same("public.type."+v.name,v.type,expected[j][1]));
  const scalarExpected=[
    ...["d","u","r","q","s","dn","un","rn","qn","db","ub","rb","qb","qbn"].map(n=>[n,"Nat"]),
    ["_hD","d=2 ∨ d=3"],["_hDB","db≤1"],["_hUB","ub≤1"],["_hRB","rb≤1"],["_hQB","qb≤1"],["_hQBN","qbn≤1"],
    ["_hDLow","10*dn≤d ∧ d≤10*dn+9"],["_hULow","10*un≤u+1 ∧ u+1≤10*un+9"],["_hRLow","10*rn≤r+1 ∧ r+1≤10*rn+9"],
    ["_hRBack","10≤r+rb ∧ r+rb≤19"],["_hQLow","10*qn≤q+1 ∧ q+1≤10*qn+9"],["_hQBack","10*qb≤q+qbn ∧ q+qbn≤10*qb+9"],
    ["_hDU","u+10*dn=2*d+db"],["_hUR","r+10*un=2*u+1+ub"],["_hRQ","q+10*(rn+1)=2*r+1+rb"],["_hQS","s+10*(qn+1)=q+10+1+qb"],
    ["_hSmall","s≤4"],["_hNotThree","s≠3"]
  ];
  eq("private.scalar_arity",sbs.length,32);eq("private.scalar_names",sbs.map(x=>x.name),scalarExpected.map(x=>x[0]));
  sbs.forEach((v,j)=>same("private.scalar_type."+v.name,v.type,scalarExpected[j][1]));
  const commonResult="dn=0 ∧ un=0 ∧ rn=1";
  const rowSpecs=[
    {d:2,qn:0,qb:0,u:4,r:9,q:0,s:1,db:0,ub:0,rb:1},
    {d:2,qn:0,qb:0,u:4,r:10,q:1,s:2,db:0,ub:1,rb:0},
    {d:2,qn:0,qb:0,u:5,r:11,q:3,s:4,db:1,ub:0,rb:0},
    {d:3,qn:1,u:6,r:14,q:9,s:0,db:0,ub:1,rb:0,qb:0,qbn:0},
    {d:3,qn:1,u:6,r:14,q:9,s:1,db:0,ub:1,rb:0,qb:1,qbn:1},
    {d:3,qn:1,u:6,r:14,q:10,s:2,db:0,ub:1,rb:1,qb:1},
    {d:3,qn:1,u:7,r:15,q:12,s:4,db:1,ub:0,rb:1,qb:1}
  ];
  const scFields=seq(sc.result,4);dsame("scalar.common_result",scFields.slice(0,3).join(" ∧ "),commonResult);
  const branch=X.split(scFields[3],"∨"),left=seq(X.strip(branch[0]),4),right=seq(X.strip(branch[1]),3);
  dsame("scalar.left_mode",left.slice(0,3).join(" ∧ "),"d=2 ∧ qn=0 ∧ qb=0");
  dsame("scalar.right_mode",right.slice(0,2).join(" ∧ "),"d=3 ∧ qn=1");
  function disjRows(t,count){const out=[];for(let j=0;j<count-1;j++){const p=X.split(t,"∨");out.push(X.strip(p[0]));t=p[1];}out.push(X.strip(t));return out;}
  const leftRows=disjRows(left[3],3),rightRows=disjRows(right[2],4);
  rowSpecs.forEach((r,j)=>{const skip=j<3?["d","qn","qb"]:["d","qn"];const expect=Object.entries(r).filter(([k])=>!skip.includes(k)).map(([k,v])=>k+"="+v).join(" ∧ ");dsame("scalar.exact_row."+j,j<3?leftRows[j]:rightRows[j-3],expect);});
  const pairs=[...["d","u","r","q","s"].map(n=>[n+" i",n]),...["d","u","r","q"].map(n=>["carry "+n+" (i+1)",n+"n"]),
    ...["d","u","r"].map(n=>["backCarry "+n+" N (i+1)",n+"b"]),["backCarry q N i","qb"],["backCarry q N (i+1)","qbn"]];
  dsame("public.complete_scalar_return",scalar(sig.result,pairs),sc.result);
  const ex=auditExamples(a);eq("audit.count",ex.length,1);const ax=H.signature(ex[0],"",true);
  same("audit.complete_domain",ax.binders,sig.binders);same("audit.complete_result",ax.result,sig.result);
  same("audit.fully_applied",ex[0].slice(ax.header.length),":= by exact "+mod+"."+name+" "+bs.map(x=>x.name).join(" "));
  has("audit.print_axioms",a,"#print axioms "+mod+"."+name);
  const scalarArgs=[...["d","u","r","q","s"].map(n=>"("+n+" i)"),...["d","u","r","q"].map(n=>"(carry "+n+" (i+1))"),
    ...["d","u","r"].map(n=>"(backCarry "+n+" N (i+1))"),"(backCarry q N i)","(backCarry q N (i+1))"];
  const gotArgs=argsAt(b,"narrow_two_three_ten_small_future",14);gotArgs.forEach((v,j)=>same("scalar.call_data_arg."+j,v,scalarArgs[j]));
  const map=Object.fromEntries(sbs.slice(0,14).map((v,j)=>[v.name,X.strip(scalarArgs[j])]));
  const scalarInst=sbs.slice(14).map(v=>X.subst(v.type,map));dsame("scalar.return_instantiation",scalar(X.subst(sc.result,map),pairs),scalar(sig.result,pairs));
  const cols={},boundsSig=pSig(s,"column_constraints"),ngSig=pSig(s,"nongrowing_balance"),growSig=pSig(s,"growing_balance");
  for(const n of["d","u","r","q"]){
    const label="h"+n.toUpperCase()+"Col",reg=haveRegion(b,label);
    apps.push(application("column."+n,reg,"column_constraints",boundsSig,[n,"N","i","h"+n,"hi"]));
    cols[label]=X.subst(boundsSig.result,{q:n,L:"N"});
  }
  for(const[n,edge]of[["d","DU"],["u","UR"],["r","RQ"]]){
    const label="h"+n.toUpperCase()+"Map",reg=haveRegion(b,label);
    apps.push(application("map."+n,reg,"nongrowing_balance",ngSig,[n,"N","i","h"+n,"hi","h"+n.toUpperCase()+"NG"]));
    has("map.same_row."+n,reg,"rw [h"+edge+"] at "+label);
  }
  apps.push(application("map.q",haveRegion(b,"hQMap"),"growing_balance",growSig,["q","N","i","hq","hi0","hi","hQG"]));
  has("map.same_row.q",haveRegion(b,"hQMap"),"rw [hQS] at hQMap");
  const projectionPaths={after_back:[2,2,2,2,1],current_back:[2,2,2,1],low_lower:[2,2,2,2,2,1],low_upper:[2,2,2,2,2,2,1],back_lower:[2,2,2,2,2,2,2,1],back_upper:[2,2,2,2,2,2,2,2]};
  for(const[label,t]of Object.entries(cols))for(const[k,path]of Object.entries(projectionPaths)){projections.push({label,path,type:X.project(t,path)});}
  const proofGoals=b.slice(b.indexOf("\n  · exact hD")).trim().split(/\n  · /).map((v,j)=>j===0?v.replace(/^· /,""):v);
  const expectedGoals=[
    "exact hD",
    "exact hDCol.2.2.2.2.1","exact hUCol.2.2.2.2.1","exact hRCol.2.2.2.2.1","exact hQCol.2.2.2.1","exact hQCol.2.2.2.2.1",
    "simpa only [hLow.1,Nat.add_zero] using And.intro hDCol.2.2.2.2.2.1 hDCol.2.2.2.2.2.2.1",
    "simpa only [hLow.2.1] using And.intro hUCol.2.2.2.2.2.1 hUCol.2.2.2.2.2.2.1",
    "simpa only [hLow.2.2.1] using And.intro hRCol.2.2.2.2.2.1 hRCol.2.2.2.2.2.2.1",
    "simpa only [hBack.2.2] using And.intro hRCol.2.2.2.2.2.2.2.1 hRCol.2.2.2.2.2.2.2.2",
    "simpa only [hLow.2.2.2] using And.intro hQCol.2.2.2.2.2.1 hQCol.2.2.2.2.2.2.1",
    "exact And.intro hQCol.2.2.2.2.2.2.2.1 hQCol.2.2.2.2.2.2.2.2",
    "simpa only [hLow.1,hBack.1,Nat.add_zero] using hDMap",
    "simpa only [hLow.2.1,hBack.2.1,Nat.add_zero] using hUMap",
    "simpa only [hLow.2.2.1,hBack.2.2] using hRMap",
    "simpa only [hQPrev,hQBackPrev,hLow.2.2.2] using hQMap",
    "exact hSmall","exact hNotThree"
  ];
  eq("public.remaining_scalar_goals",proofGoals.length,18);expectedGoals.forEach((v,j)=>same("public.scalar_goal."+j,proofGoals[j],v));
  const E=Object.fromEntries(expected);
  const projectionBindings=[
    ["_hDB","hDCol",projectionPaths.after_back],["_hUB","hUCol",projectionPaths.after_back],["_hRB","hRCol",projectionPaths.after_back],
    ["_hQB","hQCol",projectionPaths.current_back],["_hQBN","hQCol",projectionPaths.after_back]
  ];
  projectionBindings.forEach(([n,label,path])=>{const j=sbs.findIndex(v=>v.name===n);dsame("projection."+n,scalar(X.project(cols[label],path),pairs),scalar(X.subst(sbs[j].type,map),pairs));});
  const incoming=new Map([
    ["carry d i","0"],["carry u i","1"],["carry r i","1"],["carry q i","1"],
    ["backCarry d N i","0"],["backCarry u N i","0"],["backCarry r N i","1"],
    ["q (i-1)","10"],["backCarry q N (i-1)","1"]
  ]);
  function rewriteIncoming(t){t=norm(t);for(const[from,to]of[...incoming].sort((a,b)=>norm(b[0]).length-norm(a[0]).length))t=t.split(norm(from)).join(to);return natNorm(t);}
  const boundGoals=[
    ["_hDLow","hDCol",projectionPaths.low_lower,projectionPaths.low_upper],
    ["_hULow","hUCol",projectionPaths.low_lower,projectionPaths.low_upper],
    ["_hRLow","hRCol",projectionPaths.low_lower,projectionPaths.low_upper],
    ["_hRBack","hRCol",projectionPaths.back_lower,projectionPaths.back_upper],
    ["_hQLow","hQCol",projectionPaths.low_lower,projectionPaths.low_upper],
    ["_hQBack","hQCol",projectionPaths.back_lower,projectionPaths.back_upper]
  ];
  for(const[n,label,p1,p2]of boundGoals){
    const got=rewriteIncoming(X.project(cols[label],p1)+" ∧ "+X.project(cols[label],p2)),j=sbs.findIndex(v=>v.name===n);
    dsame("bounds_specialization."+n,scalar(got,pairs),scalar(X.subst(sbs[j].type,map),pairs));
  }
  const edgePairs=[["d","u","_hDU"],["u","r","_hUR"],["r","q","_hRQ"]];
  for(const[x,y,n]of edgePairs){
    let t=X.subst(ngSig.result,{q:x,L:"N"});t=t.split("nextColumns "+x+" N i").join(y+" i");
    const j=sbs.findIndex(v=>v.name===n);dsame("NG_specialization."+n,scalar(rewriteIncoming(t),pairs),scalar(X.subst(sbs[j].type,map),pairs));
  }
  let qgrow=X.subst(growSig.result,{q:"q",L:"N"}).replace("nextColumns q N i","s i");
  dsame("growing_specialization._hQS",scalar(rewriteIncoming(qgrow),pairs),scalar(X.subst(sbs[sbs.findIndex(v=>v.name==="_hQS")].type,map),pairs));
  eq("public.no_large_arithmetic_tail",/\bomega\b/.test(b),false);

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




  const P=Object.fromEntries(scalarExpected.slice(14));P._hNotThree="s<3 ∨ 3<s";
  const dnZero=prove("common.dn_zero",[P._hD,P._hDLow],"dn=0");
  const dRange=prove("common.D_range",[P._hD],"2≤d ∧ d≤3");
  const uRange=prove("common.U_range",[dRange,P._hDB,dnZero,P._hDU],"4≤u ∧ u≤7");
  const unZero=prove("common.un_zero",[uRange,P._hULow],"un=0");
  const rUpper=prove("common.R_upper",[uRange,unZero,P._hUB,P._hUR],"r≤16");
  const rLower=prove("common.R_lower",[P._hRBack,P._hRB],"9≤r");
  const rnOne=prove("common.rn_one",[rUpper,rLower,P._hRLow],"rn=1");
  const qUpper=prove("common.Q_upper",[rUpper,rnOne,P._hRB,P._hRQ],"q≤14");
  const qnBit=prove("common.Q_next_bit",[qUpper,P._hQLow],"qn≤1");
  const uTwo=prove("D2.U_upper",["d=2",dnZero,P._hDB,P._hDU],"u≤5");
  const rTwo=prove("D2.R_upper",[uTwo,unZero,P._hUB,P._hUR],"r≤12");
  const qTwo=prove("D2.Q_upper",[rTwo,rnOne,P._hRB,P._hRQ],"q≤6");
  const qnTwo=prove("D2.Q_next_zero",[qTwo,P._hQLow],"qn=0");
  const qbTwo=prove("D2.Q_back_zero",[qTwo,P._hQBN,P._hQBack],"qb=0");
  const sTwo=prove("D2.S_positive",[qnTwo,qbTwo,P._hQS],"1≤s");
  prove("D2.S_choices",[sTwo,P._hSmall,P._hNotThree],"s=1 ∨ s=2 ∨ s=4");
  const uThree=prove("D3.U_lower",["d=3",dnZero,P._hDU],"6≤u");
  const rThree=prove("D3.R_lower",[uThree,unZero,P._hUR],"13≤r");
  const qThree=prove("D3.Q_lower",[rThree,rnOne,P._hRQ],"7≤q");
  const qnThree=prove("D3.Q_next_one",[qThree,qnBit,P._hSmall,P._hQS],"qn=1",["qn"]);
  prove("D3.S_choices",[P._hSmall,P._hNotThree],"s=0 ∨ s=1 ∨ s=2 ∨ s=4");
  const partition=[],retained=[],eliminated=[],uniqueDigitProofs=new Set();
  function scalarValue(expr,env){const vars=Object.keys(env).sort(),p=arith(expr,vars);return p.slice(0,-1).reduce((s,v,j)=>s+v*BigInt(env[vars[j]]),p[p.length-1]);}
  function holds(expr,env){
    expr=X.strip(expr);
    for(const op of["∨","∧"]){const pair=splitMaybe(expr,op);if(pair)return op==="∨"?(holds(pair[0],env)||holds(pair[1],env)):(holds(pair[0],env)&&holds(pair[1],env));}
    let dep=0;for(let i=0;i<expr.length;i++){if(expr[i]==="(")dep++;else if(expr[i]===")")dep--;else if(dep===0&&["=","≤","<"].includes(expr[i])){const l=scalarValue(expr.slice(0,i),env),r=scalarValue(expr.slice(i+1),env);return expr[i]==="="?l===r:expr[i]==="≤"?l<=r:l<r;}}
    throw Error("Closed relation "+expr);
  }
  for(const d of[2,3])for(const db of[0,1])for(const ub of[0,1])for(const rb of[0,1])for(const qbn of[0,1]){
    const inlet={d,db,ub,rb,qbn},u=2*d+db,r=2*u+1+ub,q=2*r+1+rb-20;
    const partial={...inlet,dn:0,un:0,rn:1,u,r};
    ck("partition.Nat_values."+partition.length,u>=0&&r>=0,{inlet,u,r});
    if(r+rb<10||r+rb>19){const record={inlet,...partial,status:"EXCLUDED_R_BACK_INTERVAL",value:r+rb};partition.push(record);eliminated.push(record);continue;}
    ck("partition.Q_nonnegative."+partition.length,q>=0,{inlet,q});
    const qn=Math.floor((q+1)/10),qb=Math.floor((q+qbn)/10),sv=q+11+qb-10*(qn+1);
    const env={...partial,q,qn,qb,s:sv};
    const lowKey="q_low_"+q,backKey="q_back_"+q+"_"+qbn;
    if(!uniqueDigitProofs.has(lowKey)){prove("partition."+lowKey,["10*qn≤"+(q+1),(q+1)+"≤10*qn+9"],"qn="+qn);uniqueDigitProofs.add(lowKey);}
    if(!uniqueDigitProofs.has(backKey)){prove("partition."+backKey,["10*qb≤"+(q+qbn),(q+qbn)+"≤10*qb+9"],"qb="+qb);uniqueDigitProofs.add(backKey);}
    ck("partition.S_nonnegative."+partition.length,sv>=0,{inlet,q,qn,qb,s:sv});
    const valid={};
    for(const[n,premise]of Object.entries(P))valid[n]=holds(premise,env);
    const fails=Object.entries(valid).filter(([,v])=>!v).map(([n])=>n);
    const record={inlet,derived:env,source_hypotheses:valid,failed:fails};
    partition.push(record);
    if(fails.length){ck("partition.only_explicit_guards_reject."+partition.length,fails.every(n=>["_hSmall","_hNotThree"].includes(n)),{fails});eliminated.push(record);continue;}
    const hits=rowSpecs.map((row,j)=>Object.entries(row).every(([k,v])=>env[k]===v)?j:-1).filter(j=>j>=0);
    eq("partition.unique_stated_row."+partition.length,hits.length,1);
    ck("partition.complete_scalar_conclusion."+partition.length,holds(sc.result,env),{row:hits[0]});
    retained.push({...record,row:hits[0]});
  }
  eq("partition.complete_binary_count",partition.length,32);
  eq("partition.retained_states",retained.length,12);
  eq("partition.distinct_rows",[...new Set(retained.map(v=>v.row))].sort((a,b)=>a-b),[0,1,2,3,4,5,6]);
  for(let j=0;j<rowSpecs.length;j++){
    const states=retained.filter(x=>x.row===j),ports=[...new Set(states.map(x=>x.derived.qbn))].sort();
    eq("partition.Q_after_port."+j,ports,j===3?[0]:j===4?[1]:[0,1]);
  }
  const scalarProof=H.block(s,scalarName);
  has("source.common_dn",scalarProof,"have hDn : dn=0 := by omega");
  has("source.common_un",scalarProof,"have hUn : un=0 := by omega");
  has("source.common_rn",scalarProof,"have hRn : rn=1 := by omega");
  has("source.two_branches",scalarProof,"rcases _hD with hTwo | hThree");
  has("source.D2_mode",scalarProof,"have hQn : qn=0 := by omega");
  has("source.D3_mode",scalarProof,"have hQn : qn=1 := by omega");
  has("source.D2_choices",scalarProof,"have hChoices : s=1 ∨ s=2 ∨ s=4 := by omega");
  has("source.D3_choices",scalarProof,"have hChoices : s=0 ∨ s=1 ∨ s=2 ∨ s=4 := by omega");


  findings.push(
    {id:"scope",text:"One new public28 Foundation-only endpoint and one new private32 scalar contract; no actual24 transport or actual196 occurrence is inferred."},
    {id:"identity",text:"Exact baebf67 source and5211ef audit remain unchanged."},
    {id:"helper_reuse",text:"Four private helper declarations are literal to independently1518-reviewed c9de; their old proofs are not replayed."},
    {id:"domain",text:"All28 public names, exact row widths, positive/interior index, three nongrowing clocks and one growing Q clock are checked."},
    {id:"same_rows",text:"All four maps refer to the SAME current column and the given d/u/r/q/s functions."},
    {id:"inlet",text:"D is exactly2 or3, current low bits0111 and reflected D/U/R bits001, with preceding Q10 and reflected precedingQ1."},
    {id:"guards",text:"Both S≤4 and SAME S≠3 remain explicit caller hypotheses; no original-orbit guard is silently added."},
    {id:"common",text:"Independent universal inequalities force following low carries D/U/R=0/0/1."},
    {id:"D2",text:"The D2 arm has Q next low0/current reflected0 and exactly three correlated rows."},
    {id:"D3",text:"The D3 arm has Q next low1 and exactly four correlated rows."},
    {id:"exhaustion",text:"A separate complete32-case partition of the four actual bounded reflected bits and D2/3, after universal common deductions, yields12 scalar states and precisely seven stated projected rows. This is a local scalar certificate, not a width or orbit search."},
    {id:"Q_boundary",text:"The two Q9 rows fix current/next Q reflected bits to00 or11. Each of the other five rows retains both possible next reflected Q bits."},
    {id:"projection",text:"Every column_constraints projection, incoming bit rewrite, and three nongrowing plus one growing balance specialization matches the private scalar contract."},
    {id:"application",text:"All14 Nat data arguments and18 proof goals of the private32 application are checked; the public result is its complete literal substitution."},
    {id:"audit",text:"The imported example preserves the full28 domain and complete correlated result and explicitly applies all28 arguments."},
    {id:"proof_scope",text:"The public bridge contains no omega tail; arithmetic is confined to the new private scalar lemma. No compile-performance claim is made."},
    {id:"history",text:"Frozen author construction and publication history is bound by its complete reproduction reference. No author builder, linear checker, or producer is executed here."},
    {id:"qualification",text:"PASS_SOURCE_ONLY_UNCOMPILED is independent source/API/math review only. Native execution, imported object admission, future actual24 attachment, and the original guard remain separate."}
  );
  return{
    schema:"p196-independent-two-three-ten-small-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"verification_route",passed:checks.length,
    metrics:{checks:checks.length,findings:findings.length,public_arity:28,private_scalar_arity:32,exact_helper_applications:apps.length,projection_records:projections.length,new_implications:mathChecks.length,negated_clauses:mathChecks.reduce((z,p)=>z+p.runs.length,0),complete_binary_cases:partition.length,retained_scalar_states:retained.length,projected_rows:rowSpecs.length,source_corrections:0,audit_corrections:0,native:0},
    source:U.pin(s),audit:U.pin(a),complete_public_type:sig.type,complete_scalar_type:sc.type,scalar_arguments:scalarArgs,scalar_proof_goals:expectedGoals,
    exact_helper_applications:apps,projections,new_linear_certificates:mathChecks,complete_partition:partition,retained_states:retained,exact_seven_rows:rowSpecs,
    checks,findings,reuse:I.reuse,author_reproduction:U.pin(F.authorReproduction),exclusions:I.exclusions
  };
}
