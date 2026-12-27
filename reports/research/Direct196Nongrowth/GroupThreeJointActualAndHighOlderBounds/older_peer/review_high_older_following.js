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

const PINNED_INPUTS={"source":{"bytes":3514,"sha256":"8cd9704c7649ebc147e3ee648d5048c376f4b8c22c0ff7e172b7a28fffabf80d","git_blob":"d61638c754337cd7a9e15854895d8a2f260d30cb"},"audit":{"bytes":856,"sha256":"f9c4a5660cd20bb40731b4216ed333579f4e8952963b70fbd851a3caf588dbc8","git_blob":"e5fd6317edd9f62cdc0a62dfb4cbb414a99edc50"},"metadata":{"bytes":2698,"sha256":"01f5113dcbe35e87eee5b565dadcbbd132f7f7ea1f83a0ee90d10e2a37da27ce","git_blob":"d76434cbdff7edc2b4123d6bf6ffcdd3922a2a8a"},"authorInput":{"bytes":301158,"sha256":"dbbb8b373dcb89e51fd9f4de71b143bf47746732cbcbf81355db98f963e9ba87","git_blob":"742892ada715fca67664b27159e23944c92d53ad"},"priorRepro":{"bytes":3216,"sha256":"fa45b0ec8f78023e9b938a8566af8b31b5f9bd5edbefbbade021d5c63367547a","git_blob":"2c358bf7e56163f5abc81da0e04b4ac93e14fd07"}};

function reviewHighOlderFollowing(input){
 const raw=k=>input.files[k].raw,norm=s=>s.replace(/\s+/g,""),checks=[],findings=[],evidence={};
 function ck(id,b,d){if(!b)throw Error("REVIEW_FAILED "+id+(d?" "+JSON.stringify(d):""));checks.push({id,status:"PASS"});}
 function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});}
 function has(id,s,t){ck(id,norm(s).includes(norm(t)),t);}
 for(const[k,p]of Object.entries(PINNED_INPUTS)){eq("identity."+k,U.pin(raw(k)),p);eq("descriptor."+k,input.files[k].pin,p);}
 const s=raw("source"),a=raw("audit"),m=JSON.parse(raw("metadata")),author=JSON.parse(raw("authorInput"));
 const deps=Object.fromEntries(author.dependencies.map(d=>[d.role,d]));
 for(const [k,d]of Object.entries(deps))eq("dependency.identity."+k,U.pin(d.raw),d.pin);
 const foundation=deps["accepted Foundation source"].raw,donor=deps["literal existing three helper wrappers"].raw;
 eq("foundation.exact",U.pin(foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
 eq("helper.donor.exact",U.pin(donor).git_blob,"07c59ff6220d9058d2db893cb68cb7ead55f3480");
 eq("source.exact",U.pin(s).git_blob,"d61638c754337cd7a9e15854895d8a2f260d30cb");
 eq("audit.exact",U.pin(a).git_blob,"e5fd6317edd9f62cdc0a62dfb4cbb414a99edc50");
 eq("imports", [...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]);
 eq("metadata.imports",m.imports,["P196.Foundations.LychrelDigitSums"]);
 ck("no.axioms.or.untrusted.proof",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(s.replace(/^#print axioms.*$/gm,"")));
 has("scopes",s,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
 has("autoImplicit",s,"set_option autoImplicit false");
 has("async",s,"set_option Elab.async false");
 const helpers=["back_bit","back_step","nongrowing_balance"];
 eq("private.inventory",[...s.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),helpers);
 for(const n of helpers)eq("helper.literal."+n,H.block(s,n),H.block(donor,n));
 const n="high_exit_older_following_bounds",z=H.signature(s,n),bs=H.binders(z.header,n),e=m.endpoints[0];
 eq("public.inventory",[...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[n]);
 eq("arity",bs.length,14);eq("metadata.arity",e.arity,14);eq("argument.names",bs.map(x=>x.name),e.arguments);
 eq("public.header",z.header.trim(),e.header.trim());eq("public.result",z.result,e.return_type);
 const ex=a.slice(a.indexOf("example"),a.indexOf("#print axioms")).trim(),az=H.signature(ex,"",true),ap=ex.slice(ex.lastIndexOf(":= by")+5).trim();
 eq("audit.domain",norm(az.binders),norm(z.binders));eq("audit.result",norm(az.result),norm(z.result));
 eq("audit.all14.arguments",norm(ap),norm("exact "+m.module+"."+n+" "+bs.map(x=>x.name).join(" ")));
 has("audit.axiom.name",a,"#print axioms "+m.module+"."+n);
 const expectTypes=[
 ["c","Nat → Nat"],["b","Nat → Nat"],["f","Nat → Nat"],["N","Nat"],
 ["hc","Admissible N c"],["hb","Admissible N b"],["hRoom","9 ≤ N"],
 ["hCZero","carry c N = 0"],["hBZero","carry b N = 0"],
 ["hCB","nextColumns c N 8 = b 8"],["hBF","nextColumns b N 8 = f 8"],
 ["hCLow","carry c 8 = 0"],["hBLow","carry b 8 = 1"],
 ["hExit","f 7 = 14 + 2 * backCarry c N 8 + backCarry b N 8"]
 ];
 for(let i=0;i<14;i++)eq("domain."+expectTypes[i][0],[bs[i].name,norm(bs[i].type)],[expectTypes[i][0],norm(expectTypes[i][1])]);
 eq("return.exact",norm(z.result),norm("((f 7 = 14 ∨ f 7 = 16) → 1 ≤ f 8) ∧ (f 7 = 17 → f 8 ≤ 16)"));
 const body=H.block(s,n);
 const statements=[
 "c 8 ≤ 18","b 8 ≤ 18",
 "backCarry c N 8 = (c 8 + backCarry c N 9) / 10",
 "backCarry b N 8 = (b 8 + backCarry b N 9) / 10",
 "carry c 9 = c 8 / 10","carry b 9 = (b 8 + 1) / 10",
 "b 8 + 10 * (carry c 9 + backCarry c N 8) = 2 * c 8 + carry c 8 + backCarry c N 9",
 "f 8 + 10 * (carry b 9 + backCarry b N 8) = 2 * b 8 + carry b 8 + backCarry b N 9",
 "hBBackZero : backCarry b N 8 = 0","hCBackOne : backCarry c N 8 = 1",
 "hBBackOne : backCarry b N 8 = 1","hBUpper : b 8 ≤ 17"
 ];
 for(let i=0;i<statements.length;i++)has("proof.statement."+i,body,statements[i]);
 for(const [q,h]of [["c","hc"],["b","hb"]]){
  has("point.balance."+q,body,"nongrowing_balance "+q+" N 8 "+h+" (by omega) h"+q.toUpperCase()+"Zero");
  has("back.step."+q,body,"back_step "+q+" N 8 "+h+" (by omega)");
  has("current.back.bound."+q,body,"back_bit "+q+" N 8 "+h);
  has("next.back.bound."+q,body,"back_bit "+q+" N 9 "+h);
 }
 has("same.CB.rewrite",body,"rw [hCB] at hCBalance");has("same.BF.rewrite",body,"rw [hBF] at hBBalance");
 has("C.low.zero.rewrite",body,"rw [hCLow,Nat.add_zero]");
 has("B.low.one.rewrite",body,"rw [hBLow]");
 const apiNames=["carry_bounded","folded_carry_transition","next_column_no_overflow"];
 evidence.foundation_APIs=[];
 for(const name of apiNames){const q=H.signature(foundation,name);evidence.foundation_APIs.push({name,complete_header:q.header.trim()});ck("API.public."+name,new RegExp("^theorem "+name+"\\b","m").test(foundation));}
 has("back.bit.width.bound",H.block(s,"back_bit"),"(Nat.sub_le _ _)");
 has("back.step.reflection.identity",H.block(s,"back_step"),"L - (i + 1) = L - 1 - i");
 has("NG.balance.reflection.identity",H.block(s,"nongrowing_balance"),"L - 1 - i = L - (i + 1)");
 // Analytic partition, not a replay of the 76-state author calculation.
 eq("exit14.bits",14+2*0+0,14);eq("exit16.bits",14+2*1+0,16);eq("exit17.bits",14+2*1+1,17);
 ck("exit.even.beta-one.excluded",(14+2*0+1)%2===1&&(14+2*1+1)%2===1);
 ck("exit17.alpha-zero.too-small",14+2*0+1<17);
 eq("even.B.zero-to-eight.next-low",[Math.floor((0+1)/10),Math.floor((8+1)/10)],[0,0]);
 eq("even.B.zero-to-eight.F.lower",2*0+1+0,1);
 eq("even.B.nine.backnext-forced-zero",Math.floor((9+0)/10),0);
 ck("even.B.nine.backnext-one-excluded",Math.floor((9+1)/10)!==0);
 eq("even.B.nine.F",2*9+1-10,9);
 ck("odd.C.small-excluded",Math.floor((8+1)/10)<1);
 eq("odd.C.nine.nextback",Math.floor((9+1)/10),1);eq("odd.C.nine.next-low",Math.floor(9/10),0);
 eq("odd.C.nine.B",2*9+1-10,9);
 eq("odd.C.ten-to-eighteen.next-low",[Math.floor(10/10),Math.floor(18/10)],[1,1]);
 eq("odd.C.high.B.upper",2*18+1-20,17);
 ck("odd.B.back-one.lower9",Math.floor((8+1)/10)<1);
 eq("odd.B.nine.next-low",Math.floor((9+1)/10),1);
 eq("odd.B.nine.F",2*9+1+1-20,0);
 eq("odd.B.ten-to-seventeen.next-low",[Math.floor(11/10),Math.floor(18/10)],[1,1]);
 eq("odd.B.high.F.upper",2*17+1+1-20,16);
 evidence.analytic_partition={
  symbols:{x:"C8",y:"B8",z:"F8",alpha:"C-back8",beta:"B-back8",gamma:"C-back9",delta:"B-back9"},
  premises:"x,y<=18; bits alpha,beta,gamma,delta<=1; alpha=floor((x+gamma)/10); beta=floor((y+delta)/10); B8+10*(floor(x/10)+alpha)=2x+gamma; F8+10*(floor((y+1)/10)+beta)=2y+1+delta",
  even_exit:{bits:"F7=14 or16 implies beta=0",cases:[{B8:[0,8],next_low:0,F8:"2B8+1+delta>=1"},{B8:9,delta:0,next_low:1,F8:9}]},
  seventeen:{bits:"alpha=beta=1",C_cases:[{C8:9,gamma:1,C_next_low:0,B8:9},{C8:[10,18],C_next_low:1,B8:"2C8+gamma-20<=17"}],B_cases:[{B8:9,delta:1,next_low:1,F8:0},{B8:[10,17],next_low:1,F8:"2B8-19+delta<=16"}]},
  exhaustive_reason:"The reflected-carry equations split C and B at the only decimal boundary 9/10. Coefficients are bounded by18 and all carry ports by1.",author76_executed:false};
 findings.push(
 {id:"01",conclusion:"The only import is the exact existing Foundation module. No alias or unbound additional module is introduced."},
 {id:"02",conclusion:"The full14 caller list retains both actual nongrowing point maps, both admissible older rows, low carries C8=0/B8=1, and the exact F7 reflected-port correlation."},
 {id:"03",conclusion:"The three private wrappers are literal existing helpers and use public Foundation APIs with correct subtraction and width bounds."},
 {id:"04",conclusion:"All literal 8-to-9 carry and column equations have explicit reduced result types."},
 {id:"05",conclusion:"For F7=14 or16, B-back8=0; the complete B8<=8 versus B8=9 split proves F8>=1."},
 {id:"06",conclusion:"For F7=17, both reflected bits equal1; the C8=9 versus C8>=10 split gives B8<=17, then F8<=16."},
 {id:"07",conclusion:"The F8=0 possibility in the F7=17 branch remains valid; it is not excluded by this theorem."},
 {id:"08",conclusion:"The audit restates the entire14-argument type and explicitly applies all14 arguments in order."},
 {id:"09",conclusion:"No admissibility of f, whole-row equality, actual196 occurrence, palindrome, or global obstruction is asserted or silently assumed."},
 {id:"10",conclusion:"The independent certificate uses interval algebra, not the author's scalar76 program, builder, or any prior suite."},
 {id:"11",conclusion:"Source-only mathematical/API review; native compilation and kernel verification remain separate."}
 );
 return{schema:"p196-independent-high-older-following-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",candidate:{source:U.pin(s),audit:U.pin(a),metadata:U.pin(raw("metadata"))},summary:{checks:checks.length,findings:findings.length,endpoints:1,arity:14,native:0},checks,findings,complete_public_header:z.header.trim(),complete_literal_audit:a,evidence,input_members:PINNED_INPUTS,author_input_retained:U.pin(raw("authorInput")),author_program_executed:false,prior_suites_executed:false,candidate_changes:0,reviewer_history:input.reviewer_history};
}
