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
function reviewFourSmallPoint20(I){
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

  function seq(s,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(s,"∧");out.push(X.strip(p[0]));s=p[1];}out.push(X.strip(s));return out;}
  function peelLets(s){const lets=[];s=s.trim();while(s.startsWith("let ")){const end=s.indexOf("\n");if(end<0)throw Error("Unterminated let");lets.push(s.slice(0,end).trim());s=s.slice(end+1).trim();}return{lets,rest:s};}
  function implications(s,n){const guards=[];for(let i=0;i<n;i++){const z=X.split(s,"→");guards.push(X.strip(z[0]));s=z[1];}return{guards,result:X.strip(s)};}
  function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
  function span(s,a,b){const x=s.indexOf(a),y=s.indexOf(b,x);if(x<0||y<x)throw Error("Missing span");return s.slice(x,y);}
  function specialized(s,i){s=X.subst(s,{i:String(i)});for(let j=0;j<3;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,op,b)=>String(op==="+"?Number(a)+Number(b):Math.max(Number(a)-Number(b),0)));return s;}



  const apps=[],mathChecks=[];
  for(const[key,file]of Object.entries(I.files)){F[key]=file.raw;for(const p of["git_blob","bytes","sha256"])eq("identity."+key+"."+p,U.pin(file.raw)[p],file.pin[p]);}
  const s=F.source,a=F.audit,p=F.parentSource,pa=F.parentAudit,n="three_growing_four_small_next_lower_nine",ns="P196.Direct196Nongrowth.HighSeventeenFiveNineNext";
  eq("selected.source",U.pin(s).git_blob,"606c42f8d33a00a0129eb016ea7331f8a0335677");eq("selected.audit",U.pin(a).git_blob,"cbb228aabdc18a34e91e1cb280ab2cb8befd96dc");
  eq("foundation.identity",U.pin(F.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  eq("imports.Foundation-only",imports(s),["P196.Foundations.LychrelDigitSums"]);eq("audit.import",imports(a),[ns]);
  eq("publics",publics(s),[...publics(p),n]);eq("private.inventory",privates(s),privates(p));
  for(const k of privates(p))eq("literal.private."+k,H.block(s,k),H.block(p,k));
  for(const k of publics(p))eq("literal.old.public."+k,H.block(s,k),H.block(p,k));
  const d=JSON.parse(F.delta),deltaStart=s.indexOf("\ntheorem "+n);
  eq("source.addition.exact",s.slice(deltaStart,s.indexOf("end "+ns,deltaStart)),d.new_declaration);
  eq("source.whole.inverse",s.replace(d.new_declaration,""),p);eq("audit.old.prefix",a.slice(0,pa.length),pa);
  for(const opt of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000","open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"]){has("scope.source."+opt,s,opt);has("scope.audit."+opt,a,opt);}
  ck("source.no.unchecked.escape",! /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(H.block(s,n)));
  const prior=JSON.parse(F.parentIndependentReproduction);eq("prior.scope",[prior.review.checks,prior.review.findings],[274,12]);
  for(const[k,v]of[["source",p],["audit",pa]])for(const field of["bytes","sha256","git_blob"])eq("prior.binding."+k+"."+field,prior.selected[k][field],U.pin(v)[field]);
  ck("prior.not_replayed",I.reuse.replayed===false);
  const expected=[
    ["f","Nat → Nat"],["a","Nat → Nat"],["e","Nat → Nat"],["d","Nat → Nat"],["L","Nat"],["i","Nat"],
    ["hf","Admissible L f"],["ha","Admissible (L+1) a"],["he","Admissible (L+2) e"],["hRoom","i+1<L"],
    ["hFG","carry f L=1"],["hAG","carry a (L+1)=1"],["hEG","carry e (L+2)=1"],
    ["hFA","nextColumns f L (i+1)=a (i+1)"],["hAE","nextColumns a (L+1) (i+1)=e (i+1)"],["hED","nextColumns e (L+2) (i+1)=d (i+1)"],
    ["hCurrent","f i=4 ∧ backCarry f L i=0 ∧ carry f (i+1)=0"],
    ["hAEPrevious","a i=7 ∧ e i=16 ∧ backCarry a (L+1) i=0 ∧ backCarry e (L+2) i=1"],
    ["hNextLow","carry a (i+1)=0 ∧ carry e (i+1)=1"],["hFNext","f (i+1)≤3"]
  ];

  const result="a (i+1)=f (i+1)+4 ∧ e (i+1)=f (i+1)+11 ∧ d (i+1)=f (i+1)+9 ∧ 9≤d (i+1) ∧ d (i+1)≤12 ∧ backCarry f L (i+1)=0 ∧ backCarry a (L+1) (i+1)=0 ∧ backCarry e (L+2) (i+1)=1 ∧ carry f (i+2)=0 ∧ carry a (i+2)=0 ∧ carry e (i+2)=1";
  const sig=typecheck("new20",s,n,expected,result).sig,b=body(s,n);
  const ex=auditExamples(a);eq("audit.examples",ex.length,4);
  const auditSig=H.signature(ex[3],"example",true);
  same("audit.full.universal.type",auditSig.result,"∀ "+sig.binders+", "+sig.result);
  same("audit.universal.function.application",ex[3].slice(auditSig.header.length),":= by exact "+ns+"."+n);
  has("audit.axiom",a,"#print axioms "+ns+"."+n);
  const parentBody=body(p,"three_growing_four_eighteen_next_nine");
  eq("literal.complete.proof.prefix",b.slice(0,b.indexOf("  have hLowNextF")),parentBody.slice(0,parentBody.indexOf("  have hLowNextF")));
  has("previous.index",b,"have hPrevious : i+1-1=i := by omega");
  function changed(label){const z=b.indexOf("change ",b.indexOf("have "+label+" :="));ck("change.start."+label,z>=0);const e=b.indexOf(" at "+label,z);ck("change.end."+label,e>z);return b.slice(z+7,e).trim();}
  function column(q,L){return q+" (i+1)≤18 ∧ carry "+q+" (i+1)≤1 ∧ carry "+q+" (i+2)≤1 ∧ backCarry "+q+" "+L+" (i+1)≤1 ∧ backCarry "+q+" "+L+" (i+2)≤1 ∧ 10*carry "+q+" (i+2)≤"+q+" (i+1)+carry "+q+" (i+1) ∧ "+q+" (i+1)+carry "+q+" (i+1)≤10*carry "+q+" (i+2)+9 ∧ 10*backCarry "+q+" "+L+" (i+1)≤"+q+" (i+1)+backCarry "+q+" "+L+" (i+2) ∧ "+q+" (i+1)+backCarry "+q+" "+L+" (i+2)≤10*backCarry "+q+" "+L+" (i+1)+9";}
  const eqs=[
    ["hFEq","f","L","a","hf","hRoom","hFG","hFA"],
    ["hAEq","a","(L+1)","e","ha","(by omega)","hAG","hAE"],
    ["hEEq","e","(L+2)","d","he","(by omega)","hEG","hED"]
  ];
  for(const [label,q,L,out,ha,room,grow,map] of eqs){
    const segment=span(b,"have "+label+" :="," at "+label)+ " at "+label;
    apps.push(application("application."+label,segment,"growing_balance",psig(s,"growing_balance"),[q,L,"(i+1)",ha,"(by omega)",room,grow]));
    has("rewrite."+label,b,"rw [hPrevious,"+map+"] at "+label);
    same("specialization."+label,changed(label),out+" (i+1)+10*(carry "+q+" (i+2)+backCarry "+q+" "+L+" i)="+q+" (i+1)+"+q+" i+carry "+q+" (i+1)+backCarry "+q+" "+L+" (i+1)");
  }
  for(const [label,q,L,ha] of [["hF","f","L","hf"],["hAC","a","(L+1)","ha"],["hEC","e","(L+2)","he"]]){
    const segment=b.slice(b.indexOf("have "+label+" :="));
    apps.push(application("application."+label,segment,"column_constraints",psig(s,"column_constraints"),[q,L,"(i+1)",ha,"(by omega)"]));
    same("specialization."+label,changed(label),column(q,L));
  }
  const atoms={
    "backCarry f L (i+2)":"bfNext","backCarry a (L+1) (i+2)":"baNext","backCarry e (L+2) (i+2)":"beNext",
    "backCarry f L (i+1)":"bf","backCarry a (L+1) (i+1)":"ba","backCarry e (L+2) (i+1)":"be",
    "carry f (i+2)":"nf","carry a (i+2)":"na","carry e (i+2)":"ne",
    "carry f (i+1)":"lf","carry a (i+1)":"la","carry e (i+1)":"le",
    "backCarry f L i":"bfPrev","backCarry a (L+1) i":"baPrev","backCarry e (L+2) i":"bePrev",
    "f (i+1)":"F","a (i+1)":"A","e (i+1)":"E","d (i+1)":"D",
    "f i":"FPrev","a i":"APrev","e i":"EPrev"
  };
  function scalar(t){let s=norm(t);for(const[k,v]of Object.entries(atoms).sort((x,y)=>norm(y[0]).length-norm(x[0]).length))s=s.split(norm(k)).join(v);ck("scalar.closed."+(++scalarCounter),!/(carry|backCarry|Admissible|nextColumns)/.test(s),{proposition:s});return s;}
  let scalarCounter=0;
  const base=expected.filter(([k])=>["hCurrent","hAEPrevious","hNextLow","hFNext"].includes(k)).map(x=>scalar(x[1]));
  for(const label of ["hFEq","hAEq","hEEq","hF","hAC","hEC"])base.push(scalar(changed(label)));

  const linearSteps=[
    ["hLowNextF","carry f (i+2)=0"],["hBackNextF","backCarry f L (i+1)=0"],["hAExact","a (i+1)=f (i+1)+4"],["hARange","4≤a (i+1) ∧ a (i+1)≤7"],
    ["hLowNextA","carry a (i+2)=0"],["hBackNextA","backCarry a (L+1) (i+1)=0"],["hEExact","e (i+1)=f (i+1)+11"],["hERange","11≤e (i+1) ∧ e (i+1)≤14"],
    ["hLowNextE","carry e (i+2)=1"],["hBackNextE","backCarry e (L+2) (i+1)=1"],["hDExact","d (i+1)=f (i+1)+9"]
  ];
  for(const[label,t]of linearSteps)has("source.step."+label,b,"have "+label+" : "+t+" := by omega");
  same("source.final.assembly",b.slice(b.lastIndexOf("  refine ")).trim(),"refine ⟨hAExact,hEExact,hDExact,?_,?_,hBackNextF,hBackNextA,hBackNextE,hLowNextF,hLowNextA,hLowNextE⟩ <;> omega");
  const resultTerms=["hAExact","hEExact","hDExact",null,null,"hBackNextF","hBackNextA","hBackNextE","hLowNextF","hLowNextA","hLowNextE"],returned=seq(sig.result,11);
  resultTerms.forEach((label,i)=>{if(label)same("return.conjunct."+i,returned[i],linearSteps.find(x=>x[0]===label)[1]);});
  same("return.lower",returned[3],"9≤d(i+1)");same("return.upper",returned[4],"d(i+1)≤12");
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


  function flatAnd(s){try{const z=X.split(s,"∧");return[...flatAnd(z[0]),...flatAnd(z[1])];}catch(e){if(!String(e).includes("Missing top-level"))throw e;return[norm(s)];}}
  const available=new Set(base.flatMap(flatAnd));
  const plans={
    hLowNextF:["F≤3","lf=0","10*nf≤F+lf"],
    hBackNextF:["F≤3","bfNext≤1","10*bf≤F+bfNext"],
    hAExact:["A+10*(nf+bfPrev)=F+FPrev+lf+bf","nf=0","bfPrev=0","FPrev=4","lf=0","bf=0"],
    hARange:["A=F+4","F≤3"],
    hLowNextA:["A≤7","la=0","10*na≤A+la"],
    hBackNextA:["A≤7","baNext≤1","10*ba≤A+baNext"],
    hEExact:["E+10*(na+baPrev)=A+APrev+la+ba","na=0","baPrev=0","A=F+4","APrev=7","la=0","ba=0"],
    hERange:["E=F+11","F≤3"],
    hLowNextE:["11≤E","le=1","ne≤1","E+le≤10*ne+9"],
    hBackNextE:["11≤E","be≤1","E+beNext≤10*be+9"],
    hDExact:["D+10*(ne+bePrev)=E+EPrev+le+be","ne=1","bePrev=1","E=F+11","EPrev=16","le=1","be=1"]
  };
  for(const[label,t]of linearSteps){const goal=scalar(t),needed=plans[label];needed.forEach((h,i)=>ck("math.source_fact."+label+"."+i,available.has(norm(h)),{fact:h}));prove(label,needed,goal);for(const x of flatAnd(goal))available.add(x);}
  prove("D.final_interval",["D=F+9","F≤3"],"9≤D ∧ D≤12");
  prove("interior.caller.obligations",["i+1<L"],"0<i+1 ∧ i+1<L ∧ i+1<L+1 ∧ i+1<L+2");
  findings.push(
    {id:"scope",statement:"New full20 only; literal parent three endpoints and four private helpers retain independent274/12 plus its earlier594 scope, without replay."},
    {id:"domain",statement:"Exactly20 original-style arguments: SAME F/A/E/D with L/L+1/L+2 widths, i+1<L, three growth bits and three actual nextColumns maps."},
    {id:"frame",statement:"Previous F/A/E4/7/16, previous reflected001 and current lows001 are explicit original hypotheses; Fnext≤3 replaces only the local eighteenth case."},
    {id:"small_f",statement:"Fnext≤3 forces actual F-next-low0 and current F-reflected0. No arbitrary identification of low/reflected bits."},
    {id:"a",statement:"SAME F→A balance gives A=F+4 in4..7, actual A low/reflected0."},
    {id:"e",statement:"SAME A→E balance gives E=F+11 in11..14, actual E low/reflected1."},
    {id:"d",statement:"SAME E→D balance gives D=F+9 in9..12. This uses the exact previous reflected E1 and low E1."},
    {id:"free_after_bits",statement:"All reflected-after carries at i+2 stay actual free ports. Bounds used in each implication are present in the corresponding column contract."},
    {id:"normalization",statement:"The unchanged complete proof prefix explicitly normalizes every i+2 carry atom; i+1−1=i and interior room are checked."},
    {id:"return",statement:"All eleven ordered public conjuncts, including both D bounds, match explicit proof assembly."},
    {id:"audit",statement:"Full universal20 type and qualified theorem-function application match exactly; all earlier examples/axiom commands are literal."},
    {id:"universal_math",statement:"Eleven source-linked scalar implications plus final bounds and room are independently proved over all Nat variables. No author/census/graph producer runs."},
    {id:"limits",statement:"PASS_SOURCE_ONLY_UNCOMPILED. No kernel/native or actual-orbit claim; actual24 delta has separately preserved parent qualifications."}
  );
  return{schema:"p196-independent-four-small-point20-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,counts:{new_endpoints:1,new_arguments:20,complete_calls:apps.length,universal_implications:mathChecks.length,counterexample_clauses:mathChecks.reduce((n,m)=>n+m.runs.length,0)},selected:{source:U.pin(s),audit:U.pin(a)},checks,applications:apps,mathematical_certificates:mathChecks,findings,reused_scope:I.reuse,limits:I.limits,execution:I.execution};
}
