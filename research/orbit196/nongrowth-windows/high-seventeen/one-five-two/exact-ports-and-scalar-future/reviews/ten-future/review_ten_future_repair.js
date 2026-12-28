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
function reviewTenFutureProofRepair(I){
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


  const apps=[],mathChecks=[],projections=[],simpaChecks=[],scalarContracts=[],contexts={};
  for(const[k,v]of Object.entries(I.files)){const p=U.pin(v.raw);for(const t of["bytes","sha256","git_blob"])eq("identity."+k+"."+t,p[t],v.pin[t]);F[k]=v.raw;}
  const s=F.source,o=F.oldSource,a=F.audit,module="P196.Direct196Nongrowth.OneFiveTwoTenFuture";
  const names=["three_growing_ten_small_profiles","reflected_fifteen_small_guard_impossible","two_nongrowing_zero_zero_one_bound"],oldNames=["back_bit","growing_balance","nongrowing_balance","column_constraints","narrow_ten_output"],newNames=["narrow_ten_normalize","narrow_fifteen_normalize","narrow_three_ten_profiles","narrow_fifteen_small_values","narrow_two_zero_one"];
  eq("source.selected",U.pin(s).git_blob,"ce9099c7c35cc21685e840702ab8cbd9ccf192a4");eq("source.old",U.pin(o).git_blob,"3413e5115c9d731cc4becdbfd5b0a839b055ad22");eq("audit.selected",U.pin(a).git_blob,"66d3a02e650a1fd9984a89c8bd2e17bec13d05ac");
  eq("foundation",U.pin(F.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  eq("source.import",imports(s),["P196.Foundations.LychrelDigitSums"]);eq("source.publics",publics(s),names);eq("source.privates",privates(s),oldNames.concat(newNames));
  for(const n of oldNames)eq("old_private.literal."+n,H.block(s,n),H.block(o,n));
  eq("options",s.match(/^set_option .+$/gm),o.match(/^set_option .+$/gm));eq("opens",s.match(/^open .+$/gm),o.match(/^open .+$/gm));
  ck("source.no_escape",!/\b(sorry|admit|native_decide|unsafe|implemented_by|by_contra)\b|^axiom\s/m.test(s));
  const start=s.indexOf("private theorem "+newNames[0]),end=s.indexOf("theorem "+names[0]+"\n"),added=s.slice(start,end);eq("insert.inventory",privates(added),newNames);
  let inverse=s.slice(0,start)+s.slice(end);for(const n of names)inverse=inverse.replace(H.block(inverse,n),H.block(o,n));eq("source.whole_inverse",inverse,o);
  const meta=JSON.parse(F.metadata),auditEx=auditExamples(a);eq("audit.count",auditEx.length,3);eq("audit.import",imports(a),[module]);eq("metadata.source",meta.source,U.pin(s));eq("metadata.audit",meta.audit,U.pin(a));eq("metadata.module",meta.module,module);
  for(let i=0;i<3;i++){const n=names[i],sig=H.signature(s,n),old=H.signature(o,n),bs=H.binders(sig.header,n),ex=H.signature(auditEx[i],"",true);eq("public."+n+".header_literal",sig.header,old.header);eq("public."+n+".return_literal",sig.result,old.result);eq("public."+n+".arity",bs.length,[21,27,15][i]);ck("public."+n+".no_omega",!/\bomega\b/.test(body(s,n)));same("audit."+n+".binders",ex.binders,sig.binders);same("audit."+n+".result",ex.result,sig.result);same("audit."+n+".full_application",auditEx[i].slice(ex.header.length),":= by exact "+module+"."+n+" "+bs.map(x=>x.name).join(" "));has("audit."+n+".axioms",a,"#print axioms "+module+"."+n);apps.push(application("audit."+n,auditEx[i],module+"."+n,sig,bs.map(x=>x.name)));eq("metadata."+n+".header",meta.endpoints[i].header,sig.header);eq("metadata."+n+".result",meta.endpoints[i].return_type,sig.result);eq("metadata."+n+".arguments",meta.endpoints[i].arguments,bs.map(x=>x.name));}
  const prior=JSON.parse(F.priorPeer),readback=JSON.parse(F.priorReadback);eq("reuse.repro",U.pin(F.priorPeer).git_blob,I.reuse.reproduction);eq("reuse.count",prior.review.checks,1034);eq("reuse.findings",prior.review.findings,18);eq("reuse.old_source",prior.selected.source,U.pin(o));eq("reuse.audit",prior.selected.audit,U.pin(a));eq("reuse.readback",U.pin(F.priorReadback).git_blob,I.reuse.later_readback);ck("reuse.all_raw_readback",readback.members.every(x=>x.whole_readback));eq("reuse.no_replay",I.reuse.execution,"NOT_REPLAYED");
  const specs={
    narrow_ten_normalize:{v:["x","y","n","b"],p:[["_hRaw","y+10*(n+1)=x+10+1+b"]],r:"y+10*n=x+1+b"},
    narrow_fifteen_normalize:{v:["x","y","n","b"],p:[["_hRaw","y+10*(n+1)=x+15+1+b"]],r:"y+10*n=x+6+b"},
    narrow_three_ten_profiles:{v:["f","a","e","d","fn","fb","fbn","an","ab","abn","en","eb","ebn"],p:[["_hFBound","f≤11"],["_hFC","fn≤1 ∧ fb≤1 ∧ fbn≤1 ∧ 10*fn≤f+1 ∧ f+1≤10*fn+9 ∧ 10*fb≤f+fbn ∧ f+fbn≤10*fb+9"],["_hAC","an≤1 ∧ ab≤1 ∧ abn≤1 ∧ 10*an≤a ∧ a≤10*an+9 ∧ 10*ab≤a+abn ∧ a+abn≤10*ab+9"],["_hEC","en≤1 ∧ eb≤1 ∧ ebn≤1 ∧ 10*en≤e+1 ∧ e+1≤10*en+9 ∧ 10*eb≤e+ebn ∧ e+ebn≤10*eb+9"],["_hFM","a+10*fn=f+1+fb"],["_hAM","e+10*an=a+3+ab"],["_hEM","d+10*en=e+1+eb"]],r:"a≤9 ∧ e≤13 ∧ d≤9 ∧ an=0 ∧ (2≤d ∧ d≤4 → fb=0 ∧ ab=0 ∧ ((f=6 ∧ a=7 ∧ e=10 ∧ d=2 ∧ fn=0 ∧ en=1 ∧ eb=1) ∨ (f=7 ∧ a=8 ∧ e=11 ∧ d=3 ∧ fn=0 ∧ en=1 ∧ eb=1) ∨ (f=8 ∧ a=9 ∧ e=12 ∧ d=4 ∧ fn=0 ∧ en=1 ∧ eb=1) ∨ (f=9 ∧ a=0 ∧ e=3 ∧ d=4 ∧ fn=1 ∧ en=0 ∧ eb=0)))"},
    narrow_fifteen_small_values:{v:["d","u","r","q","s","dn","un","rn","qn","dbn","ubn","rbn","qb","qbn"],p:[["_hD","d≤9"],["_hBits","dbn≤1 ∧ ubn≤1 ∧ rbn≤1 ∧ qbn≤1"],["_hDCols","10*dn≤d ∧ 10≤d+dbn"],["_hUCols","10*un≤u+1 ∧ u+1≤10*un+9"],["_hRLow","10*rn≤r+1"],["_hQLow","10*qn≤q+1"],["_hQBack","10*qb≤q+qbn"],["_hDM","u+10*(dn+1)=2*d+dbn"],["_hUM","r+10*(un+1)=2*u+1+ubn"],["_hRM","q+10*rn=2*r+1+rbn"],["_hQM","s+10*qn=q+6+qb"]],r:"s=7 ∨ s=8"},
    narrow_two_zero_one:{v:["d","u","r","dn","un","dbn","ubn","rbn"],p:[["_hBits","dbn≤1 ∧ ubn≤1 ∧ rbn≤1"],["_hDLow","10*dn≤d"],["_hDBack","d+dbn≤9"],["_hULow","10*un≤u+1 ∧ u+1≤10*un+9"],["_hUBack","u+ubn≤9"],["_hRBack","10≤r+rbn"],["_hDM","u+10*dn=2*d+dbn"],["_hUM","r+10*un=2*u+1+ubn"]],r:"2≤d ∧ d≤4"}
  };
  for(const[n,c]of Object.entries(specs)){const raw=H.block(s,n).replace(/^private /,""),sig=typecheck("scalar."+n,raw,n,c.v.map(x=>[x,"Nat"]).concat(c.p),c.r).sig;ck("scalar."+n+".labels",c.p.length>0&&c.p.every(x=>x[0].startsWith("_")));scalarContracts.push({name:n,arguments:H.binders(sig.header,n),result:sig.result});}
  function exprTree(raw){
    const t=raw.match(/[A-Za-z_][A-Za-z0-9_]*|\d+|[()+*]/g)||[];if(t.join("")!==raw)throw Error("Expression token "+raw);let at=0;
    const num=x=>typeof x==="string"&&/^\d+$/.test(x);
    function reduce(op,a,b){if(num(a)&&num(b))return String(op==="+"?BigInt(a)+BigInt(b):BigInt(a)*BigInt(b));if(op==="+"){if(a==="0")return b;if(b==="0")return a;}if(op==="*"){if(a==="0"||b==="0")return"0";if(a==="1")return b;if(b==="1")return a;}return[op,a,b];}
    function atom(){const x=t[at++];if(x==="("){const y=sum();if(t[at++]!==")")throw Error("Expression close");return y;}if(!x||!/^[A-Za-z_0-9]/.test(x))throw Error("Expression atom");return x;}
    function prod(){let a=atom();while(t[at]==="*"){at++;a=reduce("*",a,atom());}return a;}
    function sum(){let a=prod();while(t[at]==="+"){at++;a=reduce("+",a,prod());}return a;}
    const r=sum();if(at!==t.length)throw Error("Expression tail");return r;
  }
  function propTree(raw){raw=X.strip(raw);if(raw==="False")return "False";for(const op of["→","∨","∧"]){let p;try{p=X.split(raw,op);}catch(e){if(!String(e).includes("Missing top-level"))throw e;}if(p)return[op,propTree(p[0]),propTree(p[1])];}let dep=0;for(let i=0;i<raw.length;i++){const ch=raw[i];if(ch==="(")dep++;else if(ch===")")dep--;else if(dep===0&&["=","≤","<"].includes(ch))return[ch,exprTree(raw.slice(0,i)),exprTree(raw.slice(i+1))];}throw Error("Proposition "+raw);}

  function scalarize(raw){let t=norm(raw);const entries=[];for(const q of["f","a","e","d","u","r","q","s"]){const W=q==="a"?"(N+1)":q==="e"?"(N+2)":"N";entries.push(["backCarry"+q+W+"(i+1)",q+"bn"],["backCarry"+q+W+"(i-1)",q+"bp"],["backCarry"+q+W+"i",q+"b"],["carry"+q+"(i+1)",q+"n"],["carry"+q+"i",q+"l"],[q+"(i-1)",q+"p"],[q+"i",q]);}entries.sort((a,b)=>b[0].length-a[0].length);for(const[x,y]of entries)t=t.split(x).join(y);for(let z=0;z<6;z++)t=t.replace(/\(([A-Za-z_][A-Za-z0-9_]*)\)/g,"$1");return t;}
  function sameProp(id,a,b){if(norm(a)===norm(b)){same(id,a,b);return;}eq(id,propTree(scalarize(a)),propTree(scalarize(b)));}
  function gs(n){let raw=H.block(s,n).replace(/^private /,"");if(n==="back_bit")raw=raw.replace(":=\n  carry_bounded",":= by\n  exact carry_bounded");return H.signature(raw,n);}
  function madeContext(name,isPrivate=false){
    const sig=isPrivate?gs(name):H.signature(s,name),decl=H.binders(sig.header,name),main=body(isPrivate?H.block(s,name).replace(/^private /,""):s,name),facts=Object.fromEntries(decl.map(x=>[x.name,x.type]));
    function resolve(arg){const m=/^([A-Za-z_][A-Za-z0-9_]*)(\.[12])*$/.exec(arg);if(!m||!facts[m[1]])throw Error("Missing fact "+name+" "+arg);const path=arg.slice(m[1].length).split(".").filter(Boolean).map(Number),out=path.length?X.project(facts[m[1]],path):facts[m[1]];if(path.length)projections.push({endpoint:name,argument:arg,type:out});return out;}
    function typed(label){const p=main.indexOf("have "+label+" :");if(p<0)throw Error("Missing typed "+name+" "+label);const a=main.indexOf(":",p),z=main.indexOf(":=",a);return main.slice(a+1,z).trim();}
    function addTyped(label,want){same(name+".typed."+label,typed(label),want);facts[label]=typed(label);return facts[label];}
    function call(label,callee,args,override={},fragment){
      const sig2=gs(callee),bs=H.binders(sig2.header,callee),frag=fragment||main.slice(main.indexOf("have "+label+" :="));apps.push(application(name+".call."+label,frag,callee,sig2,args));const sub={};
      for(let j=0;j<bs.length;j++){const p=bs[j],arg=args[j],want=X.subst(p.type,sub);if(p.type!=="Nat"&&p.type!=="Nat → Nat"){const got=Object.prototype.hasOwnProperty.call(override,j)?override[j]:resolve(arg);if(norm(want).startsWith("Admissible"))same(name+".calltype."+label+"."+p.name,got,want);else sameProp(name+".calltype."+label+"."+p.name,got,want);}sub[p.name]=/^[A-Za-z_][A-Za-z0-9_]*$|^\d+$/.test(X.strip(arg))?X.strip(arg):arg;}facts[label]=X.subst(sig2.result,sub);return facts[label];
    }
    function simpaFact(label,from,rewrites,want){
      addTyped(label,want);let raw=scalarize(resolve(from));const sub={};for(const rule of rewrites)if(!rule.startsWith("Nat.")){const[x,y]=X.split(resolve(rule),"=");sub[scalarize(x)]=scalarize(y);}raw=X.subst(raw,sub);eq(name+".simpa."+label,propTree(raw),propTree(scalarize(want)));has(name+".simpa_code."+label,main,"simpa only ["+rewrites.join(",")+"] using "+from);simpaChecks.push({endpoint:name,label,source:resolve(from),rewrites,target:want});return facts[label];
    }
    function bundle(id,target,terms){
      const fields=H.chain(target);eq(name+".bundle."+id+".length",terms.length,fields.length);const record=[];
      for(let j=0;j<terms.length;j++){const[arg,rules=[]]=terms[j],from=resolve(arg);let raw=scalarize(from),subs={};for(const rule of rules)if(!rule.startsWith("Nat.")){const[x,y]=X.split(resolve(rule),"=");subs[scalarize(x)]=scalarize(y);}raw=X.subst(raw,subs);eq(name+".bundle."+id+"."+j,propTree(raw),propTree(scalarize(fields[j])));if(rules.length){has(name+".bundle_code."+id+"."+j,main,"simpa only ["+rules.join(",")+"] using "+arg);simpaChecks.push({endpoint:name,label:id+"."+j,source:from,rewrites:rules,target:fields[j]});}record.push({proof:arg,rewrites:rules,target:fields[j]});}return{target,components:record};
    }
    function applyScalar(callee,natArgs,initialProofs,proofGroups,target,tailExpected,tailStart,tailEnd){
      const spec=specs[callee],sg=gs(callee),sub=Object.fromEntries(spec.v.map((x,j)=>[x,X.strip(natArgs[j])])),args=natArgs.concat(initialProofs);eq(name+".apply."+callee+".nat_arity",natArgs.length,spec.v.length);eq(name+".apply."+callee+".all_arity",H.binders(sg.header,callee).length,spec.v.length+spec.p.length);eq(name+".apply."+callee+".arguments",argsAt(main.slice(main.indexOf("apply "+callee)),callee,args.length),args);
      const checked=[];for(let j=0;j<initialProofs.length;j++){const want=X.subst(spec.p[j][1],sub);sameProp(name+".apply_initial."+callee+"."+j,resolve(initialProofs[j]),want);checked.push({proof:initialProofs[j],target:want});}
      for(let j=initialProofs.length;j<spec.p.length;j++){const want=X.subst(spec.p[j][1],sub),group=proofGroups[j-initialProofs.length];checked.push(bundle(spec.p[j][0],want,group));}
      sameProp(name+".apply."+callee+".result",X.subst(spec.r,sub),target);
      const begin=main.indexOf(tailStart),end=tailEnd?main.indexOf(tailEnd,begin):main.length;if(begin<0||end<begin)throw Error("Missing apply tail "+callee);same(name+".apply."+callee+".whole_tail",main.slice(begin,end),tailExpected);
      apps.push({call:callee,arity:spec.v.length+spec.p.length,natural_arguments:natArgs,checked_proofs:checked,result:target});return X.subst(spec.r,sub);
    }
    const obj={name,sig,decl,main,facts,resolve,typed,addTyped,call,simpaFact,bundle,applyScalar};contexts[name]={public:isPrivate?false:true,binders:decl,facts};return obj;
  }
  function currentMaps(C,rows){for(const[label,q,W,adm,room,growing,grow,map,out]of rows){C.call(label,growing?"growing_balance":"nongrowing_balance",growing?[q,W,"i",adm,"hi0",room,grow]:[q,W,"i",adm,room,grow]);has(C.name+".rewrite."+label,C.main,"rw ["+map+"] at "+label);same(C.name+".map."+label,C.resolve(map),"nextColumns "+q+" "+W+" i="+out+" i");const needle="nextColumns "+q+" "+W+" i";ck(C.name+".map_head."+label,C.facts[label].includes(needle));C.facts[label]=C.facts[label].replace(needle,out+" i");}}
  function cc(C,label,q,W,adm,room){C.call(label,"column_constraints",[q,W,"i",adm,room]);}

  const C1=madeContext(names[0]);C1.addTyped("hAi","i<N+1");C1.addTyped("hEi","i<N+2");
  has("room.hAi",C1.main,"have hAi : i<N+1 := Nat.lt_trans hi (Nat.lt_succ_self N)");
  has("room.hEi",C1.main,"have hEi : i<N+2 := Nat.lt_trans hAi (Nat.lt_succ_self (N+1))");
  cc(C1,"hFC","f","N","hf","hi");cc(C1,"hAC","a","(N+1)","ha","hAi");cc(C1,"hEC","e","(N+2)","he","hEi");
  currentMaps(C1,[["hFM","f","N","hf","hi",true,"hFG","hFA","a"],["hAM","a","(N+1)","ha","hAi",true,"hAG","hAE","e"],["hEM","e","(N+2)","he","hEi",true,"hEG","hED","d"]]);
  C1.simpaFact("hFRaw","hFM",["hPrev.1","hLow.1","hBackPrev.1"],"a i+10*(carry f (i+1)+1)=f i+10+1+backCarry f N i");
  C1.call("hFN","narrow_ten_normalize",["(f i)","(a i)","(carry f (i+1))","(backCarry f N i)","hFRaw"]);
  C1.simpaFact("hAN","hAM",["hPrev.2.1","hLow.2.1","hBackPrev.2.1","Nat.add_zero"],"e i+10*carry a (i+1)=a i+3+backCarry a (N+1) i");
  C1.simpaFact("hERaw","hEM",["hPrev.2.2","hLow.2.2","hBackPrev.2.2"],"d i+10*(carry e (i+1)+1)=e i+10+1+backCarry e (N+2) i");
  C1.call("hEN","narrow_ten_normalize",["(e i)","(d i)","(carry e (i+1))","(backCarry e (N+2) i)","hERaw"]);
  function sevenCC(label,low,zero){return[[label+".2.2.1"],[label+".2.2.2.1"],[label+".2.2.2.2.1"],[label+".2.2.2.2.2.1",zero?[low,"Nat.add_zero"]:[low]],[label+".2.2.2.2.2.2.1",zero?[low,"Nat.add_zero"]:[low]],[label+".2.2.2.2.2.2.2.1"],[label+".2.2.2.2.2.2.2.2"]];}
  const tail1=String.raw`  · refine ⟨hFC.2.2.1,hFC.2.2.2.1,hFC.2.2.2.2.1,?_,?_,
      hFC.2.2.2.2.2.2.2.1,hFC.2.2.2.2.2.2.2.2⟩
    · simpa only [hLow.1] using hFC.2.2.2.2.2.1
    · simpa only [hLow.1] using hFC.2.2.2.2.2.2.1
  · refine ⟨hAC.2.2.1,hAC.2.2.2.1,hAC.2.2.2.2.1,?_,?_,
      hAC.2.2.2.2.2.2.2.1,hAC.2.2.2.2.2.2.2.2⟩
    · simpa only [hLow.2.1,Nat.add_zero] using hAC.2.2.2.2.2.1
    · simpa only [hLow.2.1,Nat.add_zero] using hAC.2.2.2.2.2.2.1
  · refine ⟨hEC.2.2.1,hEC.2.2.2.1,hEC.2.2.2.2.1,?_,?_,
      hEC.2.2.2.2.2.2.2.1,hEC.2.2.2.2.2.2.2.2⟩
    · simpa only [hLow.2.2] using hEC.2.2.2.2.2.1
    · simpa only [hLow.2.2] using hEC.2.2.2.2.2.2.1
  · exact hFN
  · exact hAN
  · exact hEN`;
  C1.applyScalar("narrow_three_ten_profiles",["(f i)","(a i)","(e i)","(d i)","(carry f (i+1))","(backCarry f N i)","(backCarry f N (i+1))","(carry a (i+1))","(backCarry a (N+1) i)","(backCarry a (N+1) (i+1))","(carry e (i+1))","(backCarry e (N+2) i)","(backCarry e (N+2) (i+1))"],["hF"],[sevenCC("hFC","hLow.1",false),sevenCC("hAC","hLow.2.1",true),sevenCC("hEC","hLow.2.2",false),[["hFN"]],[["hAN"]],[["hEN"]]],C1.sig.result,tail1,"  · refine",null);

  const C2=madeContext(names[1]);for(const[q,label,adm]of[["d","hDC","hd"],["u","hUC","hu"],["r","hRC","hr"],["q","hQC","hq"]])cc(C2,label,q,"N",adm,"hi");
  currentMaps(C2,[["hDM","d","N","hd","hi",false,"hDNG","hDU","u"],["hUM","u","N","hu","hi",false,"hUNG","hUR","r"],["hRM","r","N","hr","hi",false,"hRNG","hRQ","q"],["hQM","q","N","hq","hi",true,"hQG","hQS","s"]]);
  C2.simpaFact("hDN","hDM",["hLow.1","hBack.1","Nat.add_zero"],"u i+10*(carry d (i+1)+1)=2*d i+backCarry d N (i+1)");
  C2.simpaFact("hUN","hUM",["hLow.2.1","hBack.2.1"],"r i+10*(carry u (i+1)+1)=2*u i+1+backCarry u N (i+1)");
  C2.simpaFact("hRN","hRM",["hLow.2.2.1","hBack.2.2","Nat.add_zero"],"q i+10*carry r (i+1)=2*r i+1+backCarry r N (i+1)");
  C2.simpaFact("hQRaw","hQM",["hQPrev","hLow.2.2.2","hQBackPrev"],"s i+10*(carry q (i+1)+1)=q i+15+1+backCarry q N i");
  C2.call("hQN","narrow_fifteen_normalize",["(q i)","(s i)","(carry q (i+1))","(backCarry q N i)","hQRaw"]);C2.addTyped("hSBad","s i=7 ∨ s i=8");
  const tail2=String.raw`    · exact ⟨hDC.2.2.2.2.1,hUC.2.2.2.2.1,hRC.2.2.2.2.1,hQC.2.2.2.2.1⟩
    · constructor
      · simpa only [hLow.1,Nat.add_zero] using hDC.2.2.2.2.2.1
      · simpa only [hBack.1,Nat.mul_one] using hDC.2.2.2.2.2.2.2.1
    · constructor
      · simpa only [hLow.2.1] using hUC.2.2.2.2.2.1
      · simpa only [hLow.2.1] using hUC.2.2.2.2.2.2.1
    · simpa only [hLow.2.2.1] using hRC.2.2.2.2.2.1
    · simpa only [hLow.2.2.2] using hQC.2.2.2.2.2.1
    · exact hQC.2.2.2.2.2.2.2.1
    · exact hDN
    · exact hUN
    · exact hRN
    · exact hQN`;
  C2.applyScalar("narrow_fifteen_small_values",["(d i)","(u i)","(r i)","(q i)","(s i)","(carry d (i+1))","(carry u (i+1))","(carry r (i+1))","(carry q (i+1))","(backCarry d N (i+1))","(backCarry u N (i+1))","(backCarry r N (i+1))","(backCarry q N i)","(backCarry q N (i+1))"],["hD"],[
    [["hDC.2.2.2.2.1"],["hUC.2.2.2.2.1"],["hRC.2.2.2.2.1"],["hQC.2.2.2.2.1"]],
    [["hDC.2.2.2.2.2.1",["hLow.1","Nat.add_zero"]],["hDC.2.2.2.2.2.2.2.1",["hBack.1","Nat.mul_one"]]],
    [["hUC.2.2.2.2.2.1",["hLow.2.1"]],["hUC.2.2.2.2.2.2.1",["hLow.2.1"]]],
    [["hRC.2.2.2.2.2.1",["hLow.2.2.1"]]],[["hQC.2.2.2.2.2.1",["hLow.2.2.2"]]],[["hQC.2.2.2.2.2.2.2.1"]],[["hDN"]],[["hUN"]],[["hRN"]],[["hQN"]]
  ],C2.facts.hSBad,tail2,"    · exact ⟨hDC","  rcases hSBad");
  const closedTail="rcases hSBad with hSeven | hEight\n  · exact hResidue.1 (by simpa only [hSeven] using (show 7 % 5 = 2 from by decide))\n  · exact hResidue.2 (by simpa only [hEight] using (show 8 % 5 = 3 from by decide))";
  same("modulo.complete_closed_tail",C2.main.slice(C2.main.indexOf("rcases hSBad")),closedTail);eq("modulo.old_tail_literal",C2.main.slice(C2.main.indexOf("rcases hSBad")),body(o,names[1]).slice(body(o,names[1]).indexOf("rcases hSBad")));eq("modulo.seven",String(7n%5n),"2");eq("modulo.eight",String(8n%5n),"3");same("modulo.guard2",C2.resolve("hResidue.1"),"s i%5≠2");same("modulo.guard3",C2.resolve("hResidue.2"),"s i%5≠3");
  const C3=madeContext(names[2]);for(const[q,label,adm]of[["d","hDC","hd"],["u","hUC","hu"],["r","hRC","hr"]])cc(C3,label,q,"N",adm,"hi");
  currentMaps(C3,[["hDM","d","N","hd","hi",false,"hDNG","hDU","u"],["hUM","u","N","hu","hi",false,"hUNG","hUR","r"]]);
  C3.simpaFact("hDN","hDM",["hLow.1","hBack.1","Nat.add_zero"],"u i+10*carry d (i+1)=2*d i+backCarry d N (i+1)");
  C3.simpaFact("hUN","hUM",["hLow.2","hBack.2.1","Nat.add_zero"],"r i+10*carry u (i+1)=2*u i+1+backCarry u N (i+1)");
  const tail3=String.raw`  · exact ⟨hDC.2.2.2.2.1,hUC.2.2.2.2.1,hRC.2.2.2.2.1⟩
  · simpa only [hLow.1,Nat.add_zero] using hDC.2.2.2.2.2.1
  · simpa only [hBack.1,Nat.mul_zero,Nat.zero_add] using hDC.2.2.2.2.2.2.2.2
  · constructor
    · simpa only [hLow.2] using hUC.2.2.2.2.2.1
    · simpa only [hLow.2] using hUC.2.2.2.2.2.2.1
  · simpa only [hBack.2.1,Nat.mul_zero,Nat.zero_add] using hUC.2.2.2.2.2.2.2.2
  · simpa only [hBack.2.2,Nat.mul_one] using hRC.2.2.2.2.2.2.2.1
  · exact hDN
  · exact hUN`;
  C3.applyScalar("narrow_two_zero_one",["(d i)","(u i)","(r i)","(carry d (i+1))","(carry u (i+1))","(backCarry d N (i+1))","(backCarry u N (i+1))","(backCarry r N (i+1))"],[],[
    [["hDC.2.2.2.2.1"],["hUC.2.2.2.2.1"],["hRC.2.2.2.2.1"]],
    [["hDC.2.2.2.2.2.1",["hLow.1","Nat.add_zero"]]],
    [["hDC.2.2.2.2.2.2.2.2",["hBack.1","Nat.mul_zero","Nat.zero_add"]]],
    [["hUC.2.2.2.2.2.1",["hLow.2"]],["hUC.2.2.2.2.2.2.1",["hLow.2"]]],
    [["hUC.2.2.2.2.2.2.2.2",["hBack.2.1","Nat.mul_zero","Nat.zero_add"]]],
    [["hRC.2.2.2.2.2.2.2.1",["hBack.2.2","Nat.mul_one"]]],[["hDN"]],[["hUN"]]
  ],C3.sig.result,tail3,"  · exact ⟨hDC",null);

  for(const n of["narrow_ten_normalize","narrow_fifteen_normalize","narrow_two_zero_one"])same("new_proof."+n,body(H.block(s,n).replace(/^private /,""),n),":= by omega");
  const C4=madeContext("narrow_three_ten_profiles",true);
  const argsF=["f","a","fn","fb","fbn","(by omega)","_hFC.1","_hFC.2.1","_hFC.2.2.1","_hFC.2.2.2.1","_hFC.2.2.2.2.1","_hFC.2.2.2.2.2.1","_hFC.2.2.2.2.2.2","_hFM"];
  C4.call("hAUpper","narrow_ten_output",argsF,{5:"f≤17"});
  C4.addTyped("hANextZero","an=0");C4.addTyped("hEBounds","3≤e ∧ e≤13");
  has("new_proof.Anext",C4.main,"have hANextZero : an=0 := by omega");has("new_proof.Ebounds",C4.main,"have hEBounds : 3≤e ∧ e≤13 := by omega");
  const argsE=["e","d","en","eb","ebn","(by omega)","_hEC.1","_hEC.2.1","_hEC.2.2.1","_hEC.2.2.2.1","_hEC.2.2.2.2.1","_hEC.2.2.2.2.2.1","_hEC.2.2.2.2.2.2","_hEM"];
  C4.call("hDUpper","narrow_ten_output",argsE,{5:"e≤17"});
  const out4=seq(C4.sig.result,5);for(const[x,i]of[["hAUpper",0],["hEBounds.2",1],["hDUpper",2],["hANextZero",3]])sameProp("new_proof.return."+x,C4.resolve(x),out4[i]);
  const cond=implications(out4[4],1);same("new_proof.original_conditional_guard",cond.guards[0],"2≤d ∧ d≤4");C4.facts.hD=cond.guards[0];
  C4.addTyped("hEValues","e=3 ∨ e=10 ∨ e=11 ∨ e=12");
  same("new_proof.whole_conditional_tail",C4.main.slice(C4.main.indexOf("refine ⟨")),"refine ⟨hAUpper,hEBounds.2,hDUpper,hANextZero,?_⟩ intro hD have hEValues : e=3 ∨ e=10 ∨ e=11 ∨ e=12 := by omega rcases hEValues with hThree | hTen | hEleven | hTwelve <;> omega");
  const C5=madeContext("narrow_fifteen_small_values",true);
  for(const[label,type]of[["hDNine","d=9 ∧ dn=0 ∧ dbn=1"],["hUNine","u=9 ∧ un=1 ∧ ubn=1"],["hRZero","r=0 ∧ rn=0"],["hQSmall","(q=1 ∨ q=2) ∧ qn=0 ∧ qb=0"]]){C5.addTyped(label,type);has("new_proof.stage."+label,C5.main,"have "+label+" : "+type+" := by omega");}
  same("new_proof.fifteen_whole_body",C5.main,":= by have hDNine : d=9 ∧ dn=0 ∧ dbn=1 := by omega have hUNine : u=9 ∧ un=1 ∧ ubn=1 := by omega have hRZero : r=0 ∧ rn=0 := by omega have hQSmall : (q=1 ∨ q=2) ∧ qn=0 ∧ qb=0 := by omega omega");
  const arithmeticStages=[],reuseApplications=[];
  function stateFor(n){return new Set(specs[n].p.flatMap(x=>H.chain(x[1])).map(norm));}
  function addTo(st,prop){for(const x of H.chain(prop))st.add(norm(x));}
  function derive(st,id,positive,target,bits=[]){for(const x of positive)ck("premise."+id+"."+norm(x),st.has(norm(x)),{fact:x});prove(id,positive,target,bits);addTo(st,target);arithmeticStages.push({id,positive,target,complete_binary_partition:bits});}
  function addReuse(st,id,C,label,bound){
    const contract=gs("narrow_ten_output"),actual=apps.find(x=>x.call==="narrow_ten_output"&&norm(x.arguments[0].argument)===(label==="hAUpper"?"f":"e"));
    ck("reuse_call."+id,!!actual);ck("reuse_call."+id+".bound_derived",st.has(norm(bound)));addTo(st,C.facts[label]);
    reuseApplications.push({id,helper:"narrow_ten_output",exact_literal_source:U.pin(H.block(s,"narrow_ten_output")),prior_review:I.reuse.reproduction,application:actual,derived_bound:bound,result:C.facts[label],old_proof_reexecuted:false});
  }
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


  prove("public_room_first",["i<N"],"i<N+1");prove("public_room_second",["i<N+1"],"i<N+2");
  for(const n of["narrow_ten_normalize","narrow_fifteen_normalize"]){const c=specs[n];prove("scalar."+n,c.p.map(x=>x[1]),c.r);}
  const st=stateFor("narrow_three_ten_profiles");
  derive(st,"three.f_bound_for_reused_output",["f≤11"],"f≤17");
  addReuse(st,"three.reused_A_upper",C4,"hAUpper","f≤17");
  derive(st,"three.a_next_zero",["a≤9","10*an≤a"],"an=0");
  derive(st,"three.e_bounds",["a≤9","an=0","ab≤1","e+10*an=a+3+ab"],"3≤e ∧ e≤13");
  derive(st,"three.e_bound_for_reused_output",["e≤13"],"e≤17");
  addReuse(st,"three.reused_D_upper",C4,"hDUpper","e≤17");
  const guarded=new Set(st);addTo(guarded,C4.facts.hD);
  derive(guarded,"three.complete_conditional_e_values",["3≤e","e≤13","en≤1","eb≤1","ebn≤1","10*en≤e+1","e+1≤10*en+9","10*eb≤e+ebn","e+ebn≤10*eb+9","d+10*en=e+1+eb","2≤d","d≤4"],"e=3 ∨ e=10 ∨ e=11 ∨ e=12",["en","eb"]);
  const branches=[];
  for(const[e,a,d,f,fn,en,eb]of[[3,0,4,9,1,0,0],[10,7,2,6,0,1,1],[11,8,3,7,0,1,1],[12,9,4,8,0,1,1]]){
    const branch=new Set(guarded);addTo(branch,"e="+e);
    derive(branch,"three.e"+e+".a_profile",["e="+e,"a≤9","an=0","ab≤1","abn≤1","10*ab≤a+abn","a+abn≤10*ab+9","e+10*an=a+3+ab"],"a="+a+" ∧ ab=0");
    derive(branch,"three.e"+e+".e_profile",["e="+e,"en≤1","eb≤1","ebn≤1","10*en≤e+1","e+1≤10*en+9","10*eb≤e+ebn","e+ebn≤10*eb+9","d+10*en=e+1+eb","2≤d","d≤4"],"d="+d+" ∧ en="+en+" ∧ eb="+eb,["en"]);
    derive(branch,"three.e"+e+".f_profile",["a="+a,"f≤11","fn≤1","fb≤1","fbn≤1","10*fn≤f+1","f+1≤10*fn+9","10*fb≤f+fbn","f+fbn≤10*fb+9","a+10*fn=f+1+fb"],"f="+f+" ∧ fn="+fn+" ∧ fb=0",["fn"]);
    const row="f="+f+" ∧ a="+a+" ∧ e="+e+" ∧ d="+d+" ∧ fn="+fn+" ∧ en="+en+" ∧ eb="+eb;
    for(const fact of["fb=0","ab=0",...H.chain(row)])ck("three.e"+e+".returned."+norm(fact),branch.has(norm(fact)),{fact});
    branches.push({e,row,guard:C4.facts.hD});
  }
  eq("three.complete_e_branch_values",branches.map(x=>x.e),[3,10,11,12]);
  same("three.complete_conditional_result",cond.result,"fb=0 ∧ ab=0 ∧ ("+[10,11,12,3].map(e=>"("+branches.find(x=>x.e===e).row+")").join(" ∨ ")+")");
  for(const result of["a≤9","e≤13","d≤9","an=0"])ck("three.unconditional."+norm(result),st.has(norm(result)),{result});
  const fv=stateFor("narrow_fifteen_small_values");
  derive(fv,"fifteen.d_nine",["d≤9","dbn≤1","10*dn≤d","10≤d+dbn"],C5.facts.hDNine);
  derive(fv,"fifteen.u_nine",["d=9","dn=0","dbn=1","u+10*(dn+1)=2*d+dbn","10*un≤u+1","u+1≤10*un+9","r+10*(un+1)=2*u+1+ubn","ubn≤1"],C5.facts.hUNine);
  derive(fv,"fifteen.r_zero",["u=9","un=1","ubn=1","r+10*(un+1)=2*u+1+ubn","10*rn≤r+1"],C5.facts.hRZero);
  derive(fv,"fifteen.q_small",["r=0","rn=0","rbn≤1","q+10*rn=2*r+1+rbn","10*qn≤q+1","10*qb≤q+qbn","qbn≤1"],C5.facts.hQSmall,["rbn"]);
  derive(fv,"fifteen.final_s",["q=1 ∨ q=2","qn=0","qb=0","s+10*qn=q+6+qb"],specs.narrow_fifteen_small_values.r);
  const zz=stateFor("narrow_two_zero_one");
  derive(zz,"two.d_bound_and_low",["10*dn≤d","d+dbn≤9"],"d≤9 ∧ dn=0");
  derive(zz,"two.u_bound",["u+ubn≤9"],"u≤9");
  derive(zz,"two.u_next_bit",["u≤9","10*un≤u+1"],"un≤1");
  derive(zz,"two.d_upper",["u≤9","dn=0","u+10*dn=2*d+dbn"],"d≤4");
  derive(zz,"two.d_lower",["dn=0","dbn≤1","ubn≤1","rbn≤1","10*un≤u+1","u+1≤10*un+9","10≤r+rbn","u+10*dn=2*d+dbn","r+10*un=2*u+1+ubn","un≤1"],"2≤d",["un"]);
  same("two.complete_result",specs.narrow_two_zero_one.r,"2≤d ∧ d≤4");
  ck("two.result_lower",zz.has(norm("2≤d")));ck("two.result_upper",zz.has(norm("d≤4")));
  findings.push(
    {id:"scope",statement:"Only the five new scalar helpers and exact replacement public proofs are reviewed; the established1034+18 review and five inherited private declarations are reused without replay."},
    {id:"inverse",statement:"Deleting exactly the five inserted private declarations and restoring the three old public bodies reproduces current parent3413 byte-for-byte."},
    {id:"public_interfaces",statement:"Full21/27/15 callers, every correlated conclusion, import, options and lexical opens remain literal."},
    {id:"audit",statement:"The complete imported audit remains literal and explicitly applies all63 arguments across the three qualified endpoints."},
    {id:"room",statement:"The growing public proof derives its two wider index bounds by Nat.lt_trans and Nat.lt_succ_self from the original i<N, with no added premise."},
    {id:"normalize",statement:"The two new normalization lemmas justify cancellation of the ten and fifteen inlets as exact universal Nat equations; no Nat subtraction or extra carry constraint appears."},
    {id:"three_contract",statement:"The new three-row scalar contract contains no coefficient bounds beyond F≤11 and the exact bundled carry/column inequalities. Its following reflected bits remain actual free Nat variables bounded by1."},
    {id:"old_output_reuse",statement:"The two calls to literal narrow_ten_output are checked at full14 arity, including every scalar conjunction projection and both weakened coefficient bounds."},
    {id:"conditional_complete",statement:"Under the existing conclusion-side D2..4 guard, the new scalar proof retains exactly E3/10/11/12 and all four correlated F6/7/8/9 rows, including actual current backs and following lows."},
    {id:"fifteen_contract",statement:"The weaker fifteen-mode scalar helper derives D9/U9/R0/Q1or2 and S7or8 without extra coefficient, Q-current-back or low-bit assumptions."},
    {id:"residue",statement:"The public contradiction still uses both original S%5≠2 and S%5≠3 premises, with the exact previously corrected closed ordinary-decide proofs."},
    {id:"unguarded_two_row",statement:"The independent two-nongrowing scalar helper proves D2..4 from its actual zero/zero/one reflected frame without a residue premise or a Q/history assumption."},
    {id:"applications",statement:"Every inherited balance/constraint call, new normalization call, constructed scalar bundle and return projection is checked against the exact declaration type after actual-row substitution."},
    {id:"indices",statement:"All following low and reflected atoms remain literally i+1, and growing previous atoms remain i-1; row widths N/N+1/N+2 are preserved."},
    {id:"proof_organization",statement:"All public-body omega calls are removed. Newly added omega work occurs only in the five pure-Nat helper declarations."},
    {id:"independent_math",statement:"New universal implications and complete justified binary partitions establish each new scalar stage. No author scalar checker, prior mathematical suite, model or DATA producer is executed."},
    {id:"custody",statement:"The old1034 record retains its historical pending-readback labels; a separate later seven-member readback supplement establishes complete exact recovery without rerunning it."},
    {id:"native_limit",statement:"PASS_SOURCE_ONLY_UNCOMPILED. No runtime improvement, native success, actual24 consumer or actual196 reachability is claimed. No native failure is attributed to this module."}
  );
  return {schema:"p196-independent-ten-future-proof-repair-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,counts:{public_endpoints:3,explicit_arguments:63,new_scalar_helpers:5,new_helper_arities:[5,5,20,25,16],old_private_declarations_reused:5,complete_calls:apps.length,projection_uses:projections.length,simpa_steps:simpaChecks.length,universal_implications:mathChecks.length,counterexample_clauses:mathChecks.reduce((n,c)=>n+c.runs.length,0)},selected:{source:U.pin(s),audit:U.pin(a),metadata:U.pin(F.metadata)},checks,applications:apps,scalar_contracts:scalarContracts,projections,simpa_checks:simpaChecks,actual_contexts:contexts,mathematical_certificates:mathChecks,arithmetic_stages:arithmeticStages,reused_scalar_applications:reuseApplications,conditional_branches:branches,findings,reuse:I.reuse,limits:I.limits,execution:I.execution,source_history:I.source_history};
}
