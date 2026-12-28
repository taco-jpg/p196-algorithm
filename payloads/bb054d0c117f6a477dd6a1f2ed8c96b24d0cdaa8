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
function reviewNineArmSmallFifteenthActual24(I){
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


  const apps=[],mathChecks=[],projections=[];
  for(const[k,v]of Object.entries(I.files)){for(const p of["bytes","sha256","git_blob"])eq("identity."+k+"."+p,U.pin(v.raw)[p],v.pin[p]);F[k]=v.raw;}
  const name="actual196_older_third_seventeen_small_fifteenth",oldName="actual196_older_third_cut_eight_no_fourteen",mod="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenSmallFifteenth",oldMod="P196.Direct196Nongrowth.ActualElevenOlderThirdCutEightNoFourteen",
    s=F.source,a=F.audit,p=F.parentSource,pa=F.parentAudit,cs=H.signature(s,name),ps=H.signature(p,oldName),b=body(s,name),C=I.construction;
  function oneReplace(s,from,to,id){eq(id+".count",s.split(from).length-1,1);return s.replace(from,to);}
  function existsPart(s){s=X.strip(s);if(!s.startsWith("∃ "))throw Error("Missing existential");const p=X.split(s.slice(2),",");return{binders:p[0],result:X.strip(p[1])};}
  function contract(s){const base=X.project(s,[1]),outer=implications(X.project(s,[2]),3),ex=existsPart(outer.result),fields=seq(ex.result,12),inner=implications(fields[11],3),stop=existsPart(inner.result),stopFields=seq(stop.result,8),pal=implications(stopFields[7],1);return{base,outer,ex,fields,inner,stop,stopFields,pal,palText:stopFields[7]};}
  function defNorm(s){s=s.replace(/\((columnSum\s+[a-z]\s+[A-Z])\)/g,"$1");for(let j=0;j<4;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,o,b)=>String(o==="+"?+a + +b:Math.max(+a - +b,0)));return norm(s);}
  function dsame(id,a,b){eq(id,defNorm(a),defNorm(b));}
  function proj(id,s,path,expected){const t=X.project(s,path);if(expected!==undefined)dsame(id,t,expected);projections.push({id,path,type:t});return t;}
  function forallPart(ex){const sig=H.signature(ex,"",true),r=X.strip(sig.result);ck("audit.is_universal."+sig.result.length,r.startsWith("∀ "));const z=X.split(r.slice(2),",");return{sig,binders:z[0],result:z[1]};}
  function typedHave(label){const start=b.indexOf("have "+label+" :");if(start<0)throw Error("Missing typed "+label);const q=b.indexOf(":",start),end=b.indexOf(":=",q);return b.slice(q+1,end).trim();}
  function reused(key,sourceKey,auditKey,count,findings){
    const r=JSON.parse(F[key]),selection=r.selected||r;
    const metrics=r.review||r;eq("reuse."+key+".status",r.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("reuse."+key+".checks",metrics.checks,count);eq("reuse."+key+".findings",metrics.findings,findings);
    const ss=selection.source||selection.actualSource,aa=selection.audit||selection.actualAudit;
    for(const k of["git_blob","bytes","sha256"]){eq("reuse."+key+".source."+k,ss[k],U.pin(F[sourceKey])[k]);eq("reuse."+key+".audit."+k,aa[k],U.pin(F[auditKey])[k]);}
  }
  eq("selected.source",U.pin(s).git_blob,"e5942b20dcf4e6b2d90dac407c2a5d05b58ed1f2");eq("selected.audit",U.pin(a).git_blob,"13ff6dbfb62cf48bcb5a99d1d19195bd8728cd9d");
  eq("selected.parent",U.pin(p).git_blob,"fe2e376a90e2cf1b761f628ab97413187f74760b");
  reused("pointIndependentReproduction","pointSource","pointAudit",274,12);
  reused("sharedIndependentReproduction","sharedSource","sharedAudit",2702,20);
  reused("allguardsIndependentReproduction","allguardsSource","allguardsAudit",175,12);
  reused("frameIndependentReproduction","frameSource","frameAudit",237,12);
  reused("priorActualIndependentReproduction","priorActualSource","priorActualAudit",452,18);
  eq("imports.exact",imports(s),[oldMod,"P196.Direct196Nongrowth.HighSeventeenFiveNineNext","P196.Direct196Nongrowth.HighSeventeenReflectedOneZeroOneFuture","P196.Direct196Nongrowth.HighSeventeenZeroActualGuard"]);
  eq("public.only",publics(s),[name]);eq("private.none",privates(s),[]);
  const opens=x=>[...x.matchAll(/^open (.+)$/gm)].map(x=>x[1]);
  eq("lexical.opens.parent",opens(s),opens(p));eq("lexical.opens.audit",opens(a),opens(s));
  eq("options.parent",s.match(/^set_option.*$/gm),p.match(/^set_option.*$/gm));
  const names=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"],bs=H.binders(cs.header,name),pbs=H.binders(ps.header,oldName);
  eq("domain.24",bs.length,24);eq("domain.names",bs.map(x=>x.name),names);eq("domain.original.binders",cs.binders,ps.binders);eq("domain.original.types",bs,pbs);
  for(const [n,t]of [["hc","Canonical (orbit 196 (t-5)) c C"],["hb","Canonical (orbit 196 (t-4)) b B"],["hf","Canonical (orbit 196 (t-3)) f U"],["ha","Canonical (orbit 196 (t-2)) a V"],["he","Canonical (orbit 196 (t-1)) e W"],["hd","Canonical (orbit 196 t) d L"],["hL","6≤L"],["hr0","5≤r"],["hr1","r≤8"],["hcurrent","[columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]=[1,7,15,11,r]"]])same("domain."+n,bs.find(x=>x.name===n).type,t);
  const pc=contract(ps.result),cc=contract(cs.result);
  eq("return.complete_first_parent",cc.base,pc.base);eq("return.outer_guards_literal",cc.outer.guards,pc.outer.guards);
  same("return.outer_guard",cc.outer.guards.join("→"),"r=6 → columnSum d L 5=14 → wordPrefix (columnSum c C) 5=[4,14,2,16,8]");
  eq("return.same_witness_binders",cc.ex.binders,pc.ex.binders);same("return.eight_witnesses",cc.ex.binders,"(j k m w : Nat → Nat) (J K N Q : Nat)");
  const tuple=["Canonical (orbit 196 (t-6)) j J","Canonical (orbit 196 (t-7)) k K","Canonical (orbit 196 (t-8)) m N","Canonical (orbit 196 (t-11)) w Q","J=N+1","K=N+1","C=N+1","B=N+1","U=N+1","L=N+4","wordPrefix (columnSum f U) 5=[18,16,13,5,17]"];
  tuple.forEach((t,j)=>{eq("return.literal_tuple."+j,cc.fields[j],pc.fields[j]);same("return.tuple."+j,cc.fields[j],t);});
  eq("return.inner_guards_literal",cc.inner.guards,pc.inner.guards);same("return.inner_guards",cc.inner.guards.join("→"),"columnSum m N 1=11 → wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14] → columnSum f U 5=6");
  eq("return.same_stop",cc.stop.binders,pc.stop.binders);eq("return.stop_name",cc.stop.binders,"matchedStop");
  for(let j=0;j<7;j++)eq("return.literal_stop_field."+j,cc.stopFields[j],pc.stopFields[j]);
  same("return.future_Pal",cc.pal.guards[0],"Palindrome (orbit 196 (t+7))");
  const added=X.split(cc.pal.result,"∧");eq("return.whole_old_Pal",X.strip(added[0]),pc.pal.result);
  const extra=implications(added[1],5),guards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=9","columnSum f U 12=15","columnSum f U 13=12"];
  guards.forEach((g,j)=>same("return.new_guard."+j,extra.guards[j],g));
  const lets=peelLets(extra.result),expectedLets=["let ff := columnSum f U","let aa := nextColumns ff U","let ee := nextColumns aa (U+1)","let dd := nextColumns ee (U+2)","let uu := nextColumns dd (U+3)","let rr := nextColumns uu (U+3)","let qq := nextColumns rr (U+3)","let ss := nextColumns qq (U+3)","let vv := nextColumns ss ((U+3)+1)"];
  eq("return.same_alias_count",lets.lets.length,9);lets.lets.forEach((t,j)=>same("return.same_alias."+j,t,expectedLets[j]));
  const output=X.split(lets.rest,"∧"),small="columnSum c C 15=10 ∧ columnSum b B 15=backCarry (columnSum c C) (N+1) 16 ∧ columnSum f U 15=2*backCarry (columnSum c C) (N+1) 16+backCarry (columnSum b B) (N+1) 16 ∧ columnSum f U 15≤3 ∧ backCarry (columnSum j J) (N+1) 16=1";
  same("return.smallOlder.exact",output[0],small);
  const sharedSig=H.signature(F.sharedSource,"after_twelve_thirteen_guarded_profiles"),sharedMap={d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv",N:"(U+3)",i:"15"},sharedResult=X.subst(sharedSig.result,sharedMap);
  dsame("return.whole_shared30",output[1],sharedResult);
  eq("return.whole_parent_inverse",oneReplace(cs.result,cc.palText,pc.palText,"return.inverse"),ps.result);
  eq("source.plan_old_Pal",C.sourceOldPal,pc.palText);eq("source.plan_new_Pal",C.sourceNewPal,cc.palText);
  const aes=auditExamples(a),pes=auditExamples(pa);eq("audit.single",aes.length,1);eq("audit.parent_single",pes.length,1);
  const ax=forallPart(aes[0]),px=forallPart(pes[0]),ac=contract(ax.result),pac=contract(px.result);
  same("audit.24_binders",ax.binders,cs.binders);eq("audit.literal_parent_binders",ax.binders,px.binders);
  same("audit.new_consequent",X.split(ac.pal.result,"∧")[1],added[1]);
  eq("audit.entire_old_Pal",X.strip(X.split(ac.pal.result,"∧")[0]),pac.pal.result);
  eq("audit.expanded_inverse",oneReplace(ax.result,ac.palText,pac.palText,"audit.type_inverse"),px.result);
  let rebuilt=pa.split(oldMod).join(mod).split(oldName).join(name);
  rebuilt=oneReplace(rebuilt,pac.palText,ac.palText,"audit.raw_replace");
  eq("audit.whole_literal_reconstruction",rebuilt,a);
  same("audit.intro_and_all24",aes[0].slice(ax.sig.header.length),":= by intro "+names.join(" ")+" exact "+mod+"."+name+" "+names.join(" "));
  has("audit.print",a,"#print axioms "+mod+"."+name);
  eq("repair.exact_40_bytes",U.pin(s).bytes-U.pin(F.originalSource).bytes,40);
  eq("repair.whole_source_inverse",oneReplace(F.originalSource,I.sourceRepair.from,I.sourceRepair.to,"repair.add_two_maps"),s);
  eq("repair.audit_literal",F.originalAudit,a);
  eq("repair.public_header_literal",H.signature(F.originalSource,name).header,cs.header);
  ck("repair.no_native_failure",I.sourceRepair.native_failure===false);
  for(const bad of[/\bsorry\b/,/\badmit\b/,/\bnative_decide\b/,/^axiom\s/m])ck("source.no_"+bad,!bad.test(s));
  const manualPrefix=":= by\n  have hParent :=\n    ActualElevenOlderThirdCutEightNoFourteen.actual196_older_third_cut_eight_no_fourteen\n      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent\n  refine ⟨hParent.1,?_⟩\n  intro hr6 hD5 hThird\n  obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,\n    hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,hExtra⟩ :=\n    hParent.2 hr6 hD5 hThird\n  refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,\n    hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩\n  intro hM11 hGroup hF6\n  obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,hCut⟩ := hExtra hM11 hGroup hF6\n  refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,?_⟩\n  intro hPal\n  have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩";
  same("proof.whole_same_parent_prefix",b.slice(0,b.indexOf("\n\n  intro hF17")),manualPrefix);
  apps.push(application("application.parent24",b,"ActualElevenOlderThirdCutEightNoFourteen."+oldName,ps,names));
  has("proof.new_guards",b,"intro hF17 hF9 hF11Nine hF12Fifteen hF13Twelve");
  const fourTop=implications(proj("parent.four_record",pc.pal.result,[1,1,2]),5);
  fourTop.guards.forEach((g,j)=>same("parent.four_guard."+j,g,guards[j]));
  proj("parent.four_value",fourTop.result,[1],"columnSum f U 14=4");
  const older=proj("parent.four_older",fourTop.result,[2]),olderFields=seq(older,13);
  dsame("parent.room16.literal",olderFields[0],"14+2<N");
  const fourPorts=implications(olderFields[12],1);dsame("parent.four_ports_guard",fourPorts.guards[0],"columnSum f U 14=4");
  const oldCases=X.split(fourPorts.result,"∨");
  proj("parent.F15eighteen",oldCases[0],[2,2,1],"columnSum f U 15=18");
  dsame("parent.small_older_ports",oldCases[1],small);
  const high=implications(proj("parent.high_record",pc.pal.result,Array(22).fill(1).concat([2])),1);
  proj("parent.high_F8",high.result,[1],"columnSum f U 8=0");
  const savedTop=implications(proj("parent.saved_record",pc.pal.result,[1,1,1,2]),1);
  same("parent.saved_outer_guard",savedTop.guards[0],guards[0]);
  const saved=implications(X.project(savedTop.result,[1]),4);saved.guards.forEach((g,j)=>same("parent.saved_guard."+j,g,guards[j+1]));
  const oldFuture=proj("parent.saved_future",saved.result,[1,2]),oldReturn=proj("parent.saved_return",saved.result,[2,1]),
    fLet=peelLets(oldFuture),rLet=peelLets(oldReturn),
    aliases={fifteenF:"ff",fifteenA:"aa",fifteenE:"ee",fifteenD:"dd",fifteenU:"uu",fifteenR:"rr",fifteenQ:"qq",fifteenS:"ss",fifteenV:"vv"};
  eq("parent.future_alias_count",fLet.lets.length,4);eq("parent.return_alias_count",rLet.lets.length,9);
  fLet.lets.forEach((x,j)=>same("parent.future_alias."+j,X.subst(x,aliases),expectedLets[j]));
  rLet.lets.forEach((x,j)=>same("parent.return_alias."+j,X.subst(x,aliases),expectedLets[j]));
  expectedLets.forEach((x,j)=>has("proof.same_alias."+j,b,x));
  const futureFields=seq(X.subst(fLet.rest,aliases),12),futureExpected=["aa 14=ff 14+3","ee 14=ff 14+12","dd 14=ff 14+8","10≤dd 14","dd 14≤13","backCarry ff U 14=0","backCarry aa (U+1) 14=0","backCarry ee (U+2) 14=1","carry ff 15=0","carry aa 15=0","carry ee 15=1","(dd 14=12 ∨ dd 14=13) → ff 14=4 ∨ ff 14=5"];
  futureFields.forEach((x,j)=>dsame("parent.future_port."+j,x,futureExpected[j]));
  const returnFields=seq(X.subst(rLet.rest,aliases),10),returnExpected=["ss 14=9","vv 14=9","backCarry ss ((U+3)+1) 15=0","backCarry vv ((U+3)+1) 15=0","carry dd 15=1","carry uu 15=0","carry rr 15=1","carry ss 15=1","carry vv 15=1"];
  returnExpected.forEach((x,j)=>dsame("parent.return_port."+j,returnFields[j],x));
  const modes=X.split(returnFields[9],"∨"),twelve=seq(modes[0],9),thirteen=seq(modes[1],9);
  const mode12Expected=["dd 14=12","uu 14=5","rr 14=11","qq 14=3","backCarry dd (U+3) 15=0","backCarry uu (U+3) 15=1","backCarry rr (U+3) 15=1","backCarry qq (U+3) 14=0","carry qq 15=0"];
  const mode13Expected=["dd 14=13","uu 14=8","rr 14=16","qq 14=12","backCarry dd (U+3) 15=1","backCarry uu (U+3) 15=0","backCarry rr (U+3) 15=0","backCarry qq (U+3) 14=1","carry qq 15=1"];
  twelve.forEach((x,j)=>dsame("parent.mode12."+j,x,mode12Expected[j]));thirteen.forEach((x,j)=>dsame("parent.mode13."+j,x,mode13Expected[j]));
  const widthSig=H.signature(F.foundation,"numeric196_width_bounds"),agreeSig=H.signature(F.prefixObstruction,"canonical_columns_agree");
  apps.push(application("application.width_bound",b,"DecimalWidthGrowth.numeric196_width_bounds",widthSig,["t"]));
  apps.push(application("application.canonical_width",b,"DecimalPrefixObstruction.canonical_columns_agree",agreeSig,["(orbit 196 t)","d","z","L","Z","hd","hz"]));
  same("width.API.return",widthSig.result,"∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧ K+11≤4*W ∧ 2*W≤K+7");
  same("canonical.width.projection",X.project(agreeSig.result,[1]),"L=W");
  const canonicalBlock=span(b,"  obtain ⟨z,Z,hz,_hLower,hUpper⟩ :=","\n  have ht");
  has("canonical.literal_prior452",F.priorActualSource,canonicalBlock);
  same("stop.lower",X.project(pc.stopFields[0],[1,1]),"7≤matchedStop");same("stop.admissible",pc.stopFields[2],"Admissible U (columnSum f U)");
  same("stop.prefix6",pc.stopFields[3],"[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5]=[18,16,13,5,17,6]");
  same("stop.nine_interval",pc.stopFields[4],"∀ i, 6≤i → i<matchedStop → columnSum f U i=9");
  has("prefix.F6_call",b,"hNine 6 (by decide) (by omega)");has("prefix.append_same6",b,"congrArg (fun xs : List Nat => xs ++ [columnSum f U 6]) hPrefixSix");has("prefix.concat_transitivity",b,"exact hp.trans hr");
  const frameSig=H.signature(F.frameSource,"high_seventeen_zero_full_frame"),frame=seq(peelLets(frameSig.result).rest,19),
    fmap={N:"(U+3)",L:"U",f:"ff",a:"aa",e:"ee",d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv"};
  apps.push(application("application.frame7",b,"HighSeventeenZeroForwardGuard.high_seventeen_zero_full_frame",frameSig,["ff","U","hAdmF","(by omega)","hPrefix7","hF17","hF8"]));
  const frameNames=["_hIter","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","hAA","hEA","hDA","hUA","hRA","hQA","hSA","hVA","hSNG","_hVNG","_hWNG"];
  has("frame.full_obtain",norm(b),norm("obtain ⟨"+frameNames.join(",")+"⟩ := hFrame"));
  const frameExpected=["iterPairs ff U 7=((U+3)+1,ss)","carry ff U=1","carry aa (U+1)=1","carry ee (U+2)=1","carry dd (U+3)=0","carry uu (U+3)=0","carry rr (U+3)=0","carry qq (U+3)=1","Admissible (U+1) aa","Admissible (U+2) ee","Admissible (U+3) dd","Admissible (U+3) uu","Admissible (U+3) rr","Admissible (U+3) qq","Admissible ((U+3)+1) ss","Admissible ((U+3)+1) vv","carry ss ((U+3)+1)=0","carry vv ((U+3)+1)=0","carry (nextColumns vv ((U+3)+1)) ((U+3)+1)=0"];
  frameExpected.forEach((x,j)=>same("frame.port."+frameNames[j],X.subst(frame[j],fmap),x));
  const agSig=H.signature(F.allguardsSource,"actual_high_seventeen_zero_all_guards");
  apps.push(application("application.allguards7",b,"HighSeventeenZeroActualGuard.actual_high_seventeen_zero_all_guards",agSig,["t","U","f","ht","hf","(by omega)","hPrefix7"]));
  eq("application.allguards_conclusion_args",argsAt(b,"HighSeventeenZeroActualGuard.actual_high_seventeen_zero_all_guards",10).slice(7),["hPal","hF17","hF8"]);
  const ag=implications(agSig.result,3);ag.guards.forEach((x,j)=>same("allguards.guard."+j,X.subst(x,{W:"U"}),["Palindrome (orbit 196 (t+7))","columnSum f U 7=17","columnSum f U 8=0"][j]));
  const agl=peelLets(ag.result),agmap={W:"U",N:"(U+3)",a:"aa",e:"ee",d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv"};
  same("allguards.N_alias",agl.lets[1],"let N := W+3");
  same("allguards.same_guard_function",X.subst(agl.rest,agmap),"∀ i, i<(U+3)+1 → _root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+carry ss ((U+3)+1-1-i)) (carry vv i+carry vv ((U+3)+1-1-i))");
  const guard15="_root_.Direct196Nongrowth.DoubleLowGuard (ss 15) (carry ss 15+carry ss ((U+3)+1-1-15)) (carry vv 15+carry vv ((U+3)+1-1-15))";
  same("guard15.same_typed_fact",typedHave("hGuard15"),guard15);has("guard15.same_application",b,"hGuards 15 (by omega)");
  const guardDef="def DoubleLowGuard (a s t : Nat) : Prop :=\n  a % 5 = 0 ∨\n  (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨\n  (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨\n  (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))";
  same("guard.definition",H.block(F.double,"DoubleLowGuard").split("\n\n/--")[0],guardDef);
  same("guard.actual_low_one",typedHave("hSLow15"),"carry ss 15=1");has("guard.actual_low_projection",b,"have hSLow15 : carry ss 15=1 := hSL15");
  has("guard.all_four_arms",b,"rcases hGuard15 with hZero | hOne | hTwo | hFour <;> omega");
  same("guard.residue_target",typedHave("hResidue15"),"ss 15%5≠2 ∧ ss 15%5≠3");
  const newMode="qq 14=3 ∧ carry qq 15=0 ∧ backCarry dd (U+3) 15=0 ∧ backCarry uu (U+3) 15=1 ∧ backCarry rr (U+3) 15=1";
  same("mode.typed",typedHave("hMode"),newMode);
  has("mode.exact_tuple",b,"exact ⟨hQ14,hQL15,hDB15,hUB15,hRB15⟩");has("mode.reject_thirteen",b,"change dd 14=13 at hBad");
  const full30args=["dd","uu","rr","qq","ss","vv","(U+3)","15","hDA","hUA","hRA","hQA","hSA","hVA","(by decide)","(by omega)","hDNG","hUNG","hRNG","hQG","hSNG","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","⟨hDL15,hUL15,hRL15,hSL15,hVL15⟩","⟨hSB15,hVB15⟩","(Or.inl hMode)","hResidue15"];
  apps.push(application("application.shared30",b,"HighSeventeenReflectedOneZeroOneFuture.after_twelve_thirteen_guarded_profiles",sharedSig,full30args));
  const sharedBinders=H.binders(sharedSig.header,"after_twelve_thirteen_guarded_profiles");
  for(const[k,q,w,out]of[["hDU","dd","(U+3)","uu"],["hUR","uu","(U+3)","rr"],["hRQ","rr","(U+3)","qq"],["hQS","qq","(U+3)","ss"],["hSV","ss","((U+3)+1)","vv"]]){
    const actualType=X.subst(sharedBinders.find(x=>x.name===k).type,sharedMap);same("map.definition."+k,actualType,"∀ j, j<"+(k==="hSV"?"(U+3)+1":w)+" → nextColumns "+q+" "+w+" j="+out+" j");has("map.same_alias."+k,expectedLets.join("\n"),"let "+out+" := nextColumns "+q+" "+w);
  }
  dsame("shared.input_low",X.subst(sharedBinders.find(x=>x.name==="hLow").type,sharedMap),returnExpected.slice(4).join(" ∧ "));
  dsame("shared.input_back",X.subst(sharedBinders.find(x=>x.name==="hBack").type,sharedMap),returnExpected.slice(2,4).join(" ∧ "));
  dsame("shared.input_mode_left",X.split(X.subst(sharedBinders.find(x=>x.name==="hMode").type,sharedMap),"∨")[0],newMode);
  const sharedFirstMode=implications(X.project(sharedResult,[2,2,2,2,2,1]),1);
  dsame("shared.upper_mode_guard",sharedFirstMode.guards[0],"qq 14=3");proj("shared.upper8",sharedFirstMode.result,[2,1],"dd 15≤8");
  has("shared.upper8_source_projection",b,"(hForward.2.2.2.2.2.1 hMode.1).2.1");
  const pointSig=H.signature(F.pointSource,"three_growing_four_eighteen_next_nine");
  apps.push(application("application.point20",b,"HighSeventeenFiveNineNext.three_growing_four_eighteen_next_nine",pointSig,["ff","aa","ee","dd","U","14","hAdmF","hAA","hEA","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","⟨hFour,hFRef,hFLow⟩","⟨hAValue,hEValue,hARef,hERef⟩","⟨hALow,hELow⟩","hFNext"]));
  dsame("point.D15projection",X.subst(X.project(pointSig.result,[2,2,1]),{a:"aa",e:"ee",d:"dd",f:"ff",L:"U",i:"14"}),"dd 15=9");
  has("point.contradiction_projection",b,"have hD15Nine : dd 15=9 := hPoint.2.2.1");
  same("proof.small_type",typedHave("hSmallOlder"),small);has("proof.retained_small_arm",b,"· exact hSmall");
  same("proof.final_tuple",b.slice(b.lastIndexOf("  exact ")).trim(),"exact ⟨hSmallOlder,hForward⟩");
  for(const[label,t]of [["hN","16<N"],["hAValue","aa 14=7"],["hEValue","ee 14=16"],["hDValue","dd 14=12"],["hFRef","backCarry ff U 14=0"],["hARef","backCarry aa (U+1) 14=0"],["hERef","backCarry ee (U+2) 14=1"],["hFLow","carry ff 15=0"],["hALow","carry aa 15=0"],["hELow","carry ee 15=1"],["hD15Upper","dd 15≤8"]])same("proof.typed."+label,typedHave(label),t);
  eq("scope.parent_not_credited",I.dependency_qualification.parent.independent_receipt_held,false);
  has("scope.parent_author_label",I.dependency_qualification.parent.status,"AUTHOR89+13");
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


  prove("parent.room_literal_reduction",["14+2<N"],"16<N");
  prove("interior.same_width",["16<N","U=N+1"],"9≤U ∧ 15<U ∧ 16<U+3 ∧ 15<(U+3)+1");
  prove("time.from_actual_canonical_width",["16<N","L=N+4","L=Z","2*Z≤t+7"],"3≤t");
  prove("six.before_same_stop",["7≤matchedStop"],"6<matchedStop");
  prove("same_A14",["F14=4","A14=F14+3"],"A14=7");
  prove("same_E14",["F14=4","E14=F14+12"],"E14=16");
  prove("same_D14",["F14=4","D14=F14+8"],"D14=12");
  prove("other_mode_impossible",["D14=12","D14=13"],"0=1");
  prove("DoubleLowGuard_actual_low1_residues",["low=1","residue=0 ∨ (residue=1 ∧ 2*(low+back)+vsum≤5) ∨ (residue=2 ∧ low+back=0 ∧ vsum≤1) ∨ (residue=4 ∧ (low+back=2 ∨ (low+back=1 ∧ 1≤vsum)))"],"residue=0 ∨ residue=1 ∨ residue=4");
  prove("DoubleLowGuard_excludes2and3",["residue=0 ∨ residue=1 ∨ residue=4"],"(residue<2 ∨ 2<residue) ∧ (residue<3 ∨ 3<residue)");
  prove("F15_eighteen_contradiction",["D15=9","D15≤8"],"0=1");
  findings.push(
    {id:"scope",statement:"Only the new e594 actual24 composition and exact audit delta are reviewed. No old supplier or parent suite is executed."},
    {id:"domain",statement:"All24 original caller names/types are literal, including SAME c/b/f/a/e/d canonical rows at t−5 through t and original current prefix."},
    {id:"parent",statement:"Whole source return type and fully expanded imported audit invert exactly to fe2e/a421 after removing the single new palindrome-side conjunct."},
    {id:"witnesses",statement:"SAME j/k/m/w, J/K/N/Q and matchedStop are obtained once from parent and returned unchanged, preserving the full rich exit, midpoint, admissibility, interval and selected result."},
    {id:"guards",statement:"No new caller premise. Original r6/D5=14/Hthird/M1=11/Wgroup/F5=6/Pal remain, then new F7=17/F9=0/F11=9/F12=15/F13=12 conclusion-side implication."},
    {id:"older",statement:"Parent exact four record supplies F14=4 and16<N. The old F15=18 versus F15≤3 alternatives are both retained until the new contradiction."},
    {id:"canonical_time",statement:"Existing numeric196 width bound and SAME canonical width equality internally give3≤t; no new early-time premise."},
    {id:"future_aliases",statement:"All nine ff/aa/ee/dd/uu/rr/qq/ss/vv aliases agree exactly with saved parent let chains and the full7 physical frame."},
    {id:"frame",statement:"Independent237 frame supplies all three growing clocks, subsequent NG/Q-growth modes and all required admissibility fields on SAME widths."},
    {id:"mode",statement:"F14=4 gives A14=7,E14=16,D14=12. This selects the Q14=3/current Q-low0/DUR-back011 mode from the exact saved return record."},
    {id:"guard15",statement:"Independent175 allguards7 supplies SAME ss15 DoubleLowGuard under the existing actual Pal. Actual lowS15=1 excludes residues2 and3; no guard is silently dropped."},
    {id:"shared30",statement:"All30 arguments, including both formerly omitted Q→S and S→V definitional maps, are present. Independent2702 shared30 is reused without replay."},
    {id:"forward_upper",statement:"Q14=3 specializes the returned first mode to the SAME D15≤8; whole shared eight-row conclusion is retained."},
    {id:"new20",statement:"F15=18 with the exact F/A/E preceding ports invokes independent274 full20 and forces the SAME D15=9."},
    {id:"contradiction",statement:"D15=9 and D15≤8 eliminate only the F15=18 arm. The original small older arm gives C15=10, exact B15/F15 back formulas,F15≤3 and reflectedJ16=1."},
    {id:"free_ports",statement:"No following reflected carry is assigned beyond exact supplied correlations. Both shared result modes are returned as implications; only modeQ14=3 is used for the contradiction."},
    {id:"audit",statement:"Complete literal universal audit has all24 introduced/applied arguments, the whole expanded parent and the new full result; source/audit namespace scopes agree."},
    {id:"source_history",statement:"Exact40-byte insertion of two missing definitional map arguments is whole-source-invertible to saved R0. Public header and complete audit stayed unchanged; no native failure was claimed for that correction."},
    {id:"parent_qualification",statement:I.dependency_qualification.meaning,parent:I.dependency_qualification.parent,preceding:I.dependency_qualification.preceding_parent_gaps},
    {id:"native_qualification",statement:I.dependency_qualification.shared30_native},
    {id:"status",statement:"PASS_SOURCE_ONLY_UNCOMPILED for this exact delta. No runtime/object/kernel/admission or whole actual196 closure is certified."}
  );
  return{schema:"p196-independent-nine-arm-small-fifteenth-actual24-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",scope:"EXACT_NEW_DELTA_ONLY_WITH_PARENT_COVERAGE_QUALIFICATION",check_count:checks.length,finding_count:findings.length,counts:{public_endpoints:1,explicit_arguments:24,complete_calls:apps.length,parent_projections:projections.length,universal_implications:mathChecks.length,counterexample_clauses:mathChecks.reduce((n,x)=>n+x.runs.length,0)},selected:{source:U.pin(s),audit:U.pin(a),parentSource:U.pin(p),parentAudit:U.pin(pa)},checks,applications:apps,parent_projections:projections,mathematical_certificates:mathChecks,findings,reused_scopes:I.reuse,dependency_qualification:I.dependency_qualification,execution:I.execution};
}
