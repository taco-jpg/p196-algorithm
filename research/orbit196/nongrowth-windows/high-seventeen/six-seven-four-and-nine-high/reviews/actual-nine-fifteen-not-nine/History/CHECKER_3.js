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
function reviewActualFifteenNine(I){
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




  function oneReplace(s,from,to,id){eq(id+".count",s.split(from).length-1,1);return s.replace(from,to);}
  function existsPart(s){s=X.strip(s);if(!s.startsWith("∃ "))throw Error("Missing existential");const p=X.split(s.slice(2),",");return{binders:p[0],result:X.strip(p[1])};}
  function contract(s){const base=X.project(s,[1]),outer=implications(X.project(s,[2]),3),ex=existsPart(outer.result),fields=seq(ex.result,12),inner=implications(fields[11],3),stop=existsPart(inner.result),stopFields=seq(stop.result,8),pal=implications(stopFields[7],1);return{base,outer,ex,fields,inner,stop,stopFields,pal,palText:stopFields[7]};}
  function defNorm(s){s=s.replace(/\((columnSum\s+[a-z]\s+[A-Z])\)/g,"$1");for(let j=0;j<4;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,o,b)=>String(o==="+"?+a + +b:Math.max(+a - +b,0)));for(let j=0;j<4;j++)s=s.replace(/\b(\d+)\s*([+-])\s*(\d+)\b/g,(_,a,o,b)=>String(o==="+"?+a + +b:Math.max(+a - +b,0)));return norm(s);}
  function dsame(id,a,b){eq(id,defNorm(a),defNorm(b));}
  function projectLets(s,path){for(const k of path){s=peelLets(X.strip(s)).rest;s=X.split(s,"∧")[k-1];}return peelLets(X.strip(s)).rest;}
  function proj(id,s,path,expected){const t=projectLets(s,path);if(expected!==undefined)dsame(id,t,expected);projections.push({id,path,type:t});return t;}
  function forallPart(ex){const sig=H.signature(ex,"",true),r=X.strip(sig.result);ck("audit.is_universal."+sig.result.length,r.startsWith("∀ "));const z=X.split(r.slice(2),",");return{sig,binders:z[0],result:z[1]};}
  function typedHave(label){const start=b.indexOf("have "+label+" :");if(start<0)throw Error("Missing typed "+label);const q=b.indexOf(":",start),end=b.indexOf(":=",q);return b.slice(q+1,end).trim();}
  function instantiate(sig,args){const decl=sig.header.match(/^theorem\s+(\w+)/)[1],bs=H.binders(sig.header,decl),map={};for(let j=0;j<bs.length;j++)map[bs[j].name]=args[j];return{requirements:bs.map(v=>X.subst(v.type,map)),result:X.subst(sig.result,map),map};}
  function tupleFields(id,type,names,expected){const fields=seq(type,names.length);names.forEach((n,j)=>{if(expected)dsame(id+"."+n,fields[j],expected[j]);projections.push({id:id+"."+n,path:Array(j).fill(2).concat(j===names.length-1?[]:[1]),type:fields[j]});});return Object.fromEntries(names.map((n,j)=>[n,fields[j]]));}
  const apps=[],projections=[],argumentsChecked=[],math=[],mathChecks=[];

  for(const[k,v]of Object.entries(I.files)){eq("input."+k+".identity",U.pin(v.raw),v.pin);F[k]=v.raw;}
  const s=F.source,a=F.audit,p=F.parentSource,pa=F.parentAudit,
    name="actual196_older_third_seventeen_nine_fifteen_not_nine",
    oldName="actual196_older_third_seventeen_one_five_two_following_nine",
    mod="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenNineFifteenNotNine",
    oldMod="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoFollowingNine",
    cs=H.signature(s,name),ps=H.signature(p,oldName),b=body(s,name),pb=body(p,oldName),ledger=JSON.parse(F.ledger);
  eq("source.selected",U.pin(s).git_blob,"5bb22664c74bcc874edd3d7e5e823c22497ad699");
  eq("audit.selected",U.pin(a).git_blob,"57944619171a19885c2bb3c0aebf53d134545ccc");
  eq("parent.source",U.pin(p).git_blob,"ff357c45133147d8a52947e8a4020b15b09a8691");
  eq("parent.audit",U.pin(pa).git_blob,"88986c8d11e5dba7320b91e7ae33e0754834e934");
  eq("point.source",U.pin(F.pointSource).git_blob,"69eadead1e398ed0a18b8dd478b3c44f35cb2a02");
  eq("point.audit",U.pin(F.pointAudit).git_blob,"25342cd17a1553d2f702e8cc92d6e120adb3cb22");
  eq("reuse.parent",[JSON.parse(F.parentIndependentReproduction).metrics.checks,JSON.parse(F.parentIndependentReproduction).metrics.findings],[426,22]);
  eq("reuse.point",[JSON.parse(F.pointIndependentReproduction).metrics.checks,JSON.parse(F.pointIndependentReproduction).metrics.findings],[401,18]);
  eq("reuse.frame",[JSON.parse(F.frameIndependentReproduction).checks,JSON.parse(F.frameIndependentReproduction).findings],[237,12]);
  eq("reuse.frame_source",JSON.parse(F.frameIndependentReproduction).source,U.pin(F.frameSource));
  eq("reuse.guards",[JSON.parse(F.allGuardsIndependentReproduction).review.checks,JSON.parse(F.allGuardsIndependentReproduction).review.findings],[175,12]);
  eq("reuse.guards_source",JSON.parse(F.allGuardsIndependentReproduction).source,U.pin(F.allGuardsSource));
  for(const[k,v]of Object.entries(I.reuse)){eq("reuse."+k+".status",v.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("reuse."+k+".no_replay",v.replayed,false);}
  const names="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" "),
    bs=H.binders(cs.header,name),pbs=H.binders(ps.header,oldName);
  eq("domain.arity",bs.length,24);eq("domain.names",bs.map(x=>x.name),names);
  eq("domain.complete_literal",cs.binders,ps.binders);eq("domain.all_types",bs,pbs);same("domain.ledger",cs.binders,ledger.domain);
  eq("public.inventory",publics(s),[name]);eq("private.inventory",privates(s),[]);
  eq("imports.exact",imports(s),[oldMod,"P196.Direct196Nongrowth.HighSeventeenNineFifteenNineObstruction","P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard","P196.Direct196Nongrowth.HighSeventeenZeroActualGuard","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
  eq("options.literal",s.match(/^set_option.*$/gm),p.match(/^set_option.*$/gm));
  eq("openings.literal",s.match(/^open .*$/gm),p.match(/^open .*$/gm));
  has("namespace.open",s,"namespace "+mod);has("namespace.close",s,"end "+mod);
  ck("source.no_holes_or_native",!/\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac)\b/.test(s));
  const pc=contract(ps.result),cc=contract(cs.result);
  eq("return.parent_first",cc.base,pc.base);eq("return.outer_guards",cc.outer.guards,pc.outer.guards);
  same("return.outer_values",cc.outer.guards.join(" → "),"r=6 → columnSum d L 5=14 → wordPrefix (columnSum c C) 5=[4,14,2,16,8]");
  eq("return.SAME_witnesses",cc.ex.binders,pc.ex.binders);same("return.witnesses",cc.ex.binders,"(j k m w : Nat → Nat) (J K N Q : Nat)");
  const fields=["Canonical (orbit 196 (t-6)) j J","Canonical (orbit 196 (t-7)) k K","Canonical (orbit 196 (t-8)) m N","Canonical (orbit 196 (t-11)) w Q","J=N+1","K=N+1","C=N+1","B=N+1","U=N+1","L=N+4","wordPrefix (columnSum f U) 5=[18,16,13,5,17]"];
  fields.forEach((v,j)=>{same("return.field."+j,cc.fields[j],v);eq("return.field_literal."+j,cc.fields[j],pc.fields[j]);});
  eq("return.inner_guards",cc.inner.guards,pc.inner.guards);
  same("return.inner_values",cc.inner.guards.join(" → "),"columnSum m N 1=11 → wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14] → columnSum f U 5=6");
  eq("return.SAME_stop",cc.stop.binders,pc.stop.binders);eq("return.stop_name",cc.stop.binders,"matchedStop");
  for(let j=0;j<7;j++)eq("return.stop_parent_field."+j,cc.stopFields[j],pc.stopFields[j]);
  eq("return.Pal_same_clock",cc.pal.guards,pc.pal.guards);same("return.Pal_clock",cc.pal.guards[0],"Palindrome (orbit 196 (t+7))");
  const split=X.split(cc.pal.result,"∧"),extra=implications(split[1],6);
  eq("return.entire_previous_Pal",X.strip(split[0]),pc.pal.result);same("return.new_delta_ledger",split[1],ledger.extra);
  const guards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=9","columnSum f U 12=14","columnSum f U 13=11","columnSum f U 14=15"];
  guards.forEach((v,j)=>same("return.guard."+j,extra.guards[j],v));same("return.new_exclusion",extra.result,"columnSum f U 15≠9");
  eq("return.complete_inverse",oneReplace(cs.result,cc.palText,pc.palText,"source.return_inverse"),ps.result);
  const ax=forallPart(auditExamples(a)[0]),px=forallPart(auditExamples(pa)[0]),ac=contract(ax.result),pac=contract(px.result);
  eq("audit.single",auditExamples(a).length,1);same("audit.full24",ax.binders,cs.binders);eq("audit.literal_domain",ax.binders,px.binders);
  eq("audit.whole_parent_Pal",X.project(ac.pal.result,[1]),pac.pal.result);same("audit.new_delta",X.project(ac.pal.result,[2]),split[1]);
  eq("audit.complete_inverse",oneReplace(ax.result,ac.palText,pac.palText,"audit.return_inverse"),px.result);
  let rebuilt=pa.split(oldMod).join(mod).split(oldName).join(name);
  rebuilt=oneReplace(rebuilt,pac.palText,ac.palText,"audit.raw_inverse");eq("audit.whole_reconstruction",rebuilt,a);
  same("audit.full_application",auditExamples(a)[0].slice(ax.sig.header.length),":= by intro "+names.join(" ")+" exact "+mod+"."+name+" "+names.join(" "));
  has("audit.axioms",a,"#print axioms "+mod+"."+name);
  apps.push(application("call.parent24",b,"ActualElevenOlderThirdSeventeenOneFiveTwoFollowingNine."+oldName,ps,names));
  const wrapper=b.slice(0,b.indexOf("  intro hF7 hF9 hF11 hF12 hF13 hF14 hF15"));
  same("proof.whole_same_witness_wrapper",wrapper,":= by have hParent := ActualElevenOlderThirdSeventeenOneFiveTwoFollowingNine."+oldName+" "+names.join(" ")+" refine ⟨hParent.1,?_⟩ intro hr6 hD5 hThird obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,hExtra⟩ := hParent.2 hr6 hD5 hThird refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩ intro hM11 hGroup hF6 obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,hNine,hRoomF,hSelected,hCut⟩ := hExtra hM11 hGroup hF6 refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,hNine,hRoomF,hSelected,?_⟩ intro hPal have hExisting := hCut hPal refine ⟨hExisting,?_⟩");

  const E=Object.fromEntries(bs.map(x=>[x.name,x.type]));
  E.hF7=guards[0];E.hF9=guards[1];E.hF11=guards[2];E.hF12=guards[3];E.hF13=guards[4];E.hF14=guards[5];E.hF15="columnSum f U 15=9";
  E.hExisting=pc.pal.result;E.hAdmF=pc.stopFields[2];E.hPrefixSix=pc.stopFields[3];E.hNine=pc.stopFields[4];
  function factRegion(label){const st=b.indexOf("have "+label+" ");if(st<0)throw Error("Missing fact "+label);const en=b.indexOf("\n  have ",st+1);return b.slice(st,en<0?b.length:en);}
  function projectCall(label,root,argNames=[],after=[]){
    const reg=factRegion(label),m=reg.match(new RegExp("\\b"+root+"((?:\\.[12])+)"));
    if(!m)throw Error("Missing projected root "+label);
    const path=m[1].slice(1).split(".").map(Number);let t=projectLets(E[root],path);
    const i=implications(t,argNames.length);
    argNames.forEach((n,j)=>{aliasSame("projection."+label+".premise."+j,i.guards[j],E[n]);});
    if(argNames.length)has("projection."+label+".arguments",reg,root+m[1]+" "+argNames.join(" "));
    t=projectLets(i.result,after);E[label]=t;projections.push({fact:label,from:root,path,arguments:argNames,post:after,type:t});return t;
  }
  projectCall("hBefore66","hExisting");eq("projection.before66.path",projections.at(-1).path,[1,1,1,1]);
  projectCall("hBase","hBefore66");eq("projection.base.path",projections.at(-1).path,[1,1,1,1]);
  projectCall("hFollowing","hBefore66",["hF7","hF9","hF11","hF12","hF13"]);eq("projection.following.path",projections.at(-1).path,[1,1,1,2]);
  projectCall("hNRoom","hBase",["hF7"],[1]);dsame("room.from_parent",E.hNRoom,"16≤N");dsame("room.typed",typedHave("hNRoom"),E.hNRoom);
  projectCall("hF8","hBase",["hF7"],[1]);dsame("F8.parent_zero",E.hF8,"columnSum f U 8=0");
  const definitions=[
    ["futureF","columnSum f U"],["futureWidth","U+3"],["futureA","nextColumns futureF U"],["futureE","nextColumns futureA (U+1)"],
    ["futureD","nextColumns futureE (U+2)"],["futureU","nextColumns futureD futureWidth"],["futureR","nextColumns futureU futureWidth"],
    ["futureQ","nextColumns futureR futureWidth"],["futureS","nextColumns futureQ futureWidth"],["futureV","nextColumns futureS (futureWidth+1)"]
  ];
  definitions.forEach(([n,v])=>has("same.alias."+n,b,"let "+n+" := "+v));
  function aliasNorm(s){s=s.replace(/columnSum f U/g,"futureF").replace(/\bU\s*\+\s*3\b/g,"futureWidth");return defNorm(s).replace(/\((future[A-Za-z]+)\)/g,"$1");}
  function aliasSame(id,a,b){eq(id,aliasNorm(a),aliasNorm(b));}
  same("prefix.retained_six",E.hPrefixSix,"[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5]=[18,16,13,5,17,6]");
  for(const[i,v]of[18,16,13,5,17,6].entries()){
    dsame("prefix.value."+i,typedHave("hF"+i),"futureF "+i+"="+v);
    has("prefix.projection."+i,factRegion("hF"+i),"(fun xs : List Nat => xs["+i+"]?.getD 0) hPrefixSix");
  }
  has("prefix.nine_interval",b,"hNine 6 (by decide) (by omega)");
  dsame("prefix.F6",typedHave("hF6"),"futureF 6=9");
  dsame("prefix.seven",typedHave("hPrefix7"),"[futureF 0,futureF 1,futureF 2,futureF 3,futureF 4,futureF 5,futureF 6]=[18,16,13,5,17,6,9]");
  has("prefix.stop_lower",norm(pc.stopFields[0]),norm("7 ≤ matchedStop"));
  E.hPrefix7=typedHave("hPrefix7");
  const frameName="high_seventeen_zero_full_frame",frameSig=H.signature(F.frameSource,frameName);
  apps.push(application("call.frame7",b,"HighSeventeenZeroForwardGuard."+frameName,frameSig,["futureF","U","hAdmF","(by omega)","hPrefix7","hF7","hF8"]));
  const frameInst=instantiate(frameSig,["futureF","U","hAdmF","(by omega)","hPrefix7","hF7","hF8"]);
  const frameBody=peelLets(X.strip(frameInst.result));
  const frameAlias={N:"futureWidth",a:"futureA",e:"futureE",d:"futureD",u:"futureU",r:"futureR",q:"futureQ",s:"futureS",v:"futureV"};
  const frameType=X.subst(frameBody.rest,frameAlias);
  const frameNames=["hSame","hFG","hAG","hEG","hDNg","hUNg","hRNg","hQG","hA","hE","hD","hU","hR","hQ","hS","hV","hSNg","hVNg","hWNg"];
  Object.assign(E,tupleFields("frame.complete19",frameType,frameNames));
  same("frame.obtain_names",span(b,"  obtain ⟨hSame"," :=\n    HighSeventeenZeroForwardGuard").replace(/\s+/g,""),"obtain⟨"+frameNames.join(",")+"⟩");
  projectCall("hFuture","hBase",["hF7","hF9","hF11"],[1]);
  const chStart=b.indexOf("  change 14≤U"),chEnd=b.indexOf(" at hFuture",chStart);
  ck("future.change_exists",chStart>=0&&chEnd>chStart);
  dsame("future.complete_change",b.slice(chStart+9,chEnd),E.hFuture);
  projectCall("hOldNine","hFuture",["hF11"]);
  projectCall("hReturn","hFuture");
  projectCall("hFourteen","hFuture",["hF12"]);
  E.hQ12="futureQ 12=3";projectCall("hNext","hFuture",["hQ12"]);
  projectCall("hFront","hFollowing");
  for(const[n,root]of[["hAEqualsD","hFront"],["hERelation","hFront"],["hAChoice","hFront"],["hFRelation","hFront"]]){
    projectCall(n,root);dsame("following.type."+n,typedHave(n),E[n]);
  }
  const expectedFacts={
    hD12:"futureD 12=5",hQ12:"futureQ 12=3",hFBack13:"backCarry futureF U 13=1",hD13:"futureD 13=7",hA13:"futureA 13=7",hE13:"futureE 13=11",hQ13:"futureQ 13=1",
    hLow14:"carry futureD 14=0 ∧ carry futureU 14=1 ∧ carry futureR 14=1 ∧ carry futureS 14=0 ∧ carry futureV 14=1",
    hBack14:"backCarry futureD futureWidth 14=0 ∧ backCarry futureU futureWidth 14=1 ∧ backCarry futureR futureWidth 14=1 ∧ backCarry futureS (futureWidth+1) 14=0 ∧ backCarry futureV (futureWidth+1) 14=0",
    hD14:"futureD 14=8",hA14:"futureA 14=8",hE14:"futureE 14=15",hFFifteen:"futureF 14=15"
  };
  for(const[n,t]of Object.entries(expectedFacts)){dsame("proof.fact_type."+n,typedHave(n),t);E[n]=t;}

  function flattenAnd(t){t=X.strip(t);try{const z=X.split(t,"∧");return flattenAnd(z[0]).concat(flattenAnd(z[1]));}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;return[t];}}
  const unconditional=flattenAnd(E.hFuture);
  for(const atom of["7≤futureA 13","futureA 13≤9","backCarry futureS (futureWidth+1) 14=0","backCarry futureV (futureWidth+1) 14=0","carry futureV 14=1"]){
    ck("future.unconditional."+norm(atom),unconditional.some(v=>defNorm(v)===defNorm(atom)),{atom});
  }
  has("frame.Fadmissible",E.hAdmF,"Admissible U (columnSum f U)");
  const widthSig=H.signature(F.foundation,"numeric196_width_bounds"),agreeSig=H.signature(F.prefixObstruction,"canonical_columns_agree");
  apps.push(application("call.numeric_width",b,"DecimalWidthGrowth.numeric196_width_bounds",widthSig,["t"]));
  apps.push(application("call.width_agree",b,"DecimalPrefixObstruction.canonical_columns_agree",agreeSig,["(orbit 196 t)","d","z","L","Z","hd","hz"]));
  has("width.upper",widthSig.result,"2*W ≤ K+7");has("time.internal",b,"have ht : 8≤t := by omega");
  const backSig=H.signature(F.foundation,"backCarry_bounded");
  apps.push(application("call.back13",factRegion("hFBackBound"),"backCarry_bounded",backSig,["futureF","U","13","hAdmF.2.2.1"]));
  apps.push(application("call.back14",factRegion("hFB14Bound"),"backCarry_bounded",backSig,["futureF","U","14","hAdmF.2.2.1"]));
  dsame("back14.bound_type",typedHave("hFB14Bound"),"backCarry futureF U 14≤1");
  const pointName="fifteen_nine_forces_preceding_three",pointSig=H.signature(F.pointSource,pointName),pointBinders=H.binders(pointSig.header,pointName);
  const pointArgs=["futureF","futureA","futureE","futureD","futureU","futureR","futureQ","futureS","U","15","hAdmF","hA","hE","hD","hU","hR","hQ","(by decide)","(by omega)","hFG","hAG","hEG","hDNg","hUNg","hRNg","hQG","rfl","rfl","rfl","rfl","rfl","rfl","rfl","rfl","rfl","⟨hF14,hA14,hE14,hD14,hQ13⟩","⟨hLow14.1,hLow14.2.1,hLow14.2.2.1⟩","hF15"];
  apps.push(application("call.point38",b,"HighSeventeenNineFifteenNineObstruction."+pointName,pointSig,pointArgs));
  const pi=instantiate(pointSig,pointArgs);
  function commaParts(t){const out=[];for(;;){try{const z=X.split(t,",");out.push(z[0]);t=z[1];}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(t);return out;}}}
  function exprType(x,index){
    x=X.strip(x);if(E[x])return E[x];
    if(/^future[F AEDURQS]+$/.test(x.replace(/ /g,"")))return"Nat → Nat";
    if(x==="U"||x==="15")return"Nat";
    if(x==="by decide")return"2≤15";
    if(x==="by omega")return"15<U";
    if(x==="rfl"){
      const edges=[["futureF","U","futureA",15],["futureA","(U+1)","futureE",15],["futureE","(U+2)","futureD",15],["futureD","futureWidth","futureU",15],["futureU","futureWidth","futureR",15],["futureD","futureWidth","futureU",14],["futureU","futureWidth","futureR",14],["futureR","futureWidth","futureQ",14],["futureQ","futureWidth","futureS",14]],e=edges[index-26];
      if(!e)throw Error("Bad definitional map position");
      const def=definitions.find(([n])=>n===e[2])[1];same("point.definitional_map."+index,def,"nextColumns "+e[0]+" "+e[1]);
      return"nextColumns "+e[0]+" "+e[1]+" "+e[3]+"="+e[2]+" "+e[3];
    }
    if(x.startsWith("⟨")&&x.endsWith("⟩"))return commaParts(x.slice(1,-1)).map(v=>exprType(v,index)).join(" ∧ ");
    const m=x.match(/^(hLow14)((?:\.[12])+)$/);if(m)return projectLets(E[m[1]],m[2].slice(1).split(".").map(Number));
    throw Error("Unresolved point argument "+x);
  }
  for(let j=0;j<pointArgs.length;j++){
    const t=exprType(pointArgs[j],j);aliasSame("point.argument_type."+(j+1),t,pi.requirements[j]);argumentsChecked.push({position:j+1,name:pointBinders[j].name,argument:pointArgs[j],required:pi.requirements[j],provided:t});
  }
  aliasSame("point.SAME_S14",X.project(pi.result,[1]),"futureS 14=3");
  dsame("point.projection_type",typedHave("hS3"),"futureS 14=3");has("point.projection",b,"have hS3 : futureS 14=3 := hThree.1");
  const guardName="actual_high_seventeen_zero_all_guards",guardSig=H.signature(F.allGuardsSource,guardName),guardArgs=["t","U","f","(by omega)","hf","(by omega)","hPrefix7"];
  apps.push(application("call.allguards7",b,"HighSeventeenZeroActualGuard."+guardName,guardSig,guardArgs));
  has("call.allguards_conclusion_side",b,"t U f (by omega) hf (by omega) hPrefix7 hPal hF7 hF8");
  const gi=instantiate(guardSig,guardArgs),gim=implications(gi.result,3);
  aliasSame("guard.Pal_input",gim.guards[0],cc.pal.guards[0]);aliasSame("guard.F7_input",gim.guards[1],E.hF7);aliasSame("guard.F8_input",gim.guards[2],E.hF8);
  const gp=peelLets(gim.result),gmap={ff:"futureF",N:"futureWidth",a:"futureA",e:"futureE",d:"futureD",u:"futureU",r:"futureR",q:"futureQ",s:"futureS",v:"futureV"},
    gt=X.subst(gp.rest,gmap);
  const gforall=X.split(X.strip(gt).slice(2),","),gat=implications(gforall[1],1);
  dsame("guard.quantifier",gforall[0],"i");dsame("guard.room",gat.guards[0],"i<futureWidth+1");
  dsame("guard.exact_index14",typedHave("hGuard14"),X.subst(gat.result,{i:"14"}));
  has("guard.room_discharged",b,"hGuards 14 (by dsimp [futureWidth]; omega)");
  const guardDef=F.guardSource.slice(F.guardSource.indexOf("def DoubleLowGuard"),F.guardSource.indexOf("\n\n/--",F.guardSource.indexOf("def DoubleLowGuard")));
  same("guard.exact_definition",guardDef,"def DoubleLowGuard (a s t : Nat) : Prop := a % 5 = 0 ∨ (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨ (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨ (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))");
  eq("guard.same_coefficient_remainder",3%5,3);
  for(const residue of[0,1,2,4])ck("guard.contradiction_residue."+residue,3%5!==residue);
  has("guard.final_reduction",b,"simpa [_root_.Direct196Nongrowth.DoubleLowGuard,hS3] using hGuard14");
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



  function scalarize(t){
    const pairs=[
      ["backCarry futureF U 13","fb13"],["backCarry futureF U 14","fb14"],
      ...["D","U","R","Q","S","V"].flatMap(row=>[13,14].flatMap(j=>[["backCarry future"+row+" "+(["S","V"].includes(row)?"(futureWidth+1)":"futureWidth")+" "+j,row.toLowerCase()+"b"+j],["carry future"+row+" "+j,row.toLowerCase()+"l"+j]])),
      ...["F","A","E","D","U","R","Q","S","V"].flatMap(row=>[12,13,14,15].map(j=>["future"+row+" "+j,row.toLowerCase()+j]))
    ];
    let out=defNorm(t);
    for(const[from,to]of pairs.sort((a,b)=>defNorm(b[0]).length-defNorm(a[0]).length))out=out.split(defNorm(from)).join(to);
    return out;
  }
  const oldNine=scalarize(E.hOldNine),ret=scalarize(E.hReturn),fourteen=scalarize(E.hFourteen),next=scalarize(E.hNext),front=scalarize(E.hFront);
  const d12=prove("parent_select.D12",[oldNine,"f12=14"],"d12=5");
  const q12=prove("parent_select.Q12",[ret,d12],"q12=3");
  const d13Range=prove("parent_select.D13_range",[fourteen,"7≤a13","a13≤9"],"7≤d13 ∧ d13≤9");
  const fb13=prove("parent_select.Fback13",[fourteen,d13Range,"f13=11","fb13≤1"],"fb13=1");
  const d13=prove("parent_select.D13",[fourteen,fb13,"f13=11"],"d13=7");
  prove("parent_select.AE13",[fourteen,d13],"a13=7 ∧ e13=11");
  prove("parent_select.Q13",[next,d13],"q13=1");
  prove("parent_select.low14",[next,d13,"vl14=1"],"dl14=0 ∧ ul14=1 ∧ rl14=1 ∧ sl14=0 ∧ vl14=1");
  prove("parent_select.back14",[next,d13,"sb14=0","vb14=0"],"db14=0 ∧ ub14=1 ∧ rb14=1 ∧ sb14=0 ∧ vb14=0");
  const d14=prove("new_F14fifteen.D14",[front,"f14=15","fb14≤1"],"d14=8");
  prove("new_F14fifteen.AE14",[front,d14],"a14=8 ∧ e14=15");
  prove("room.point",["16≤N","U=N+1"],"15<U ∧ 9≤U ∧ 14<U+4");
  prove("room.time",["16≤N","L=N+4","L=Z","2*Z≤t+7"],"8≤t");
  math.push({id:"same_guard_residue",coefficient:3,modulus:5,remainder:3,all_allowed_residues:[0,1,2,4],contradiction:true});

  findings.push(
    {id:"identity",text:"Exact current5bb226 source and579446 expanded audit remain unchanged."},
    {id:"scope",text:"One additive actual24 conclusion excludesF15=9 only beneath the retained high17/F9zero/F11nine/F12fourteen/F13eleven/F14fifteen branch."},
    {id:"domain",text:"All original24 caller names, types, times and canonical premises remain literal."},
    {id:"parent",text:"The entire ff357 result is retained; complete source-return and expanded-audit inverses are checked."},
    {id:"witnesses",text:"The original j/k/m/w functions, all four widths, same matchedStop and all preceding tuple fields are reused exactly."},
    {id:"guards",text:"All original outer/inner/Palindrome guards remain in the conclusion. No new caller premise is introduced."},
    {id:"free_phases",text:"The inherited two M17/M18 phases and free later reflected M bit remain inside the untouched full parent."},
    {id:"parent_projections",text:"Every new parent projection is resolved against the complete type, including the older following record and future frame."},
    {id:"same_forward",text:"futureF/A/E/D/U/R/Q/S/V are the literal nextColumns chain on the SAME f/U witness."},
    {id:"room",text:"Parent16≤N andU=N+1 imply all new indices and width requirements. Numeric196 width bounds derive the needed time internally."},
    {id:"prefix",text:"The exact retained six-prefix and same nine interval provide the full seven-prefix for the frame supplier."},
    {id:"frame",text:"All19 fields from the reviewed full7 frame retain the seven clocks and exact admissibilities."},
    {id:"previous_column",text:"The parent future/older projections deriveQ13=1, lowD/U/R14=0/1/1, andF14/A14/E14/D14=15/8/15/8."},
    {id:"point38",text:"All38 supplier arguments, their instantiated types and all nine definitional maps are checked; the result concerns SAME S14."},
    {id:"guard_transfer",text:"The existing reviewed allguards7 applies with the SAME f/U, futurePalindrome and F7/F8. Exact S14 inlets and width match the point result."},
    {id:"contradiction",text:"DoubleLowGuard at coefficient3 is false for arbitrary inlet values because its four allowed residue cases exclude3."},
    {id:"audit",text:"The complete expanded universal audit retains its old parent and applies all24 local arguments explicitly."},
    {id:"source_visibility",text:"Every new called public endpoint is imported or in exact Foundation/PrefixObstruction context; no private donor helper is called."},
    {id:"historical_labels",text:"Frozen author pending labels remain immutable. Later426/401/237/175 peer receipts are bound separately."},
    {id:"prior_qualification",text:"Inherited pending qualifications outside these exact scoped reviews remain unchanged; no transitive source/native status is promoted."},
    {id:"reproduction",text:"Independent code and complete input are saved before two deterministic whole-report runs. No author builder or old suite is executed."},
    {id:"native",text:"PASS_SOURCE_ONLY_UNCOMPILED only; no compiler, host, original intake, native budget, activation, or ref action."}
  );
  return {schema:"p196-independent-actual-fifteen-nine-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"verification_route",passed:checks.length,
    metrics:{checks:checks.length,findings:findings.length,public_endpoints:1,arity:24,supplier_arity:38,exact_applications:apps.length,argument_types:argumentsChecked.length,projection_records:projections.length,new_local_implications:mathChecks.length,negated_clauses:mathChecks.reduce((z,x)=>z+x.runs.length,0),source_corrections:0,audit_corrections:0,native:0},
    source:U.pin(s),audit:U.pin(a),parent_source:U.pin(p),parent_audit:U.pin(pa),full_type:cs.type,expanded_audit_type:ax.sig.type,
    complete_new_delta:split[1],applications:apps,arguments:argumentsChecked,projections,linear_certificates:mathChecks,mathematical_notes:math,
    checks,findings,reuse:I.reuse,historical_authority:I.historical_authority,dependency_qualification:I.dependency_qualification,exclusions:I.exclusions};
}
