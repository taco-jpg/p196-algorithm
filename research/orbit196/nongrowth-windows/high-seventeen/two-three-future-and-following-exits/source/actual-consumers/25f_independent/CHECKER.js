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
function reviewActualEightTen(I){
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
  function defNorm(s){s=s.replace(/\((columnSum\s+[a-z]\s+[A-Z])\)/g,"$1");for(let j=0;j<4;j++)s=s.replace(/\((\d+)\s*([+-])\s*(\d+)\)/g,(_,a,o,b)=>String(o==="+"?+a + +b:Math.max(+a - +b,0)));return norm(s);}
  function dsame(id,a,b){eq(id,defNorm(a),defNorm(b));}
  function projectLets(s,path){for(const k of path){s=peelLets(X.strip(s)).rest;s=X.split(s,"∧")[k-1];}return peelLets(X.strip(s)).rest;}
  function proj(id,s,path,expected){const t=projectLets(s,path);if(expected!==undefined)dsame(id,t,expected);projections.push({id,path,type:t});return t;}
  function forallPart(ex){const sig=H.signature(ex,"",true),r=X.strip(sig.result);ck("audit.is_universal."+sig.result.length,r.startsWith("∀ "));const z=X.split(r.slice(2),",");return{sig,binders:z[0],result:z[1]};}
  function typedHave(label){const start=b.indexOf("have "+label+" :");if(start<0)throw Error("Missing typed "+label);const q=b.indexOf(":",start),end=b.indexOf(":=",q);return b.slice(q+1,end).trim();}
  function instantiate(sig,args){const decl=sig.header.match(/^theorem\s+(\w+)/)[1],bs=H.binders(sig.header,decl),map={};for(let j=0;j<bs.length;j++)map[bs[j].name]=args[j];return{requirements:bs.map(v=>X.subst(v.type,map)),result:X.subst(sig.result,map),map};}
  function tupleFields(id,type,names,expected){const fields=seq(type,names.length);names.forEach((n,j)=>{if(expected)dsame(id+"."+n,fields[j],expected[j]);projections.push({id:id+"."+n,path:Array(j).fill(2).concat(j===names.length-1?[]:[1]),type:fields[j]});});return Object.fromEntries(names.map((n,j)=>[n,fields[j]]));}
  const apps=[],projections=[],argumentsChecked=[],math=[];

  for(const[k,v]of Object.entries(I.files)){eq("input."+k+".identity",U.pin(v.raw),v.pin);F[k]=v.raw;}
  const s=F.source,a=F.audit,p=F.parentSource,pa=F.parentAudit,
    name="actual196_older_third_seventeen_one_five_two_eight_ten",
    oldName="actual196_older_third_seventeen_one_five_two_six_eight",
    mod="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoEightTen",
    oldMod="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoSixEight",
    cs=H.signature(s,name),ps=H.signature(p,oldName),b=body(s,name),pb=body(p,oldName),
    ledger=JSON.parse(F.ledger),packet=JSON.parse(F.packet),
    supplierPeer=JSON.parse(F.supplierIndependentReproduction),helperPeer=JSON.parse(F.priorHelperIndependentReproduction);
  eq("selection.source",U.pin(s).git_blob,"25f046c5d3334d6231b17ac5cac4bd3a3e8aaa5c");
  eq("selection.audit",U.pin(a).git_blob,"1172114b296e33b92dcc6635934a8769aa263be5");
  eq("selection.parent",U.pin(p).git_blob,"e665274b5fa8129a45842110f541072e64b22cca");
  eq("selection.parent_audit",U.pin(pa).git_blob,"2235ba909bf9b01626808215d00b8b62de814501");
  eq("selection.frame",U.pin(F.frameSource).git_blob,"c0d2df174123fb813e3d20cb49af2764f26a94e4");
  eq("parent.author_only_label",ledger.authority.parent.kind,"author_only");
  eq("parent.independent_pending_label",ledger.authority.parent.independent,"pending");
  eq("reuse.supplier_review.status",I.reuse.supplier219_222.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  eq("reuse.supplier_review.counts",[I.reuse.supplier219_222.checks,I.reuse.supplier219_222.findings],[1598,22]);
  eq("reuse.supplier_repro",U.pin(F.supplierIndependentReproduction).git_blob,"1db7838e3f6a690272a83a52adc5af3194b5f273");
  eq("reuse.no_supplier_replay",I.reuse.supplier219_222.replayed,false);
  eq("reuse.no_helper_replay",I.reuse.canonicalHelpers.replayed,false);
  const names="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" "),
    bs=H.binders(cs.header,name),pbs=H.binders(ps.header,oldName);
  eq("domain.arity",bs.length,24);eq("domain.names",bs.map(x=>x.name),names);
  eq("domain.whole_literal",cs.binders,ps.binders);eq("domain.all_types_literal",bs,pbs);
  same("domain.ledger_whole",cs.binders,ledger.domain);
  eq("public.inventory",publics(s),[name]);
  eq("imports.exact",imports(s),[oldMod,
    "P196.Direct196Nongrowth.NongrowingFourTenSmallFuture",
    "P196.Direct196Nongrowth.ThreeGrowingEightNineTwelveFrame",
    "P196.Direct196Nongrowth.NongrowingElevenBackOneZeroOne",
    "P196.Direct196Nongrowth.FourNongrowingOneTenFrame",
    "P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard",
    "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
  const helperExcerpt=JSON.parse(F.reviewedHelperExcerpts);
  eq("private.inventory",privates(s),helperExcerpt.names);
  for(const v of helperExcerpt.excerpts){eq("private.literal_current_parent."+v.name,H.block(s,v.name),H.block(p,v.name));eq("private.literal_prior_review."+v.name,H.block(s,v.name),v.raw);}
  eq("options.literal",s.match(/^set_option.*$/gm),p.match(/^set_option.*$/gm));
  eq("openings.literal",s.match(/^open .*$/gm),p.match(/^open .*$/gm));
  has("namespace.current",s,"namespace "+mod);has("namespace.close",s,"end "+mod);
  ck("source.no_proof_holes",!/\b(undefined|sorry|admit|native_decide|axiom)\b/.test(s));
  const pc=contract(ps.result),cc=contract(cs.result);
  eq("return.entire_parent_first",cc.base,pc.base);
  eq("return.outer_guards",cc.outer.guards,pc.outer.guards);
  same("return.outer_values",cc.outer.guards.join("→"),"r=6 → columnSum d L 5=14 → wordPrefix (columnSum c C) 5=[4,14,2,16,8]");
  eq("return.SAME_witness_binders",cc.ex.binders,pc.ex.binders);
  same("return.witness_inventory",cc.ex.binders,"(j k m w : Nat → Nat) (J K N Q : Nat)");
  const fields=["Canonical (orbit 196 (t-6)) j J","Canonical (orbit 196 (t-7)) k K","Canonical (orbit 196 (t-8)) m N","Canonical (orbit 196 (t-11)) w Q","J=N+1","K=N+1","C=N+1","B=N+1","U=N+1","L=N+4","wordPrefix (columnSum f U) 5=[18,16,13,5,17]"];
  fields.forEach((v,j)=>{same("return.SAME_field."+j,cc.fields[j],v);eq("return.literal_field."+j,cc.fields[j],pc.fields[j]);});
  eq("return.inner_guards",cc.inner.guards,pc.inner.guards);
  same("return.inner_values",cc.inner.guards.join("→"),"columnSum m N 1=11 → wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14] → columnSum f U 5=6");
  eq("return.SAME_stop",cc.stop.binders,pc.stop.binders);eq("return.stop_name",cc.stop.binders,"matchedStop");
  for(let j=0;j<7;j++)eq("return.complete_stop_field."+j,cc.stopFields[j],pc.stopFields[j]);
  eq("return.Pal_guard",cc.pal.guards,pc.pal.guards);same("return.Pal_clock",cc.pal.guards[0],"Palindrome (orbit 196 (t+7))");
  const split=X.split(cc.pal.result,"∧"),extra=implications(split[1],8),aliases=peelLets(extra.result),results=seq(aliases.rest,3);
  eq("return.entire_previous_Pal_consequence",X.strip(split[0]),pc.pal.result);
  same("return.ledger_delta",split[1],ledger.extra);
  const extraGuards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=8"];
  extraGuards.forEach((v,j)=>same("return.new_guard."+j,extra.guards[j],v));
  const aliasLines=["let ff := columnSum f U","let aa := nextColumns ff U","let ee := nextColumns aa (U+1)","let dd := nextColumns ee (U+2)","let uu := nextColumns dd (U+3)","let rr := nextColumns uu (U+3)","let qq := nextColumns rr (U+3)","let ss := nextColumns qq (U+3)"];
  eq("return.alias_count",aliases.lets.length,8);
  aliases.lets.forEach((v,j)=>{same("return.SAME_alias."+j,v,aliasLines[j]);has("proof.SAME_alias."+j,b,aliasLines[j]);});
  eq("return.complete_parent_inverse",oneReplace(cs.result,cc.palText,pc.palText,"source.result_inverse"),ps.result);
  const aes=auditExamples(a),pas=auditExamples(pa);eq("audit.count",aes.length,1);eq("audit.parent_count",pas.length,1);
  const ax=forallPart(aes[0]),px=forallPart(pas[0]),ac=contract(ax.result),pac=contract(px.result);
  same("audit.full24_domain",ax.binders,cs.binders);eq("audit.parent_domain_literal",ax.binders,px.binders);
  eq("audit.old_Pal_literal",X.project(ac.pal.result,[1]),pac.pal.result);
  same("audit.new_delta",X.project(ac.pal.result,[2]),split[1]);
  eq("audit.complete_parent_inverse",oneReplace(ax.result,ac.palText,pac.palText,"audit.result_inverse"),px.result);
  let rebuilt=pa.split(oldMod).join(mod).split(oldName).join(name);
  rebuilt=oneReplace(rebuilt,pac.palText,ac.palText,"audit.raw_inverse");eq("audit.whole_raw_reconstruction",rebuilt,a);
  same("audit.full_application",aes[0].slice(ax.sig.header.length),":= by intro "+names.join(" ")+" exact "+mod+"."+name+" "+names.join(" "));
  has("audit.axioms_request",a,"#print axioms "+mod+"."+name);
  apps.push(application("call.parent24",b,"ActualElevenOlderThirdSeventeenOneFiveTwoSixEight."+oldName,ps,names));
  const pIntro="  intro hF17 hF9 hF11One hF12Four hF13Five hF14Two";
  const parentPrefix=pb.slice(0,pb.indexOf(pIntro)).replace(
    "ActualElevenOlderThirdSeventeenNineElevenNotFourteen.actual196_older_third_seventeen_nine_eleven_not_fourteen",
    "ActualElevenOlderThirdSeventeenOneFiveTwoSixEight."+oldName);
  eq("proof.SAME_witness_prefix",b.slice(0,b.indexOf(pIntro)),parentPrefix);
  has("proof.new_conclusion_intro",b,pIntro+" hF15Ten hF16");
  has("proof.no_new_witness",b,"refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,");
  has("proof.SAME_stop_witness",b,"refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,");
  eq("proof.native_or_external_calls",/\b(native_decide|run_tac|unsafe|extern)\b/.test(s),false);

  const hExisting=pc.pal.result,hPrior=proj("parent.prior",hExisting,[1]),
    hBase=proj("parent.base",hPrior,[1,1]);
  const nPath=Array(12).fill(1).concat(2),f8Path=Array(30).fill(1).concat(2),
    nConditional=implications(proj("parent.room_record",hBase,nPath),1),
    f8Conditional=implications(proj("parent.zero_eighth_record",hBase,f8Path),1),
    joined=implications(proj("parent.joined_record",hBase,[1,1,1,1,2]),6),
    ten=implications(proj("parent.ten_record",hPrior,[1,2]),7),
    older=implications(proj("parent.older_record",hExisting,[2]),8);
  for(const[id,x,count]of[["N",nConditional,1],["F8",f8Conditional,1],["Joined",joined,6],["Ten",ten,7],["Older",older,8]]){
    for(let j=0;j<count;j++)dsame("parent."+id+".guard."+j,x.guards[j],id==="Older"&&j===7?"columnSum f U 16≠9":extraGuards[j]);
  }
  proj("parent.N_lower",nConditional.result,[1],"16≤N");
  proj("parent.F8",f8Conditional.result,[1],"columnSum f U 8=0");
  has("proof.N_projection",b,"(hBase"+nPath.map(x=>"."+x).join("")+" hF17).1");
  has("proof.F8_projection",b,"(hBase"+f8Path.map(x=>"."+x).join("")+" hF17).1");
  has("proof.Joined_projection",b,"hBase.1.1.1.1.2 hF17 hF9 hF11One hF12Four hF13Five hF14Two");
  has("proof.Ten_projection",b,"hPrior.1.2 hF17 hF9 hF11One hF12Four hF13Five hF14Two hF15Ten");
  has("proof.Older_projection",b,"hExisting.2 hF17 hF9 hF11One hF12Four hF13Five hF14Two hF15Ten hNotNine");
  const canonStart="  have hF2 :",canonEnd="  have hBNG :";
  const newCanonical=span(b,canonStart,canonEnd)+span(b,canonEnd,"\n\n  have hStopLower"),
    oldCanonical=span(pb,canonStart,canonEnd)+span(pb,canonEnd,"\n\n\n  have hFChoice");
  eq("canonical.whole_parent_block_literal",newCanonical.trim(),oldCanonical.trim());
  dsame("room.typed_Nmore",typedHave("hNMore"),"16<N");dsame("room.typed_room17",typedHave("hRoom17"),"17<N");
  has("room.N16_mirror",b,"have hIndex : U-1-2=14 := by omega");
  has("room.N17_mirror",b,"have hIndex : U-1-2=15 := by omega");
  has("room.uses_actual_F2",b,"(List.cons.inj (List.cons.inj (List.cons.inj hPrefixSix).2).2).1");
  same("room.actual_prefix_six",pc.stopFields[3],"[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5]=[18,16,13,5,17,6]");
  const admissible=H.block(F.foundation,"Admissible");
  has("room.actual_symmetry_contract",admissible,"(∀ i, i < L → q i = q (L - 1 - i))");
  for(const[N,u,m,value]of[[16,17,14,2],[17,18,15,10]]){
    eq("room.mirror_index.N"+N,u-1-2,m);ck("room.prefix_conflict.N"+N,13!==value);
    math.push({id:"room.N"+N,assumptions:["U=N+1","F2=13","F"+m+"="+value,"Admissible U F"],mirror:{U:u,index:2,reflected:m},contradiction:[13,value]});
  }
  dsame("room.width_clock",pc.fields[9],"L=N+4");
  has("room.time_width_API",H.block(F.foundation,"numeric196_width_bounds"),"2*W ≤ K+7");
  eq("room.minimum_U",18+1,19);eq("room.minimum_L",18+4,22);
  ck("room.time_bound_suffices",2*(18+4)-7>=8);
  math.push({id:"room.time",premises:["18≤N","L=N+4","L=Z","2*Z≤t+7"],conclusion:"37≤t; therefore8≤t"});
  const stepContract=psig(s,"same_actual_previous_step");
  for(const r of [8,7,6,5,4]){
    const callBlock=span(b,"  have h"+({8:"K",7:"J",6:"C",5:"B",4:"F"}[r])+"Step",
      "  have h"+({8:"MK",7:"KJ",6:"JC",5:"CB",4:"BF"}[r])+"Raw");
    apps.push(application("canonical.clock."+r,callBlock,"same_actual_previous_step",stepContract,["t",String(r),"(by decide)","(by omega)"]));
    has("canonical.clock_target."+r,callBlock,"orbit 196 (t-"+(r-1)+")=step (orbit 196 (t-"+r+"))");
  }
  const rowData=[["K","k","K",7,"hKN"],["J","j","J",6,"hJN"],["C","c","C",5,"hCN"],["B","b","B",4,"hBN"]];
  for(const[key,row,width,clock,wEq]of rowData){
    dsame("canonical.admissible."+key,typedHave("h"+row+"A"),"Admissible (N+1) (columnSum "+row+" "+width+")");
    has("canonical.actual_time."+key,b,"NormalizationBridge.canonical_admissible (orbit 196 (t-"+clock+")) "+row+" "+width+" h"+row);
    has("canonical.width_substitution."+key,b,"simpa only ["+wEq+"] using");
  }
  const transportRows=[
    ["KJ","k","K","j","J","hKN","hJN","hk","hJStep",7],
    ["JC","j","J","c","C","hJN","hCN","hj","hCStep",6],
    ["CB","c","C","b","B","hCN","hBN","hc","hBStep",5],
    ["BF","b","B","f","U","hBN","hUN","hb","hFStep",4]];
  for(const[edge,x,Xw,y,Yw,hX,hY,hx,hy,time]of transportRows){
    dsame("canonical.map."+edge,typedHave("h"+edge),"∀ i, i<N+1 → nextColumns (columnSum "+x+" "+Xw+") (N+1) i=(columnSum "+y+" "+Yw+") i");
    const block=span(b,"  have h"+edge+"Raw","  have h"+edge[0]+"NG :");
    apps.push(application("canonical.next_columns."+edge,block,"same_canonical_next_columns",psig(s,"same_canonical_next_columns"),["(orbit 196 (t-"+time+"))",x,y,Xw,Yw,hx,hy]));
    apps.push(application("canonical.next_width."+edge,block,"same_canonical_next_width",psig(s,"same_canonical_next_width"),["(orbit 196 (t-"+time+"))",x,y,Xw,Yw,hx,hy]));
    dsame("canonical.NG."+edge,typedHave("h"+edge[0]+"NG"),"carry (columnSum "+x+" "+Xw+") (N+1)=0");
  }
  const E={hAdmF:pc.stopFields[2],hN:"16≤N",hRoom17:"17<N",hF16:"ff 16=8",hF2:"columnSum f U 2=13"};
  rowData.forEach(([key,row])=>E["h"+row+"A"]=typedHave("h"+row+"A"));
  for(const edge of ["K","J","C","B"])E["h"+edge+"NG"]=typedHave("h"+edge+"NG");
  const tenFields=seq(ten.result,6),tenAliases=peelLets(tenFields[5]),tail=seq(tenAliases.rest,3);
  eq("parent.Ten_aliases",tenAliases.lets,aliasLines.concat("let vv := nextColumns ss ((U+3)+1)"));
  const modeNames=["_hD15","_hU15","_hR15","hQ15","_hS15","hDB16","hUB16","hRB16","hQB15","hDL16","hUL16","hRL16","hQL16","hSL16"];
  const modeExpected=["dd 15=8","uu 15=17","rr 15=14","qq 15=10","ss 15=4",
    "backCarry dd (U+3) 16=0","backCarry uu (U+3) 16=0","backCarry rr (U+3) 16=1","backCarry qq (U+3) 15=1",
    "carry dd 16=0","carry uu 16=1","carry rr 16=1","carry qq 16=1","carry ss 16=0"];
  Object.assign(E,tupleFields("parent.mode",tail[0],modeNames,modeExpected));
  has("proof.mode_unpack",norm(b),norm("obtain ⟨"+modeNames.join(",")+"⟩ := hMode"));
  dsame("parent.DRange",tail[1],"2≤dd 16 ∧ dd 16≤4");E.hDRange=tail[1];
  const growFields=seq(tail[2],5),cond=implications(growFields[4],1);
  dsame("parent.grow_lowA",growFields[3],"carry aa 17=0");E.hAL17=growFields[3];
  dsame("parent.grow_guard",cond.guards[0],tail[1]);
  const rowFields=seq(cond.result,3),fourRows=(()=>{let v=rowFields[2],out=[];for(let z=0;z<3;z++){const q=X.split(v,"∨");out.push(X.strip(q[0]));v=q[1];}out.push(X.strip(v));return out;})();
  dsame("parent.previous_backF",rowFields[0],"backCarry ff U 16=0");E.hFB16=rowFields[0];
  dsame("parent.previous_backA",rowFields[1],"backCarry aa (U+1) 16=0");E.hAB16=rowFields[1];
  fourRows.forEach((v,j)=>proj("parent.F16_four_cases."+j,v,[1],"ff 16="+(j+6)));
  const hEight=proj("parent.eight_frame",fourRows[2],[2]);
  dsame("proof.hEightFrame_type",typedHave("hEightFrame"),hEight);
  const eightNames=["hA16","hE16","hD16","hFL17","hEL17","hEB16"];
  Object.assign(E,tupleFields("parent.eight_frame",hEight,eightNames,["aa 16=9","ee 16=12","dd 16=4","carry ff 17=0","carry ee 17=1","backCarry ee (U+2) 16=1"]));
  has("proof.eight_frame_unpack",norm(b),norm("obtain ⟨"+eightNames.join(",")+"⟩ := hEightFrame"));
  has("proof.F16_other_cases_rejected",b,"rcases hGrowingRows.2.2 with hSix | hSeven | hEight | hNine");
  has("proof.eight_frame_same_row",b,"· exact hEight.2");
  const joinedTail=peelLets(seq(joined.result,3)[2]),forward=proj("parent.forward_record",joinedTail.rest,[2]);
  E.hSB16=proj("parent.current_S_back16",forward,[2,2,1],"backCarry ss ((U+3)+1) 16=0");
  E.hVB16=proj("parent.current_V_back16",forward,[2,2,2,1],"backCarry vv ((U+3)+1) 16=0");
  dsame("proof.current_S_back",typedHave("hSB16"),E.hSB16);dsame("proof.current_V_back",typedHave("hVB16"),E.hVB16);
  has("proof.forward_projection",b,"have hForward := hJoined.2.2.2");
  const olderNames=["_hM16","_hML16","_hML17","_hMB16","_hK17Bound","_hK16","hKL17","hJL17","hCL17","_hKB17","hOlderCases"];
  const olderFields=seq(older.result,11);Object.assign(E,tupleFields("parent.older_unpack",older.result,olderNames));
  dsame("parent.K_low17",E.hKL17,"carry (columnSum k K) 17=0");
  dsame("parent.J_low17",E.hJL17,"carry (columnSum j J) 17=1");
  dsame("parent.C_low17",E.hCL17,"carry (columnSum c C) 17=1");
  const olderCases=(()=>{const q=X.split(olderFields[10],"∨"),r=X.split(q[1],"∨");return[X.strip(q[0]),X.strip(r[0]),X.strip(r[1])];})();
  olderCases.forEach((v,j)=>proj("parent.older_case."+j,v,[1],"(columnSum f U) 16="+(j+6)));
  E.hFollowingPorts=proj("parent.older_eight_following",olderCases[2],[2,2,2,2]);
  dsame("proof.following_ports_type",typedHave("hFollowingPorts"),E.hFollowingPorts);
  const follows=["carry (columnSum b B) 17=1","backCarry (columnSum k K) (N+1) 17=1","backCarry (columnSum j J) (N+1) 17=1","backCarry (columnSum c C) (N+1) 17=0","backCarry (columnSum b B) (N+1) 17=0"];
  seq(E.hFollowingPorts,5).forEach((v,j)=>dsame("parent.older_eight_port."+j,v,follows[j]));
  has("proof.older_branch_partition",b,"rcases hOlderCases with hSix | hSeven | hEight");
  has("proof.older_same_eight_tail",b,"· exact hEight.2.2.2.2");

  const fName="high_seventeen_zero_full_frame",fSig=H.signature(F.frameSource,fName);
  const fArgs=["ff","U","hAdmF","(by omega)","hPrefix7","hF17","hF8"];
  apps.push(application("call.frame7",b,"HighSeventeenZeroForwardGuard."+fName,fSig,fArgs));
  eq("frame.public_visible",publics(F.frameSource).includes(fName),true);
  has("frame.namespace",F.frameSource,"namespace P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard");
  E.ff="Nat → Nat";E.aa=E.ee=E.dd=E.uu=E.rr=E.qq=E.ss=E.vv="Nat → Nat";
  E.U=E.N="Nat";E["(N+1)"]=E["(U+3)"]=E["((U+3)+1)"]="Nat";E["16"]=E["17"]="Nat";
  E.hPrefix7=typedHave("hPrefix7");E.hF17=extraGuards[0];E.hF8="columnSum f U 8=0";
  const frameLets=peelLets(fSig.result);
  const frameMap={f:"ff",L:"U",N:"(U+3)",a:"aa",e:"ee",d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv"};
  const frameResult=X.subst(frameLets.rest,frameMap),
    frameNames=["_hIter","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","hAA","hEA","hDA","hUA","hRA","hQA","hSA","hVA","hSNG","_hVNG","_hWNG"],
    frameExpected=["iterPairs ff U 7=((U+3)+1,ss)","carry ff U=1","carry aa (U+1)=1","carry ee (U+2)=1","carry dd (U+3)=0","carry uu (U+3)=0","carry rr (U+3)=0","carry qq (U+3)=1","Admissible (U+1) aa","Admissible (U+2) ee","Admissible (U+3) dd","Admissible (U+3) uu","Admissible (U+3) rr","Admissible (U+3) qq","Admissible ((U+3)+1) ss","Admissible ((U+3)+1) vv","carry ss ((U+3)+1)=0","carry vv ((U+3)+1)=0","carry (nextColumns vv ((U+3)+1)) ((U+3)+1)=0"];
  Object.assign(E,tupleFields("frame.exact19_fields",frameResult,frameNames,frameExpected));
  has("proof.frame_unpack",norm(b),norm("obtain ⟨"+frameNames.join(",")+"⟩ := hFrame"));
  has("proof.prefix7_source",b,"congrArg (fun xs : List Nat => xs ++ [columnSum f U 6]) hPrefixSix");
  has("proof.F6_same_stop",b,"hNine 6 (by decide) (by omega)");
  proj("parent.stop_lower",pc.stopFields[0],[1,1],"7≤matchedStop");
  same("parent.nine_interval",pc.stopFields[4],"∀ i, 6≤i → i<matchedStop → columnSum f U i=9");
  dsame("proof.prefix7_value",E.hPrefix7,"[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5,columnSum f U 6]=[18,16,13,5,17,6,9]");
  has("proof.F16_definitional_alias",b,"change ff 16=8 at hF16");
  function aliasNorm(t){return defNorm(t).replace(/columnSumfU/g,"ff");}
  function asame(id,x,y){eq(id,aliasNorm(x),aliasNorm(y));}
  function commaParts(t){const out=[];for(;;){try{const p=X.split(t,",");out.push(p[0]);t=p[1];}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(t);return out;}}}
  function fact(arg){arg=X.strip(arg);if(E[arg])return E[arg];if(/^[0-9UN()+\-\s]+$/.test(arg))return"Nat";if(/^\(?(?:columnSum)\s+[a-z]\s+[A-Z]\)?$/.test(arg))return"Nat → Nat";
    if(arg.startsWith("⟨")&&arg.endsWith("⟩"))return commaParts(arg.slice(1,-1)).map(x=>fact(x)).join(" ∧ ");
    const m=/^(\w+)((?:\.[12])+)$/.exec(arg);if(m&&E[m[1]])return projectLets(E[m[1]],m[2].slice(1).split(".").map(Number));
    throw Error("No typed fact for "+arg);}
  const mapDefs=[["nextColumns ff U","aa"],["nextColumns aa (U+1)","ee"],["nextColumns ee (U+2)","dd"],["nextColumns dd (U+3)","uu"],["nextColumns uu (U+3)","rr"],["nextColumns rr (U+3)","qq"],["nextColumns qq (U+3)","ss"],["nextColumns ss ((U+3)+1)","vv"]];
  function rflType(id,t){const q=X.split(t,"=");let left=norm(q[0]);for(const[from,to]of mapDefs)left=left.split(norm(from)).join(norm(to));eq(id,left,norm(q[1]));}
  function affine(t){t=t.replace(/[() \n]/g,"").replace(/U/g,"(19+z)").replace(/N/g,"(18+z)");if(!/^[0-9z()+*-]+$/.test(t))throw Error("Unexpected room arithmetic "+t);
    const terms=t.replace(/\(/g,"").replace(/\)/g,"").replace(/-/g,"+-").split("+").filter(Boolean);let c=0,z=0;for(const x of terms){if(x==="z")z++;else if(x==="-z")z--;else if(/^-?\d+$/.test(x))c+=Number(x);else throw Error("Nonaffine "+x);}return[c,z];}
  function roomType(id,t){const m=/^(.*?)\s*(≤|<)\s*(.*?)$/.exec(X.strip(t));if(!m)throw Error("Unexpected room goal "+t);const l=affine(m[1]),r=affine(m[3]),d=[r[0]-l[0],r[1]-l[1]];ck(id,d[1]>=0&&d[0]>=(m[2]==="<"?1:0),{goal:t,N:"18+z",U:"19+z",z_nonnegative:true,margin:d});math.push({id,goal:t,margin:d});}
  function verifyCall(id,file,n,expected,alias){
    const sig=H.signature(F[file],n),call=application(id,b,alias||n,sig,expected);apps.push(call);
    const instantiated=instantiate(sig,expected);
    for(let j=0;j<expected.length;j++){
      const arg=X.strip(expected[j]),req=instantiated.requirements[j],label=id+".type."+(j+1);
      if(arg==="rfl")rflType(label,req);
      else if(arg==="by omega"||arg==="by decide")roomType(label,req);
      else asame(label,fact(expected[j]),req);
      argumentsChecked.push({id:label,argument:expected[j],required:req});
    }
    return instantiated.result;
  }
  const fi=instantiate(fSig,fArgs);fArgs.forEach((v,j)=>{const t=X.strip(v);if(t==="by omega")roomType("frame.argument."+j,fi.requirements[j]);else asame("frame.argument."+j,fact(v),fi.requirements[j]);});
  E.hSBound=verifyCall("call.small_S12","s219","nongrowing_two_zero_backs_small",
    ["ss","vv","((U+3)+1)","16","hSA","hVA","(by omega)","hSNG","rfl","hSL16","hSB16","hVB16"],
    "NongrowingFourTenSmallFuture.nongrowing_two_zero_backs_small");
  proj("supplier.small_S_result",E.hSBound,[1],"ss 16≤4");
  E.hFour=verifyCall("call.four_ten27","s219","physical_four_ten_small_future",
    ["dd","uu","rr","qq","ss","(U+3)","16","hDA","hUA","hRA","hQA","(by decide)","(by omega)","hDNG","hUNG","hRNG","hQG","rfl","rfl","rfl","rfl","hD16",
      "⟨hDL16,hUL16,hRL16,hQL16⟩","⟨hDB16,hUB16,hRB16⟩","hQ15","hQB15","hSBound.1"],
    "NongrowingFourTenSmallFuture.physical_four_ten_small_future");
  const fourNames=["_hU16","_hR16","_hQ16","_hS16","hDL17","hUL17","_hRL17","_hQL17","hDB17","hUB17","hRB17","_hQB16"];
  Object.assign(E,tupleFields("supplier.four_ten12_fields",E.hFour,fourNames,
    ["uu 16=9","rr 16=9","qq 16=0","ss 16=1","carry dd 17=0","carry uu 17=1","carry rr 17=1","carry qq 17=0","backCarry dd (U+3) 17=1","backCarry uu (U+3) 17=0","backCarry rr (U+3) 17=1","backCarry qq (U+3) 16=0"]));
  has("proof.four_ten_unpack",norm(b),norm("obtain ⟨"+fourNames.join(",")+"⟩ := hFourCopy"));
  E.hFuture=verifyCall("call.growing22","s220","three_growing_eight_nine_twelve_frame",
    ["ff","aa","ee","dd","U","17","hAdmF","hAA","hEA","hDA","(by decide)","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl",
      "⟨hF16,hA16,hE16⟩","⟨hFL17,hAL17,hEL17⟩","⟨hFB16,hAB16,hEB16⟩","hDB17"],
    "ThreeGrowingEightNineTwelveFrame.three_growing_eight_nine_twelve_frame");
  E.hNoEleven=verifyCall("call.no_eleven15","s221","nongrowing_eleven_back_one_zero_one_impossible",
    ["dd","uu","rr","(U+3)","17","hDA","hUA","hRA","(by omega)","hDNG","hUNG","rfl","rfl",
      "⟨hDL17,hUL17⟩","⟨hDB17,hUB17,hRB17⟩"],
    "NongrowingElevenBackOneZeroOne.nongrowing_eleven_back_one_zero_one_impossible");
  dsame("supplier.no_eleven_result",E.hNoEleven,"dd 17≠11");
  const futureRows=(()=>{const q=X.split(proj("future.rows",E.hFuture,[1]),"∨"),r=X.split(q[1],"∨");return[X.strip(q[0]),X.strip(r[0]),X.strip(r[1])];})();
  const values=[0,1,10];
  futureRows.forEach((v,j)=>proj("future.F17_candidate."+j,v,[1],"ff 17="+values[j]));
  proj("future.zero_D17_conflict",futureRows[0],[2,2,2,1],"dd 17=11");
  has("proof.rejects_zero_with_same_D",b,"exact False.elim (hNoEleven hZero.2.2.2.1)");
  E.hOneTen=typedHave("hOneTen");asame("proof.remaining_one_ten",E.hOneTen,"ff 17=1 ∨ ff 17=10");
  has("proof.keeps_one",b,"exact Or.inl hOne.1");has("proof.keeps_ten",b,"exact Or.inr hTen.1");
  for(const[edge,x,Xw,y,Yw]of transportRows){
    E["h"+edge+" 17 (by omega)"]="nextColumns (columnSum "+x+" "+Xw+") (N+1) 17=(columnSum "+y+" "+Yw+") 17";
    roomType("canonical.map_call_room."+edge,"17<N+1");
  }
  E.hFinal=verifyCall("call.older23","s222","four_nongrowing_one_ten_frame",
    ["(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","(N+1)","17","hkA","hjA","hcA","hbA",
      "(by omega)","hKNG","hJNG","hCNG","hBNG","(hKJ 17 (by omega))","(hJC 17 (by omega))","(hCB 17 (by omega))","(hBF 17 (by omega))",
      "⟨hKL17,hJL17,hCL17,hFollowingPorts.1⟩","hFollowingPorts.2","hOneTen"],
    "FourNongrowingOneTenFrame.four_nongrowing_one_ten_frame");
  dsame("return.entire_older_tuple",results[0],E.hFinal);
  dsame("return.entire_four_ten_tuple",results[1],E.hFour);
  dsame("return.entire_growing_tuple",results[2],E.hFuture);
  has("proof.complete_final_assembly",b,"exact ⟨hFinal,hFour,hFuture⟩");
  const finalFields=seq(E.hFinal,13);
  const finalExpected=["columnSum f U 17=10","columnSum k K 17=15","columnSum j J 17=10","columnSum c C 17=1","columnSum b B 17=4",
    "carry (columnSum k K) 18=1","carry (columnSum j J) 18=1","carry (columnSum c C) 18=0","carry (columnSum b B) 18=0",
    "backCarry (columnSum k K) (N+1) 18=0","backCarry (columnSum j J) (N+1) 18=0","backCarry (columnSum c C) (N+1) 18=1","backCarry (columnSum b B) (N+1) 18=1"];
  finalFields.forEach((v,j)=>dsame("return.final_field."+j,v,finalExpected[j]));
  eq("application.total_new_supplier_arguments",argumentsChecked.length,99);

  for(const k of ["219","220","221","222"]){
    eq("supplier."+k+".frozen_source",U.pin(F["s"+k]),packet.suppliers[k].source);
    eq("supplier."+k+".frozen_audit",U.pin(F["a"+k]),packet.suppliers[k].audit);
    has("supplier."+k+".independent_binding",F.supplierIndependentReproduction,U.pin(F["s"+k]).git_blob);
    eq("supplier."+k+".historical_pending_label",packet.suppliers[k].authority.independent,"pending");
  }
  eq("supplier.review_later_binding",supplierPeer.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  eq("supplier.review_scope",[supplierPeer.metrics.checks,supplierPeer.metrics.findings],[1598,22]);
  eq("execution.no_author_builder",I.execution.author_builders,0);
  eq("execution.no_author_checker",I.execution.author_checkers,0);
  eq("execution.no_prior_suite",I.execution.old_suites,0);
  eq("execution.no_producer",I.execution.producer_replays,0);
  eq("execution.no_native",I.execution.native,0);
  findings.push(
    {id:"selected",conclusion:"Exact source25f046 and audit117211 are selected; no source or audit edit was made."},
    {id:"domain",conclusion:"All 24 original public binders and their types are literal. No extra actual caller premise is introduced."},
    {id:"parent",conclusion:"The complete old return survives an exact inverse, including all tables, nested guards and original conclusions."},
    {id:"witnesses",conclusion:"The same j/k/m/w and J/K/N/Q witnesses remain in place; no new canonical witness is selected for the new result."},
    {id:"stop",conclusion:"The existing matchedStop, rich interval, midpoint, admissible F row and selected-frame branch are retained in full."},
    {id:"palindrome",conclusion:"The new implication is under the existing Palindrome at t+7 and the eight explicit high17/one-five-two/F15ten/F16eight conclusion-side conditions."},
    {id:"room",conclusion:"N=16 and N=17 are excluded by actual F2=13 symmetry against F14=2 or F15=10, yielding 17<N internally."},
    {id:"time",conclusion:"The retained L=N+4 and exact numeric196 width upper bound supply the previous-step time room internally."},
    {id:"canonical",conclusion:"All five adjacent older canonical edges preserve their distinct t-8 through t-3 clocks. The four needed nongrowth maps retain width N+1."},
    {id:"helper_visibility",conclusion:"All five private helpers are present locally and literal relative to the separately reviewed helper source; no private import is relied on."},
    {id:"frame",conclusion:"The public full7 frame exposes exact ff→aa→ee→dd→uu→rr→qq→ss→vv, mode1110001000, admissibilities and the SAME finite pair."},
    {id:"F16",conclusion:"The parent growing record selects A16=9,E16=12,D16=4 and the actual corresponding low/back carry ports under F16=8."},
    {id:"smallS",conclusion:"The separate actual S16 and V16 reflected-zero facts and S-low16=0 feed full12, which supplies S16≤4 without a new assumption."},
    {id:"supplier219",conclusion:"Full27 at16 returns U16=R16=9,Q16=0,S16=1 and every named following carry port; the result is retained whole."},
    {id:"supplier220",conclusion:"Full22 at17 uses the same three growing rows and returns all three F17 zero/one/ten cases with their correlations."},
    {id:"supplier221",conclusion:"Full15 at17 rejects the zero case through the same D17=11 contradiction; no extra future guard is used."},
    {id:"older_ports",conclusion:"The parent F16eight branch supplies older low17=0111 and back17=1100 on exactly K/J/C/B at width N+1."},
    {id:"supplier222",conclusion:"Full23 at17 then forces F17=10,K17=15,J17=10,C17=1,B17=4 with all eight next low/back fields."},
    {id:"whole_output",conclusion:"The final assembly retains the entire older tuple, entire full27 output, and entire full22 three-case output, not just F17=10."},
    {id:"audit",conclusion:"The universal imported audit preserves the fully expanded parent literally, appends exactly the new result, and applies all 24 arguments."},
    {id:"qualification",conclusion:"Suppliers219–222 reuse independent1598+22 without replay. Frozen pending labels remain unchanged; later review is bound separately. The e665 parent and other historical pending scopes are not promoted."},
    {id:"execution",conclusion:"This is a reproducible source/API/composition review only. No author builder, earlier suite, DATA producer, Lean compiler, native job or object admission was executed."}
  );
  const metrics={checks:checks.length,findings:findings.length,public_endpoints:1,arity:24,suppliers:5,supplier_arguments:99,complete_source_applications:apps.length,projection_records:projections.length,source_corrections:0,audit_corrections:0,author_program_replays:0,old_suite_replays:0,native_executions:0};
  return{schema:"p196-independent-actual25f-eight-ten-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",metrics,
    selected:{source:U.pin(s),audit:U.pin(a),parent:U.pin(p),parent_audit:U.pin(pa),frame:U.pin(F.frameSource)},
    domain:bs,complete_type_evidence:{source_header:U.pin(cs.header),expanded_audit_header:U.pin(ax.sig.header),full_source_and_audit_in_complete_input:true,new_conditional_return:split[1]},
    dependency_qualification:I.dependency_qualification,reuse:I.reuse,checks,findings,applications:apps,checked_argument_types:argumentsChecked,projections,mathematical_transport:math,
    historical_labels_preserved:true,execution:I.execution};
}
