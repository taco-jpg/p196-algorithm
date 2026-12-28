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

function reviewActualFollowingNine(I){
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
  const apps=[],projections=[],argumentsChecked=[],math=[];


  for(const[k,v]of Object.entries(I.files)){eq("input."+k+".identity",U.pin(v.raw),v.pin);F[k]=v.raw;}
  const s=F.source,a=F.audit,p=F.parentSource,pa=F.parentAudit,
    name="actual196_older_third_seventeen_one_five_two_following_nine",
    oldName="actual196_older_third_seventeen_one_five_two_eight_ten",
    mod="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoFollowingNine",
    oldMod="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoEightTen",
    cs=H.signature(s,name),ps=H.signature(p,oldName),b=body(s,name),pb=body(p,oldName),
    ledger=JSON.parse(F.ledger),packet=JSON.parse(F.packet);
  eq("selection.source",U.pin(s).git_blob,"ff357c45133147d8a52947e8a4020b15b09a8691");
  eq("selection.audit",U.pin(a).git_blob,"88986c8d11e5dba7320b91e7ae33e0754834e934");
  eq("selection.parent_source",U.pin(p).git_blob,"25f046c5d3334d6231b17ac5cac4bd3a3e8aaa5c");
  eq("selection.parent_audit",U.pin(pa).git_blob,"1172114b296e33b92dcc6635934a8769aa263be5");
  eq("selection.supplier_source",U.pin(F.s224).git_blob,"b157ed1348760dc88bb3f26d9d32d01d4b06b4ad");
  eq("selection.supplier_audit",U.pin(F.a224).git_blob,"bd194f4505b002d9796d4f7955aae5ee6052eb07");
  eq("reuse.parent_repro",U.pin(F.parentIndependentReproduction).git_blob,"1845a8f764d819869b6a677930809312a9c042ca");
  eq("reuse.supplier_repro",U.pin(F.supplierIndependentReproduction).git_blob,"90dcae92f1ac16e244818806757844a7f3ceefa3");
  eq("reuse.parent_metrics",[JSON.parse(F.parentIndependentReproduction).metrics.checks,JSON.parse(F.parentIndependentReproduction).metrics.findings],[699,22]);
  eq("reuse.supplier_metrics",[JSON.parse(F.supplierIndependentReproduction).metrics.checks,JSON.parse(F.supplierIndependentReproduction).metrics.findings],[1336,22]);
  for(const[k,v]of Object.entries(I.reuse)){eq("reuse."+k+".status",v.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("reuse."+k+".no_replay",v.replayed,false);}
  eq("history.author_parent_pending",packet.supplier.authority.independent,"pending");
  eq("history.current_review_separate",packet.independent_actual_review,"pending");
  const names="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" "),
    bs=H.binders(cs.header,name),pbs=H.binders(ps.header,oldName);
  eq("domain.arity",bs.length,24);eq("domain.names",bs.map(x=>x.name),names);
  eq("domain.complete_literal",cs.binders,ps.binders);eq("domain.all_types",bs,pbs);same("domain.ledger",cs.binders,ledger.domain);
  eq("public.inventory",publics(s),[name]);
  eq("imports.exact",imports(s),[oldMod,"P196.Direct196Nongrowth.GrowingEighteenFifteenNineFollowing","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
  const helpers=["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"];
  eq("private.inventory",privates(s),helpers);for(const n of helpers)eq("private.literal_parent."+n,H.block(s,n),H.block(p,n));
  eq("options.literal",s.match(/^set_option.*$/gm),p.match(/^set_option.*$/gm));
  eq("openings.literal",s.match(/^open .*$/gm),p.match(/^open .*$/gm));
  has("namespace.current",s,"namespace "+mod);has("namespace.close",s,"end "+mod);
  ck("source.no_holes_or_native",!/\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac)\b/.test(s));
  const pc=contract(ps.result),cc=contract(cs.result);
  eq("return.full_parent_first",cc.base,pc.base);eq("return.outer_guards",cc.outer.guards,pc.outer.guards);
  same("return.outer_values",cc.outer.guards.join(" → "),"r=6 → columnSum d L 5=14 → wordPrefix (columnSum c C) 5=[4,14,2,16,8]");
  eq("return.SAME_witnesses",cc.ex.binders,pc.ex.binders);same("return.witness_inventory",cc.ex.binders,"(j k m w : Nat → Nat) (J K N Q : Nat)");
  const fields=["Canonical (orbit 196 (t-6)) j J","Canonical (orbit 196 (t-7)) k K","Canonical (orbit 196 (t-8)) m N","Canonical (orbit 196 (t-11)) w Q","J=N+1","K=N+1","C=N+1","B=N+1","U=N+1","L=N+4","wordPrefix (columnSum f U) 5=[18,16,13,5,17]"];
  fields.forEach((v,j)=>{same("return.field."+j,cc.fields[j],v);eq("return.field_literal."+j,cc.fields[j],pc.fields[j]);});
  eq("return.inner_guards",cc.inner.guards,pc.inner.guards);
  same("return.inner_values",cc.inner.guards.join(" → "),"columnSum m N 1=11 → wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14] → columnSum f U 5=6");
  eq("return.SAME_stop",cc.stop.binders,pc.stop.binders);eq("return.stop_name",cc.stop.binders,"matchedStop");
  for(let j=0;j<7;j++)eq("return.stop_parent_field."+j,cc.stopFields[j],pc.stopFields[j]);
  eq("return.Pal_same_clock",cc.pal.guards,pc.pal.guards);same("return.Pal_clock",cc.pal.guards[0],"Palindrome (orbit 196 (t+7))");
  const split=X.split(cc.pal.result,"∧"),extra=implications(split[1],8);
  eq("return.entire_previous_Pal",X.strip(split[0]),pc.pal.result);same("return.new_delta_ledger",split[1],ledger.extra);
  const guards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=8"];
  guards.forEach((v,j)=>same("return.guard."+j,extra.guards[j],v));
  eq("return.complete_inverse",oneReplace(cs.result,cc.palText,pc.palText,"source.return_inverse"),ps.result);
  const ax=forallPart(auditExamples(a)[0]),px=forallPart(auditExamples(pa)[0]),ac=contract(ax.result),pac=contract(px.result);
  eq("audit.single",auditExamples(a).length,1);same("audit.full24",ax.binders,cs.binders);eq("audit.literal_domain",ax.binders,px.binders);
  eq("audit.whole_parent_Pal",X.project(ac.pal.result,[1]),pac.pal.result);same("audit.new_delta",X.project(ac.pal.result,[2]),split[1]);
  eq("audit.complete_inverse",oneReplace(ax.result,ac.palText,pac.palText,"audit.return_inverse"),px.result);
  let rebuilt=pa.split(oldMod).join(mod).split(oldName).join(name);
  rebuilt=oneReplace(rebuilt,pac.palText,ac.palText,"audit.raw_inverse");eq("audit.whole_reconstruction",rebuilt,a);
  same("audit.fully_applied",auditExamples(a)[0].slice(ax.sig.header.length),":= by intro "+names.join(" ")+" exact "+mod+"."+name+" "+names.join(" "));
  has("audit.axioms",a,"#print axioms "+mod+"."+name);
  apps.push(application("call.parent24",b,"ActualElevenOlderThirdSeventeenOneFiveTwoEightTen."+oldName,ps,names));
  const marker="  intro hF17 hF9 hF11One hF12Four hF13Five hF14Two hF15Ten hF16";
  const oldCallee=/have hParent :=\s+([A-Za-z0-9_.]+)/.exec(pb)[1];
  eq("proof.SAME_witness_prefix",b.slice(0,b.indexOf(marker)),pb.slice(0,pb.indexOf(marker)).replace(oldCallee,"ActualElevenOlderThirdSeventeenOneFiveTwoEightTen."+oldName));
  has("proof.exact_new_intro",b,marker);
  has("proof.SAME_stop",b,"refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,");
  has("proof.SAME_witness_tuple",b,"refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,");
  const hExisting=pc.pal.result,hBase=proj("parent.base",hExisting,[1,1,1,1]),
    nPath=Array(12).fill(1).concat(2),nConditional=implications(proj("parent.room_conditional",hBase,nPath),1),
    current=implications(proj("parent.current",hExisting,[2]),8),
    older=implications(proj("parent.older",hExisting,[1,2]),8);
  dsame("parent.N_guard",nConditional.guards[0],guards[0]);proj("parent.N_lower",nConditional.result,[1],"16≤N");
  for(let j=0;j<8;j++){dsame("parent.current_guard."+j,current.guards[j],guards[j]);dsame("parent.older_guard."+j,older.guards[j],j===7?"columnSum f U 16≠9":guards[j]);}
  has("proof.base_projection",b,"have hBase := hExisting.1.1.1.1");
  has("proof.room_projection",b,"(hBase"+nPath.map(x=>"."+x).join("")+" hF17).1");
  has("proof.current_projection",b,"hExisting.2 hF17 hF9 hF11One hF12Four hF13Five hF14Two hF15Ten hF16");
  has("proof.older_projection",b,"hExisting.1.2 hF17 hF9 hF11One hF12Four hF13Five hF14Two hF15Ten hNotNine");
  const currentRecord=peelLets(current.result),currentFields=seq(currentRecord.rest,3);
  eq("parent.current_aliases_count",currentRecord.lets.length,8);
  const currentNames=["hF17Ten","hK17","_hJ17","_hC17","_hB17","hKL18","hJL18","hCL18","hBL18","hKB18","hJB18","hCB18","hBB18"];
  const currentExpected=["columnSum f U 17=10","columnSum k K 17=15","columnSum j J 17=10","columnSum c C 17=1","columnSum b B 17=4",
    "carry (columnSum k K) 18=1","carry (columnSum j J) 18=1","carry (columnSum c C) 18=0","carry (columnSum b B) 18=0",
    "backCarry (columnSum k K) (N+1) 18=0","backCarry (columnSum j J) (N+1) 18=0","backCarry (columnSum c C) (N+1) 18=1","backCarry (columnSum b B) (N+1) 18=1"];
  const E=tupleFields("parent.current_tuple",currentFields[0],currentNames,currentExpected);
  has("proof.current_unpack",norm(b),norm("obtain ⟨"+currentNames.join(",")+"⟩ := hCurrent.1"));
  E.hM16=proj("parent.M16",older.result,[1],"columnSum m N 16=18");
  E.hML17=proj("parent.M_low17",older.result,[2,2,1],"carry (columnSum m N) 17=1");
  E.hMB16=proj("parent.M_back16",older.result,[2,2,2,1],"backCarry (columnSum m N) N 16=1");
  for(const[n,v]of Object.entries(E))if(["hM16","hML17","hMB16"].includes(n))dsame("proof."+n+"_type",typedHave(n),v);
  has("proof.M16_projection",b,":= hOlder.1");has("proof.M_low17_projection",b,":= hOlder.2.2.1");has("proof.M_back16_projection",b,":= hOlder.2.2.2.1");


  const addRoom=span(b,"  have hF1 :","  obtain ⟨z,Z,hz,_hLower,hUpper⟩");
  const newCanonical=span(b,"  have hF2 :","\n\n  have hM16").trim();
  const oldCanonical=span(pb,"  have hF2 :","\n\n  have hStopLower").trim();
  eq("canonical.exact_parent_block_inverse",oneReplace(newCanonical,addRoom,"","canonical.room_delta"),oldCanonical);
  dsame("room.retained17",typedHave("hRoom17"),"17<N");
  dsame("room.new18",typedHave("hRoom18"),"18<N");
  dsame("room.F1",typedHave("hF1"),"columnSum f U 1=16");
  has("room.prefix_projection",addRoom,"(List.cons.inj (List.cons.inj hPrefixSix).2).1");
  same("room.retained_prefix_six",pc.stopFields[3],"[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5]=[18,16,13,5,17,6]");
  has("room.only_boundary_case",addRoom,"have hNEq : N=18 := by omega");
  has("room.SAME_Fwidth",addRoom,"have hUEq : U=19 := by omega");
  has("room.SAME_symmetry",addRoom,"have hSym := hAdmF.2.2.2.1 1 (by omega)");
  has("room.mirror_index",addRoom,"have hIndex : U-1-1=17 := by omega");
  has("room.actual_reflected_equation",addRoom,"rw [hIndex] at hSym");
  eq("room.numeric_mirror",19-1-1,17);ck("room.actual_coefficients_conflict",16!==10);
  math.push({id:"room18",premises:["17<N","U=N+1","Admissible U (columnSum f U)","F1=16","F17=10"],excluded_case:{N:18,U:19,mirror:[1,17],coefficient_conflict:[16,10]},conclusion:"18<N"});
  has("Foundation.symmetry_contract",H.block(F.foundation,"Admissible"),"(∀ i, i < L → q i = q (L - 1 - i))");
  const widthSig=H.signature(F.foundation,"numeric196_width_bounds"),agreeSig=H.signature(F.prefixObstruction,"canonical_columns_agree");
  apps.push(application("call.numeric_width",b,"DecimalWidthGrowth.numeric196_width_bounds",widthSig,["t"]));
  apps.push(application("call.canonical_width_agree",b,"DecimalPrefixObstruction.canonical_columns_agree",agreeSig,["(orbit 196 t)","d","z","L","Z","hd","hz"]));
  has("Foundation.width_upper",widthSig.result,"2*W ≤ K+7");
  dsame("room.Lwidth",pc.fields[9],"L=N+4");dsame("room.Uwidth",pc.fields[8],"U=N+1");
  has("room.time_internal",b,"have ht : 8≤t := by omega");
  ck("room.time_inequality",2*(19+4)-7>=8);
  math.push({id:"time_room",premises:["N≥19","L=N+4","L=Z","2*Z≤t+7"],lower_time:39,needed:8});
  for(const[n,t]of Object.entries({
    hmA:"Admissible N (columnSum m N)",hkA:"Admissible (N+1) (columnSum k K)",hjA:"Admissible (N+1) (columnSum j J)",hcA:"Admissible (N+1) (columnSum c C)",hbA:"Admissible (N+1) (columnSum b B)",
    hMGrow:"carry (columnSum m N) N=1",hKNG:"carry (columnSum k K) (N+1)=0",hJNG:"carry (columnSum j J) (N+1)=0",hCNG:"carry (columnSum c C) (N+1)=0",hBNG:"carry (columnSum b B) (N+1)=0",hRoom18:"18<N"
  })){dsame("proof.fact_type."+n,typedHave(n),t);E[n]=t;}
  const edgeRows=[["MK","m","N","k","K","N",8],["KJ","k","K","j","J","(N+1)",7],["JC","j","J","c","C","(N+1)",6],["CB","c","C","b","B","(N+1)",5],["BF","b","B","f","U","(N+1)",4]];
  for(const[edge,x,xw,y,yw,sourceWidth,clock]of edgeRows){
    const mapType="∀ i, i<N+1 → nextColumns (columnSum "+x+" "+xw+") "+sourceWidth+" i=(columnSum "+y+" "+yw+") i";
    dsame("canonical.same_map."+edge,typedHave("h"+edge),mapType);E["h"+edge]=mapType;
    const factStart="  have h"+edge+"Raw",modeName=edge==="MK"?"MGrow":edge[0]+"NG",block=span(b,factStart,"  have h"+modeName+" :");
    const yProof="h"+y.toUpperCase()+"Step";
    apps.push(application("canonical.columns."+edge,block,"same_canonical_next_columns",psig(s,"same_canonical_next_columns"),["(orbit 196 (t-"+clock+"))",x,y,xw,yw,"h"+x,yProof]));
    apps.push(application("canonical.width."+edge,block,"same_canonical_next_width",psig(s,"same_canonical_next_width"),["(orbit 196 (t-"+clock+"))",x,y,xw,yw,"h"+x,yProof]));
    const stepBlock=span(b,"  have "+yProof,"  have h"+edge+"Raw");
    apps.push(application("canonical.clock."+edge,stepBlock,"same_actual_previous_step",psig(s,"same_actual_previous_step"),["t",String(clock),"(by decide)","(by omega)"]));
    has("canonical.clock_exact."+edge,stepBlock,"orbit 196 (t-"+(clock-1)+")=step (orbit 196 (t-"+clock+"))");
  }
  const supplierName="growing_eighteen_fifteen_nine_following",supplierSig=H.signature(F.s224,supplierName),supplierBinders=H.binders(supplierSig.header,supplierName);
  eq("supplier.public31",supplierBinders.length,31);
  eq("supplier.only_Foundation",imports(F.s224),["P196.Foundations.LychrelDigitSums"]);
  has("supplier.namespace",F.s224,"namespace P196.Direct196Nongrowth.GrowingEighteenFifteenNineFollowing");
  const supplierArgs=[
    "(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","17",
    "hmA","hkA","hjA","hcA","hbA","⟨by decide,hRoom18⟩",
    "hMGrow","hKNG","hJNG","hCNG","hBNG",
    "(hMK 17 (by omega))","(hMK 18 (by omega))",
    "(hKJ 18 (by omega))","(hJC 18 (by omega))","(hCB 18 (by omega))","(hBF 18 (by omega))",
    "hM16","hML17","hMB16","hK17","⟨hKL18,hJL18,hCL18,hBL18⟩","⟨hKB18,hJB18,hCB18,hBB18⟩"
  ];
  apps.push(application("supplier.full31_call",b,"GrowingEighteenFifteenNineFollowing."+supplierName,supplierSig,supplierArgs));
  const inst=instantiate(supplierSig,supplierArgs);
  function commaParts(t){const out=[];for(;;){try{const p=X.split(t,",");out.push(p[0]);t=p[1];}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(t);return out;}}}
  function argType(arg){
    arg=X.strip(arg);if(E[arg])return E[arg];
    if(/^(N|17)$/.test(arg))return"Nat";
    if(/^columnSum [a-z] [A-Z]$/.test(arg))return"Nat → Nat";
    if(arg==="by decide")return"0<17";
    if(arg.startsWith("⟨")&&arg.endsWith("⟩"))return commaParts(arg.slice(1,-1)).map(argType).join(" ∧ ");
    const map=/^(hMK|hKJ|hJC|hCB|hBF) (17|18) \(by omega\)$/.exec(arg);
    if(map){
      const q=E[map[1]],tail=X.split(q.slice(2),",")[1],v=implications(tail,1);
      const idx=Number(map[2]);ck("supplier.map_room."+map[1]+"."+idx,idx<19+1,{minimum_N:19,exact_index:idx});
      return X.subst(v.result,{i:map[2]});
    }
    throw Error("Unresolved argument type "+arg);
  }
  for(let j=0;j<supplierArgs.length;j++){
    const actual=argType(supplierArgs[j]);dsame("supplier.argument_type."+(j+1),actual,inst.requirements[j]);
    argumentsChecked.push({position:j+1,name:supplierBinders[j].name,argument:supplierArgs[j],required:inst.requirements[j],actual});
  }
  dsame("return.complete31_result",extra.result,inst.result);
  const fieldsOut=seq(extra.result,9);
  dsame("return.current_both_M_phases",fieldsOut[0],"((columnSum m N 17=6 ∧ backCarry (columnSum m N) N 17=0 ∧ carry (columnSum m N) 18=0) ∨ (columnSum m N 17=15 ∧ backCarry (columnSum m N) N 17=1 ∧ carry (columnSum m N) 18=1))");
  for(let j=0;j<5;j++)dsame("return.all_nine."+j,fieldsOut[j+1],"columnSum "+["k K","j J","c C","b B","f U"][j]+" 18=9");
  dsame("return.next_both_M_phases",fieldsOut[6],"((columnSum m N 18=3 ∧ backCarry (columnSum m N) N 18=0 ∧ carry (columnSum m N) 19=0) ∨ (columnSum m N 18=12 ∧ backCarry (columnSum m N) N 18=1 ∧ carry (columnSum m N) 19=1))");
  dsame("return.low19",fieldsOut[7],"[carry (columnSum k K) 19,carry (columnSum j J) 19,carry (columnSum c C) 19,carry (columnSum b B) 19]=[1,1,0,0]");
  dsame("return.back19",fieldsOut[8],"[backCarry (columnSum k K) (N+1) 19,backCarry (columnSum j J) (N+1) 19,backCarry (columnSum c C) (N+1) 19,backCarry (columnSum b B) (N+1) 19]=[0,0,1,1]");
  ck("return.reflected_M19_free",!defNorm(extra.result).includes(defNorm("backCarry (columnSum m N) N 19")));


  findings.push(
    {id:"scope",text:"Only the new ff357 actual24 following-nine attachment is reviewed; the exact25f parent and224 mathematics are reused without replay."},
    {id:"domain",text:"All24 original caller names and complete binder types remain literal."},
    {id:"whole_parent",text:"The complete previous return is preserved by an exact source-result inverse and an independent universal-audit inverse."},
    {id:"witnesses",text:"The same j/k/m/w functions, J/K/N/Q widths, and matchedStop witness are retained; no fresh row or stop is selected."},
    {id:"guards",text:"Original outer r6/currentD5/folded-third guards, inner M/W/F5 guards, and Palindrome(t+7) condition remain unchanged."},
    {id:"branch",text:"The new implication is guarded by the retained F7=17,F9=0,F11=1,F12=4,F13=5,F14=2,F15=10,F16=8 record."},
    {id:"projections",text:"Exact parent conjunction paths supply M16=18,lowM17=1,backM16=1,K17=15 and all eight following K/J/C/B carry fields."},
    {id:"room",text:"Retained17<N plus actual F1=16/F17=10 symmetry excludes N18 internally, yielding18<N without a caller premise."},
    {id:"canonical",text:"The complete canonical-map construction is literal to the reviewed parent after removing only the new F1/room18 insertion."},
    {id:"time",text:"Actual numeric width bounds and SAME current-row canonical agreement supply8≤t internally for the five adjacent canonical joins."},
    {id:"widths",text:"Growing M uses widthN toN+1. All K/J/C/B maps use the SAME widthN+1 with nongrowing carry0."},
    {id:"maps",text:"The two M map applications use17 and18; all four nongrowing maps use18 within the derived width."},
    {id:"full31",text:"Every one of the31 supplier arguments is matched to its exact instantiated type; index arithmetic is normalized explicitly."},
    {id:"current_phase",text:"Both M17=6 and15 phases, with their actual reflected and low carries, remain."},
    {id:"next_phase",text:"Both M18=3 and12 phases, with their actual carries, remain."},
    {id:"all_nines",text:"The result includes K/J/C/B/F18 all9, following low carries1100 and reflected carries0011."},
    {id:"free_M_port",text:"The reflected M19 carry remains unassigned."},
    {id:"audits",text:"The expanded imported universal example is reconstructed byte-for-byte from the parent audit with the new conjunction, module, and endpoint substitutions; all24 arguments are applied."},
    {id:"visibility",text:"Five private transport helpers are literal local copies; the imported224 endpoint is public and exactly qualified."},
    {id:"historical_status",text:"Frozen author metadata retains its original pending labels. Later699/1336 reviews are bound separately; no historical pending source is relabeled retroactively."},
    {id:"transitive_qualification",text:"Earlier e665/fe2e/fefaa/195 and frame qualifications remain unchanged. This delta review adds no whole-ancestry or imported-object admission."},
    {id:"source_only",text:"No Lean/native, source author, old review, DATA producer, census, provider, original intake, or ref action is executed. Supplier225 actual attachments and226 are separate scopes."}
  );
  return{
    schema:"p196-independent-actual-following-nine-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"verification_route",
    passed:checks.length,metrics:{checks:checks.length,findings:findings.length,public_endpoints:1,arity:24,supplier_arity:31,exact_applications:apps.length,argument_types:argumentsChecked.length,projection_records:projections.length,source_corrections:0,audit_corrections:0,native:0},
    findings,source:U.pin(s),audit:U.pin(a),parent_source:U.pin(p),parent_audit:U.pin(pa),supplier_source:U.pin(F.s224),supplier_audit:U.pin(F.a224),
    complete_public_type:cs.type,complete_supplier_type:H.signature(F.s224,"growing_eighteen_fifteen_nine_following").type,
    new_return:extra.result,exact_applications:apps,argument_types:argumentsChecked,projections,room_math:math,
    checks,reuse:I.reuse,dependency_qualification:I.dependency_qualification,exclusions:I.exclusions
  };
}
