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

function reviewThreeNongrowingHighZeroZeroPoint19(I){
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

  ck("input.schema",I.schema==="p196-independent-three-NG-high-zero-zero-point19-input-v1");
  for(const[role,v]of Object.entries(I.files)){F[role]=v.raw;for(const k of["bytes","sha256","git_blob"])eq("file."+role+"."+k,U.pin(v.raw)[k],v[k]);}
  const name="three_nongrowing_high_zero_zero_bound",module="P196.Direct196Nongrowth.ThreeNongrowingHighZeroZeroBound",src=F.source,audit=F.audit;
  const expected=[...["k","j","c","b"].map(n=>[n,"Nat → Nat"]),["L","Nat"],["i","Nat"],
    ["hk","Admissible L k"],["hj","Admissible L j"],["hc","Admissible L c"],["hi","i<L"],
    ["hKNG","carry k L=0"],["hJNG","carry j L=0"],["hCNG","carry c L=0"],
    ["hKJ","nextColumns k L i=j i"],["hJC","nextColumns j L i=c i"],["hCB","nextColumns c L i=b i"],
    ["hKBound","k i≤10"],["hLow","carry k i=0 ∧ carry j i=0 ∧ carry c i=1"],["hBack","backCarry k L i=1 ∧ backCarry j L i=0 ∧ backCarry c L i=0"]];
  const result="k i=10 ∧ j i≤1 ∧ c i≤3 ∧ b i≤8";
  const checked=typecheck("public",src,name,expected,result),sig=checked.sig,bs=checked.binders,meta=JSON.parse(F.metadata);
  eq("public.one",publics(src),[name]);eq("source.import",imports(src),["P196.Foundations.LychrelDigitSums"]);
  eq("metadata.module",meta.module,module);eq("metadata.count",meta.endpoints.length,1);eq("metadata.names",meta.endpoints[0].arguments,bs.map(b=>b.name));eq("metadata.arity",meta.endpoints[0].arity,19);
  eq("metadata.literal_header",meta.endpoints[0].header,sig.header);eq("metadata.literal_result",meta.endpoints[0].return_type,sig.result);
  for(const[role,raw]of[["source",src],["audit",audit]])for(const k of["bytes","sha256","git_blob"])eq("metadata."+role+"."+k,meta[role][k],U.pin(raw)[k]);
  const examples=auditExamples(audit);eq("audit.count",examples.length,1);
  const asig=H.signature(examples[0],"",true);eq("audit.all_arguments",H.binders(asig.header,"example"),bs);same("audit.full_return",asig.result,sig.result);
  same("audit.full_application",examples[0].slice(asig.header.length),":= by exact "+module+"."+name+" "+bs.map(b=>b.name).join(" "));
  eq("audit.import",imports(audit),[module]);eq("audit.print",(audit.match(/^#print axioms .*$/gm)||[]),["#print axioms "+module+"."+name]);
  for(const[role,text]of[["source",src],["audit",audit]]){has(role+".namespace_open",text,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");has(role+".autoimplicit",text,"set_option autoImplicit false");ck(role+".no_bypass",!/\b(sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(text));}
  const primitive=["back_bit","nongrowing_balance","column_constraints"],scalarNames=["narrow_low_zero","narrow_middle_four","narrow_high_ten","narrow_middle_three","narrow_last_eight"];
  eq("helpers.exact_inventory",privates(src),[...primitive,...scalarNames]);
  for(const n of primitive)eq("helper.literal_"+n,H.block(src,n),H.block(F.donor,n));
  const constraints=psig(src,"column_constraints"),balance=psig(src,"nongrowing_balance"),fields=seq(constraints.result,9);
  const expectedFields=["q i≤18","carry q i≤1","carry q (i+1)≤1","backCarry q L i≤1","backCarry q L (i+1)≤1","10*carry q (i+1)≤q i+carry q i","q i+carry q i≤10*carry q (i+1)+9","10*backCarry q L i≤q i+backCarry q L (i+1)","q i+backCarry q L (i+1)≤10*backCarry q L i+9"];
  fields.forEach((x,i)=>same("primitive.constraints_"+i,x,expectedFields[i]));
  same("primitive.balance",balance.result,"nextColumns q L i+10*(carry q (i+1)+backCarry q L i)=2*q i+carry q i+backCarry q L (i+1)");
  const pbody=body(src,name),applications=[],projections=[],scalarContracts=[];
  for(const[row,adm,clock,map]of[["k","hk","hKNG","hKJ"],["j","hj","hJNG","hJC"],["c","hc","hCNG","hCB"]]){
    const sub=pbody.slice(pbody.indexOf("column_constraints "+row));
    applications.push(application("point.constraints_"+row,sub,"column_constraints",constraints,[row,"L","i",adm,"hi"]));
    const bal=pbody.slice(pbody.indexOf("nongrowing_balance "+row));
    applications.push(application("point.balance_"+row,bal,"nongrowing_balance",balance,[row,"L","i",adm,"hi",clock]));
    has("point.map_rewrite_"+row,pbody,"rw ["+map+"] at h"+row.toUpperCase()+"Map");
  }
  const expectedScalars={
    narrow_low_zero:{vars:["x","n"],hypotheses:["x≤9","10*n≤x"],result:"n=0"},
    narrow_middle_four:{vars:["j","c","b"],hypotheses:["c≤9","c=2*j+b"],result:"j≤4"},
    narrow_high_ten:{vars:["k","j","n","b"],hypotheses:["k≤10","j≤4","b≤1","10*n≤k","k≤10*n+9","10≤k+b","j+10*(n+1)=2*k+b"],result:"k=10 ∧ n=1 ∧ j≤1"},
    narrow_middle_three:{vars:["j","c","b"],hypotheses:["j≤1","b≤1","c=2*j+b"],result:"c≤3"},
    narrow_last_eight:{vars:["c","b","n","cb"],hypotheses:["c≤3","cb≤1","10*n≤c+1","b+10*n=2*c+1+cb"],result:"b≤8"}
  };
  const scalarSigs={};
  for(const n of scalarNames){
    const s=psig(src,n),sbs=H.binders(s.header,n),spec=expectedScalars[n];scalarSigs[n]=s;
    eq("scalar."+n+".nat_names",sbs.filter(b=>b.type==="Nat").map(b=>b.name),spec.vars);
    const hyps=sbs.filter(b=>b.type!=="Nat");eq("scalar."+n+".hypothesis_count",hyps.length,spec.hypotheses.length);
    hyps.forEach((b,i)=>same("scalar."+n+".hypothesis_"+i,b.type,spec.hypotheses[i]));
    same("scalar."+n+".result",s.result,spec.result);
    same("scalar."+n+".proof",H.block(src,n).replace(/^private /,"").slice(s.header.length),":= by omega");
    scalarContracts.push({name:n,binders:sbs,result:s.result});
  }
  applications.push(application("point.narrow_low_call",pbody,"narrow_low_zero",scalarSigs.narrow_low_zero,["(j i)","(carry j (i+1))","hJUpper","(by simpa only [hLJ,Nat.add_zero] using hJI.2.2.2.2.2.1)"]));
  applications.push(application("point.narrow_four_call",pbody,"narrow_middle_four",scalarSigs.narrow_middle_four,["(j i)","(c i)","(backCarry j L (i+1))","hCUpper","hJMapSmall"]));
  applications.push(application("point.narrow_ten_call",pbody,"narrow_high_ten",scalarSigs.narrow_high_ten,["(k i)","(j i)","(carry k (i+1))","(backCarry k L (i+1))","hKBound","hJFour","hKI.2.2.2.2.1","(by simpa only [hLK,Nat.add_zero] using hKI.2.2.2.2.2.1)","(by simpa only [hLK,Nat.add_zero] using hKI.2.2.2.2.2.2.1)","(by simpa only [hBK,Nat.mul_one] using hKI.2.2.2.2.2.2.2.1)","hKMapSmall"]));
  applications.push(application("point.narrow_three_call",pbody,"narrow_middle_three",scalarSigs.narrow_middle_three,["(j i)","(c i)","(backCarry j L (i+1))","hKTen.2.2","hJI.2.2.2.2.1","hJMapSmall"]));
  applications.push(application("point.narrow_eight_call",pbody,"narrow_last_eight",scalarSigs.narrow_last_eight,["(c i)","(b i)","(carry c (i+1))","(backCarry c L (i+1))","hCThree","hCI.2.2.2.2.1","(by simpa only [hLC] using hCI.2.2.2.2.2.1)","hCMapSmall"]));
  const fieldPaths=[[2,2,2,2,1],[2,2,2,2,2,1],[2,2,2,2,2,2,1],[2,2,2,2,2,2,2,1]];
  fieldPaths.forEach((p,i)=>{same("projection.constraints_"+p.join("."),X.project(constraints.result,p),fields[4+i]);projections.push({source:"column_constraints",path:p,type:X.project(constraints.result,p)});});
  same("projection.high_ten_value",X.project(scalarSigs.narrow_high_ten.result,[1]),"k=10");
  same("projection.high_ten_j_bound",X.project(scalarSigs.narrow_high_ten.result,[2,2]),"j≤1");
  const mapSmallK=/have hKMapSmall\s*:\s*([\s\S]*?)\s*:= by/.exec(pbody)[1],
    mapSmallJ=/have hJMapSmall\s*:\s*([\s\S]*?)\s*:= by/.exec(pbody)[1],
    mapSmallC=/have hCMapSmall\s*:\s*([\s\S]*?)\s*:= by/.exec(pbody)[1];
  same("point.K_simplified_type",mapSmallK,"j i+10*(carry k (i+1)+1)=2*k i+backCarry k L (i+1)");
  same("point.J_simplified_type",mapSmallJ,"c i=2*j i+backCarry j L (i+1)");
  same("point.C_simplified_type",mapSmallC,"b i+10*carry c (i+1)=2*c i+1+backCarry c L (i+1)");
  has("point.J_exact_simp",pbody,"simpa only [hLJ,hBJ,hJLowNext,Nat.add_zero,Nat.mul_zero,Nat.zero_add] using hJMap");
  has("point.K_exact_simp",pbody,"simpa only [hBK,hLK,Nat.add_zero] using hKMap");
  has("point.C_exact_simp",pbody,"simpa only [hBC,hLC,Nat.add_zero] using hCMap");
  has("point.complete_assembly",pbody,"exact ⟨hKTen.1,hKTen.2.2,hCThree,hBEight⟩");
  same("Foundation.no_overflow_API",H.signature(F.foundation,"next_column_no_overflow").result,
    "nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) = 2 * q i + carry q i + carry q (L - 1 - i)");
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

  
  const pointAtoms=[];
  for(const q of["k","j","c","b"])for(const[term,tag]of[[q+" i",q.toUpperCase()],["carry "+q+" i","L"+q.toUpperCase()],["carry "+q+" (i+1)","LN"+q.toUpperCase()],["backCarry "+q+" L i","B"+q.toUpperCase()],["backCarry "+q+" L (i+1)","BN"+q.toUpperCase()]])pointAtoms.push({term,tag});
  function abstractPoint(raw){let s=raw.replace(/\s+/g,"");for(const a of pointAtoms.slice().sort((x,y)=>y.term.replace(/\s+/g,"").length-x.term.replace(/\s+/g,"").length))s=s.split(a.term.replace(/\s+/g,"")).join(a.tag);return s;}
  const implicationsChecked=[];
  function proveImplication(id,hypotheses,goal){
    const all=[...hypotheses,goal].map(abstractPoint),vars=[...new Set(all.flatMap(s=>s.match(/[A-Za-z_][A-Za-z0-9_]*/g)||[]))].sort();
    let clauses=[[]];for(const h of hypotheses)clauses=dnfJoin(clauses,asDNF(formula(abstractPoint(h),vars),true));clauses=dnfJoin(clauses,asDNF(formula(abstractPoint(goal),vars),false));
    const naturals=vars.map((_,i)=>{const a=constantPoly(vars,0);a[i]=1n;return a;}),runs=[];
    for(let ci=0;ci<clauses.length;ci++){
      const raw=[...naturals,...clauses[ci]],proof=proveInfeasible(raw,vars);
      ck("math."+id+"."+ci,proof.proved,{counterexample_clause:ci,contradiction:proof.contradiction,steps:proof.steps.length});
      runs.push({counterexample_clause:ci,initial:canonicalPolys(raw).map(p=>showPoly(p,vars)),...proof});
    }
    implicationsChecked.push({id,hypotheses,goal,variables:vars,runs});
  }
  for(const n of scalarNames){const c=scalarContracts.find(x=>x.name===n);proveImplication(n,c.binders.filter(b=>b.type!=="Nat").map(b=>b.type),c.result);}
  const specializedConstraints=Object.fromEntries(["k","j","c"].map(q=>[q,fields.map(f=>X.subst(f,{q}))]));
  const specializedBalances=[
    "j i+10*(carry k (i+1)+backCarry k L i)=2*k i+carry k i+backCarry k L (i+1)",
    "c i+10*(carry j (i+1)+backCarry j L i)=2*j i+carry j i+backCarry j L (i+1)",
    "b i+10*(carry c (i+1)+backCarry c L i)=2*c i+carry c i+backCarry c L (i+1)"
  ];
  ["k","j","c"].forEach((q,i)=>{
    const raw=X.subst(balance.result,{q}).replace("nextColumns "+q+" L i",["j i","c i","b i"][i]);
    same("math.bound_balance_"+q,raw,specializedBalances[i]);
  });
  proveImplication("Jupper_reflected_zero",[specializedConstraints.j[8],"backCarry j L i=0"],"j i≤9");
  proveImplication("Cupper_reflected_zero",[specializedConstraints.c[8],"backCarry c L i=0"],"c i≤9");
  proveImplication("J_lower_for_low_zero",[specializedConstraints.j[5],"carry j i=0"],"10*carry j (i+1)≤j i");
  proveImplication("J_simplified_balance",[specializedBalances[1],"carry j i=0","backCarry j L i=0","carry j (i+1)=0"],mapSmallJ);
  proveImplication("K_simplified_balance",[specializedBalances[0],"carry k i=0","backCarry k L i=1"],mapSmallK);
  proveImplication("K_low_bound",[specializedConstraints.k[5],"carry k i=0"],"10*carry k (i+1)≤k i");
  proveImplication("K_high_bound",[specializedConstraints.k[6],"carry k i=0"],"k i≤10*carry k (i+1)+9");
  proveImplication("K_reflected_lower",[specializedConstraints.k[7],"backCarry k L i=1"],"10≤k i+backCarry k L (i+1)");
  proveImplication("C_simplified_balance",[specializedBalances[2],"carry c i=1","backCarry c L i=0"],mapSmallC);
  proveImplication("C_lower_substitution",[specializedConstraints.c[5],"carry c i=1"],"10*carry c (i+1)≤c i+1");
  const witness={K:10,J:1,C:3,B:8,LK:0,LJ:0,LC:1,LNK:1,LNJ:0,LNC:0,BK:1,BJ:0,BC:0,BNK:1,BNJ:1,BNC:1};
  function evalP(p,vars,model){return p.slice(0,-1).reduce((s,c,i)=>s+c*BigInt(model[vars[i]]||0),p[p.length-1]);}
  function evaluate(p,vars,model){if(p.op==="∧")return evaluate(p.left,vars,model)&&evaluate(p.right,vars,model);if(p.op==="∨")return evaluate(p.left,vars,model)||evaluate(p.right,vars,model);const a=evalP(p.left,vars,model),b=evalP(p.right,vars,model);return p.op==="="?a===b:p.op==="≤"?a<=b:a<b;}
  const localRelations=[...specializedConstraints.k,...specializedConstraints.j,...specializedConstraints.c,...specializedBalances,"k i≤10",expected[17][1],expected[18][1]];
  const witnessVars=Object.keys(witness);
  localRelations.forEach((h,i)=>ck("local_balance_sharpness."+i,evaluate(formula(abstractPoint(h),witnessVars),witnessVars,witness),{relation:h}));
  const witnessQualification="One local arithmetic assignment attains all four bounds. It is not a finite symmetric word or actual196 history, and is not used as a proof premise.";

  const texts=[
    "The sole public endpoint retains exactly19 explicit arguments, complete Foundation-only imports and a fully applied imported audit.",
    "Three primitive helper bodies are literal copies of the supplied f4dc source. Their native custody is outside this review; no provider proof or original is replayed.",
    "All five new private scalar implications are independently proved over arbitrary natural numbers by complete integer-linear counterexample infeasibility.",
    "The actual reflected-zero J and C column constraints imply J<=9 and C<=9. No high-prefix or future-guard assumption is introduced.",
    "The exact J low quotient inequality gives next lowJ0; its actual NG balance becomes C=2J+backJnext and hence J<=4.",
    "The K bound10, incoming low0/reflected1, actual quotient intervals and NG equation force K10, next lowK1 and J<=1.",
    "The exact J balance and binary reflected carry then force C<=3; the C balance with incoming low1/reflected0 gives B<=8.",
    "Every scalar call, conjunction projection and simpa normalization is checked against its complete source signature. All relevant current/next indices are the same symbolic i and i+1.",
    "The final tuple uses KTen.1, KTen.2.2, CThree and BEight in exactly the public order, retaining all input functions and carry premises.",
    "The final function b requires no admissibility premise: its coefficient is bounded through the supplied actual C-to-B nextColumns equality.",
    "A separate sharp local balance assignment attains K10/J1/C3/B8; it is not claimed as an admissible word or actual history.",
    "No author builder/checker, eight-row DATA,18992-row DATA, old review suite, graph or candidate search is executed.",
    "The checker and complete input are saved before execution; the external receipt records two whole identical deterministic reports.",
    "This is source/API/math review only. Lean compilation, official replay, complete imported-audit execution and native admission remain separate."
  ];
  texts.forEach((text,i)=>findings.push({id:"finding."+String(i+1).padStart(2,"0"),status:"PASS",text}));
  return{schema:"p196-independent-point19-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,
    counts:{public_endpoints:1,explicit_arguments:19,new_scalar_lemmas:5,universal_implications:implicationsChecked.length,counterexample_clauses:implicationsChecked.reduce((s,x)=>s+x.runs.length,0)},
    selected:{source:U.pin(src),audit:U.pin(audit)},inputs:Object.fromEntries(Object.entries(F).map(([k,v])=>[k,U.pin(v)])),
    complete_endpoint:{name,binders:bs,result:sig.result,imported_example:examples[0]},complete_applications:applications,scalar_contracts:scalarContracts,projection_types:projections,
    universal_implications:implicationsChecked,local_balance_sharpness:{assignment:witness,qualification:witnessQualification},
    prior_scope:I.prior_scopes,source_corrections:0,reviewer_history:[...I.reviewer_history,{"kind":"REVIEWER_ONLY_DIAGNOSTIC_ARGUMENT","failure":{"bytes":1255,"sha256":"7b994568046901c0d7bef870834978c61b021be60f03dc838ca34f1d56954387","git_blob":"78375d92c9b20118607c86c5b985e36ecd2c5da2","created":true,"whole_readback":true},"old_checker":{"bytes":33851,"sha256":"8180bd5b0e520ba69ec2f90e3c2260241755d3cd5e2306411cf113d90b76941d","git_blob":"99049acd72888956acb966b4ac1f9e4ee3835534","created":true,"whole_readback":true},"correction":"Supply the already computed variable ordering to the local sharpness evaluator. All universal implication checks had completed; source, audit, proof premises and scalar verification are unchanged."}],checks,findings,
    performed:{Lean:false,host:false,native:false,author_builder:false,author_checker:false,old_review:false,DATA_producer:false,ref_mutation:false}};
}
