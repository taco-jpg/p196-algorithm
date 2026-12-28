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
function reviewOneTwoNineTenFull22(I){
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
  const s=F.source,a=F.audit,name="three_growing_two_small_nine_ten",ns="P196.Direct196Nongrowth.HighSeventeenOneTwoNineTen",sig=H.signature(s,name),b=body(s,name);
  eq("selected.source",U.pin(s).git_blob,"999bce42ea2efb38d15d9365130da67dbcf70d68");eq("selected.audit",U.pin(a).git_blob,"e201647f6e241b722845dcd15f037f7a6628c91b");
  eq("Foundation.identity",U.pin(F.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  eq("imports.Foundation_only",imports(s),["P196.Foundations.LychrelDigitSums"]);eq("audit.import",imports(a),[ns]);
  eq("public.inventory",publics(s),[name]);eq("private.inventory",privates(s),["back_bit","growing_balance","column_constraints","narrow_e_back","narrow_a_match","narrow_two_seven_rows"]);
  for(const n of["back_bit","growing_balance","column_constraints"])eq("literal_primitive."+n,H.block(s,n),H.block(F.primitiveSource,n));
  const peer=JSON.parse(F.primitivePeer);eq("primitive_peer.status",peer.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("primitive_peer.metrics",[peer.review.checks,peer.review.findings],[274,12]);
  for(const k of["bytes","sha256","git_blob"]){eq("primitive_peer.source."+k,peer.selected.source[k],U.pin(F.primitiveSource)[k]);eq("primitive_peer.audit."+k,peer.selected.audit[k],U.pin(F.primitiveAudit)[k]);}
  has("scope.source_open",s,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");has("scope.audit_open",a,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
  for(const t of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])has("source.option."+t,s,t);
  ck("source.no_escape",!/\b(sorry|admit|native_decide|unsafe|implemented_by)\b|^axiom\s/m.test(s));
  const expected=[
    ["f","Nat → Nat"],["a","Nat → Nat"],["e","Nat → Nat"],["d","Nat → Nat"],["N","Nat"],["i","Nat"],
    ["hf","Admissible N f"],["ha","Admissible (N+1) a"],["he","Admissible (N+2) e"],["hi0","0<i"],["hi","i<N"],
    ["hFG","carry f N=1"],["hAG","carry a (N+1)=1"],["hEG","carry e (N+2)=1"],
    ["hFA","nextColumns f N i=a i"],["hAE","nextColumns a (N+1) i=e i"],["hED","nextColumns e (N+2) i=d i"],
    ["hPrev","f (i-1)=2 ∧ a (i-1)=7 ∧ e (i-1)=16"],["hLow","carry f i=0 ∧ carry a i=0 ∧ carry e i=1"],
    ["hBackPrev","backCarry f N (i-1)=0 ∧ backCarry a (N+1) (i-1)=0 ∧ backCarry e (N+2) (i-1)=1"],
    ["hD","d i=7 ∨ d i=8"],["hF","3≤f i ∧ f i≤10"]
  ];
  const rows=[
    "f i=9 ∧ a i=11 ∧ e i=9 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1",
    "f i=9 ∧ a i=12 ∧ e i=10 ∧ carry f (i+1)=0 ∧ backCarry f N i=1 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1",
    "f i=10 ∧ a i=3 ∧ e i=10 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0"
  ];
  const result="e i=d i+2 ∧ carry e (i+1)=1 ∧ backCarry e (N+2) i=1 ∧ (("+rows[0]+") ∨ ("+rows[1]+") ∨ ("+rows[2]+"))";
  typecheck("public22",s,name,expected,result);
  const ex=auditExamples(a);eq("audit.only_one",ex.length,1);const ax=H.signature(ex[0],"",true);
  same("audit.full22_binders",ax.binders,sig.binders);same("audit.complete_result",ax.result,sig.result);
  same("audit.all22_applied",ex[0].slice(ax.header.length),":= by exact "+ns+"."+name+" "+expected.map(x=>x[0]).join(" "));
  has("audit.print",a,"#print axioms "+ns+"."+name);
  const metadata=JSON.parse(F.metadata);eq("metadata.module",metadata.module,ns);eq("metadata.one_endpoint",metadata.endpoints.length,1);
  eq("metadata.exact22",metadata.endpoints[0].arguments,expected.map(x=>x[0]));eq("metadata.arity",metadata.endpoints[0].arity,22);eq("metadata.literal_header",metadata.endpoints[0].header,sig.header);eq("metadata.literal_result",metadata.endpoints[0].return_type,sig.result);
  const scalarSpecs={
    narrow_e_back:{
      vars:["d","e","n","b","bn"],props:[["_hD","d=7 ∨ d=8"],["_hE","7≤e"],["_hN","n≤1"],["_hB","b≤1"],["_hBack","e+bn≤10*b+9"],["_hMap","d+10*(n+1)=e+17+b"]],result:"e=d+2 ∧ n=1 ∧ b=1"
    },
    narrow_a_match:{
      vars:["a","e","n","b","bn"],props:[["_hE","e=9 ∨ e=10"],["_hN","n≤1"],["_hB","b≤1"],["_hBN","bn≤1"],["_hLowLo","10*n≤a"],["_hLowHi","a≤10*n+9"],["_hBackLo","10*b≤a+bn"],["_hBackHi","a+bn≤10*b+9"],["_hMap","e+10*n=a+7+b"]],result:"n=b"
    },
    narrow_two_seven_rows:{
      vars:["f","a","e","fn","fb","fbn","an","ab"],props:[["_hFlo","3≤f"],["_hFhi","f≤10"],["_hFn","fn≤1"],["_hFb","fb≤1"],["_hFbn","fbn≤1"],["_hAn","an≤1"],["_hFLowLo","10*fn≤f"],["_hFLowHi","f≤10*fn+9"],["_hFBackLo","10*fb≤f+fbn"],["_hFBackHi","f+fbn≤10*fb+9"],["_hFMap","a+10*fn=f+2+fb"],["_hAMatched","an=ab"],["_hAMap","e+10*an=a+7+ab"],["_hE","e=9 ∨ e=10"]],
      rows:["f=9 ∧ a=11 ∧ e=9 ∧ fn=0 ∧ fb=0 ∧ an=1 ∧ ab=1","f=9 ∧ a=12 ∧ e=10 ∧ fn=0 ∧ fb=1 ∧ an=1 ∧ ab=1","f=10 ∧ a=3 ∧ e=10 ∧ fn=1 ∧ fb=1 ∧ an=0 ∧ ab=0"]
    }
  };
  scalarSpecs.narrow_two_seven_rows.result=scalarSpecs.narrow_two_seven_rows.rows.map(x=>"("+x+")").join(" ∨ ");
  const scalarSignatures={};
  for(const[n,c]of Object.entries(scalarSpecs)){
    const privateText=H.block(s,n).replace(/^private /,""),e=c.vars.map(x=>[x,"Nat"]).concat(c.props);
    scalarSignatures[n]=typecheck("private."+n,privateText,n,e,c.result).sig;
    ck("private."+n+".all_labelled",c.props.length>0&&c.props.every(x=>x[0].startsWith("_h")),{assumptions:c.props.map(x=>x[0])});
    ck("private."+n+".ordinary_only",!/\b(native_decide|sorry|admit|by_contra)\b/.test(privateText));
  }
  const ebody=body(H.block(s,"narrow_e_back").replace(/^private /,""),"narrow_e_back"),
    abody=body(H.block(s,"narrow_a_match").replace(/^private /,""),"narrow_a_match"),
    rbody=body(H.block(s,"narrow_two_seven_rows").replace(/^private /,""),"narrow_two_seven_rows");
  has("private.E.complete_D_split",ebody,"rcases _hD with hSeven | hEight <;> omega");
  has("private.A.complete_E_split",abody,"rcases _hE with hNine | hTen <;> omega");
  has("private.rows.complete_E_split",rbody,"rcases _hE with hNine | hTen");
  has("private.rows.nine_A_split",rbody,"have hA : a=2 ∨ a=11 := by omega");has("private.rows.ten_A_split",rbody,"have hA : a=3 ∨ a=12 := by omega");
  has("private.rows.nine_cases",rbody,"rcases hA with hTwo | hEleven <;> omega");has("private.rows.ten_cases",rbody,"rcases hA with hThree | hTwelve <;> omega");
  const cols={},growth={};
  for(const[label,q,width,ha,hi]of[["hFCol","f","N","hf","hi"],["hACol","a","(N+1)","ha","(by omega)"],["hECol","e","(N+2)","he","(by omega)"]]){
    apps.push(application("application."+label,b.slice(b.indexOf("have "+label+" :=")),"column_constraints",psig(s,"column_constraints"),[q,width,"i",ha,hi]));
    cols[label]=X.subst(psig(s,"column_constraints").result,{q,L:width});
  }
  for(const[label,q,width,ha,hi,grow,map]of[["hFMap","f","N","hf","hi","hFG","hFA"],["hAMap","a","(N+1)","ha","(by omega)","hAG","hAE"],["hEMap","e","(N+2)","he","(by omega)","hEG","hED"]]){
    apps.push(application("application."+label,b.slice(b.indexOf("have "+label+" :=")),"growing_balance",psig(s,"growing_balance"),[q,width,"i",ha,"hi0",hi,grow]));
    has("rewrite."+label,b,"rw ["+map+"] at "+label);
    growth[label]=X.subst(psig(s,"growing_balance").result,{q,L:width});
  }
  function typed(label){const z=b.indexOf("have "+label+" :");if(z<0)throw Error("No typed "+label);const a=b.indexOf(":",z),end=b.indexOf(":=",a);return b.slice(a+1,end).trim();}
  const normalized=[
    ["hFNormalized","a i+10*carry f (i+1)=f i+2+backCarry f N i"],
    ["hANormalized","e i+10*carry a (i+1)=a i+7+backCarry a (N+1) i"],
    ["hENormalized","d i+10*(carry e (i+1)+1)=e i+17+backCarry e (N+2) i"],
    ["hELower","7≤e i"],["hEValues","e i=9 ∨ e i=10"]
  ];
  normalized.forEach(([label,t])=>same("proof.typed."+label,typed(label),t));
  has("proof.F_simpa_exact",b,"simpa only [hPrev.1,hLow.1,hBackPrev.1,Nat.add_zero] using hFMap");
  has("proof.A_simpa_exact",b,"simpa only [hPrev.2.1,hLow.2.1,hBackPrev.2.1,Nat.add_zero] using hAMap");
  const prev=seq(expected.find(x=>x[0]==="hPrev")[1],3),low=seq(expected.find(x=>x[0]==="hLow")[1],3),back=seq(expected.find(x=>x[0]==="hBackPrev")[1],3);
  ["f (i-1)=2","a (i-1)=7","e (i-1)=16"].forEach((t,j)=>same("previous_projection."+j,prev[j],t));
  ["carry f i=0","carry a i=0","carry e i=1"].forEach((t,j)=>same("low_projection."+j,low[j],t));
  ["backCarry f N (i-1)=0","backCarry a (N+1) (i-1)=0","backCarry e (N+2) (i-1)=1"].forEach((t,j)=>same("back_projection."+j,back[j],t));
  function projectCol(label,path,expected){const r=X.project(cols[label],path);same("column_projection."+label+"."+path.join(""),r,expected);projections.push({label,path,type:r});return r;}
  for(const[label,q,width]of[["hFCol","f","N"],["hACol","a","(N+1)"],["hECol","e","(N+2)"]]){
    projectCol(label,[2,2,1],"carry "+q+" (i+1)≤1");
    projectCol(label,[2,2,2,1],"backCarry "+q+" "+width+" i≤1");
    projectCol(label,[2,2,2,2,1],"backCarry "+q+" "+width+" (i+1)≤1");
    projectCol(label,[2,2,2,2,2,1],"10*carry "+q+" (i+1)≤"+q+" i+carry "+q+" i");
    projectCol(label,[2,2,2,2,2,2,1],q+" i+carry "+q+" i≤10*carry "+q+" (i+1)+9");
    projectCol(label,[2,2,2,2,2,2,2,1],"10*backCarry "+q+" "+width+" i≤"+q+" i+backCarry "+q+" "+width+" (i+1)");
    projectCol(label,[2,2,2,2,2,2,2,2],q+" i+backCarry "+q+" "+width+" (i+1)≤10*backCarry "+q+" "+width+" i+9");
  }
  apps.push(application("application.narrow_e_back",b,"narrow_e_back",scalarSignatures.narrow_e_back,["(d i)","(e i)","(carry e (i+1))","(backCarry e (N+2) i)","(backCarry e (N+2) (i+1))","hD","hELower","hECol.2.2.1","hECol.2.2.2.1","hECol.2.2.2.2.2.2.2.2","hENormalized"]));
  apps.push(application("application.narrow_a_match",b,"narrow_a_match",scalarSignatures.narrow_a_match,["(a i)","(e i)","(carry a (i+1))","(backCarry a (N+1) i)","(backCarry a (N+1) (i+1))","hEValues","hACol.2.2.1","hACol.2.2.2.1","hACol.2.2.2.2.1","(by omega)","(by omega)","hACol.2.2.2.2.2.2.2.1","hACol.2.2.2.2.2.2.2.2","hANormalized"]));
  apps.push(application("application.narrow_two_seven_rows",b,"narrow_two_seven_rows",scalarSignatures.narrow_two_seven_rows,["(f i)","(a i)","(e i)","(carry f (i+1))","(backCarry f N i)","(backCarry f N (i+1))","(carry a (i+1))","(backCarry a (N+1) i)","hF.1","hF.2","hFCol.2.2.1","hFCol.2.2.2.1","hFCol.2.2.2.2.1","hACol.2.2.1","(by omega)","(by omega)","hFCol.2.2.2.2.2.2.2.1","hFCol.2.2.2.2.2.2.2.2","hFNormalized","hAMatched","hANormalized","hEValues"]));
  same("proof.final_tuple",b.slice(b.lastIndexOf("  exact ")).trim(),"exact ⟨hER.1,hER.2.1,hER.2.2,hRows⟩");
  const returned=seq(sig.result,4),eResult=X.subst(scalarSignatures.narrow_e_back.result,{d:"d i",e:"e i",n:"carry e (i+1)",b:"backCarry e (N+2) i",bn:"backCarry e (N+2) (i+1)"}),eParts=seq(eResult,3);
  eParts.forEach((t,j)=>same("final.E_field."+j,returned[j],t));
  const actualRows=X.subst(scalarSignatures.narrow_two_seven_rows.result,{f:"f i",a:"a i",e:"e i",fn:"carry f (i+1)",fb:"backCarry f N i",fbn:"backCarry f N (i+1)",an:"carry a (i+1)",ab:"backCarry a (N+1) i"});
  same("final.whole_rows",returned[3],actualRows);
  const tailBits=["backCarry f N (i+1)","backCarry a (N+1) (i+1)","backCarry e (N+2) (i+1)"];
  tailBits.forEach(t=>ck("return.free_following_reflection."+t,!sig.result.includes(t),{atom:t}));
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


  const E=scalarSpecs.narrow_e_back,A=scalarSpecs.narrow_a_match,R=scalarSpecs.narrow_two_seven_rows;
  prove("private.narrow_e_back",E.props.map(x=>x[1]),E.result);
  prove("private.narrow_a_match",A.props.map(x=>x[1]),A.result,["n","b"]);
  const rbase=R.props.filter(x=>x[0]!=="_hE").map(x=>x[1]);
  const apart=["an≤1","an=ab","e+10*an=a+7+ab"];
  prove("private.rows.E9_A_partition",[...apart,"e=9"],"a=2 ∨ a=11",["an"]);
  prove("private.rows.E10_A_partition",[...apart,"e=10"],"a=3 ∨ a=12",["an"]);
  prove("private.rows.E9_A2_impossible",[...rbase,"e=9","a=2"],"0=1",["fn","fb","an"]);
  prove("private.rows.E9_A11_complete",[...rbase,"e=9","a=11"],R.rows[0],["fn","fb","an"]);
  prove("private.rows.E10_A12_complete",[...rbase,"e=10","a=12"],R.rows[1],["fn","fb","an"]);
  prove("private.rows.E10_A3_complete",[...rbase,"e=10","a=3"],R.rows[2],["fn","fb","an"]);
  prove("main.F_normalization",["A+10*(nf+bfPrev)=F+FPrev+lf+bf","FPrev=2","lf=0","bfPrev=0"],"A+10*nf=F+2+bf");
  prove("main.A_normalization",["E+10*(na+baPrev)=A+APrev+la+ba","APrev=7","la=0","baPrev=0"],"E+10*na=A+7+ba");
  prove("main.E_normalization",["D+10*(ne+bePrev)=E+EPrev+le+be","EPrev=16","le=1","bePrev=1"],"D+10*(ne+1)=E+17+be");
  prove("main.E_lower",["E+10*na=A+7+ba","10*na≤A+la","la=0"],"7≤E");
  prove("main.E_values",["E=D+2","D=7 ∨ D=8"],"E=9 ∨ E=10");
  prove("main.A_low_bounds",["10*na≤A+la","A+la≤10*na+9","la=0"],"10*na≤A ∧ A≤10*na+9");
  prove("main.F_low_bounds",["10*nf≤F+lf","F+lf≤10*nf+9","lf=0"],"10*nf≤F ∧ F≤10*nf+9");
  prove("main.strict_room",["0<i","i<N"],"0<i ∧ i<N+1 ∧ i<N+2");
  prove("rows.D7_correlation",["E=D+2","E=9"],"D=7");
  prove("rows.D8_correlation",["E=D+2","E=10"],"D=8");
  const normalizedTypes=Object.fromEntries(normalized.map(([k])=>[k,typed(k)]));
  findings.push(
    {id:"scope",statement:"Only the new Foundation-only full22 and three new scalar implications are reviewed. Root author/linear programs and prior source suites are not executed."},
    {id:"domain",statement:"Exactly22 explicit arguments: SAME F/A/E/D, widthsN/N+1/N+2,0<i<N, three growth bits, three pointwise maps and explicit previous/current ports."},
    {id:"previous",statement:"Previous coefficients2/7/16, incoming lows0/0/1 and previous reflected0/0/1 are exact public premises. No extra guard, whole prefix, finite table or actual-orbit premise is introduced."},
    {id:"bounds",statement:"Current F interval3..10 and current D7or8 are explicit hypotheses, not inferred from this leaf. Actual consumers must supply them."},
    {id:"primitive",statement:"Three Foundation helper bodies are literal copies of the already reviewed point20 source. Their public Foundation import is exact LychrelDigitSums; no unresolved alias import."},
    {id:"E_lower",statement:"The normalized A→E equation and actual A low bound alone give E≥7; no omitted F or reflected carry bound is needed."},
    {id:"E_back",statement:"narrow_e_back allows its following reflected bn to be any Nat. Its exact stated upper inequality suffices to force next E-low1,current E-reflected1,E=D+2."},
    {id:"A_match",statement:"narrow_a_match preserves all stated low/reflected bounds and proves actual A-next-low equals current A-reflected. No unrelated low/back equality is assumed."},
    {id:"rows_complete",statement:"Both E values are split. E9 yields A2or11; A2 is impossible. E10 yields A3or12. Those complete branches prove exactly all three returned rows with full carry correlations."},
    {id:"D_correlations",statement:"The first returned row has D7; the second and third have D8, from the common E=D+2 equality."},
    {id:"free_tail",statement:"The following reflected F/A/E carries are not assigned by the conclusion. Binary splits in the independent certificate use only explicit scalar≤1 hypotheses."},
    {id:"calls",statement:"All nine full helper applications and21 column-constraint projections are checked; the four by-omega low-bound arguments are independently derived from actual incoming zero carries."},
    {id:"normalization",statement:"F/A simpa-only lists and E linear normalization match the SAME current-index growing equations. All atoms use i and i+1 exactly; no arbitrary numeral-index reduction is hidden."},
    {id:"assembly",statement:"The final hER projections and hRows fill the complete public four-conjunct return without lost rows or changed witnesses."},
    {id:"audit",statement:"The imported example reproduces all22 binders and the full three-row result, and explicitly applies all22 arguments to the qualified theorem."},
    {id:"metadata",statement:"Frozen endpoint metadata matches the exact source header and audit; no author build is replayed."},
    {id:"independent_math",statement:"Universal Nat affine implications and complete source-directed binary/branch partitions are independently checked; no finite-word or graph census is performed."},
    {id:"limits",statement:"PASS_SOURCE_ONLY_UNCOMPILED. This certifies source/API math scope only; native kernel execution, actual24 attachment, actual width and whole196 reachability remain separate."}
  );
  return{schema:"p196-independent-one-two-nine-ten-full22-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,counts:{public_endpoints:1,explicit_arguments:22,new_scalar_contracts:3,complete_calls:apps.length,column_projections:projections.length,universal_implications:mathChecks.length,counterexample_clauses:mathChecks.reduce((n,c)=>n+c.runs.length,0)},selected:{source:U.pin(s),audit:U.pin(a)},checks,applications:apps,column_projections:projections,normalized_types:normalizedTypes,mathematical_certificates:mathChecks,findings,reuse:I.reuse,limits:I.limits,execution:I.execution};
}
