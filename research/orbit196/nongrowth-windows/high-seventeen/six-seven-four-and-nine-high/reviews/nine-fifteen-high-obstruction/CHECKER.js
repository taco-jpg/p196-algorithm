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
function reviewFifteenNine38(I){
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




  const apps=[],projections=[],mathChecks=[];
  function pSig(src,n){let z=H.block(src,n).replace(/^private /,"");if(!z.includes(":= by"))z=z.replace(":=",":= by\n  exact ");return H.signature(z,n);}
  function declarationHave(n){const at=b.indexOf("have "+n+" :");if(at<0)throw Error("Missing fact "+n);const colon=b.indexOf(":",at),end=b.indexOf(":=",colon);return b.slice(colon+1,end).trim();}
  for(const[k,v]of Object.entries(I.files)){eq("input."+k+".identity",U.pin(v.raw),v.pin);F[k]=v.raw;}
  const s=F.source,a=F.audit,name="fifteen_nine_forces_preceding_three",mod="P196.Direct196Nongrowth.HighSeventeenNineFifteenNineObstruction",b=body(s,name);
  eq("source.selected",U.pin(s).git_blob,"69eadead1e398ed0a18b8dd478b3c44f35cb2a02");
  eq("audit.selected",U.pin(a).git_blob,"25342cd17a1553d2f702e8cc92d6e120adb3cb22");
  eq("Foundation.selected",U.pin(F.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  eq("source.imports",imports(s),["P196.Foundations.LychrelDigitSums"]);eq("audit.import",imports(a),[mod]);
  eq("source.publics",publics(s),[name]);const helpers=["back_bit","growing_balance","nongrowing_balance","column_constraints"];
  eq("source.private_helpers",privates(s),helpers);
  for(const n of helpers)eq("helpers.literal."+n,H.block(s,n),H.block(F.reviewedHelpers,n));
  eq("helpers.reused_source",U.pin(F.reviewedHelpers).git_blob,"c9de104c76b5b0e798628fd8b1e8f73e79bdfdc0");
  eq("helpers.reused_peer",JSON.parse(F.helpersIndependentReproduction).metrics.checks,1518);
  eq("helpers.not_replayed",I.reuse.helpers.replayed,false);
  has("source.namespace",s,"namespace "+mod);has("source.open",s,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
  has("source.autoImplicit",s,"set_option autoImplicit false");has("source.async",s,"set_option Elab.async false");
  ck("source.no_bypass",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(s.replace(/--.*$/gm,"").replace(/\/-[\s\S]*?-\//g,"")));
  const expected=[
    ...["f","a","e","d","u","r","q","s"].map(n=>[n,"Nat → Nat"]),["L","Nat"],["i","Nat"],
    ["hf","Admissible L f"],["ha","Admissible (L+1) a"],["he","Admissible (L+2) e"],
    ["hd","Admissible (L+3) d"],["hu","Admissible (L+3) u"],["hr","Admissible (L+3) r"],["hq","Admissible (L+3) q"],
    ["hi2","2≤i"],["hi","i<L"],
    ["hFG","carry f L=1"],["hAG","carry a (L+1)=1"],["hEG","carry e (L+2)=1"],
    ["hDNg","carry d (L+3)=0"],["hUNg","carry u (L+3)=0"],["hRNg","carry r (L+3)=0"],["hQG","carry q (L+3)=1"],
    ["hFA","nextColumns f L i=a i"],["hAE","nextColumns a (L+1) i=e i"],["hED","nextColumns e (L+2) i=d i"],
    ["hDU","nextColumns d (L+3) i=u i"],["hUR","nextColumns u (L+3) i=r i"],
    ["hDUP","nextColumns d (L+3) (i-1)=u (i-1)"],["hURP","nextColumns u (L+3) (i-1)=r (i-1)"],
    ["hRQP","nextColumns r (L+3) (i-1)=q (i-1)"],["hQSP","nextColumns q (L+3) (i-1)=s (i-1)"],
    ["hPrevious","f (i-1)=15 ∧ a (i-1)=8 ∧ e (i-1)=15 ∧ d (i-1)=8 ∧ q (i-2)=1"],
    ["hPreviousLow","carry d (i-1)=0 ∧ carry u (i-1)=1 ∧ carry r (i-1)=1"],["hFNine","f i=9"]
  ];
  const result="s (i-1)=3 ∧ a i=5+backCarry f L i ∧ e i=13+backCarry f L i ∧ d i=10+backCarry f L i ∧ u i≤3 ∧ r i≤8 ∧ backCarry d (L+3) i=1 ∧ backCarry u (L+3) i=0 ∧ backCarry r (L+3) i=0 ∧ u (i-1)=17 ∧ r (i-1)=15 ∧ q (i-1)=11";
  const {sig,binders}=typecheck("public38",s,name,expected,result);
  const ae=auditExamples(a);eq("audit.example_count",ae.length,1);
  const ax=H.signature(ae[0],"",true),univ=X.split(X.strip(ax.result).slice(2),",");
  ck("audit.universal_shape",X.strip(ax.result).startsWith("∀ "));
  const fake="theorem imported "+univ[0]+" : "+univ[1]+" := by\n  exact";
  eq("audit.full_binders",H.binders(fake,"imported"),binders);same("audit.full_result",univ[1],sig.result);
  ck("audit.full_function_application",ae[0].trim().endsWith("exact "+mod+"."+name));
  has("audit.axiom_print",a,"#print axioms "+mod+"."+name);
  const columnType="q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧ backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧ 10*carry q (i+1)≤q i+carry q i ∧ q i+carry q i≤10*carry q (i+1)+9 ∧ 10*backCarry q L i≤q i+backCarry q L (i+1) ∧ q i+backCarry q L (i+1)≤10*backCarry q L i+9";
  same("columns.complete_contract",pSig(s,"column_constraints").result,columnType);

  const calls=[
    ["hFP","column_constraints",["f","L","(i-1)","hf","(by omega)"],"rw [hPredSucc] at hFP"],
    ["hF","column_constraints",["f","L","i","hf","hi"]],
    ["hAP","column_constraints",["a","(L+1)","(i-1)","ha","(by omega)"],"rw [hPredSucc] at hAP"],
    ["hA","column_constraints",["a","(L+1)","i","ha","(by omega)"]],
    ["hEP","column_constraints",["e","(L+2)","(i-1)","he","(by omega)"],"rw [hPredSucc] at hEP"],
    ["hE","column_constraints",["e","(L+2)","i","he","(by omega)"]],
    ["hDP","column_constraints",["d","(L+3)","(i-1)","hd","(by omega)"],"rw [hPredSucc] at hDP"],
    ["hD","column_constraints",["d","(L+3)","i","hd","(by omega)"]],
    ["hU","column_constraints",["u","(L+3)","i","hu","(by omega)"]],
    ["hR","column_constraints",["r","(L+3)","i","hr","(by omega)"]],
    ["hUP","column_constraints",["u","(L+3)","(i-1)","hu","(by omega)"],"rw [hPredSucc] at hUP"],
    ["hRP","column_constraints",["r","(L+3)","(i-1)","hr","(by omega)"],"rw [hPredSucc] at hRP"],
    ["hQPP","column_constraints",["q","(L+3)","(i-2)","hq","(by omega)"],"rw [hPredTwoSucc] at hQPP"],
    ["hQP","column_constraints",["q","(L+3)","(i-1)","hq","(by omega)"],"rw [hPredSucc] at hQP"],
    ["hFEq","growing_balance",["f","L","i","hf","(by omega)","hi","hFG"],"rw [hFA] at hFEq"],
    ["hAEq","growing_balance",["a","(L+1)","i","ha","(by omega)","(by omega)","hAG"],"rw [hAE] at hAEq"],
    ["hEEq","growing_balance",["e","(L+2)","i","he","(by omega)","(by omega)","hEG"],"rw [hED] at hEEq"],
    ["hDEq","nongrowing_balance",["d","(L+3)","i","hd","(by omega)","hDNg"],"rw [hDU] at hDEq"],
    ["hUEq","nongrowing_balance",["u","(L+3)","i","hu","(by omega)","hUNg"],"rw [hUR] at hUEq"],
    ["hDPEq","nongrowing_balance",["d","(L+3)","(i-1)","hd","(by omega)","hDNg"],"rw [hPredSucc,hDUP] at hDPEq"],
    ["hUPEq","nongrowing_balance",["u","(L+3)","(i-1)","hu","(by omega)","hUNg"],"rw [hPredSucc,hURP] at hUPEq"],
    ["hRPEq","nongrowing_balance",["r","(L+3)","(i-1)","hr","(by omega)","hRNg"],"rw [hPredSucc,hRQP] at hRPEq"],
    ["hQPEq","growing_balance",["q","(L+3)","(i-1)","hq","(by omega)","(by omega)","hQG"],"rw [hPredSucc,hPredPred,hQSP] at hQPEq"]
  ];
  for(const[label,helper,as,rw]of calls){
    const st=b.indexOf("have "+label+" :="),en=b.indexOf("\n  have ",st+1);ck("call.exists."+label,st>=0);
    apps.push(application("call."+label,b.slice(st,en<0?b.length:en),helper,pSig(s,helper),as));
    if(rw)has("call.rewrite."+label,b,rw);
  }
  const facts={
    hPredSucc:"i-1+1=i",hPredPred:"i-1-1=i-2",hPredTwoSucc:"i-2+1=i-1",
    hFPorts:"carry f i=1 ∧ backCarry f L (i-1)=1 ∧ carry f (i+1)=1",
    hAAffine:"a i=5+backCarry f L i",hARange:"5≤a i ∧ a i≤6",
    hAPorts:"carry a i=0 ∧ backCarry a (L+1) (i-1)=0 ∧ carry a (i+1)=0 ∧ backCarry a (L+1) i=0",
    hEAffine:"e i=13+backCarry f L i",hERange:"13≤e i ∧ e i≤14",
    hEPorts:"carry e i=1 ∧ backCarry e (L+2) (i-1)=1 ∧ carry e (i+1)=1 ∧ backCarry e (L+2) i=1",
    hDAffine:"d i=10+backCarry f L i",hDRange:"10≤d i ∧ d i≤11",
    hDPorts:"carry d i=0 ∧ backCarry d (L+3) (i-1)=0 ∧ carry d (i+1)=1 ∧ backCarry d (L+3) i=1",
    hUUpper:"u i≤3",hUPorts:"carry u (i+1)=0 ∧ backCarry u (L+3) i=0",
    hRUpper:"r i≤8",hRB0:"backCarry r (L+3) i=0",
    hUP17:"u (i-1)=17",hUPPorts:"carry u i=1 ∧ backCarry u (L+3) (i-1)=1",
    hRP15:"r (i-1)=15",hRPPorts:"carry r i=1 ∧ backCarry r (L+3) (i-1)=1",hQP11:"q (i-1)=11",
    hQPorts:"carry q (i-1)=0 ∧ backCarry q (L+3) (i-2)=0 ∧ carry q i=1 ∧ backCarry q (L+3) (i-1)=1",
    hS3:"s (i-1)=3"
  };
  for(const[n,t]of Object.entries(facts)){same("fact."+n,declarationHave(n),t);projections.push({fact:n,type:t});}
  has("prior.values",b,"obtain ⟨hFP15,hAP8,hEP15,hDP8,hQPP1⟩ := hPrevious");
  has("prior.low_values",b,"obtain ⟨hDPL0,hUPL1,hRPL1⟩ := hPreviousLow");
  const returned=["hS3","hAAffine","hEAffine","hDAffine","hUUpper","hRUpper","hDB1","hUB0","hRB0","hUP17","hRP15","hQP11"];
  same("return.explicit_assembly",b.slice(b.lastIndexOf("  exact ⟨")).trim(),"exact ⟨"+returned.join(",")+"⟩");
  seq(sig.result,12).forEach((t,j)=>projections.push({field:j+1,proof:returned[j],type:t}));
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



  function low(v,l,n){return["10*"+n+"≤"+v+"+"+l,v+"+"+l+"≤10*"+n+"+9"];}
  function back(v,b,bn){return["10*"+b+"≤"+v+"+"+bn,v+"+"+bn+"≤10*"+b+"+9"];}
  const derived={};
  function goal(id,p,t,bits=[]){derived[id]=prove(id,p,t,bits);return derived[id];}
  goal("room.current",["i=j+2","i<L"],"0<i ∧ j<L ∧ j+1<L ∧ 0<j+1 ∧ i<L+1 ∧ i<L+2 ∧ i<L+3");
  goal("room.previous",["i=j+2","i<L"],"j+1<L+1 ∧ j+1<L+2 ∧ j+1<L+3 ∧ j<L+3");
  const fl=goal("F.previous_low",["fp=15","fpl≤1",...low("fp","fpl","fl")],"fl=1");
  const fpb=goal("F.previous_back",["fp=15","fb≤1",...back("fp","fpb","fb")],"fpb=1");
  const fln=goal("F.current_nextlow",["f=9",fl,...low("f","fl","fln")],"fln=1");
  const aa=goal("A.affine",["f=9","fp=15",fl,fpb,fln,"a+10*(fln+fpb)=f+fp+fl+fb"],"a=5+fb");
  const ar=goal("A.range",[aa,"fb≤1"],"5≤a ∧ a≤6");
  const al=goal("A.previous_low",["ap=8","apl≤1",...low("ap","apl","al")],"al=0");
  const apb=goal("A.previous_back",["ap=8","ab≤1",...back("ap","apb","ab")],"apb=0");
  const aln=goal("A.current_nextlow",[ar,al,...low("a","al","aln")],"aln=0");
  const ab=goal("A.current_back",[ar,"abn≤1",...back("a","ab","abn")],"ab=0");
  const ee=goal("E.affine",[aa,"ap=8",al,apb,aln,ab,"e+10*(aln+apb)=a+ap+al+ab"],"e=13+fb");
  const er=goal("E.range",[ee,"fb≤1"],"13≤e ∧ e≤14");
  const el=goal("E.previous_low",["ep=15","epl≤1",...low("ep","epl","el")],"el=1");
  const epb=goal("E.previous_back",["ep=15","eb≤1",...back("ep","epb","eb")],"epb=1");
  const eln=goal("E.current_nextlow",[er,el,...low("e","el","eln")],"eln=1");
  const eb=goal("E.current_back",[er,"ebn≤1",...back("e","eb","ebn")],"eb=1");
  const dd=goal("D.affine",[ee,"ep=15",el,epb,eln,eb,"d+10*(eln+epb)=e+ep+el+eb"],"d=10+fb");
  const dr=goal("D.range",[dd,"fb≤1"],"10≤d ∧ d≤11");
  const dl=goal("D.previous_low",["dp=8","dpl≤1",...low("dp","dpl","dl")],"dl=0");
  const dpb=goal("D.previous_back",["dp=8","db≤1",...back("dp","dpb","db")],"dpb=0");
  const dln=goal("D.current_nextlow",[dr,dl,...low("d","dl","dln")],"dln=1");
  const db=goal("D.current_back",[dr,"dbn≤1",...back("d","db","dbn")],"db=1");
  const uu=goal("U.upper",[dr,dl,dln,db,"dbn≤1","u+10*(dln+db)=2*d+dl+dbn"],"u≤3");
  const uln=goal("U.current_nextlow",[uu,"ul≤1",...low("u","ul","uln")],"uln=0");
  const ub=goal("U.current_back",[uu,"ubn≤1",...back("u","ub","ubn")],"ub=0");
  const rr=goal("R.upper",[uu,uln,ub,"ul≤1","ubn≤1","r+10*(uln+ub)=2*u+ul+ubn"],"r≤8");
  const rb=goal("R.current_back",[rr,"rbn≤1",...back("r","rb","rbn")],"rb=0");
  const up=goal("U.previous_value",["dp=8","dpl=0",dl,dpb,db,"up+10*(dl+dpb)=2*dp+dpl+db"],"up=17");
  const ul=goal("U.previous_nextlow",[up,"upl=1",...low("up","upl","ul")],"ul=1");
  const upb=goal("U.previous_back",[up,ub,...back("up","upb","ub")],"upb=1");
  const rp=goal("R.previous_value",[up,"upl=1",ul,upb,ub,"rp+10*(ul+upb)=2*up+upl+ub"],"rp=15");
  const rl=goal("R.previous_nextlow",[rp,"rpl=1",...low("rp","rpl","rl")],"rl=1");
  const rpb=goal("R.previous_back",[rp,rb,...back("rp","rpb","rb")],"rpb=1");
  const qp=goal("Q.previous_value",[rp,"rpl=1",rl,rpb,rb,"qp+10*(rl+rpb)=2*rp+rpl+rb"],"qp=11");
  const qpl=goal("Q.previous_low",["qpp=1","qppl≤1",...low("qpp","qppl","qpl")],"qpl=0");
  const qppb=goal("Q.previous_previous_back",["qpp=1","qpb≤1",...back("qpp","qppb","qpb")],"qppb=0");
  const ql=goal("Q.previous_nextlow",[qp,qpl,...low("qp","qpl","ql")],"ql=1");
  const qpb=goal("Q.previous_back",[qp,"qb≤1",...back("qp","qpb","qb")],"qpb=1");
  const sp=goal("S.previous_value",[qp,"qpp=1",qpl,qppb,ql,qpb,"sp+10*(ql+qppb)=qp+qpp+qpl+qpb"],"sp=3");
  goal("complete.return",[sp,aa,ee,dd,uu,rr,db,ub,rb,up,rp,qp],
    "sp=3 ∧ a=5+fb ∧ e=13+fb ∧ d=10+fb ∧ u≤3 ∧ r≤8 ∧ db=1 ∧ ub=0 ∧ rb=0 ∧ up=17 ∧ rp=15 ∧ qp=11");
  eq("maps.current_and_previous_count",calls.filter(x=>x[1]!=="column_constraints").length,9);
  eq("columns.current_and_previous_count",calls.filter(x=>x[1]==="column_constraints").length,14);

  findings.push(
    {id:"scope",text:"New Foundation-only public38 local carry theorem. No actual196 or actual24 result is inferred in this supplier receipt."},
    {id:"identity",text:"Source69eade and audit25342 are exact unchanged frozen bytes."},
    {id:"domain",text:"All38 explicit arguments, seven admissible rows, positive predecessor room2≤i and strict current roomi<L are checked."},
    {id:"clocks",text:"Three growing F/A/E rows, nongrowing D/U/R rows, and growing Q use the SAME functions and stated widths."},
    {id:"maps",text:"All nine actual nextColumns maps, including the four predecessor maps, remain explicit."},
    {id:"helper_reuse",text:"Four helpers are literal to independent1518-reviewed c9de. Their proof suite is not replayed."},
    {id:"index",text:"The three Nat predecessor equalities and every helper index/room are valid under2≤i andi<L; no width search is used."},
    {id:"F",text:"PreviousF15/currentF9 force lowF_i=lowF_after=1 and previous reflectedF1; current reflectedF remains an actual free bit."},
    {id:"AE",text:"Growing F/A balances force A=5+backF and E=13+backF with exact low/reflected normalization."},
    {id:"D",text:"The growing E balance forces D=10+backF and its four required current/previous carry facts."},
    {id:"UR",text:"Nongrowing balances give U≤3,R≤8 and current reflectedU=reflectedR=0."},
    {id:"backward",text:"Predecessor nongrowing balances force U_previous17,R_previous15,Q_previous11."},
    {id:"Q",text:"Q_(i−2)=1 fixes the predecessor Q carries; the SAME growing Q balance forces S_(i−1)=3."},
    {id:"return",text:"All twelve conjunction fields are explicitly assembled from the verified new facts; no correlation or upper bound is dropped."},
    {id:"audit",text:"The imported example is universally quantified over the full38 domain and proves the complete theorem type by the qualified function. There are no locally bound arguments left unapplied."},
    {id:"independent_math",text:"New universal integer-linear implications are checked separately from the source author's enumeration or checker."},
    {id:"proof_performance",text:"Source arithmetic uses public-context omega; no compiler-performance or successful elaboration claim is made."},
    {id:"qualification",text:"All reports are SOURCE_ONLY_UNCOMPILED; no native, host, old suite, author builder, DATA producer, or admission action occurs."}
  );
  return {schema:"p196-independent-fifteen-nine38-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"verification_route",passed:checks.length,
    metrics:{checks:checks.length,findings:findings.length,public_endpoints:1,arity:38,exact_helper_applications:apps.length,projection_records:projections.length,new_implications:mathChecks.length,negated_clauses:mathChecks.reduce((z,x)=>z+x.runs.length,0),source_corrections:0,audit_corrections:0,native:0},
    source:U.pin(s),audit:U.pin(a),full_type:sig.type,binders,helper_applications:apps,source_facts:projections,independent_linear_certificates:mathChecks,
    checks,findings,reuse:I.reuse,exclusions:I.exclusions};
}
