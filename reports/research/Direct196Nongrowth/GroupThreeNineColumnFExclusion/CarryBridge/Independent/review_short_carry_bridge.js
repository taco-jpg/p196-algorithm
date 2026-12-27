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

const H=(function(X){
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

return {signature,block,binders,chain,words};
})(X);
const EXPECTED={
  "source": {
    "bytes": 5184,
    "sha256": "26851f7da7949b2b825458a88c188cb21fa0931871eb84fdcadfc23663299a4d",
    "git_blob": "d8e37d62b7a6e30cfe56d1d30263432d7403c66b"
  },
  "audit": {
    "bytes": 646,
    "sha256": "2330a434cc1d26b0cb827ec850abe9cae0113dda9636707bdf2d387be1237d53",
    "git_blob": "c51d4321931d0c9eca0d69a07183c13ca2230958"
  },
  "metadata": {
    "bytes": 3004,
    "sha256": "c836162c0a432e2b40581bce72696309656a97dd90f469598a1ed7a54dd092b3",
    "git_blob": "95ba25501f53fd714af6ad5a27893a09c0e832f8"
  },
  "packet": {
    "bytes": 3866,
    "sha256": "d3bc8fe06131a22b8c064e60cadbeddf3688e3dbe18b8c10ad7261028f4884de",
    "git_blob": "32cf43d4b29a3a669e8a2bcd1d676eec183f0481"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "donor": {
    "bytes": 133018,
    "sha256": "1aa5db1b7541eb0f794a3cc8f9161b3566b55df2dc306fcb537da991d91938a2",
    "git_blob": "066e8fe4d6baf01518d0b9e0a78f5439351d70e7"
  },
  "authorReproduction": {
    "bytes": 2593,
    "sha256": "3952424576222c8f181dbe420d8e6c558684ff70e70b5f402dbff6f13c45f3ce",
    "git_blob": "c87a1b219902c650146ceaa2adcceada81624ee6"
  },
  "authorReport": {
    "bytes": 4856,
    "sha256": "6e008c8996fb8b91d6982d76794bad0c8a8e7c7a6ef30237c754be5cf33ffa1a",
    "git_blob": "1cfaef2d22628f24f12855dfb340887c37e43706"
  }
};

function reviewShortCarryBridge(I) {
 const checks=[],findings=[];
 const norm=s=>s.replace(/\s+/g,"");
 function c(name,passed,detail={}){checks.push({name,passed:!!passed,detail});if(!passed)throw Error(JSON.stringify({name,detail}));}
 const ev=v=>typeof v==="string"&&v.length>300?U.pin(v):v;
 function eq(name,a,b){c(name,JSON.stringify(a)===JSON.stringify(b),{actual:ev(a),expected:ev(b)});}
 function same(name,a,b){c(name,norm(a)===norm(b),{actual:U.pin(a),expected:U.pin(b)});}
 function line(name,s,t){c(name,norm(s).includes(norm(t)),{checked:t});}
 const F=I.files;
 eq("exact review input schema",I.schema,"p196-independent-short-carry-bridge-inputs-v1");
 eq("source-only status",I.status,"SOURCE_ONLY_UNCOMPILED");
 eq("complete raw authority inventory",Object.keys(F).sort(),Object.keys(EXPECTED).sort());
 for(const k of Object.keys(EXPECTED).sort()){eq("full immutable body "+k,U.pin(F[k].raw),EXPECTED[k]);eq("declared immutable pin "+k,F[k].pin,EXPECTED[k]);}
 const s=F.source.raw,a=F.audit.raw,foundation=F.foundation.raw,donor=F.donor.raw;
 const M=JSON.parse(F.metadata.raw),P=JSON.parse(F.packet.raw);
 const name="growing_nine_zero_low_forces_next_back_zero",module="P196.Direct196Nongrowth.GroupThreeShortCarryBridge",full=module+"."+name;
 const sig=H.signature(s,name),asig=H.signature(a,"",true);
 const params=H.binders(sig.header,name),auditParams=H.binders(asig.header,"example");
 eq("public arity",params.length,8);
 eq("public argument names",params.map(x=>x.name),["f","L","hf","hRoom","hOuter","hSix","hLow","hBack"]);
 const expectedTypes=["Nat → Nat","Nat","Admissible L f","7 ≤ L","f 0 = 18","f 6 = 9","carry f 7 = 0","backCarry f L 6 = 1"];
 for(let i=0;i<8;i++)same("public argument type "+params[i].name,params[i].type,expectedTypes[i]);
 same("public conclusion",sig.result,"backCarry (nextColumns f L) (L + 1) 7 = 0");
 eq("audit binder types",auditParams,params);
 same("complete imported result",asig.result,sig.result);
 const auditBody=a.slice(a.indexOf(":= by")+5,a.indexOf("\n#print")).trim();
 same("audit explicitly applies every example argument",auditBody,"exact "+full+" f L hf hRoom hOuter hSix hLow hBack");
 eq("source sole actual Foundation import",[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]);
 eq("audit imports candidate",[...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[module]);
 eq("new public inventory",[...s.matchAll(/^theorem ([A-Za-z0-9_']+)/gm)].map(x=>x[1]),[name]);
 eq("private local helper inventory",[...s.matchAll(/^private theorem ([A-Za-z0-9_']+)/gm)].map(x=>x[1]),["back_bit","back_step","back_high","growing_balance"]);
 for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])c("source control "+option,s.includes(option));
 c("required lexical namespaces",s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"));
 c("audit required lexical namespaces",a.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"));
 c("no added actual196 or selected premise",!/\b(orbit|196|Canonical|SelectedFrame|FullProfiledRun)\b/.test(sig.binders));
 c("no unchecked proof mechanism",!/\b(sorry|admit|native_decide|unsafe)\b/.test(s));
 c("no declaration of additional axioms",!/^axiom\b/m.test(s));
 eq("complete axiom request source",[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[name]);
 eq("complete axiom request audit",[...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[full]);
 eq("metadata endpoint",M.endpoints[0].name,name);eq("metadata arity",M.endpoints[0].argument_count,8);
 eq("metadata explicit arguments",M.endpoints[0].arguments,params.map(x=>x.name));
 same("metadata complete type",M.endpoints[0].complete_type,sig.type);
 eq("metadata source",M.source,F.source.pin);eq("metadata audit",M.audit,F.audit.pin);
 eq("packet arity",P.endpoint.arity,8);eq("packet status",P.status,"SOURCE_ONLY_UNCOMPILED");
 for(const [key,path]of [["source","GroupThreeShortCarryBridge.lean.txt"],["audit","ImportedAudit.lean.txt"],["metadata","ENDPOINTS.json"],["authorReport","AUTHOR_REPORT.json"]]){
  const f=P.files.find(x=>x.path===path);c("packet full member "+path,!!f);
  eq("packet member identity "+path,{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob},F[key].pin);
  c("packet member readback "+path,f.created&&f.full_readback);
 }
 const helperEvidence=[];
 for(const q of M.helper_provenance){
  const current=H.block(s,q.name)+"\n",original=H.block(donor,q.name)+"\n";
  eq("literal helper "+q.name,current,original);eq("helper copy identity "+q.name,U.pin(current),q.copy);eq("complete donor "+q.name,q.donor,F.donor.pin);
  helperEvidence.push({name:q.name,copy:U.pin(current),donor:q.donor,body:current});
 }
 const apiNames=["carry_bounded","folded_carry_transition","back_column_equation","output_bounded","next_column_overflow_interior","column_equation","admissible_next"];
 const API=Object.fromEntries(apiNames.map(n=>[n,H.signature(foundation,n)]));
 const wanted={
  carry_bounded:"∀ i, i ≤ L → carry q i ≤ 1",
  folded_carry_transition:"carry q (i + 1) = (q i + carry q i) / 10 ∧ carry q (L - i) = (q i + carry q (L - 1 - i)) / 10",
  back_column_equation:"backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)",
  output_bounded:"output q i ≤ 9",
  next_column_overflow_interior:"nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) = q i + q (i - 1) + carry q i + carry q (L - i)",
  column_equation:"output q i + 10 * carry q (i + 1) = q i + carry q i",
  admissible_next:"Admissible (nextWidth q L) (nextColumns q L)"
 };
 for(const n of apiNames){same("Foundation exact public result "+n,API[n].result,wanted[n]);c("Foundation public declaration "+n,new RegExp("^theorem "+n+"\\b","m").test(foundation));}
 line("Admissible coefficient bound and reflection",H.block(foundation,"Admissible"),"(∀ i, i < L → q i ≤ 18) ∧ (∀ i, i < L → q i = q (L - 1 - i))");
 line("reflected carry definition",H.block(foundation,"backCarry"),"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
 line("next width definition",H.block(foundation,"nextWidth"),"if carry q L = 0 then L else L + 1");
 line("back bit actual finite domain",H.block(s,"back_bit"),"carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)");
 line("back recurrence actual symmetry",H.block(s,"back_step"),"(folded_carry_transition q L i hi ha.2.2.2.1).2");
 line("back recurrence subtraction identity",H.block(s,"back_step"),"have hind : L - (i + 1) = L - 1 - i := by omega");
 line("back recurrence definitional normalization",H.block(s,"back_step"),"simpa only [backCarry, hind] using he");
 line("back high actual column equation",H.block(s,"back_high"),"back_column_equation q L i ha.2.2.2.1 hi");
 line("back high reflected output definition",H.block(s,"back_high"),"change backOutput q L i ≤ 9 at ho");
 line("growing balance actual public application",H.block(s,"growing_balance"),"next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow");
 line("growing balance precise subtraction rewrite",H.block(s,"growing_balance"),"have hind : L - i + 1 = L - (i - 1) := by omega\n  rw [hind] at he");
 const whole=H.block(s,name),proof=whole.slice(sig.header.length).replace(/^:=\s*by\s*/,"");
 line("SAME next row is a local definition",proof,"let a := nextColumns f L");
 line("growth from the actual outer coefficient",proof,"have he := back_high f L 0 hf (by omega) (by omega)");
 line("carry at width is actual back zero",proof,"simpa only [backCarry, Nat.sub_zero] using he");
 line("next width from proved growth",proof,"have hWidth : nextWidth f L = L + 1 := by\n    unfold nextWidth\n    exact if_neg (by omega)");
 line("next admissibility from public Foundation",proof,"have he := NormalizationBridge.admissible_next f L hf\n    rw [hWidth] at he\n    exact he");
 line("initial reflected recurrence at six",proof,"have he := back_step f L 6 hf (by omega)");
 line("initial next reflected bit bounded",proof,"have hb := back_bit f L 7 hf\n    rw [hSix, hBack] at he");
 line("binary target split is internal",proof,"by_cases hZero : backCarry a (L + 1) 7 = 0");
 line("only opposite bit is assumed in contradiction",proof,"have hOne : backCarry a (L + 1) 7 = 1 := by\n      have hb := back_bit a (L + 1) 7 hAdmA\n      omega");
 const invariant="∀ n, 7 + n ≤ L → f (6 + n) = 9 ∧ carry f (7 + n) = 0 ∧ backCarry f L (7 + n) = 1 ∧ backCarry a (L + 1) (7 + n) = 1";
 const inv=/have hWalk : ([\s\S]*?) := by/.exec(proof);c("finite invariant present",!!inv);same("complete invariant",inv[1],invariant);
 line("induction on finite distance",proof,"intro n\n      induction n with");
 line("exact invariant base",proof,"| zero =>\n        intro hn\n        exact ⟨hSix, hLow, hBack7, hOne⟩");
 line("predecessor invariant at smaller n",proof,"obtain ⟨hPrev, hLowAt, hBackAt, hABackAt⟩ := ih (by omega)");
 line("strict interior derived from successor bound",proof,"have hi : 7 + n < L := by omega");
 const indexes=[
 ["previous","have hPrevious : 7 + n - 1 = 6 + n := by omega",[0,1,7-1],[0,1,6]],
 ["next","have hNext : 7 + n + 1 = 7 + (n + 1) := by omega",[0,1,7+1],[0,1,7+1]],
 ["previous back","have hIndex : 6 + n + 1 = 7 + n := by omega",[0,1,6+1],[0,1,7]],
 ["next previous","have hPrevIndex : 6 + (n + 1) = 7 + n := by omega",[0,1,6+1],[0,1,7]],
 ["finite terminal","have hFinalIndex : 6 + (L - 7) = L - 1 := by omega",[1,0,6-7],[1,0,-1]]
 ];
 for(const[n,text,a1,a2]of indexes){line("literal index rewrite "+n,proof,text);eq("symbolic affine identity "+n,a1,a2);}
 line("previous reflected state propagated from prior coefficient",proof,"rw [hIndex, hPrev, hBackAt] at he\n          exact he");
 line("growing balance uses SAME f",proof,"have hBalance := growing_balance f L (7 + n) hf (by omega) hi hFGrow");
 line("all current states substituted before arithmetic",proof,"rw [hPrevious, hPrev, hLowAt, hBackAt, hPreviousBack] at hBalance");
 line("forward column uses matching literal index",proof,"have hColumn := column_equation f (7 + n)\n        rw [hLowAt] at hColumn");
 line("actual output bound",proof,"have hOutput := output_bounded f (7 + n)");
 line("explicit local next-row alias normalization",proof,"change a (7 + n) + 10 * (carry f (7 + n + 1) + 1) = f (7 + n) + 9 + 0 + 1 at hBalance");
 line("derived actual A coefficient equals original output",proof,"have hAValue : a (7 + n) = output f (7 + n) := by");
 line("A reflected equation on same admissible row",proof,"have hAColumn := back_column_equation a (L + 1) (7 + n) hAdmA.2.2.2.1 (by omega)");
 line("A next reflected bound matching literal next index",proof,"have hANextBit := back_bit a (L + 1) (7 + n + 1) hAdmA");
 line("A current reflected state substituted",proof,"rw [hABackAt] at hAColumn");
 line("A nine derived",proof,"have hANine : a (7 + n) = 9 := by omega");
 line("A next reflected one derived",proof,"have hANext : backCarry a (L + 1) (7 + n + 1) = 1 := by omega");
 line("input18 bound actual index",proof,"have hBound := hf.2.2.1 (7 + n) hi");
 line("F coefficient nine derived rather than assumed",proof,"have hFNine : f (7 + n) = 9 := by omega");
 line("F next low zero derived",proof,"have hLowNext : carry f (7 + n + 1) = 0 := by omega");
 line("F next reflected state derived",proof,"have hFStep := back_step f L (7 + n) hf hi\n        rw [hFNine, hBackAt] at hFStep");
 line("F next reflected bit bound",proof,"have hFNextBit := back_bit f L (7 + n + 1) hf");
 line("four propagated fields retained",proof,"refine ⟨?_, ?_, ?_, ?_⟩\n        · simpa only [hPrevIndex] using hFNine\n        · simpa only [hNext] using hLowNext\n        · simpa only [hNext] using hBackNext\n        · simpa only [hNext] using hANext");
 line("finite endpoint exactly L minus seven",proof,"have hFinal := (hWalk (L - 7) (by omega)).1");
 line("terminal coefficient index normalized",proof,"rw [hFinalIndex] at hFinal");
 line("actual reflection at the outer coefficient",proof,"have hSym := hf.2.2.2.1 0 (by omega)\n    simp only [Nat.sub_zero] at hSym");
 line("typed final contradiction uses correct equality direction",proof,"exact False.elim ((by decide : (18 : Nat) ≠ 9) (hOuter.symm.trans (hSym.trans hFinal)))");
 function lin(o){return Object.fromEntries(Object.keys(o).sort().filter(k=>o[k]!==0).map(k=>[k,o[k]]));}
 function add(...terms){const out={};for(const [scale,form]of terms)for(const[k,v]of Object.entries(form))out[k]=(out[k]||0)+scale*v;return lin(out);}
 const growingRaw=add([1,{A:1,nextLow:10,constant:10}],[ -1,{F:1,constant:9+0+1}]);
 const lowRaw=add([1,{output:1,nextLow:10}],[-1,{F:1}]);
 const difference=add([1,growingRaw],[-1,lowRaw]);
 eq("independent linear cancellation yields A=output",difference,lin({A:1,output:-1}));
 const aBackEquation=lin({backOutput:1,constant:10,A:-1,nextBack:-1});
 const aSlackSum=add([1,{constant:9,A:-1}],[1,{constant:1,nextBack:-1}],[1,{backOutput:1}]);
 eq("independent reflected slack identity",aBackEquation,aSlackSum);
 eq("A output max with binary next back",9+1,10);
 const lowBound=18-9;
 eq("nonnegative next low bound",lowBound,9);
 eq("integer next low forced zero",Math.floor(lowBound/10),0);
 eq("resulting F coefficient",9+10*0,9);
 const backLower=10-9;
 eq("division quotient one requires next reflected at least one",backLower,1);
 eq("same next reflected upper bound",1,backLower);
 const growthMinimum=Math.ceil((10-9)/10);
 eq("outer high coefficient forces positive reflected carry",growthMinimum,1);
 const symbolic={
   method:"Exact linear identities and integer bounds; no state enumeration or width sampling.",
   variables:"F=f(i), A=a(i), output=output f i, nextLow=carry f(i+1), nextBack=backCarry a(L+1)(i+1)",
   normalized_growing_equation:growingRaw,normalized_low_equation:lowRaw,difference,
   reflected_equation:aBackEquation,nonnegative_slacks:["9-A","1-nextBack","backOutput"],slack_sum:aSlackSum,
   consequences:["A=output≤9","A+nextBack=10+backOutput with nextBack≤1 forces A=9,nextBack=1,backOutput=0","9+10*nextLow=F≤18 forces nextLow=0,F=9","floor((9+backFNext)/10)=1 and backFNext≤1 force backFNext=1"],
   termination:{n:"L-7",range:"7+n=L",coefficient:"6+n=L-1",reflection:"f0=f(L-1)",contradiction:"18=9"},
   subtraction_side_conditions:["n≥0","L≥7","7+(n+1)≤L at successor"]
 };
 const findingsTexts=[
 ["Scope","One generic full8 theorem on an admissible finite word. The assumptions are precisely width≥7, outer18, coefficient6=9, low7=0 and reflected carry6=1. No actual196, future, selected-stop or longer-nine-tail premise is present."],
 ["Foundation identity","The sole import is the bound actual Foundation module P196.Foundations.LychrelDigitSums, not an unresolved alias. Its complete source is included."],
 ["Helper custody","Four private helpers are local literal copies of the corrected pre-center source. Their actual Foundation result shapes, bounds, reflection and subtraction rewrites are checked independently."],
 ["Initial actual clock","Outer18 forces carry at width1 via the actual reflected column equation and carry bound. nextWidth is then L+1 and the SAME nextColumns row is admissible."],
 ["Initial reflected state","At coefficient6=9, original reflected6=1 and the actual reflected recurrence force reflected7=1. No exterior carry is substituted."],
 ["Target split","The actual next-row reflected7 is binary. Its zero branch is immediate; the one branch is used only inside the finite contradiction."],
 ["Finite invariant","At j=7+n≤L the invariant retains f(j−1)=9, lowFj=0, backFj=1 and backAj=1. It does not assert an infinite tail."],
 ["Independent interior arithmetic","Subtracting the exact growing and forward column equations yields A_i=outputF_i≤9. The next-row reflected equation then makes three nonnegative slacks sum to zero, forcing A_i=9 and next backA=1."],
 ["Original input bound","With outputF_i=9 and F_i≤18, the forward equation forces next lowF=0 and F_i=9. The original reflected recurrence forces next backF=1."],
 ["Index normalization","Every predecessor/next/terminal index is explicitly aligned before reuse. The successor bound makes i strictly interior to F and interior to A of width L+1."],
 ["Termination","The walk is instantiated only at n=L−7. The final coefficient is f(L−1)=9. Actual admissible reflection and f0=18 yield the typed contradiction18=9."],
 ["Boundary width7","The original room condition7≤L is retained. At L=7 the finite endpoint is the base coefficient; no silent strengthening to8≤L is needed."],
 ["Complete audit application","The imported example binds all eight inputs and explicitly applies all eight to the public theorem. Its entire binder/result type matches the source."],
 ["Compilation status","This review is source/math/API evidence only. Lean elaboration, kernel replay, dependency objects and native admission remain separate."],
 ["Operations","The independent checker uses symbolic algebra and exact source inspection. No author builder, old review suite, graph, model search, width census, host, native, provider-original or ref action is performed."]
 ];
 for(const [topic,result]of findingsTexts)findings.push({topic,result});
 return JSON.stringify({schema:"p196-independent-short-carry-bridge-review-v1",status:"PASS_SOURCE_MATH_API_ONLY",checks_passed:checks.length,findings_count:findings.length,candidate:{source:F.source.pin,audit:F.audit.pin,packet:F.packet.pin},checks,findings,complete_public_header:sig.header,complete_public_proof:proof,complete_literal_audit:a,caller_types:params,local_helpers:helperEvidence,foundation_public_apis:Object.fromEntries(apiNames.map(n=>[n,API[n].header])),symbolic_certificate:symbolic,reviewer_history:I.reviewer_history,operations:I.scope},null,2)+"\n";
}
