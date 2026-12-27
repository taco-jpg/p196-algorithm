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


function reviewThresholdTenComposition(input){
  const checks=[],findings=[];
  const json=x=>JSON.stringify(x,null,2)+"\n",norm=x=>x.replace(/\s+/g,"");
  function ck(name,ok,evidence=null){if(!ok)throw Error(name);checks.push({name,pass:true,evidence});}
  function eq(name,a,b){ck(name,a===b,{actual:typeof a==="string"&&a.length>350?U.pin(a):a,expected:typeof b==="string"&&b.length>350?U.pin(b):b});}
  function same(name,a,b){eq(name,norm(X.strip(a)),norm(X.strip(b)));}
  function has(name,s,t){ck(name,s.includes(t),t.length>400?U.pin(t):t);}
  function once(name,s,t){eq(name,s.split(t).length-1,1);}
  function pin(name,raw,wanted){const p=U.pin(raw);for(const k of ["bytes","sha256","git_blob"])eq(name+" "+k,p[k],wanted[k]);return p;}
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
  const current={};for(const [k,v]of Object.entries(input.current)){pin("Complete current "+k,v.raw,v.pin);current[k]=v.raw;}
  const source=current.source,audit=current.audit,meta=JSON.parse(current.metadata),ai=JSON.parse(current.author_input),edits=JSON.parse(current.edits);
  eq("Frozen source",U.pin(source).git_blob,"fb14f15c238f3323be95f2c3b4e6b8b872648f02");
  eq("Frozen audit",U.pin(audit).git_blob,"5b7f08734c5473497dcc64bbba7b667b45382c3f");
  eq("Exact module",meta.module,"P196.Direct196Nongrowth.GroupThreeHighExitPalindrome");
  eq("Source-only metadata",meta.status,"SOURCE_ONLY_UNCOMPILED");
  pin("Metadata source",source,meta.source);pin("Metadata audit",audit,meta.audit);
  eq("Five complete dependency bodies",ai.dependencies.length,5);
  const dep={};for(const d of ai.dependencies){pin("Dependency "+d.role,d.raw,d.pin);dep[d.role]=d.raw;}
  eq("Metadata dependency identities",JSON.stringify(meta.dependencies),JSON.stringify(ai.dependencies.map(d=>({role:d.role,...d.pin}))));
  const expectedDeps={
    "threshold10 U supply":"18c6d5fdec45daabf5da80f066d11b39e8fa706e",
    "U9 scalar":"82703c7de8e4b7a91d151df3e606d46c447ad382",
    "existing Q cascade":"c9eed43346956f488452ed726fef40bed69bc691",
    "existing actual obstruction":"f22fe956ff1c49f4722807ddcdb9cbf693225bbd",
    "reviewed direct16 predecessor":"f1fe4cd6df2f5ff4026aabaefbea36b4d64a46cb"
  };
  for(const [role,id]of Object.entries(expectedDeps))eq("Fixed exact dependency "+role,U.pin(dep[role]).git_blob,id);
  pin("Whole accepted Foundation source",input.foundation.raw,input.foundation.pin);
  eq("Foundation exact source",input.foundation.pin.git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  for(const [k,v]of Object.entries(input.reused))pin("Reused evidence "+k,v.raw,v.pin);
  const ur=JSON.parse(input.reused.u_report.raw),sr=JSON.parse(input.reused.scalar_report.raw),dr=JSON.parse(input.reused.direct_report.raw);
  eq("Threshold10 peer exact",input.reused.u_report.pin.git_blob,"382ea0db77e488346008ca9a7b9f1247a70720be");
  eq("Threshold10 peer checks",ur.checks_passed,259);eq("Threshold10 peer findings",ur.findings_count,16);
  eq("Threshold10 peer source",ur.candidate.source.git_blob,expectedDeps["threshold10 U supply"]);
  eq("Scalar peer exact",input.reused.scalar_report.pin.git_blob,"7c3b781faf272daf5480b2249c3d1b2814757739");
  eq("Scalar peer checks",sr.checks,227);eq("Scalar peer findings",sr.findings,15);
  eq("Scalar peer source",sr.sourcePins.Source.git_blob,expectedDeps["U9 scalar"]);
  eq("Direct16 peer exact",input.reused.direct_report.pin.git_blob,"d19526876a9ed8b56cfbb699af5fc3ecffb50d10");
  eq("Direct16 peer checks",dr.checks_count,104);eq("Direct16 peer findings",dr.findings_count,14);
  eq("Direct16 peer source",dr.source.git_blob,expectedDeps["reviewed direct16 predecessor"]);
  const n14="precenter_six_high_exit_q_prefix",n16="actual_precenter_six_palindrome_exit_lt_ten",old16="actual_precenter_six_palindrome_requires_small_exit";
  const s14=signature(source,n14),s16=signature(source,n16),oldS=signature(dep["reviewed direct16 predecessor"],old16);
  const d14=block(source,n14),d16=block(source,n16);
  const names14=["f","L","cut","hf","hCut","hRoom","h0","h1","h2","h3","h4","h5","hNine","hExit"];
  const names16=["t","W","cut","f","ht","hf","hCut","hRoom","h0","h1","h2","h3","h4","h5","hNine","hPal"];
  eq("Exactly two public endpoints",(source.match(/^theorem /gm)||[]).length,2);
  eq("Exactly one local private helper",(source.match(/^private theorem /gm)||[]).length,1);
  eq("Full14 arguments",U.args(s14.header,n14).join("|"),names14.join("|"));
  eq("Full16 arguments",U.args(s16.header,n16).join("|"),names16.join("|"));
  const types14=["Nat → Nat","Nat","Nat","Admissible L f","13 ≤ cut","2*cut<L","f 0=18","f 1=16","f 2=13","f 3=5","f 4=8 ∨ f 4=17","f 5=6","∀ i,6≤i→i<cut→f i=9","10≤f cut"];
  const types16=["Nat","Nat","Nat","Nat → Nat","3≤t","Canonical (orbit 196 (t-3)) f W","13≤cut","2*cut<W","columnSum f W 0=18","columnSum f W 1=16","columnSum f W 2=13","columnSum f W 3=5","columnSum f W 4=8 ∨ columnSum f W 4=17","columnSum f W 5=6","∀ i,6≤i→i<cut→columnSum f W i=9","Palindrome (orbit 196 (t+7))"];
  const b14=binders(s14.header,n14),b16=binders(s16.header,n16);
  b14.forEach((b,i)=>same("Full14 premise "+b.name,b.type,types14[i]));
  b16.forEach((b,i)=>same("Full16 premise "+b.name,b.type,types16[i]));
  eq("Entire16 caller domain literal",s16.binders,oldS.binders);
  same("New actual conclusion only below10",s16.result,"columnSum f W cut<10");
  const us=signature(dep["threshold10 U supply"],"precenter_six_high_exit_u_prefix");
  eq("New physical14 domain exactly U supplier",s14.binders,us.binders);
  const expectedQ="((iterPairs f L 7).1=L+4 ∧ (iterPairs f L 7).2 6=13) ∧ (iterPairs f L 6).1=L+3 ∧ Admissible(L+3)(iterPairs f L 6).2 ∧ [(iterPairs f L 6).2 0,(iterPairs f L 6).2 1,(iterPairs f L 6).2 2,(iterPairs f L 6).2 3,(iterPairs f L 6).2 4,(iterPairs f L 6).2 5]=[11,2,7,16,17,15]";
  same("Complete SAME Q/S result",s14.result,expectedQ);
  const oldQ=signature(dep["threshold10 U supply"],"precenter_six_large_exit_q_prefix");
  eq("Full Q/S result literal to prior exposure",s14.result,oldQ.result);
  const uFields=chain(us.result);
  eq("Exactly three U supplier fields",uFields.length,3);
  same("U supplied width",uFields[0],"(iterPairs f L 4).1=L+3");
  same("U supplied admissibility",uFields[1],"Admissible(L+3)(iterPairs f L 4).2");
  same("U supplied complete nine prefix",uFields[2],"[(iterPairs f L 4).2 0,(iterPairs f L 4).2 1,(iterPairs f L 4).2 2,(iterPairs f L 4).2 3,(iterPairs f L 4).2 4,(iterPairs f L 4).2 5,(iterPairs f L 4).2 6,(iterPairs f L 4).2 7,(iterPairs f L 4).2 8]=[2,15,11,3,14,8,6,9,12]");
  has("Exact fourteen-argument supplier call",d14,"GroupThreePrecenterFuture.precenter_six_high_exit_u_prefix\n      "+names14.join(" "));
  has("Original SAME fourth row",d14,"let u := (iterPairs f L 4).2");
  for(const [to,from]of [["r","u"],["q","r"],["s","q"]])has("Actual next map "+from+"→"+to,d14,"let "+to+" := nextColumns "+from+" (L + 3)");
  const scalar=signature(dep["U9 scalar"],"u_nine_prefix_forces_thirteen");
  eq("Scalar exact full5",U.args(scalar.header,"u_nine_prefix_forces_thirteen").length,5);
  has("Scalar return retains r let",scalar.result,"let r := nextColumns u L");
  has("Scalar return retains q let",scalar.result,"let q := nextColumns r L");
  const scalarTail=scalar.result.replace(/^let r := nextColumns u L\s+let q := nextColumns r L\s+/,"");
  ck("Two exact return lets stripped only for projection",scalarTail!==scalar.result);
  const scalarFields=chain(scalarTail);
  const expectedFields=["carry u L=0","nextWidth u L=L","Admissible L r","carry r L=0","nextWidth r L=L","Admissible L q","carry q L=1","nextWidth q L=L+1","[q 0,q 1,q 2,q 3,q 4,q 5,q 6]=[11,2,7,16,17,15,7]","nextColumns q L 6=13"];
  eq("All ten scalar fields",scalarFields.length,10);
  scalarFields.forEach((f,i)=>same("Scalar field "+(i+1),f,expectedFields[i]));
  const scalarTypes=binders(scalar.header,"u_nine_prefix_forces_thirteen");
  same("Scalar actual width premise",scalarTypes[3].type,"9≤L");
  same("Scalar prefix equals supplied U prefix",scalarTypes[4].type,"[u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8]=[2,15,11,3,14,8,6,9,12]");
  has("All scalar values unpacked in exact order",d14,"obtain ⟨_hUng, hwu, _hRa, _hRng, hwr, hQa, _hQg, hwq, hQp, hS6⟩ :=");
  has("Exact scalar call on SAME U and width",d14,"GroupThreeUNineFuture.u_nine_prefix_forces_thirteen\n      u (L + 3) hUa (by omega) hUp");
  eq("Uniform minimal initial width",2*13+1,27);
  ck("Uniform scalar width room",2*13+1+3>=9);
  has("Foundation exact recursive state",input.foundation.raw,"| k+1 =>\n    let prev := iterPairs q L k\n    (nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)");
  const states=[
    {step:4,row:"u",width:"L + 3",proof:"exact Prod.ext hUw rfl"},
    {step:5,row:"r",width:"L + 3",previous:4,previousName:"U",previousRow:"u",widthProof:"hwu"},
    {step:6,row:"q",width:"L + 3",previous:5,previousName:"R",previousRow:"r",widthProof:"hwr"},
    {step:7,row:"s",width:"L + 4",previous:6,previousName:"Q",previousRow:"q",widthProof:"hwq"}
  ];
  for(let i=0;i<states.length;i++){
    const st=states[i],label=["U","R","Q","S"][i];
    has("Exact state "+st.step,d14,"have hSame"+label+" : iterPairs f L "+st.step+" = ("+st.width+", "+st.row+") := by");
    if(i===0)has("Fourth state pair extensionality",d14,st.proof);
    else{
      eq("Consecutive step "+st.step,st.previous+1,st.step);
      has("Step "+st.step+" recursive product",d14,"change (nextWidth (iterPairs f L "+st.previous+").2 (iterPairs f L "+st.previous+").1,\n      nextColumns (iterPairs f L "+st.previous+").2 (iterPairs f L "+st.previous+").1) = ("+st.width+", "+st.row+")");
      has("Step "+st.step+" SAME predecessor rewrite",d14,"rw [hSame"+st.previousName+"]");
      has("Step "+st.step+" next width uses actual row",d14,"change (nextWidth "+st.previousRow+" (L + 3), "+st.row+") = ("+st.width+", "+st.row+")");
      has("Step "+st.step+" supplied width",d14,i===3?"rw [hwq, show L + 3 + 1 = L + 4 by omega]":"rw ["+st.widthProof+"]");
    }
  }
  eq("Growing final width offset",3+1,4);
  has("S width from SAME state",d14,"exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSameS");
  has("S6 from SAME state and scalar",d14,"exact (congrArg (fun st : Nat × (Nat → Nat) => st.2 6) hSameS).trans hS6");
  has("Q width from SAME state",d14,"exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSameQ");
  has("Q admissibility from SAME state",d14,"rw [hSameQ]\n    exact hQa");
  has("Q prefix exact take6 on SAME state",d14,"rw [hSameQ]\n    exact congrArg (fun xs : List Nat => xs.take 6) hQp");
  eq("Concrete seven-to-six prefix projection",JSON.stringify([11,2,7,16,17,15,7].slice(0,6)),JSON.stringify([11,2,7,16,17,15]));

  const expectedEdits=[
    [old16,n16],
    ["columnSum f W cut<15","columnSum f W cut<10"],
    ["have hExit : 15 ≤ columnSum f W cut","have hExit : 10 ≤ columnSum f W cut"],
    ["GroupThreePrecenterFuture.precenter_six_large_exit_q_prefix","precenter_six_high_exit_q_prefix"]
  ];
  eq("Exact four permitted direct16 edits",JSON.stringify(edits.edits),JSON.stringify(expectedEdits));
  pin("Delta predecessor identity",dep["reviewed direct16 predecessor"],edits.predecessor);
  const oldDecl=block(dep["reviewed direct16 predecessor"],old16);let forward=oldDecl;
  for(let i=0;i<expectedEdits.length;i++){const [a,b]=expectedEdits[i];once("Unique direct16 forward edit "+i,forward,a);forward=forward.replace(a,b);}
  eq("Whole direct16 forward equality",forward,d16);
  let inverse=d16;for(const [i,e]of expectedEdits.slice().reverse().entries()){once("Unique direct16 inverse edit "+i,inverse,e[1]);inverse=inverse.replace(e[1],e[0]);}
  eq("Whole direct16 inverse",inverse,oldDecl);
  eq("Whole local private helper literal",block(source,"nongrowing_columns_congr"),block(dep["reviewed direct16 predecessor"],"nongrowing_columns_congr"));
  eq("Private helper implementation precedes current use",source.indexOf("private theorem nongrowing_columns_congr")<source.indexOf("theorem "+n16),true);
  eq("Whole direct16 remainder after generic call literal",d16.slice(d16.indexOf("  let q :=")),oldDecl.slice(oldDecl.indexOf("  let q :=")));
  eq("Source author-declaration list fixed",ai.endpoints.map(e=>e.name).join("|"),[n14,n16].join("|"));
  eq("Author-held full14 declaration",ai.endpoints[0].declaration,d14);
  eq("Author-held helper plus actual declaration",ai.endpoints[1].declaration,block(source,"nongrowing_columns_congr")+"\n\n"+d16);
  has("Contradiction derives threshold10 internally",d16,"apply Classical.byContradiction\n  intro hNot\n  have hExit : 10 ≤ columnSum f W cut := by omega");
  has("Exact new physical14 call on original canonical columns",d16,"have hGen := precenter_six_high_exit_q_prefix\n    (columnSum f W) W cut hAdm hCut hRoom\n    h0 h1 h2 h3 h4 h5 hNine hExit");
  const genFields=[
    [[1,1],"(iterPairs f L 7).1=L+4"],
    [[1,2],"(iterPairs f L 7).2 6=13"],
    [[2,1],"(iterPairs f L 6).1=L+3"],
    [[2,2,1],"Admissible(L+3)(iterPairs f L 6).2"],
    [[2,2,2],"[(iterPairs f L 6).2 0,(iterPairs f L 6).2 1,(iterPairs f L 6).2 2,(iterPairs f L 6).2 3,(iterPairs f L 6).2 4,(iterPairs f L 6).2 5]=[11,2,7,16,17,15]"]
  ];
  for(const [path,expect]of genFields)same("New hGen projection "+path.join("."),X.project(s14.result,path),expect);
  has("Actual SAME Q from sixth state",d16,"let q := (iterPairs (columnSum f W) W 6).2");
  has("Actual SAME S from seventh state",d16,"let v := (iterPairs (columnSum f W) W 7).2");
  for(const p of ["hGen.2.1","hGen.2.2.1","hGen.2.2.2","hGen.1.1","hGen.1.2"])has("Retained generic projection "+p,d16,p);
  const cs=signature(dep["existing Q cascade"],"physical_q1127161715_forward_cascade");
  eq("Exact existing cascade full5",U.args(cs.header,"physical_q1127161715_forward_cascade").length,5);
  same("Exact cascade result",cs.result,"QForwardCascadeFrame q L");
  same("Exact cascade admissibility",binders(cs.header,"physical_q1127161715_forward_cascade")[2].type,"Admissible L q");
  same("Exact cascade room",binders(cs.header,"physical_q1127161715_forward_cascade")[3].type,"6≤L");
  same("Exact cascade prefix",binders(cs.header,"physical_q1127161715_forward_cascade")[4].type,"[q 0,q 1,q 2,q 3,q 4,q 5]=[11,2,7,16,17,15]");
  has("One retained actual cascade application",d16,"CurrentSixZeroDepartureThirdPrefix.physical_q1127161715_forward_cascade\n      q (W+3) hQAdm (by omega) hQPrefix");
  const frame=block(dep["existing Q cascade"],"QForwardCascadeFrame");
  const frameTail=frame.slice(frame.indexOf("  carry q L = 1"));
  for(const [path,expect]of [
    [[2,2,2,1],"carry s N=0"],
    [[2,2,2,2,2,2,1],"carry t N=0"],
    [[2,2,2,2,2,2,2,2,2,1],"carry w N=0"]
  ])same("Retained nongrowth projection "+path.join("."),X.project(frameTail,path),expect);
  has("Cascade S definition",frame,"let s := nextColumns q L");
  has("Cascade subsequent common width",frame,"let N := L+1");
  has("Cascade T definition",frame,"let t := nextColumns s N");
  has("Cascade W definition",frame,"let w := nextColumns t N");
  const actualContract=signature(dep["existing actual obstruction"],"three_nongrowth_forbidden_impossible");
  eq("Existing actual obstruction full8",U.args(actualContract.header,"three_nongrowth_forbidden_impossible").length,8);
  same("Existing terminal time result",actualContract.result,"¬ Palindrome (orbit 196 (t+3))");
  has("Exact forbidden13 witness",d16,"⟨6, by omega, Or.inr (Or.inr (Or.inl hSix))⟩");
  has("Exact actual obstruction application",d16,"Direct196Nongrowth.Actual.three_nongrowth_forbidden_impossible\n    (t+4) (W+4) s hsAt hsZero hsOneZero hsTwoZero hBad");
  has("SAME real numeric seven-step representation",d16,"iterPairs_representation\n    (orbit 196 (t-3)) f (columnSum f W) W 7 hf (fun _ _ => rfl)");
  has("Natural time subtraction guarded",d16,"have hTime : t-3+7=t+4 := by omega");
  has("Exact public orbit qualification retained",d16,"rw [← LychrelCertificates.orbit_add, hTime] at h");
  eq("Time offsets after guarded subtraction",-3+7,4);
  eq("Three nongrowth terminal time",4+3,7);
  has("No extra terminal normalization tactic",d16,"  apply hNo\n  exact hPal");
  ck("No selected frame in either public domain",![s14.binders,s16.binders].some(x=>/Selected|FullProfiledRun|firstHit|hFrame/.test(x)));
  ck("No hExit premise added to actual16",!b16.some(x=>x.name==="hExit"));
  ck("All new declarations have no placeholder or trust shortcut",!/\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b/.test(d14+"\n"+d16+"\n"+block(source,"nongrowing_columns_congr")));
  const expectedImports=[
    "P196.Direct196Nongrowth.GroupThreePrecenterFuture",
    "P196.Direct196Nongrowth.GroupThreeUNineFuture",
    "P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix",
    "P196.Direct196Nongrowth.Actual"
  ];
  eq("Exact current public imports",(source.match(/^import .*$/gm)||[]).map(s=>s.slice(7)).join("|"),expectedImports.join("|"));
  eq("Metadata imports exact",meta.imports.join("|"),expectedImports.join("|"));
  for(const [role,mod]of [
    ["threshold10 U supply","P196.Direct196Nongrowth.GroupThreePrecenterFuture"],
    ["U9 scalar","P196.Direct196Nongrowth.GroupThreeUNineFuture"],
    ["existing Q cascade","P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix"],
    ["existing actual obstruction","Direct196Nongrowth.Actual"]
  ])has("Actual public namespace "+role,dep[role],"namespace "+mod);
  eq("U supplier correct Foundation import",dep["threshold10 U supply"].split("\n")[0],"import P196.Foundations.LychrelDigitSums");
  eq("Scalar correct Foundation import",dep["U9 scalar"].split("\n")[0],"import P196.Foundations.LychrelDigitSums");
  for(const op of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])has("Current option "+op,source,op);
  for(const open of ["open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization","open Direct196Nongrowth"]){has("Source scope "+open,source,open);has("Audit scope "+open,audit,open);}
  eq("Full2 metadata endpoint count",meta.endpoints.length,2);
  const auditStarts=[...audit.matchAll(/^example\b/gm)].map(m=>m.index);
  eq("Exactly two imported examples",auditStarts.length,2);
  eq("Exactly two imported axiom requests",(audit.match(/^#print axioms /gm)||[]).length,2);
  eq("Exactly two source axiom requests",(source.match(/^#print axioms /gm)||[]).length,2);
  const endpointEvidence=[];
  for(const [i,n,sig,names]of [[0,n14,s14,names14],[1,n16,s16,names16]]){
    const e=meta.endpoints[i],asrc=audit.slice(auditStarts[i],i+1<auditStarts.length?auditStarts[i+1]:audit.length);
    const au=signature(asrc,"",true);
    eq("Metadata exact name "+i,e.name,n);
    eq("Metadata exact full arity "+n,e.arity,names.length);
    eq("Metadata all arguments "+n,e.arguments.join("|"),names.join("|"));
    eq("Metadata whole header "+n,e.header,sig.header);
    eq("Metadata entire result "+n,e.return_type,sig.result);
    same("Literal audit complete caller domain "+n,au.binders,sig.binders);
    same("Literal audit complete return type "+n,au.result,sig.result);
    has("Audit exact all-argument application "+n,asrc,"exact "+meta.module+"."+n+" "+names.join(" "));
    has("Audit exact axiom request "+n,asrc,"#print axioms "+meta.module+"."+n);
    has("Source endpoint axiom request "+n,source,"#print axioms "+n);
    endpointEvidence.push({name:n,arity:names.length,arguments:names,complete_public_header:sig.header,complete_literal_audit:asrc.trimEnd()+"\n"});
  }
  const findingsText=[
    "The public14 domain is exactly the reviewed threshold10 U-supply domain. Its original cut, room, two F4 branches, F5=6, and full earlier-nine interval remain.",
    "The U supplier identifies the SAME fourth iterated row, its width L+3, its admissibility, and every one of the nine scalar input coefficients.",
    "The complete scalar public5 return includes both let-bound rows and all ten correlated fields. Projection parsing deliberately retains those return lets before expanding the conjunction.",
    "The exact scalar call uses width L+3. From cut>=13 and 2*cut<L, L>=27 uniformly; its width>=9 premise introduces no caller assumption or finite-width sampling.",
    "Three definitional iterPairs transitions produce the SAME fifth, sixth, and seventh states. Only the scalar width equalities are used; no existential row is selected.",
    "The fifth and sixth widths are L+3. The seventh width is L+4, normalized from L+3+1, and its coefficient6 is exactly13.",
    "The six-entry Q prefix is the exact take6 projection of the scalar seven-entry prefix, on the SAME sixth iterated row.",
    "The physical14 entire Q/S return type is literal to the previous exposure contract, allowing the retained actual16 proof to consume the same projections.",
    "The actual16 caller domain is byte-identical to its independently reviewed predecessor. Its only four declaration edits are the new name, result<10, internal contradiction bound>=10, and new physical supplier name.",
    "The private nongrowing_columns_congr helper is copied literally into this module before use; no private imported name is assumed exported.",
    "The complete actual16 remainder after the generic call is literal. It still transports the existing Q cascade's three nongrowth carries through the actual canonical seventh row.",
    "The actual initial canonical row is at t-3, seven steps give t+4 under the original t>=3 premise, and the three-addition obstruction has terminal time t+7.",
    "The forbidden coefficient is actual S6=13. The full canonical representation and carry congruences remain bound to the same numeric history.",
    "The actual endpoint has no selected frame, first-hit certificate, or supplied high-exit premise. The >=10 assumption is derived only inside the contradiction proof.",
    "Both complete imported audit examples preserve every domain binder, complete result, all explicit applications, and exact axiom requests.",
    "Threshold10 peer259/16, scalar peer227/15, and direct16 peer104/14 are reused as exact immutable authorities. No supplier mathematics, author builder, model search, or old census is rerun.",
    "This is a source/API/composition review. Native compilation, same-object replay, imported audit execution, and final admission remain separate and pending."
  ];
  findingsText.forEach((text,i)=>findings.push({id:i+1,text}));
  const report={
    schema:"p196-threshold-ten-composition-independent-review-v1",
    status:"PASS_SOURCE_ONLY_UNCOMPILED",
    checks_passed:checks.length,findings_count:findings.length,
    candidate:Object.fromEntries(Object.entries(input.current).map(([k,v])=>[k,v.pin])),
    full_endpoints:endpointEvidence,
    exact_direct16_edits:expectedEdits,
    complete_direct16_inverse_verified:true,private_helper_literal:true,
    scalar_complete_header:scalar.header,
    scalar_return_lets:["r := nextColumns u L","q := nextColumns r L"],
    scalar_correlated_fields:scalarFields,
    same_four_states:states,
    same_row_projections:genFields.map(([path,type])=>({path,type})),
    canonical_time:{initial:"t-3",steps:7,actual_S:"t+4",terminal:"t+7",guard:"3<=t"},
    reused_authorities:Object.fromEntries(Object.entries(input.reused).map(([k,v])=>[k,v.pin])),
    foundation:input.foundation.pin,checks,findings,
    reviewer_history:{source_corrections:0,audit_corrections:0,checker_failures:input.history||[]},
    operations:{author_builder:0,author_checker:0,supplier_review_replays:0,old_census:0,graph:0,model_search:0,host:0,native:0,provider_original:0,activation:0,refs:0}
  };
  return{report:json(report),checks:checks.length,findings:findings.length};
}
