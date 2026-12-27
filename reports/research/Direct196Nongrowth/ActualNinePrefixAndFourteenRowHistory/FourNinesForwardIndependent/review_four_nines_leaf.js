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

function reviewFourNinesLeaf(input){
  const checks=[], findings=[];
  const json=x=>JSON.stringify(x,null,2)+"\n";
  const norm=x=>x.replace(/\s+/g,"");
  function check(name,pass,evidence=null){if(!pass)throw Error(name);checks.push({name,pass:true,evidence});}
  function equal(name,a,b){check(name,a===b,{actual:typeof a==="string"&&a.length>350?U.pin(a):a,expected:typeof b==="string"&&b.length>350?U.pin(b):b});}
  function same(name,a,b){equal(name,norm(a),norm(b));}
  function contains(name,s,t){check(name,s.includes(t),t.length<300?t:U.pin(t));}
  function one(s,a,b,name){check(name+" occurrence",s.split(a).length===2,U.pin(a));return s.replace(a,b);}
  function mul(a,b){return a.reduce((s,v,k)=>s+v*b[k],0);}
  function words(s){const out=[];let start=-1,st=[];const C={")":"(","]":"[","}":"{"};for(let p=0;p<=s.length;p++){let c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Argument delimiter");if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;}}if(st.length)throw Error("Argument unclosed");return out;}
  function ex(s){s=X.strip(s);if(!s.startsWith("∃ "))throw Error("Expected existential");let st=[],C={")":"(","]":"[","}":"{"};for(let p=2;p<s.length;p++){const c=s[p];if(!st.length&&c===",")return {binders:s.slice(2,p).trim(),body:s.slice(p+1).trim()};if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Existential delimiter");}throw Error("Existential end");}
  function chain(s){const out=[];for(;;){const term=X.strip(s);if(/^(?:∀|∃)\s/.test(term)){out.push(term);return out;}let p;try{p=X.split(term,"∧");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(term);return out;}let arrow=null;try{arrow=X.split(term,"→");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;}if(arrow&&arrow[0].length<p[0].length){out.push(term);return out;}out.push(X.strip(p[0]));s=p[1];}}
  function theoremBlock(src,name){const re=new RegExp("^(?:private )?theorem "+name+"\\b","m"),m=re.exec(src);if(!m)throw Error("Theorem "+name);const tail=src.slice(m.index),next=/\n(?:private theorem|theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
  function binders(header,name){const sig=header.slice(header.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const start=p,st=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Binder");}while(st.length&&p<sig.length);const inner=sig.slice(start+1,p-1),ix=inner.indexOf(":");for(const n of inner.slice(0,ix).trim().split(/\s+/))out.push({name:n,type:inner.slice(ix+1).trim()});}return out;}


  const expectedHeader="theorem physical_four_nines_small_fifth_forward\n    (w : Nat → Nat) (N : Nat) (hw : Admissible N w) (hN : 5 ≤ N)\n    (hPrefix : [w 0,w 1,w 2,w 3] = [9,9,9,9]) (hSmall : w 4 ≤ 8) :\n    let y := nextColumns w N\n    let z := nextColumns y N\n    let a := nextColumns z (N+1)\n    let p := nextColumns a (N+2)\n    carry w N = 0 ∧ nextWidth w N = N ∧\n    Admissible N y ∧ carry y N = 1 ∧ nextWidth y N = N+1 ∧\n    Admissible (N+1) z ∧ carry z (N+1) = 1 ∧ nextWidth z (N+1) = N+2 ∧\n    Admissible (N+2) a ∧ carry a (N+2) = 1 ∧ nextWidth a (N+2) = N+3 ∧\n    Admissible (N+3) p ∧ carry p (N+3) = 0 ∧ nextWidth p (N+3) = N+3 ∧\n    [y 0,y 1,y 2,y 3] = [18,18,18,18] ∧\n    [z 0,z 1,z 2,z 3] = [9,18,18,18] ∧\n    [a 0,a 1,a 2,a 3] = [10,8,18,18] ∧\n    [p 0,p 1,p 2,p 3] = [1,9,17,18]";
  const expectedProof="  let y := nextColumns w N\n  let z := nextColumns y N\n  let a := nextColumns z (N+1)\n  obtain ⟨hwng,hww,hy,_hyg,hYP⟩ :=\n    four_nines_to_eighteens w N hw hN hPrefix hSmall\n  obtain ⟨hyg,hwy,hz,hzg,hZP⟩ :=\n    eighteens_to_nine_eighteens y N hy (by omega) hYP\n  obtain ⟨hwz,ha,_hag,hAP⟩ :=\n    nine_eighteens_to_ten_eight z (N+1) hz (by omega) hZP hzg\n  obtain ⟨hag,hwa,hp,hpng,hwp,hPP⟩ :=\n    ten_eight_to_one_nine a (N+2) ha (by omega) hAP\n  exact ⟨hwng,hww,hy,hyg,hwy,hz,hzg,hwz,ha,hag,hwa,hp,hpng,hwp,hYP,hZP,hAP,hPP⟩";

  function pinRecord(name,raw,pin){
    const got=U.pin(raw);
    for(const k of ["bytes","sha256","git_blob"])equal(name+" "+k,got[k],pin[k]);
    return got;
  }
  function jEqual(name,a,b){equal(name,JSON.stringify(a),JSON.stringify(b));}
  function head(src,name){
    const b=theoremBlock(src,name),p=b.indexOf(" := by");
    check(name+" explicit public proof delimiter",p>=0);
    return b.slice(0,p);
  }
  function publicAPI(name,scope){
    const re=new RegExp("^theorem "+name+"\\b","gm"),matches=[...foundation.matchAll(re)];
    equal("Foundation public declaration "+name,matches.length,1);
    const pos=matches[0].index;
    const opened=foundation.lastIndexOf("namespace "+scope+"\n",pos);
    const closed=foundation.lastIndexOf("end "+scope+"\n",pos);
    check("Foundation lexical namespace "+scope+"."+name,opened>=0&&opened>closed);
    const block=theoremBlock(foundation,name);
    return {name:scope+"."+name,pin:U.pin(block),complete_declaration:block};
  }
  equal("input schema",input.schema,"p196-four-nines-small-fifth-independent-input-v1");
  const pins={};
  for(const [name,file] of Object.entries(input.files))pins[name]=pinRecord("complete input "+name,file.raw,file.pin);
  const packet=JSON.parse(input.files.packet.raw),repro=JSON.parse(input.files.reproduction.raw);
  equal("frozen packet Git",pins.packet.git_blob,"8d97f906e5a74a201ac6e11b0a899d5cc3e2f87e");
  equal("frozen reproduction Git",pins.reproduction.git_blob,"1cf0d6fef609b6329c65152b77988d29a917ae31");
  equal("Foundation exact source",pins.foundation.git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  equal("current reviewed cascade source",pins.cascade_source.git_blob,"c9eed43346956f488452ed726fef40bed69bc691");
  equal("complete prior338 report",pins.cascade_review.git_blob,"72c86467f019bb9139b225cd34ccd39832a65246");
  equal("prior338 reproduction",pins.cascade_reproduction.git_blob,"6b2646aa841a129014c5371f9302ee57005a6f0d");
  equal("packet source-only status",packet.status,"SOURCE_ONLY_UNCOMPILED");
  equal("packet module",packet.module,"P196.Direct196Nongrowth.FourNinesSmallFifthForward");
  equal("packet complete file count",packet.files.length,6);
  const files={};
  for(const f of packet.files){
    check("unique packet path "+f.path,!(f.path in files));
    pinRecord("packet raw "+f.path,f.raw,f.pin);
    files[f.path]=f;
    const rr=repro.files.find(x=>x.path===f.path);
    check("reproduction retains "+f.path,!!rr);
    pinRecord("reproduction raw "+f.path,f.raw,rr);
  }
  pinRecord("reproduction packet identity",input.files.packet.raw,repro.packet);
  const source=files["FourNinesSmallFifthForward.lean.txt"].raw;
  const audit=files["ImportedAudit.lean.txt"].raw;
  const foundation=input.files.foundation.raw;
  const cascade=input.files.cascade_source.raw;
  const authorInput=JSON.parse(files["INPUTS.json"].raw);
  pinRecord("source exact authority",source,packet.source);
  pinRecord("audit exact authority",audit,packet.audit);
  equal("source Git",U.pin(source).git_blob,"46a1837a5980f9c332273f89917066edb2f890bc");
  equal("audit Git",U.pin(audit).git_blob,"86557ab143e00eb95892b62f764195a201ca3905");
  equal("author input source",authorInput.source,source);
  equal("author input audit",authorInput.audit,audit);
  equal("author input whole Foundation",authorInput.foundation,foundation);
  equal("author growth helper donor is reviewed current cascade",authorInput.growth_helper_donor,cascade);
  equal("older helper donor exact authority",U.pin(authorInput.helper_donor).git_blob,"4d23df8428b85225f31e91dd098c80fd8c1d85be");
  const prior=JSON.parse(input.files.cascade_review.raw);
  const priorRepro=JSON.parse(input.files.cascade_reproduction.raw);
  equal("prior review passed338",prior.checks_passed,338);
  equal("prior review findings19",prior.findings_count,19);
  equal("prior review source-only status",prior.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  equal("prior reproduction338",priorRepro.checks,338);
  const imports=[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  jEqual("sole public import",imports,["P196.Foundations.LychrelDigitSums"]);
  contains("required backCarry lexical scope",source,"open DecimalDigits FoldedDecimal DecimalZeroGap\n");
  contains("source disable autoImplicit",source,"set_option autoImplicit false\n");
  contains("source disable asynchronous elaboration",source,"set_option Elab.async false\n");
  check("no sorry/admit/native_decide/axiom bypass",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"")));
  equal("public theorem count",[...source.matchAll(/^theorem /gm)].length,1);
  equal("private theorem count",[...source.matchAll(/^private theorem /gm)].length,13);
  const copied=["ng_emission","ng_relation","low_bounds","back_bounds","low_bit","back_bit","small_column_carries","large_column_carries","cascade_growth_relation"];
  const copiedRecords=[];
  for(const n of copied){
    const current=theoremBlock(source,n),donor=theoremBlock(cascade,n);
    equal("literal reviewed helper "+n,current,donor);
    copiedRecords.push({name:n,pin:U.pin(current),donor:U.pin(cascade).git_blob});
  }
  const stageNames=["four_nines_to_eighteens","eighteens_to_nine_eighteens","nine_eighteens_to_ten_eight","ten_eight_to_one_nine"];
  const stages=Object.fromEntries(stageNames.map(n=>[n,theoremBlock(source,n)]));
  const api=[
    publicAPI("column_equation","DecimalDigits"),
    publicAPI("output_bounded","DecimalDigits"),
    publicAPI("carry_bounded","DecimalDigits"),
    publicAPI("back_column_equation","DecimalZeroGap"),
    publicAPI("next_column_overflow_outer","FoldedDecimal"),
    publicAPI("next_column_overflow_interior","FoldedDecimal"),
    publicAPI("admissible_next","NormalizationBridge"),
    publicAPI("outer_small_no_overflow","NormalizationBridge"),
    publicAPI("outer_large_overflow","OverflowNormalizationNine")
  ];
  contains("reflected carry is actual carry",foundation,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
  contains("literal growth reflected-index bridge",theoremBlock(source,"cascade_growth_relation"),
    "have hind : L-i+1 = L-(i-1) := by omega\n  rw [hind] at he\n  exact he");
  contains("actual low-bit bound from admissibility",theoremBlock(source,"low_bit"),
    "carry_bounded q L hq.2.2.1 i hi");
  contains("actual reflected-bit bound from admissibility",theoremBlock(source,"back_bit"),
    "carry_bounded q L hq.2.2.1 (L-i) (Nat.sub_le _ _)");
  contains("nongrowing relation uses same symmetric row",theoremBlock(source,"ng_relation"),
    "have eb := back_column_equation q L i ha.2.2.2.1 hi");
  const first=stages.four_nines_to_eighteens;
  contains("fifth column is used at actual interior4",first,
    "have hwc4 := small_column_carries w N 4 hw (by omega) (by omega)");
  contains("actual literal fifth-column carry indices",first,
    "change carry w 5 = 0 ∧ backCarry w N 4 = 0 at hwc4");
  contains("low boundary carry0",first,"have hwl0 : carry w 0 = 0 := rfl");
  const smallFacts={coefficient_upper:8,incoming_low_upper:1,incoming_reflected_upper:1,maximum_sum:9,quotient:0};
  equal("small column independent of incoming low bit",Math.floor((8+1)/10),0);
  equal("small column independent of incoming back bit",Math.floor((8+1)/10),0);
  for(let i=0;i<4;i++){
    const j=i+1;
    contains("initial low propagation equation "+i,first,
      "change 10 * carry w "+j+" ≤ w "+i+" + carry w "+i+" ∧\n      w "+i+" + carry w "+i+" ≤ 10 * carry w "+j+" + 9 at he");
    contains("initial low propagation rewrites "+i,first,"rw [hw"+i+",hwl"+i+"] at he");
    contains("initial low propagation conclusion "+j,first,"have hwl"+j+" : carry w "+j+" = 0 := by");
    equal("fixed low-nine recurrence "+i,Math.floor((9+0)/10),0);
    contains("initial backward propagation equation "+i,first,
      "change 10 * backCarry w N "+i+" ≤ w "+i+" + backCarry w N "+j+" ∧\n      w "+i+" + backCarry w N "+j+" ≤ 10 * backCarry w N "+i+" + 9 at he");
    contains("initial backward propagation rewrites "+i,first,"rw [hw"+i+",hwb"+j+"] at he");
    contains("initial backward propagation conclusion "+i,first,"have hwb"+i+" : backCarry w N "+i+" = 0 := by");
    equal("fixed back-nine recurrence "+i,Math.floor((9+0)/10),0);
    contains("actual NG column specialization "+i,first,
      "have he := ng_relation w N "+i+" hw (by omega) hwng");
    contains("normalized actual NG column equation "+i,first,
      "change y "+i+" + 10 * (carry w "+j+" + backCarry w N "+i+") =\n      2 * w "+i+" + carry w "+i+" + backCarry w N "+j+" at he");
    contains("complete NG arithmetic substitution "+i,first,
      "rw [hw"+i+",hwl"+j+",hwb"+i+",hwl"+i+",hwb"+j+"] at he");
    equal("fixed NG result eighteen "+i,2*9+0+0-10*(0+0),18);
  }
  contains("global initial clock is actual back0",first,
    "change carry w N = 0 at hwb0\n    exact hwb0");
  contains("same actual width for first successor",first,
    "have hww : nextWidth w N = N := by\n    unfold nextWidth\n    exact if_pos hwng");
  contains("same first successor admissibility",first,
    "have he := NormalizationBridge.admissible_next w N hw\n    rw [hww] at he\n    exact he");
  contains("first successor growth is derived",first,
    "OverflowNormalizationNine.outer_large_overflow y N hy (by omega)");
  const specs=[
    {name:"eighteens_to_nine_eighteens",row:"y",out:"z",base:[18,18,18,18],low:[0,1,1,1,1],back:[1,1,1,1],want:[9,18,18,18],bound:["large","large","large","large"],valuePrefix:"hy",lowPrefix:"hyl",backPrefix:"hyb",clock:"hyg"},
    {name:"nine_eighteens_to_ten_eight",row:"z",out:"a",base:[9,18,18,18],low:[0,0,1,1,1],back:[1,1,1,1],want:[10,8,18,18],bound:["nine","large","large","large"],valuePrefix:"hz",lowPrefix:"hzl",backPrefix:"hzb",clock:"hzg"},
    {name:"ten_eight_to_one_nine",row:"a",out:"p",base:[10,8,18,18],low:[0,1,0,1,1],back:[1,0,1,1],want:[1,9,17,18],bound:["large","small","large","large"],valuePrefix:"ha",lowPrefix:"hal",backPrefix:"hab",clock:"hag"}
  ];
  const arithmetic=[];
  for(const s of specs){
    const b=stages[s.name],q=s.row,r=s.out;
    const low=[0]; for(const n of s.base)low.push(Math.floor((n+low.at(-1))/10));
    jEqual("complete low-carry derivation "+q,low,s.low);
    const reflected=[];
    for(const innerBit of [0,1]){
      const back=Array(5);back[4]=innerBit;
      for(let j=3;j>=0;j--)back[j]=Math.floor((s.base[j]+back[j+1])/10);
      jEqual("reflected carries insensitive to free interior bit "+q+"/"+innerBit,back.slice(0,4),s.back);
      reflected.push({inner_bit:innerBit,back});
    }
    contains("outer actual growth formula "+q,b,
      "have he := next_column_overflow_outer "+q+" N (by omega) "+s.clock);
    contains("normalized outer actual growth formula "+q,b,
      "change "+r+" 0 + 10 * carry "+q+" 1 = "+q+" 0 + 1 at he");
    contains("outer exact substitutions "+q,b,
      "rw ["+s.lowPrefix+"1,"+s.valuePrefix+"0] at he");
    const result=[s.base[0]+1-10*low[1]];
    equal("fixed outer growth result "+q,result[0],s.want[0]);
    for(let j=1;j<=3;j++){
      const v=s.base[j]+s.base[j-1]+low[j]+s.back[j]-10*(low[j+1]+s.back[j-1]);
      result.push(v);equal("fixed interior growth result "+q+"/"+j,v,s.want[j]);
      contains("exact growth API specialization "+q+"/"+j,b,
        "have he := cascade_growth_relation "+q+" N "+j+" h"+q+" (by omega) (by omega) "+s.clock);
      contains("normalized growth equation "+q+"/"+j,b,
        "change "+r+" "+j+" + 10 * (carry "+q+" "+(j+1)+" + backCarry "+q+" N "+(j-1)+") =\n      "+q+" "+j+" + "+q+" "+(j-1)+" + carry "+q+" "+j+" + backCarry "+q+" N "+j+" at he");
      contains("complete fixed-growth substitution "+q+"/"+j,b,
        "rw ["+s.valuePrefix+j+","+s.valuePrefix+(j-1)+","+s.lowPrefix+(j+1)+","+s.backPrefix+(j-1)+","+s.lowPrefix+j+","+s.backPrefix+j+"] at he");
    }
    for(let j=0;j<4;j++){
      if(s.bound[j]==="nine")continue;
      const helper=s.bound[j]==="small"?"small_column_carries":"large_column_carries";
      contains("actual carried-column helper "+q+"/"+j,b,
        "have h"+q+"c"+j+" := "+helper+" "+q+" N "+j+" h"+q+" (by omega) (by omega)");
      contains("literal helper carry indices "+q+"/"+j,b,
        "change carry "+q+" "+(j+1)+" = "+low[j+1]+" ∧ backCarry "+q+" N "+j+" = "+s.back[j]+" at h"+q+"c"+j);
    }
    arithmetic.push({stage:s.name,input:s.base,low,reflected,clock:1,output:result});
  }
  const second=stages.eighteens_to_nine_eighteens;
  contains("outer nine successor back1 forced by interior eighteen",second,
    "(large_column_carries z (N+1) 1 hz (by omega) (by omega)).2");
  contains("outer nine successor actual back equation",second,
    "have hb := back_bounds z (N+1) 0 hz (by omega)");
  contains("outer nine successor uses actual9 and back1",second,"rw [hz0,hzb1] at hb");
  contains("outer nine successor has normalized actual global carry",second,
    "change 10 * carry z (N+1) ≤ 10 ∧ 10 ≤ 10 * carry z (N+1) + 9 at hb");
  equal("outer nine plus reflected one grows",Math.floor((9+1)/10),1);
  const third=stages.nine_eighteens_to_ten_eight;
  contains("third helper low0 actual definition",third,"have hzl0 : carry z 0 = 0 := rfl");
  contains("third helper low1 differs from global carry",third,"have hzl1 : carry z 1 = 0 := by");
  contains("third helper global growth passed explicitly",third,"(hzg : carry z N = 1)");
  contains("third helper actual back0 is global clock",third,
    "have hzb0 : backCarry z N 0 = 1 := by\n    change carry z N = 1\n    exact hzg");
  const fourth=stages.ten_eight_to_one_nine;
  contains("terminal clock from outer small theorem",fourth,
    "NormalizationBridge.outer_small_no_overflow p (N+1) hp (by omega)");
  contains("terminal width retains final nongrowth",fourth,
    "have hwp : nextWidth p (N+1) = N+1 := by\n    unfold nextWidth\n    exact if_pos hpng");
  for(const [s,q,out,adm,wn] of [
    [second,"y","z","hy","hwy"],
    [third,"z","a","hz","hwz"],
    [fourth,"a","p","ha","hwa"]
  ]){
    contains("exact growth width "+q,s,
      "have "+wn+" : nextWidth "+q+" N = N+1 := by\n    unfold nextWidth\n    exact if_neg (by omega)");
    contains("actual admissible successor "+out,s,
      "have he := NormalizationBridge.admissible_next "+q+" N "+adm+"\n    rw ["+wn+"] at he\n    exact he");
  }
  const name="physical_four_nines_small_fifth_forward";
  const header=head(source,name),bs=binders(header,name);
  equal("complete literal full6 public header",header,expectedHeader);
  equal("six explicit caller arguments",bs.length,6);
  jEqual("exact caller names",bs.map(x=>x.name),["w","N","hw","hN","hPrefix","hSmall"]);
  jEqual("exact caller types",bs.map(x=>norm(x.type)),[
    "Nat→Nat","Nat","AdmissibleNw","5≤N","[w0,w1,w2,w3]=[9,9,9,9]","w4≤8"
  ]);
  const pub=theoremBlock(source,name);
  equal("whole literal composition proof",pub.slice(pub.indexOf(" := by\n")+7),expectedProof);
  const resultTail=header.slice(header.indexOf("    carry w N"));
  equal("all complete result conjuncts",chain(resultTail).length,18);
  for(const [row,width,next] of [["y","N","N+1"],["z","(N+1)","N+2"],["a","(N+2)","N+3"],["p","(N+3)","N+3"]]){
    contains("same successor admissibility in public result "+row,header,"Admissible "+width+" "+row);
    contains("same successor exact width in public result "+row,header,"nextWidth "+row+" "+width+" = "+next);
  }
  contains("first call unchanged input small premise",pub,"four_nines_to_eighteens w N hw hN hPrefix hSmall");
  contains("second call consumes actual same y",pub,"eighteens_to_nine_eighteens y N hy (by omega) hYP");
  contains("third call consumes derived outer9 growth",pub,"nine_eighteens_to_ten_eight z (N+1) hz (by omega) hZP hzg");
  contains("fourth call consumes actual same a",pub,"ten_eight_to_one_nine a (N+2) ha (by omega) hAP");
  check("public domain has no growth/cut/selection premise",!bs.some(x=>/carry|Canonical|selected|backCarry/.test(x.type)));
  const fq=packet.module+"."+name;
  const expectedAudit="import "+packet.module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap\n"+
    "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\n"+
    "set_option maxHeartbeats 4000000\n\n"+
    header.replace("theorem "+name,"example")+" := by\n  exact "+fq+
    "\n    w N hw hN hPrefix hSmall\n\n#print axioms "+fq+"\n";
  equal("entire full6 imported literal audit",audit,expectedAudit);
  equal("full imported audit example count",[...audit.matchAll(/^example\b/gm)].length,1);
  equal("full source axiom request count",[...source.matchAll(/^#print axioms /gm)].length,1);
  equal("full imported audit axiom request count",[...audit.matchAll(/^#print axioms /gm)].length,1);
  jEqual("packet exact full endpoint arities",packet.arities,[6]);
  equal("packet full endpoint count",packet.full_endpoints,1);
  jEqual("all five clocks",packet.clocks,[0,1,1,1,0]);
  jEqual("all five widths",packet.widths,["N","N","N+1","N+2","N+3"]);
  jEqual("all five output prefixes",packet.prefixes,[[9,9,9,9],[18,18,18,18],[9,18,18,18],[10,8,18,18],[1,9,17,18]]);
  contains("prior cascade upper bit remains bound",cascade,"gamma ≤ 1");
  contains("prior cascade supplies exact small fifth column",cascade,"[9,9,9,9,4+gamma]");
  equal("prior maximum fifth coefficient",4+1,5);
  check("prior fifth coefficient implies current upper8",5<=8);
  equal("packet prior source binding",packet.prior_cascade.source,U.pin(cascade).git_blob);
  equal("packet prior packet binding",packet.prior_cascade.packet,"29e0d296e45ff2083885745764577371f0875d26");
  for(const k of ["native","host","provider_original_acquisition","ref_mutations"])equal("candidate "+k,packet[k],0);
  for(const [k,v] of Object.entries(input.operations))equal("independent operation "+k,v,0);
  equal("reviewer preparation history count",input.reviewer_preparation.length,1);
  equal("reviewer preparation not a source correction",input.reviewer_preparation[0].source_or_audit_change,false);
  findings.push(
    {id:"scope",detail:"One new Foundation-only full1/6 fixed-prefix transport; all four nextColumns rows are actual iterates of the same input."},
    {id:"caller",detail:"The complete caller contains only w,N,Admissible N w,5<=N,four initial nines,w4<=8. No growth, selected exit, occurrence, future-cover or uniform-smallness assumption is added."},
    {id:"small-fifth",detail:"The actual fifth coefficient bound and admissible carry bits force backCarry w N4=0, which propagates through the four nines to the actual global nongrowing clock."},
    {id:"low-chain",detail:"The zero low carry at0 propagates through the initial four nines. Four exact nongrowing balances yield four eighteens."},
    {id:"outer-nine",detail:"Growth of the intermediate outer-nine row uses its next coefficient18 and actual backCarry1=1. It is not inferred from the outer coefficient9 alone."},
    {id:"fixed-growth",detail:"The three growth updates are checked by exact public outer/interior equations with normalized actual low/back indices; their fixed outputs are [9,18,18,18],[10,8,18,18],[1,9,17,18]."},
    {id:"free-interior",detail:"The fixed large last coefficient removes dependence on the unused incoming reflected bit; both admissible bit values give the same required four reflected carries."},
    {id:"admissibility",detail:"Each successor uses public admissible_next and the independently derived same-row width; final outer1 proves nongrowth."},
    {id:"clocks-widths",detail:"The complete clock list is 0,1,1,1,0 at widths N,N,N+1,N+2,N+3."},
    {id:"private-visibility",detail:"All nine reused private helper declarations are literal local copies of the reviewed cascade; the new module calls no inaccessible imported private theorem."},
    {id:"api",detail:"All additional Foundation calls are public in the exact imported source; DecimalZeroGap is explicitly open in both source and audit."},
    {id:"composition",detail:"The four helper applications consume the same derived y,z,a witnesses and widths. All18 conclusion fields are retained in the full6 public endpoint."},
    {id:"audit",detail:"The entire imported example is reconstructed byte-for-byte from the complete public header, followed by the exact six-argument application and fully qualified axiom request."},
    {id:"prior-reuse",detail:"The independent338 cascade review is bound unchanged and not rerun. Its w4=4+gamma<=5 discharges this leaf's explicit <=8 premise for every prior beta/gamma arm."},
    {id:"limitations",detail:"No actual196 wrapper, reachability, selected exit, recurrence, contradiction, native compilation or observed axiom outcome is claimed."},
    {id:"reviewer-history",detail:"One checker-string assembly syntax error occurred before publication/execution; it was corrected without changing source/audit. The complete preparation record is retained."}
  );
  return {report:json({
    schema:"p196-four-nines-small-fifth-independent-review-v1",
    status:"PASS_SOURCE_ONLY_UNCOMPILED",module:packet.module,packet:pins.packet,
    source:U.pin(source),audit:U.pin(audit),checks_passed:checks.length,findings_count:findings.length,
    checks,findings,full_endpoint_table:[{name:fq,explicit_argument_count:bs.length,binders:bs,complete_public_header:header}],
    complete_literal_audit:audit,complete_public_proof:expectedProof,
    copied_helpers:copiedRecords,private_stage_declarations:stages,small_fifth_bound:smallFacts,
    correlated_fixed_arithmetic:arithmetic,public_foundation_api_bindings:api,
    prior_review_reused:{report:pins.cascade_review,reproduction:pins.cascade_reproduction,checks:338,findings:19,reexecuted:false},
    input_pins:pins,reviewer_preparation:input.reviewer_preparation,source_or_audit_corrections:[],
    operations:input.operations,
    verification_limit:"Independent exact source/API/math and portable JavaScript DATA review. No Lean elaboration, kernel or original native claim."
  })};

}
