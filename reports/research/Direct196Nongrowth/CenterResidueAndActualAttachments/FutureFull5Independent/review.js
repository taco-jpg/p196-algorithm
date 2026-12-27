function reviewFuturePrefix(I){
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


const PINS={
  "source": {
    "bytes": 16369,
    "sha256": "0e08b0207d579c03a59ad1410938f08636392a63758169cf006e0aea239090aa",
    "git_blob": "f73508414d8c72fc3285af14bd559b98bd1c5f58"
  },
  "audit": {
    "bytes": 1083,
    "sha256": "da407cda9c00d1fc29d102d85e337279b92929966fe364feb286cf76b1c216e8",
    "git_blob": "7a21dbc84c55973684b5f21426907ad7e6ca3e2b"
  },
  "endpoints": {
    "bytes": 2111,
    "sha256": "bcb2ba68f1640d184dfec8d271822e6f612e99862219db57235680dbc4ebaf84",
    "git_blob": "829a1a6ce817850cd3075c6f1cf22c0965ea6202"
  },
  "proof": {
    "bytes": 3709,
    "sha256": "5b02acd9a5a86670afaf55b7a565e441f98deb9d5eccbdd45a59698b7b180ce3",
    "git_blob": "7c890b51b0ef45dcb833c5f9a804ed339472126f"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "donor": {
    "bytes": 32984,
    "sha256": "7478045a037546e6ce39e0d8b9b4592733e0cc30ecca871c5862787eab34dbac",
    "git_blob": "52c63b8df32814d4783e935156b7c5f57dfe7978"
  },
  "baseline_review": {
    "bytes": 99286,
    "sha256": "b900adafef7e635fafbb8c7b72ab82f427bde672ae56a8b0ec25341813bd05ec",
    "git_blob": "b84f6f7ff322e8aae3392e2bb5bd85dc6b905a21"
  }
};

  const src=I.source,audit=I.audit,F=I.foundation,D=I.donor;
  const ep=JSON.parse(I.endpoints),proof=JSON.parse(I.proof),old=JSON.parse(I.baseline_review);
  const endpoint="physical_current_eight_third_prefix";
  const module="P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix";
  for(const [name,pin] of Object.entries(PINS)){
    equal("exact input "+name,JSON.stringify(U.pin(I[name])),JSON.stringify(pin));
  }
  equal("input schema",I.schema,"p196-independent-prefix-transport-review-input-v1");
  equal("candidate import",src.split("\n").filter(s=>s.startsWith("import ")).join("\n"),"import P196.Foundations.LychrelDigitSums");
  equal("audit import",audit.split("\n").filter(s=>s.startsWith("import ")).join("\n"),"import "+module);
  contains("source lexical carry scope",src,"open DecimalDigits FoldedDecimal DecimalZeroGap");
  contains("audit lexical carry scope",audit,"open DecimalDigits FoldedDecimal DecimalZeroGap");
  contains("exact namespace",src,"namespace "+module+"\n");
  for(const s of [src,audit])for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])contains("explicit option "+option,s,"set_option "+option);
  check("no proof escape in candidate",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(src));
  equal("one public theorem",src.split("\n").filter(x=>/^theorem /.test(x)).length,1);
  equal("eleven local private helpers",src.split("\n").filter(x=>/^private theorem /.test(x)).length,11);
  equal("source-only endpoint status",ep.status,"SOURCE_ONLY_UNCOMPILED");
  equal("metadata import",JSON.stringify(ep.imports),JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
  equal("metadata source",JSON.stringify(ep.source),JSON.stringify(PINS.source));
  equal("metadata audit",JSON.stringify(ep.audit),JSON.stringify(PINS.audit));
  equal("baseline donor pin",JSON.stringify(old.source),JSON.stringify(PINS.donor));
  equal("baseline source review count",old.passed,313);
  equal("baseline finding count",old.findings.length,18);
  equal("baseline source-only status",old.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  const helperNames=["ng_emission","ng_relation","low_bounds","back_bounds","low_bit","back_bit","small_column_carries","large_column_carries"];
  const helperRecords=[];
  for(const n of helperNames){
    const current=theoremBlock(src,n),prior=theoremBlock(D,n);
    equal("whole literal local helper "+n,current,prior);
    check("helper local private "+n,current.startsWith("private theorem "+n));
    helperRecords.push({name:n,current:U.pin(current),donor:U.pin(prior),complete_declaration:current});
  }
  function proofHeader(text,name){
    const block=theoremBlock(text,name),end=block.indexOf(" := by");
    if(end<0)throw Error("Missing proof terminator "+name);
    return block.slice(0,end).trimEnd();
  }
  const header=proofHeader(src,endpoint);
  const bs=binders(header,endpoint);
  equal("exact five public names",JSON.stringify(bs.map(x=>x.name)),JSON.stringify(["d","L","hd","hL","hPrefix"]));
  equal("exact five public types",JSON.stringify(bs.map(x=>norm(x.type))),JSON.stringify([
    "Nat→Nat","Nat","AdmissibleLd","8≤L","[d0,d1,d2,d3,d4,d5,d6,d7]=[1,7,15,11,6,14,9,1]"
  ]));
  equal("metadata complete header",ep.endpoints[0].full_type,header);
  equal("metadata endpoint count",ep.endpoints.length,1);
  equal("metadata full arity",ep.endpoints[0].argument_count,5);
  equal("metadata five ordered names",JSON.stringify(ep.endpoints[0].arguments),JSON.stringify(bs.map(x=>x.name)));
  const options="open DecimalDigits FoldedDecimal DecimalZeroGap\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
  const expectedAudit="import "+module+"\n"+options+header.replace("theorem "+endpoint,"example")+" := by\n  exact "+module+"."+endpoint+" d L hd hL hPrefix\n\n#print axioms "+module+"."+endpoint+"\n";
  equal("whole literal imported audit",audit,expectedAudit);
  contains("source axiom query",src,"#print axioms "+endpoint+"\n");
  const resultHeader=header.slice(header.indexOf("    let u :="));
  const expectedResult=[
    "    let u := nextColumns d L",
    "    let r := nextColumns u L",
    "    let q := nextColumns r L",
    "    carry d L = 0 ∧ Admissible L u ∧ carry u L = 0 ∧",
    "    Admissible L r ∧ carry r L = 0 ∧ Admissible L q ∧ carry q L = 1 ∧",
    "    [u 0,u 1,u 2,u 3,u 4,u 5,u 6] = [2,15,11,3,14,8,9] ∧",
    "    u 7 = 3 + backCarry d L 8 ∧ 3 ≤ u 7 ∧ u 7 ≤ 4 ∧",
    "    [r 0,r 1,r 2,r 3,r 4,r 5,r 6] = [5,11,3,8,8,17,18] ∧",
    "    [q 0,q 1,q 2,q 3,q 4,q 5] = [11,2,7,16,17,15]"
  ].join("\n");
  equal("entire independent expected result",resultHeader,expectedResult);
  const primitiveNames=["column_equation","output_bounded","carry_bounded","back_column_equation","admissible_next","outer_small_no_overflow","outer_large_overflow"];
  const primitiveRecords=[];
  for(const n of primitiveNames){
    const b=theoremBlock(F,n);check("public Foundation API "+n,b.startsWith("theorem "+n));
    primitiveRecords.push({name:n,complete_declaration:b,pin:U.pin(b)});
  }
  contains("actual carry recursion",F,"def carry (q : Nat → Nat) : Nat → Nat");
  contains("actual nongrowing nextColumns",F,"if carry q L = 0 then columnSum (output q) L i");
  contains("actual nextWidth",F,"if carry q L = 0 then L else L + 1");
  contains("actual reflected carry",F,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
  contains("actual reflected output",F,"def backOutput (q : Nat → Nat) (L i : Nat) : Nat := output q (L - 1 - i)");
  contains("actual admissibility symmetry",F,"(∀ i, i < L → q i = q (L - 1 - i))");
  contains("qualified nongrowth namespace",F,"namespace NormalizationBridge");
  contains("qualified growth namespace",F,"namespace OverflowNormalizationNine");
  contains("no larger hidden width",header,"(hL : 8 ≤ L)");
  const stages=[
    {name:"first_nongrowing_prefix",q:"d",out:"u",ha:"hd",ng:"hdng",small:[0,1,4,7],large:[2,3,5],prefix:[1,7,15,11,6,14,9,1],result:[2,15,11,3,14,8,9],limit:8},
    {name:"second_nongrowing_prefix",q:"u",out:"r",ha:"hu",ng:"hung",small:[0,3,5,7],large:[1,2,4],prefix:[2,15,11,3,14,8,9],result:[5,11,3,8,8,17,18],limit:7},
    {name:"third_nongrowing_prefix",q:"r",out:"q",ha:"hr",ng:"hrng",small:[0,2,3,4],large:[1,5,6],prefix:[5,11,3,8,8,17,18],result:[11,2,7,16,17,15],limit:6}
  ];
  for(const st of stages){
    const block=theoremBlock(src,st.name);
    contains(st.name+" actual next row",block,"let "+st.out+" := nextColumns "+st.q+" L");
    contains(st.name+" clock derived from actual head",block,"NormalizationBridge.outer_small_no_overflow "+st.q+" L "+st.ha+" (by omega)");
    contains(st.name+" actual zero lower carry",block,"have h"+st.q+"l0 : carry "+st.q+" 0 = 0 := rfl");
    contains(st.name+" nextWidth proof",block,"have hw"+st.q+" : nextWidth "+st.q+" L = L := by\n    unfold nextWidth\n    exact if_pos "+st.ng);
    contains(st.name+" canonical admissible transport",block,"have h := NormalizationBridge.admissible_next "+st.q+" L "+st.ha+"\n    rw [hw"+st.q+"] at h\n    exact h");
    for(const [kind,indices,val] of [["small",st.small,0],["large",st.large,1]]){
      for(const i of indices){
        contains(st.name+" "+kind+" actual column "+i,block,kind+"_column_carries "+st.q+" L "+i+" "+st.ha+" (by omega) (by omega)");
        contains(st.name+" numeral-normalized carry pair "+i,block,"change carry "+st.q+" "+(i+1)+" = "+val+" ∧ backCarry "+st.q+" L "+i+" = "+val+" at hc"+st.q+i);
      }
    }
    for(let i=0;i<st.limit;i++){
      contains(st.name+" exact NG call "+i,block,"have he := ng_relation "+st.q+" L "+i+" "+st.ha+" (by omega) "+st.ng);
      const eq="change "+st.out+" "+i+" + 10 * (carry "+st.q+" "+(i+1)+" + backCarry "+st.q+" L "+i+") =\n      2 * "+st.q+" "+i+" + carry "+st.q+" "+i+" + backCarry "+st.q+" L "+(i+1)+" at he";
      contains(st.name+" typed low/reflected indices "+i,block,eq);
      const rwNames=["h"+st.q+i,"h"+st.q+"l"+(i+1),"h"+st.q+"b"+i,"h"+st.q+"l"+i];
      if(!(st.q==="d"&&i===7))rwNames.push("h"+st.q+"b"+(i+1));
      contains(st.name+" exact same carry rewrites "+i,block,"rw ["+rwNames.join(",")+"] at he");
    }
  }
  for(const q of ["d","u"]){
    const b=theoremBlock(src,q==="d"?"first_nongrowing_prefix":"second_nongrowing_prefix");
    contains("actual nine lower carry "+q,b,"change 10 * carry "+q+" 7 ≤ "+q+" 6 + carry "+q+" 6 ∧\n      "+q+" 6 + carry "+q+" 6 ≤ 10 * carry "+q+" 7 + 9 at h");
    contains("actual nine reflected carry "+q,b,"change 10 * backCarry "+q+" L 6 ≤ "+q+" 6 + backCarry "+q+" L 7 ∧\n      "+q+" 6 + backCarry "+q+" L 7 ≤ 10 * backCarry "+q+" L 6 + 9 at h");
  }
  contains("D boundary bit is bounded, not selected",src,"have hb8 := back_bit d L 8 hd");
  contains("Q actual growth API",src,"OverflowNormalizationNine.outer_large_overflow q L hq (by omega)");
  const pub=theoremBlock(src,endpoint);
  contains("first actual row invocation",pub,"obtain ⟨hdng,hu,hU,hU7,hUlo,hUhi⟩ := first_nongrowing_prefix d L hd hL hPrefix");
  contains("second actual row invocation",pub,"obtain ⟨hung,hr,hR⟩ := second_nongrowing_prefix u L hu hL hU (by omega)");
  contains("third actual row invocation",pub,"obtain ⟨hrng,hq,hqg,hQ⟩ := third_nongrowing_prefix r L hr hL hR");
  contains("all thirteen result fields retained",pub,"exact ⟨hdng,hu,hung,hr,hrng,hq,hqg,hU,hU7,hUlo,hUhi,hR,hQ⟩");
  equal("private stage sizes",JSON.stringify(stages.map(st=>binders(proofHeader(src,st.name),st.name).length)),JSON.stringify([5,6,5]));

  // Affine identities in three actual bounded reflected bits; no assignments are enumerated.
  const A=n=>[n,0,0,0],variable=i=>[0,...[1,2,3].map(j=>+(j===i))];
  const add=(a,b)=>a.map((x,i)=>x+b[i]),scale=(n,a)=>a.map(x=>n*x),sub=(a,b)=>add(a,scale(-1,b));
  const range=a=>[a[0]+a.slice(1).reduce((s,x)=>s+Math.min(x,0),0),a[0]+a.slice(1).reduce((s,x)=>s+Math.max(x,0),0)];
  const arithmetic=[];
  function quotient(label,a){
    const [lo,hi]=range(a),q=Math.floor(lo/10);
    check(label+" nonnegative numerator",lo>=0,{affine:a,range:[lo,hi]});
    check(label+" unique bounded quotient",q===Math.floor(hi/10),{range:[lo,hi],quotient:q});
    check(label+" bit result",q===0||q===1,q);
    arithmetic.push({label,numerator:a,range:[lo,hi],quotient:q});
    return A(q);
  }
  function row(label,q,boundary,limit){
    const low=[A(0)],back=Array(q.length+1);
    for(let i=0;i<q.length;i++)low.push(quotient(label+" low"+(i+1),add(q[i],low[i])));
    back[q.length]=boundary;
    for(let i=q.length-1;i>=0;i--)back[i]=quotient(label+" back"+i,add(q[i],back[i+1]));
    const out=[];
    for(let i=0;i<limit;i++){
      const value=sub(add(add(scale(2,q[i]),low[i]),back[i+1]),scale(10,add(low[i+1],back[i])));
      const [lo,hi]=range(value);check(label+" emitted coefficient bound "+i,lo>=0&&hi<=18,{affine:value,range:[lo,hi]});out.push(value);
      const forward=sub(add(q[i],low[i]),scale(10,low[i+1]));
      const reflected=sub(add(q[i],back[i+1]),scale(10,back[i]));
      equal(label+" independent emission cancellation "+i,JSON.stringify(add(forward,reflected)),JSON.stringify(value));
    }
    return {name:label,coefficients:q,lower:low,reflected:back,emitted:out};
  }
  const d=row("D",[1,7,15,11,6,14,9,1].map(A),variable(1),8);
  for(let i=0;i<7;i++)equal("independent U coefficient "+i,JSON.stringify(d.emitted[i]),JSON.stringify(A([2,15,11,3,14,8,9][i])));
  equal("independent exact free U7",JSON.stringify(d.emitted[7]),JSON.stringify(add(A(3),variable(1))));
  equal("independent U7 bounds",JSON.stringify(range(d.emitted[7])),JSON.stringify([3,4]));
  const u=row("U",d.emitted,variable(2),7);
  for(let i=0;i<7;i++)equal("independent R coefficient "+i,JSON.stringify(u.emitted[i]),JSON.stringify(A([5,11,3,8,8,17,18][i])));
  const r=row("R",u.emitted,variable(3),6);
  for(let i=0;i<6;i++)equal("independent Q coefficient "+i,JSON.stringify(r.emitted[i]),JSON.stringify(A([11,2,7,16,17,15][i])));
  for(const [name,a]of [["D",d.coefficients[0]],["U",u.coefficients[0]],["R",r.coefficients[0]]])check("actual small-head clock "+name,range(a)[1]<=8,range(a));
  check("actual large-head clock Q",range(r.emitted[0])[0]>=10,range(r.emitted[0]));
  equal("retained clocks0001",JSON.stringify([d.reflected[0][0],u.reflected[0][0],r.reflected[0][0],1]),JSON.stringify([0,0,0,1]));
  check("all source point indices fit original room",Math.max(...stages.flatMap(st=>[...st.small,...st.large,...Array.from({length:st.limit},(_,i)=>i)]))===7);
  equal("proof metadata D prefix",JSON.stringify(proof.proof_stages[0].prefix),JSON.stringify([1,7,15,11,6,14,9,1]));
  equal("proof metadata free actual boundary",proof.proof_stages[0].free_boundary,"backCarry d L 8");
  for(let i=0;i<3;i++)equal("proof metadata stage output "+i,JSON.stringify(proof.proof_stages[i].result),JSON.stringify(stages[i].result));
  const findingTexts=[
    "The public interface has exactly d,L,Admissible L d,8<=L,and the eight-coefficient prefix; no extra carry, history, growth, future-Q or width premise.",
    "The sole import is accepted Foundation source8a865. All eight52c helper declarations are copied locally and byte-exact, so no private imported name is used.",
    "Both source and audit explicitly open DecimalZeroGap, covering every bare backCarry/backOutput occurrence.",
    "The complete public type is extracted through its proof terminator, retaining all three let-bound actual nextColumns rows; the full imported example is byte-exact.",
    "The D prefix forces lower carries0,0,0,1,1,0,1,1,0 and reflected carries0,0,1,1,0,1,0,0; the actual reflected carry at8 remains free.",
    "D6=9 uses actual low6=1 and reflected7=0. Low7=1 and reflected6=0 follow from precise bounds with normalized numeric indices.",
    "The first emitted row retains U7=3+backCarry D L8 and the entire3..4 range; no particular value is chosen.",
    "U7<=4 forces reflected U7=0 for every actual deeper reflected bit. This supplies the same U6=9 equations and R6=18.",
    "All three admissibility transports invoke public admissible_next and rewrite actual nextWidth with the just-derived nongrowth clock.",
    "R5=17 and R6=18 large-column carries force Q5=15, without an extra neighbor constraint.",
    "Q0=11 and Admissible L Q invoke qualified public outer_large_overflow, yielding clocks0001.",
    "Every specialized NG equation has an explicit change to literal carry indices before omega.",
    "The final tuple retains all thirteen conjuncts in order, including admissibility, clocks and the unfixed U7 relation.",
    "Independent arithmetic uses affine identities and interval quotient bounds for universally bounded actual bits. It performs no assignment enumeration, graph replay, word search or finite realization.",
    "The prior313+18 donor review is bound and reused, not rerun. The source author84+14 checker and its eight-assignment DATA were not executed.",
    "This is conditional prefix transport, with no actual196 occurrence, return cycle, contradiction or reachability assertion.",
    "No Lean compilation, same-object replay, kernel audit, native intake, host access, ref mutation or activation occurred. Native verification remains separate."
  ];
  findingTexts.forEach((text,i)=>findings.push({id:i+1,text}));
  const report={
    schema:"p196-independent-future-prefix-source-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    reviewer:{logical_agent:"verification_route",serotine_agent:387,role:"auditor"},
    packet:{git_blob:"cfa2f2f463c6fbf28f9a4573d9a498df34baf0aa",bytes:395627,sha256:"410cb6fd5bbdab3bdacfda0eb173aebde91b6ff35ccb73b0d5295eb122d75f5e",whole_packet_refetched:false,raw_source_transfer_event:10476},
    passed:checks.length,findings,checks,input_components:PINS,source:PINS.source,audit:PINS.audit,
    complete_public_header:header,complete_literal_audit:audit,copied_helpers:helperRecords,foundation_apis:primitiveRecords,
    independent_symbolic_transport:{variables:["beta=backCarry d L8","gamma=backCarry U L8","delta=backCarry R L7"],each_variable_bounds:[0,1],basis:"constant,beta,gamma,delta",rows:[d,u,r],quotient_certificates:arithmetic,enumerations:0,model_searches:0},
    reused_review:{report:PINS.baseline_review,passed:313,findings:18,reexecuted:false},
    reviewer_preparation:{inherited_header_splitter_not_used:"First top-level := belongs to a let. This review binds the exact := by terminator.",candidate_modified:false},
    execution_scope:{cloud_data_only:true,source_author_checker_runs:0,census_runs:0,native_runs:0,host_calls:0,provider_original_reads:0,ref_mutations:0},
    qualification:"Source/API/math and exact-type review with independently reproduced affine necessary relations. This is not a Lean compile, replay or kernel audit. No candidate/source byte changed."
  };
  return {report:json(report)};

}
