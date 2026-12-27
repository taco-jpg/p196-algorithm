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

function reviewNinthColumnObstruction(input){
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



  function pinRecord(name,raw,pin){
    const got=U.pin(raw);
    for(const k of ["bytes","sha256","git_blob"])equal(name+" "+k,got[k],pin[k]);
    return got;
  }
  function jEqual(name,a,b){equal(name,JSON.stringify(a),JSON.stringify(b));}
  function header(src,name){
    const block=theoremBlock(src,name),i=block.indexOf(" := by");
    check("explicit complete header delimiter "+name,i>=0);
    return block.slice(0,i).trimEnd();
  }
  function api(name,scope){
    const hits=[...foundation.matchAll(new RegExp("^theorem "+name+"\\b","gm"))];
    equal("public Foundation API "+name,hits.length,1);
    const p=hits[0].index;
    check("public exact namespace "+scope+"."+name,
      foundation.lastIndexOf("namespace "+scope+"\n",p)>foundation.lastIndexOf("end "+scope+"\n",p));
    const block=theoremBlock(foundation,name);
    return {name:scope+"."+name,pin:U.pin(block),complete_declaration:block};
  }
  equal("independent input schema",input.schema,"p196-ninth-column-obstruction-independent-input-v1");
  const allPins={};
  for(const [path,f] of Object.entries(input.files))allPins[path]=pinRecord("raw input "+path,f.raw,f.pin);
  const p=JSON.parse(input.files.packet.raw);
  equal("current packet",allPins.packet.git_blob,"f4a19ee403798732f0699bfa467cf5809301b229");
  equal("source-only pending label preserved",p.status,"SOURCE_ONLY_UNCOMPILED_INDEPENDENT_REVIEW_PENDING");
  equal("packet module",p.module,"P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction");
  equal("complete packet member count",p.files.length,12);
  const paths=new Set();
  for(const m of p.files){
    check("unique packet member "+m.path,!paths.has(m.path));paths.add(m.path);
    const f=input.files[m.path];check("complete packet member held "+m.path,!!f);
    pinRecord("manifest member "+m.path,f.raw,m);
  }
  const source=input.files["GroupThreeXWholeWordPredecessorObstruction.lean"].raw;
  const audit=input.files["ImportedAudit.lean"].raw;
  const metadata=JSON.parse(input.files["ENDPOINTS.json"].raw);
  const build=JSON.parse(input.files["BUILD_INPUTS.json"].raw);
  const provenance=JSON.parse(input.files["PROVENANCE.json"].raw);
  const authorHistory=JSON.parse(input.files["AUTHOR_HISTORY.json"].raw);
  const reproduction=JSON.parse(input.files["REPRODUCTION.json"].raw);
  const parent=build.parent_source_raw,foundation=build.foundation_raw;
  const prior=JSON.parse(input.files["FIRST_SIX_INDEPENDENT.json"].raw);
  const finite=JSON.parse(input.files["FINITE_HISTORY_INDEPENDENT.json"].raw);
  pinRecord("candidate source",source,p.source);pinRecord("candidate audit",audit,p.audit);
  pinRecord("candidate endpoint metadata",input.files["ENDPOINTS.json"].raw,p.endpoint_metadata);
  equal("fixed new source",U.pin(source).git_blob,"0d7de2c1a20d5954dca44f97fa33f4044b2cbe5a");
  equal("fixed new audit",U.pin(audit).git_blob,"0fcd49d085605f731d8e74ec02538bedc2262489");
  equal("author complete source text binding",build.source_template,source);
  equal("author complete audit text binding",build.audit_template,audit);
  const boundInputs={
    parent_source:build.parent_source_raw,parent_audit:build.parent_audit_raw,
    parent_metadata:build.parent_metadata_raw,foundation:build.foundation_raw,
    target_source:build.target_source_raw,whole_word_report:build.whole_word_report_raw,
    whole_word_reproduction:build.whole_word_reproduction_raw
  };
  for(const [name,raw] of Object.entries(boundInputs)){
    pinRecord("complete bound authority "+name,raw,build.pins[name]);
    pinRecord("provenance bound authority "+name,raw,provenance.pins[name]);
  }
  equal("exact Foundation authority",U.pin(foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  equal("first-six exact source",U.pin(parent).git_blob,"e5731216bd821564a1c704d19e0362e6a25922c5");
  equal("fixed finite certificate source",U.pin(build.target_source_raw).git_blob,"bf3b7bb391e4293f2223af0a4dc50c61a03200dc");
  equal("first-six independent report authority",allPins["FIRST_SIX_INDEPENDENT.json"].git_blob,"e992122ba90140420aa86f7f903f39384593344d");
  equal("first-six peer233 reused",prior.passed,233);equal("first-six peer14 findings reused",prior.findings_count,14);
  equal("first-six peer no failures",prior.failed,0);
  pinRecord("peer233 source identity",parent,prior.source);
  pinRecord("peer233 audit identity",build.parent_audit_raw,prior.audit);
  equal("finite peer586 reused",finite.checks_passed,586);
  equal("finite peer18 findings reused",finite.findings_count,18);
  equal("finite peer exact authority",allPins["FINITE_HISTORY_INDEPENDENT.json"].git_blob,"735c78778a26da74cbac22ada48c74e20b139d71");
  pinRecord("finite peer source identity",build.target_source_raw,finite.source);
  for(const m of reproduction.expected_outputs)pinRecord("author reproduction output only bound "+m.path,input.files[m.path].raw,m);
  pinRecord("author reproduction builder only bound",input.files["build_source.js"].raw,reproduction.builder);
  pinRecord("author reproduction inputs only bound",input.files["BUILD_INPUTS.json"].raw,reproduction.input);
  jEqual("sole literal import",[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),
    ["P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor"]);
  jEqual("parent literal Foundation import",[...parent.matchAll(/^import (.+)$/gm)].map(m=>m[1]),
    ["P196.Foundations.LychrelDigitSums"]);
  contains("lexical carry scope source",source,"open DecimalDigits FoldedDecimal DecimalZeroGap\n");
  contains("public parent namespace source",source,"open P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor\n");
  contains("lexical carry scope audit",audit,"open DecimalDigits FoldedDecimal DecimalZeroGap\n");
  for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){
    contains("source option "+opt,source,"set_option "+opt+"\n");
    contains("audit option "+opt,audit,"set_option "+opt+"\n");
  }
  const clean=source.replace(/\/-[\s\S]*?-\//g,"");
  check("no holes axioms native_decide or unsafe",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(clean));
  equal("three public declarations",[...source.matchAll(/^theorem /gm)].length,3);
  equal("eleven local private declarations",[...source.matchAll(/^private theorem /gm)].length,11);
  const helperNames=["ng_emission","ng_relation","low_bounds","back_bounds","low_bit","back_bit","g_relation"];
  jEqual("exact helper inventory",build.helper_names,helperNames);
  const helperBindings=[];
  for(const n of helperNames){
    const current=theoremBlock(source,n),old=theoremBlock(parent,n);
    equal("literal parent private helper "+n,current,old);
    const binding=provenance.helper_bindings.find(x=>x.name===n);
    check("provenance helper record "+n,!!binding);
    pinRecord("whole helper pin "+n,current+"\n",binding.pin);
    helperBindings.push({name:n,pin:U.pin(current),donor:U.pin(parent)});
  }
  const apiBindings=[
    api("folded_emission_overflow","FoldedDecimal"),
    api("column_equation","DecimalDigits"),
    api("back_column_equation","DecimalZeroGap"),
    api("carry_bounded","DecimalDigits"),
    api("canonical_exists","DecimalDigits"),
    api("canonical_admissible","NormalizationBridge"),
    api("representation_next","FoldedDecimal"),
    api("decimalLength_of_canonical","DecimalQuantitativeMass"),
    api("same_width_step_eq_iff_pair_sums","ReverseAddInverse")
  ];
  const emission=theoremBlock(source,"g_emission");
  same("complete new growing-emission helper",emission,
    "private theorem g_emission (q : Nat → Nat) (L i : Nat)\n"+
    "    (hi0 : 0 < i) (hi : i < L) (hg : carry q L = 1) :\n"+
    "    nextColumns q L i = output q i + backOutput q L (i-1) := by\n"+
    "  have he := folded_emission_overflow q L i hi hg\n"+
    "  have hm : L-i < L := by omega\n"+
    "  have hind : L-1-(i-1) = L-i := by omega\n"+
    "  simpa only [output, backOutput, extended, if_pos hm, hind] using he");
  contains("exact public emission definition",foundation,
    "nextColumns q L i =\n      (q i + carry q i) % 10 + extended q L (L - i)");
  contains("backOutput actual reflected index",foundation,
    "def backOutput (q : Nat → Nat) (L i : Nat) : Nat := output q (L - 1 - i)");
  const ng=theoremBlock(source,"ng_ninth_positive"),g=theoremBlock(source,"g_ninth_positive");
  const combined=theoremBlock(source,"positive_ninth");
  for(const [name,b] of [["ng",ng],["g",g]]){
    contains(name+" exact ninth interior room",b,"(hL : 9 ≤ L)");
    contains(name+" actual successor6=13",b,"(hNext6 : nextColumns q L 6 = 13)");
    contains(name+" actual successor7=5",b,"(hNext7 : nextColumns q L 7 = 5)");
    contains(name+" derived positive ninth",b,"0 < nextColumns q L 8 := by");
    contains(name+" actual low7 bit bound",b,"have hl7 := low_bit q L 7 ha (by omega)");
    contains(name+" actual reflected7 bit bound",b,"have hb7 := back_bit q L 7 ha");
    contains(name+" actual low8 bit bound",b,"have hl8 := low_bit q L 8 ha (by omega)");
    contains(name+" actual reflected8 bit bound",b,"have hb8 := back_bit q L 8 ha");
    contains(name+" normalized column6 low equation",b,
      "change 10 * carry q 7 ≤ q 6 + carry q 6 ∧\n    q 6 + carry q 6 ≤ 10 * carry q 7 + 9 at hf6");
    contains(name+" normalized column6 reflected equation",b,
      "change 10 * backCarry q L 6 ≤ q 6 + backCarry q L 7 ∧\n    q 6 + backCarry q L 7 ≤ 10 * backCarry q L 6 + 9 at hb6");
  }
  for(const i of [6,7,8]){
    const j=i+1;
    contains("NG actual balance specialization "+i,ng,"have he"+i+" := ng_relation q L "+i+" ha (by omega) hg");
    contains("NG literal balance index normalization "+i,ng,
      "change nextColumns q L "+i+" + 10 * (carry q "+j+" + backCarry q L "+i+") =\n    2 * q "+i+" + carry q "+i+" + backCarry q L "+j+" at he"+i);
    contains("NG literal low index normalization "+i,ng,
      "change 10 * carry q "+j+" ≤ q "+i+" + carry q "+i+" ∧\n    q "+i+" + carry q "+i+" ≤ 10 * carry q "+j+" + 9 at hf"+i);
  }
  contains("NG source derives exact6 ports",ng,"have hs6 : q 6 = 16 ∧ carry q 7 = 1 ∧ backCarry q L 7 = 1 := by omega");
  contains("NG source derives exact7 ports",ng,"have hs7 : q 7 = 12 ∧ carry q 8 = 1 ∧ backCarry q L 8 = 0 := by omega");
  contains("NG column8 has complete outgoing low bound",ng,"have hl9 := low_bit q L 9 ha (by omega)");
  contains("NG column8 leaves reflected9 bit free",ng,"have hb9 := back_bit q L 9 ha");
  const algebra={notation:"a_i=carry q i, b_i=backCarry q L i, r_i=nextColumns q L i",nongrowing:[],growing:[]};
  for(const a7 of [0,1]){
    const b7=1,q6=11+5*a7;
    equal("NG6 parity and balance branch "+a7,13+10*(a7+1),2*q6+b7);
    const lowValid=10*a7<=q6&&q6<=10*a7+9;
    equal("NG6 low consistency branch "+a7,lowValid,a7===1);
    algebra.nongrowing.push({column:6,a7,b7,q6,low_consistent:lowValid,reason:a7?"unique possible ports":"q6=11 contradicts low7=0"});
  }
  for(const a8 of [0,1]){
    const b8=0,q7=7+5*a8;
    equal("NG7 parity and balance branch "+a8,5+10*(a8+1),2*q7+1+b8);
    const backValid=10<=q7+b8&&q7+b8<=19;
    equal("NG7 reflected consistency branch "+a8,backValid,a8===1);
    algebra.nongrowing.push({column:7,a8,b8,q7,reflected_consistent:backValid,reason:a8?"unique possible ports":"q7=7 contradicts back7=1"});
  }
  for(const a9 of [0,1]){
    const minQ8=a9?9:0,minR8=2*minQ8+1-10*a9;
    check("NG8 positive for either actual low9 bit "+a9,minR8>0,{a9,minQ8,minR8,free_b9:[0,1]});
    algebra.nongrowing.push({column:8,a9,minQ8,minR8,formula:"r8=2*q8+1+b9-10*a9",basis:a9?"low bound q8+1>=10":"q8>=0",free_b9:[0,1]});
  }
  contains("G actual sixth balance",g,
    "change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 5) =\n    q 6 + q 5 + carry q 6 + backCarry q L 6 at he6");
  contains("G source derives exact sixth coefficient",g,"have hs6 : q 6 = 3 ∧ carry q 7 = 0 := by omega");
  contains("G normalized seventh balance",g,
    "change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 6) =\n    q 7 + q 6 + carry q 7 + backCarry q L 7 at he7");
  contains("G actual seventh reflected output equation",g,
    "change backOutput q L 7 + 10 * backCarry q L 7 =\n    q 7 + backCarry q L 8 at hbOut7");
  contains("G positive reflected seventh output",g,"have hPositive : 0 < backOutput q L 7 := by omega");
  contains("G actual ninth-emission application",g,"have he8 := g_emission q L 8 (by omega) (by omega) hg");
  contains("G ninth-emission same actual output",g,
    "change nextColumns q L 8 = output q 8 + backOutput q L 7 at he8");
  for(const a7 of [0,1]){
    const q6=3+10*a7;
    equal("G6 normalized balance branch "+a7,13+10*a7,q6+9+1);
    const backCanFit=q6<=9;
    equal("G6 back6=0 feasibility branch "+a7,backCanFit,a7===0);
    algebra.growing.push({column:6,a7,q6,back6:0,free_b7:[0,1],feasible:backCanFit,reason:a7?"q6>=13 contradicts reflected upper9":"q6=3 and low7=0"});
  }
  for(const a8 of [0,1])for(const b7 of [0,1]){
    const q7=2+10*a8-b7,minBack=2+10*a8-11*b7,maxBack=minBack+1;
    equal("G7 exact balance branch "+a8+"/"+b7,5+10*a8,q7+3+b7);
    equal("G7 reflected equation branch "+a8+"/"+b7,minBack+10*b7,q7);
    check("G7 positive or impossible nonnegative output "+a8+"/"+b7,minBack>0||maxBack<0,{a8,b7,minBack,maxBack});
    algebra.growing.push({column:7,a8,b7,q7,backOutput7_min:minBack,backOutput7_max:maxBack,free_b8:[0,1],kind:maxBack<0?"impossible negative Nat output":"strictly positive reflected output"});
  }
  contains("combined exact first-six public call NG",combined,
    "nongrowing_predecessor_prefix q L ha (by omega) hg hp6");
  contains("combined exact first-six public call G",combined,
    "growing_predecessor_prefix q L ha (by omega) hgOne hp6");
  contains("complete actual global binary split",combined,
    "have hCarry := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)\n  by_cases hg : carry q L = 0");
  contains("nongrowing actual low6 projection",combined,
    "have hLow6 := congrArg (fun xs : List Nat => xs[6]!) hOld.2.1\n    change carry q 6 = 0 at hLow6");
  contains("nongrowing actual back6 projection",combined,
    "have hBack6 := congrArg (fun xs : List Nat => xs[6]!) hOld.2.2\n    change backCarry q L 6 = 1 at hBack6");
  contains("growing exact q5 projection",combined,
    "have hQ5 := congrArg (fun xs : List Nat => xs[5]!) hOld.2.1\n    change q 5 = 9 at hQ5");
  contains("growing exact low6 projection",combined,
    "have hLow6 := congrArg (fun xs : List Nat => xs[6]!) hOld.2.2.1\n    change carry q 6 = 1 at hLow6");
  for(const k of [5,6])contains("growing exact actual back"+k+" projection",combined,
    "have hBack"+k+" := congrArg (fun xs : List Nat => xs["+k+"]!) hOld.2.2.2.1\n    change backCarry q L "+k+" = 0 at hBack"+k);
  contains("NG complete new helper application",combined,
    "exact ng_ninth_positive q L ha hL hg hLow6 hBack6 hn6 hn7");
  contains("G complete new helper application",combined,
    "exact g_ninth_positive q L ha hL hgOne hQ5 hLow6 hBack5 hBack6 hn6 hn7");
  const parentHeaders={};
  for(const name of ["nongrowing_predecessor_prefix","growing_predecessor_prefix"]){
    parentHeaders[name]=header(parent,name);
    equal("reused full6 API "+name,binders(parentHeaders[name],name).length,6);
  }
  const ngResult=parentHeaders.nongrowing_predecessor_prefix.slice(parentHeaders.nongrowing_predecessor_prefix.indexOf(" :\n")+3);
  const gResult=parentHeaders.growing_predecessor_prefix.slice(parentHeaders.growing_predecessor_prefix.indexOf(" :\n")+3);
  equal("NG public result3 conjunctions",chain(ngResult).length,3);
  equal("G public result5 conjunctions",chain(gResult).length,5);
  contains("NG low6 is final0",chain(ngResult)[1],"= [0,0,0,1,0,0,0]");
  contains("NG back6 is final1",chain(ngResult)[2],"= [0,0,1,0,0,0,1]");
  contains("G q5 is9 independent of back2",chain(gResult)[1],"= [9,15,6+9*backCarry q L 2,14,9,9]");
  contains("G low6 is1 independent of back2",chain(gResult)[2],"= [0,0,1,backCarry q L 2,1,1,1]");
  contains("G back5/back6 both0 independent of back2",chain(gResult)[3],"= [1,1,backCarry q L 2,1,0,0,0]");
  const target=[10,5,12,11,4,9,13,5,0,0,9,18,18,3,14,3,18,18,9,0,0,5,13,9,4,11,12,5,10];
  jEqual("exact complete29 target word",build.target_word,target);
  const targetLiteral="["+target.join(",")+"]";
  contains("fixed target is exact reviewed qX word",build.target_source_raw,
    "(List.range 29).map qX = "+targetLiteral);
  contains("qX is actual columnSum of fixed digits",build.target_source_raw,
    "def qX : Nat → Nat := columnSum digitsX 29");
  const names=["nine_column_prefix_impossible","whole_x_word_no_folded_predecessor","whole_x_word_no_numeric_predecessor"];
  jEqual("public endpoint order",[...source.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]),names);
  jEqual("full endpoint arities",p.explicit_argument_counts,[5,5,0]);
  const endpointTable=[],examples=[];
  const expectedArgs=[["q","L","ha","hL","hp"],["q","L","ha","hWidth","hWord"],[]];
  for(let k=0;k<3;k++){
    const name=names[k],h=header(source,name),args=binders(h,name),m=metadata.endpoints[k],fq=p.module+"."+name;
    equal("metadata whole header "+name,m.complete_public_header.trimEnd(),h);
    jEqual("complete caller inventory "+name,args.map(x=>x.name),expectedArgs[k]);
    equal("complete caller count "+name,args.length,[5,5,0][k]);
    equal("metadata fully qualified endpoint "+name,m.name,fq);
    jEqual("metadata exact caller map "+name,m.arguments,expectedArgs[k]);
    const tail=h.slice(("theorem "+name).length).trim();
    equal("metadata complete type "+name,tail,m.complete_type);
    const example="example "+tail+" := by\n  exact "+fq+(args.length?" "+expectedArgs[k].join(" "):"")+
      "\n\n#print axioms "+fq;
    equal("whole literal audit example "+name,example,m.literal_audit_example);
    examples.push(example);endpointTable.push({name:fq,arguments:args,explicit_argument_count:args.length,complete_public_header:h,complete_type:tail});
  }
  const expectedAudit="import "+p.module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap\n"+
    "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
    examples.join("\n\n")+"\n\n";
  equal("entire three imported audit examples",audit,expectedAudit);
  equal("all3 source axiom requests",[...source.matchAll(/^#print axioms /gm)].length,3);
  equal("all3 audit axiom requests",[...audit.matchAll(/^#print axioms /gm)].length,3);
  const uniform=theoremBlock(source,names[0]),whole=theoremBlock(source,names[1]),numeric=theoremBlock(source,names[2]);
  contains("uniform caller explicit minimum9",endpointTable[0].complete_public_header,"(hL : 9 ≤ L)");
  contains("uniform target9 retains exact zero",uniform,"[10,5,12,11,4,9,13,5,0]");
  contains("uniform actual ninth zero projection",uniform,
    "have hn8 := congrArg (fun xs : List Nat => xs[8]!) hp\n  change nextColumns q L 8 = 0 at hn8");
  contains("uniform positive result exact same row",uniform,"have hPositive := positive_ninth q L ha hL hp8");
  contains("whole width is derived for NG29",whole,
    "have hSize : L = 29 := by simpa only [nextWidth, hg, if_true] using hWidth");
  contains("whole width is derived for G28",whole,
    "have hSize : L+1 = 29 := by simpa only [nextWidth, hg, if_false] using hWidth");
  check("both derived widths meet9",29>=9&&28>=9);
  contains("whole endpoint invokes uniform guard",whole,
    "exact nine_column_prefix_impossible q L ha hL hp9");
  check("whole public caller has no extra L bound",!endpointTable[1].arguments.some(x=>x.name==="hL"));
  contains("numeric all positive n/splits retained",endpointTable[2].complete_public_header,
    "¬ ∃ (n : Nat) (e : Nat → Nat), 0 < n ∧");
  contains("numeric exact same canonical successor width",endpointTable[2].complete_public_header,
    "Canonical (Lychrel196.step n) e 29");
  contains("numeric canonical existence actual n",numeric,
    "obtain ⟨d, L, hc⟩ := canonical_exists n hn");
  contains("numeric folded input is actual columnSum",numeric,
    "NormalizationBridge.canonical_admissible n d L hc");
  contains("numeric next representation exact call",numeric,
    "obtain ⟨f, hf, hRep⟩ := representation_next n d (columnSum d L) L hc\n    (fun _ _ => rfl)");
  contains("numeric width equality correctly oriented",numeric,
    "(DecimalQuantitativeMass.decimalLength_of_canonical\n      (Lychrel196.step n) f (nextWidth (columnSum d L) L) hf).symm.trans\n      (DecimalQuantitativeMass.decimalLength_of_canonical\n        (Lychrel196.step n) e 29 he)");
  contains("numeric canonical width rewrite",numeric,"simpa only [hWidth] using hf");
  contains("numeric pointwise width rewrite",numeric,"simpa only [hWidth] using hRep");
  contains("numeric qualified same-width public API",numeric,
    "(ReverseAddInverse.same_width_step_eq_iff_pair_sums (Lychrel196.step n)\n      (Lychrel196.step n) f e 29 hf29 he).mp rfl");
  contains("numeric pointwise equality correctly oriented",numeric,
    "exact (hRep29 i hi).symm.trans (hSame i hi)");
  const left="["+Array.from({length:29},(_,i)=>"nextColumns (columnSum d L) L "+i).join(",")+"]";
  const right="["+Array.from({length:29},(_,i)=>"columnSum e 29 "+i).join(",")+"]";
  contains("numeric complete29 literal map expansion",numeric,"change "+left+" =\n      "+right);
  const rewrites="rw ["+Array.from({length:29},(_,i)=>"hNext "+i+" (by decide)").join(",")+"]";
  contains("all29 ordinary bound proofs and rewrites",numeric,rewrites);
  for(let i=0;i<29;i++)check("ordinary numeric map index "+i,i<29);
  contains("numeric final application same input",numeric,
    "exact whole_x_word_no_folded_predecessor (columnSum d L) L ha hWidth\n    (hMap.trans hWord)");
  check("numeric result does not mention fixed chosen predecessor seed",!endpointTable[2].complete_public_header.includes("10320040000990739990059949959"));
  const old=input.files["history/source_before_inverse_namespace.lean"].raw;
  pinRecord("old namespace history exact",old,authorHistory.original_source);
  equal("one exact historical public API qualification",
    one(old,"same_width_step_eq_iff_pair_sums","ReverseAddInverse.same_width_step_eq_iff_pair_sums","namespace correction"),source);
  equal("author history no native failure",authorHistory.native_failure_claim,false);
  contains("source no actual196 reachability claim",source,"No exclusion of all group3 words or actual196 reachability result is asserted.");
  for(const [k,v] of Object.entries(input.operations))equal("independent operation "+k,v,0);
  const dp=JSON.parse(build.whole_word_report_raw);
  equal("saved inverse DATA status binding only",dp.passed,24);
  check("no inverse-DATA table used by Lean source",!/7ef29db|finish|invert_whole|REPORT\.json/.test(clean));
  findings.push(
    {id:"scope",detail:"Uniform first-nine obstruction at actual predecessor width>=9, then complete fixed29 folded and positive-numeric predecessor exclusions. These are distinct from all-group3 or actual196 claims."},
    {id:"parent-reuse",detail:"Exact first-six source e573 and its233+14 independent report are retained. The old coefficient classification and census are not rerun."},
    {id:"helper-visibility",detail:"All seven reused private helpers are copied locally; the new growing-emission helper uses a public Foundation theorem with explicit positive/interior index hypotheses."},
    {id:"ng-six",detail:"At nongrowing column6, parity forces reflected7=1 and q6=11+5*low7; the actual low bound leaves q6=16,low7=1."},
    {id:"ng-seven",detail:"At nongrowing column7, parity forces reflected8=0 and q7=7+5*low8; reflected7=1 leaves q7=12,low8=1."},
    {id:"ng-eight",detail:"The actual eighth low balance and both possible low9 values force successor8>=1. No assumption on the free reflected9 bit beyond its actual bit bound is added."},
    {id:"g-six",detail:"At growing column6, the retained q5=9,low6=1,back5=back6=0 give q6=3+10*low7; back6=0 excludes low7=1."},
    {id:"g-seven",detail:"The actual column7 and reflected-output equations force a positive backOutput7; the only nonpositive formal bit arm is impossible for a Nat output."},
    {id:"g-eight",detail:"The growing successor8 is actual output8 plus actual backOutput7, so it is strictly positive without needing a new q8 restriction."},
    {id:"free-parent-bit",detail:"Both growing first-six alternatives remain: the parent back2 bit is never fixed or replaced. Each has the same needed q5/low6/back5/back6 boundary."},
    {id:"width",detail:"Successor width29 gives predecessor width29 for nongrowth or28 for growth. The required width>=9 is derived inside the folded whole-word theorem."},
    {id:"numeric-width",detail:"Canonical existence and representation_next produce the actual successor; decimalLength_of_canonical aligns its width29 with the supplied canonical split."},
    {id:"numeric-split",detail:"The public fully qualified same_width_step_eq_iff_pair_sums theorem compares the two same numeric successors, yielding equal folded columns for every canonical digit split."},
    {id:"full-map",detail:"All29 list entries and bound proofs are explicit. The numeric endpoint excludes every positive n with the target successor word; it is not restricted to the displayed finite seed."},
    {id:"audits",detail:"All three public headers, all5/5/0 arguments, whole literal imported examples and all axiom requests reconstruct exactly."},
    {id:"finite-history",detail:"The existing586 finite forward-history review is reused unchanged. Its starting X word remains a valid finite initial state; the new theorem adds an obstruction to extending that fixed word one step backward."},
    {id:"history",detail:"The sole author preparation source change qualifies the existing public ReverseAddInverse API. Its old source and exact inverse are retained; no native failure is claimed."},
    {id:"data-scope",detail:"The saved24-check whole-word inverse report is provenance only. This review uses new local symbolic balance cases at columns6/7/8 and does not replay that inverse algorithm, graph or finite history."},
    {id:"native",detail:"The new source and first-six supplier remain source-only/native pending. No observed elaboration, kernel acceptance or native axiom set is claimed."}
  );
  return {report:json({
    schema:"p196-ninth-column-obstruction-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    module:p.module,packet:allPins.packet,source:U.pin(source),audit:U.pin(audit),
    checks_passed:checks.length,findings_count:findings.length,checks,findings,
    full_endpoint_table:endpointTable,complete_literal_audit:audit,
    private_positive_proofs:{g_emission:emission,ng_ninth_positive:ng,g_ninth_positive:g,positive_ninth:combined},
    complete_public_proofs:Object.fromEntries(names.map(n=>[n,theoremBlock(source,n)])),
    local_symbolic_certificate:algebra,exact_target_word:target,
    copied_helpers:helperBindings,public_foundation_api_bindings:apiBindings,
    reused_first_six:{source:U.pin(parent),report:allPins["FIRST_SIX_INDEPENDENT.json"],checks:233,findings:14,complete_headers:parentHeaders,reexecuted:false},
    reused_finite_history:{source:U.pin(build.target_source_raw),report:allPins["FINITE_HISTORY_INDEPENDENT.json"],reproduction:allPins["FINITE_HISTORY_REPRODUCTION.json"],checks:586,findings:18,reexecuted:false},
    author_history:authorHistory,source_or_audit_corrections:[],reviewer_preparation:input.reviewer_preparation,
    input_pins:allPins,operations:input.operations,
    verification_limit:"Independent source/API/math and portable JavaScript DATA review only; no Lean/native acceptance."
  })};

}
