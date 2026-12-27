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


function reviewFiniteHistory(input) {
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


  const pins = Object.fromEntries(Object.entries(input.files).map(([k,v])=>[k,v.pin]));
  for (const [name,f] of Object.entries(input.files)) equal("complete raw identity: "+name, json(U.pin(f.raw)), json(f.pin));
  const src=input.files.source.raw, audit=input.files.audit.raw, foundation=input.files.foundation.raw;
  const packet=JSON.parse(input.files.packet.raw), ep=JSON.parse(input.files.endpoints.raw);
  const R=JSON.parse(input.files.rows.raw), provenance=JSON.parse(input.files.provenance.raw);
  const saved=JSON.parse(input.files.saved_data.raw), apis=JSON.parse(input.files.foundation_api.raw);
  const ar=JSON.parse(input.files.author_reproduction.raw);
  const moduleName="P196.Direct196Nongrowth.GroupThreeModNinetyNineFiniteCenterWitness";
  const names=["X","W","V","S","M","K","J","C","B","F","A","E","D"];
  const publicNames=["positive_mod99_twelve_step_history","complete_thirteen_row_mod99_realization","retained_mod99_group_three_center_exit"];
  const integers=[
    "10320040000990739990059949959","106315035010984449890063952260",
    "168574395109928938900594465861","337138890119768768802187941722",
    "564288671328636636713286773455","1118666353646273273536463655920",
    "1414229999999997000000000324031","2718460000000004999999999548172",
    "5436919999999999000000000196344","9873830000000008999999999392689",
    "19736770000000006999999999776478","107204569999999967000000007540269",
    "1069250270000000736999999972942970"
  ];
  const clean=src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  equal("sole Foundation source import",json([...clean.matchAll(/^import (.+)$/gm)].map(x=>x[1])),json(["P196.Foundations.LychrelDigitSums"]));
  equal("audit sole import",json([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1])),json([moduleName]));
  for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]) {
    contains("source option "+opt,src,"set_option "+opt);
    contains("audit option "+opt,audit,"set_option "+opt);
  }
  contains("source all lexical namespaces",src,"open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap");
  contains("audit all lexical namespaces",audit,"open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap");
  contains("audit public module namespace",audit,"open "+moduleName);
  check("no unchecked proof or extra axiom",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|constant)\b/m.test(clean));
  equal("exact three public theorem declarations",json([...clean.matchAll(/^theorem (\w+)/gm)].map(x=>x[1])),json(publicNames));
  equal("public definitions only explicit digits and folded columns",json([...clean.matchAll(/^def (\w+)/gm)].map(x=>x[1])),json(names.flatMap(n=>["digits"+n,"q"+n])));
  equal("metadata module",ep.module,moduleName);
  equal("metadata full endpoint count",ep.full_endpoints,3);
  equal("metadata arities",json(ep.endpoints.map(x=>x.explicit_arguments)),json([0,0,0]));
  equal("metadata source pin",json(ep.source),json(pins.source));
  equal("metadata audit pin",json(ep.audit),json(pins.audit));
  equal("metadata pending native status",ep.status,"SOURCE_ONLY_UNCOMPILED");
  const packetPaths={source:"GroupThreeModNinetyNineFiniteCenterWitness.lean",audit:"ImportedAudit.lean",endpoints:"ENDPOINTS.json",rows:"EXACT_ROWS.json",provenance:"PROVENANCE.json",foundation_api:"FOUNDATION_API.json",author_reproduction:"REPRODUCTION.json"};
  for(const [key,path] of Object.entries(packetPaths)){
    const f=packet.files.find(x=>x.path===path);
    check("packet member "+path,!!f);
    equal("packet identity "+path,json({bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}),json(pins[key]));
  }
  equal("provenance exact Foundation",json(provenance.foundation),json(pins.foundation));
  equal("provenance exact fixed DATA",json({bytes:provenance.data.bytes,sha256:provenance.data.sha256,git_blob:provenance.data.git_blob}),json(pins.saved_data));
  equal("author source reproduction pin",json(ar.outputs["GroupThreeModNinetyNineFiniteCenterWitness.lean"]),json(pins.source));
  equal("author audit reproduction pin",json(ar.outputs["ImportedAudit.lean"]),json(pins.audit));
  equal("scope zero native",provenance.native,false);
  equal("scope actual time unbound",provenance.actual_time_unbound,true);
  contains("source explicit finite limitation",src,"No actual196 reachability, actual time, backward predecessor, periodic orbit");
  for(const api of apis) {
    equal("public Foundation API pin "+api.name,json(api.foundation),json(pins.foundation));
    equal("literal public Foundation API "+api.name,foundation.slice(api.offset,api.offset+api.body.length),api.body);
    check("API remains public "+api.name,!/^private\b/.test(api.body));
  }
  contains("Foundation admissible parity and bounds",foundation,
    "def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)");
  contains("Foundation reflected index convention",foundation,"def reflected (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d (L - 1 - i)");
  const dec= new Map();
  const marks=[...src.matchAll(/^(?:private )?(?:def|theorem) (\w+)\b/gm)];
  for(let j=0;j<marks.length;j++){
    const begin=marks[j].index, end=j+1<marks.length?marks[j+1].index:src.indexOf("\n#print",begin);
    dec.set(marks[j][1],src.slice(begin,end<0?src.length:end).trim());
  }
  function declaration(name){const s=dec.get(name);if(!s)throw Error("Missing declaration "+name);return s;}
  function type(name){const b=declaration(name),end=b.indexOf(" := by");if(end<0)throw Error("Missing proof terminator "+name);return b.slice(b.indexOf(":")+1,end).trim();}
  function body(name){const b=declaration(name),p=b.indexOf(" := by");if(p<0)throw Error("Missing proof "+name);return b.slice(p+6).trim();}
  function array(xs){return "["+xs.join(",")+"]";}
  function value(ds){let n=0n,p=1n;for(const d of ds){n+=BigInt(d)*p;p*=10n;}return n;}
  function rowType(r){
    const {name:n,integer:z,width:L,q,carry,back}=r;
    return "Canonical "+z+" digits"+n+" "+L+" ∧\n    Admissible "+L+" q"+n+" ∧\n    "+
      "(List.range "+L+").map q"+n+" = "+array(q)+" ∧\n    "+
      "(List.range "+(L+1)+").map (carry q"+n+") = "+array(carry)+" ∧\n    "+
      "(List.range "+(L+1)+").map (fun i => backCarry q"+n+" "+L+" i) = "+array(back)+" ∧\n    "+
      z+" % 3 = "+(BigInt(z)%3n)+" ∧ "+z+" % 9 = "+(BigInt(z)%9n)+" ∧\n    "+
      z+" % 11 = 0 ∧ "+z+" % 99 = "+(BigInt(z)%99n)+" ∧\n    "+
      "DecimalDigits.value q"+n+" "+L+" % 11 = 0";
  }
  equal("fixed row count",R.rows.length,13);
  equal("fixed row order",json(R.rows.map(x=>x.name)),json(names));
  equal("fixed thirteen integers",json(R.rows.map(x=>x.integer)),json(integers));
  equal("saved DATA one selected witness",saved.witnesses.length,1);
  const W=saved.witnesses[0];
  equal("all thirteen rows preserved from saved DATA",json(R.rows),json(W.rows));
  equal("all twelve numeric steps preserved from DATA",json(R.steps),json(W.steps));
  equal("saved path identifiers retained without traversal",json(R.path_state_ids),json(W.path_state_ids));
  equal("saved ending edge retained without search",R.ending_edge,W.ending_edge);
  const derivedRows=[];
  for(let index=0;index<R.rows.length;index++){
    const r=R.rows[index],n=r.name,L=r.width,z=BigInt(r.integer);
    const digitsBlock=declaration("digits"+n);
    const pairs=[...digitsBlock.matchAll(/^\s*\| (\d+) => (\d+)$/gm)].map(x=>[Number(x[1]),Number(x[2])]);
    equal(n+" explicit consecutive digit cases",json(pairs.map(x=>x[0])),json(Array.from({length:L},(_,i)=>i)));
    const ds=pairs.map(x=>x[1]);
    equal(n+" literal digits match fixed row",json(ds),json(r.digits_little_endian));
    equal(n+" complete default tail",digitsBlock.split("| _ => 0").length,2);
    check(n+" positive canonical width",L>0 && ds[L-1]>0,{width:L,lead:ds[L-1]});
    check(n+" all decimal digits bounded",ds.every(d=>Number.isInteger(d)&&0<=d&&d<=9),{digits:ds});
    equal(n+" independently reconstructed integer",value(ds).toString(),r.integer);
    equal(n+" decimal width",r.integer.length,L);
    equal(n+" fixed reversed decimal digits",ds.join(""),r.integer.split("").reverse().join(""));
    const q=ds.map((d,i)=>d+ds[L-1-i]),c=[0];
    for(const qj of q)c.push(Math.floor((qj+c[c.length-1])/10));
    const back=c.slice().reverse(),out=q.map((qj,i)=>(qj+c[i])%10);
    equal(n+" actual folded columns",json(q),json(r.q));
    equal(n+" actual recursive carry array",json(c),json(r.carry));
    equal(n+" reflected carry index L-i",json(back),json(r.back));
    equal(n+" actual overflow bit",c[L],r.grow);
    check(n+" admissible positive and bounded coefficients",q[0]>0&&q.every(v=>v<=18));
    check(n+" admissible symmetry",q.every((v,i)=>v===q[L-1-i]));
    check(n+" admissible even middle coefficient",L%2===0||q[(L-1)/2]%2===0);
    check(n+" all actual carry bits",c.every(v=>v===0||v===1));
    equal(n+" folded value equals exact reverse-add",value(q).toString(),(z+BigInt(r.integer.split("").reverse().join(""))).toString());
    equal(n+" normalized output value matches folded value",(value(out)+BigInt(c[L])*10n**BigInt(L)).toString(),value(q).toString());
    equal(n+" integer mod11",Number(z%11n),r.integer_mod11);
    equal(n+" folded value mod11",Number(value(q)%11n),r.folded_value_mod11);
    equal(n+" ordinary folded q definition",norm(declaration("q"+n)),norm("def q"+n+" : Nat → Nat := columnSum digits"+n+" "+L));
    const expectedCan="private theorem can"+n+" : Canonical "+r.integer+" digits"+n+" "+L+" := by\n"+
      "  refine ⟨by decide, ?_, by decide, by decide⟩\n"+
      "  have hDigits : ∀ i : Fin "+L+", digits"+n+" i ≤ 9 := by decide\n"+
      "  intro i hi\n  exact hDigits ⟨i, hi⟩";
    same(n+" canonical proof uses bounded Fin and exact value",declaration("can"+n),expectedCan);
    same(n+" complete ten-field row statement",type("row"+n),rowType(r));
    same(n+" row proof public canonical_admissible with all exact fields",body("row"+n),
      "exact ⟨can"+n+", NormalizationBridge.canonical_admissible "+r.integer+" digits"+n+" "+L+" can"+n+", "+
      Array(8).fill("by decide").join(", ")+"⟩");
    const modular={index,integer:r.integer,mod3:Number(z%3n),mod9:Number(z%9n),mod11:Number(z%11n),mod99:Number(z%99n)};
    equal(n+" all four public residues",json(R.modular_rows[index]),json(modular));
    equal(n+" mod99 doubling trace",modular.mod99,Number((88n*(2n**BigInt(index)))%99n));
    derivedRows.push({...r,reverse:r.integer.split("").reverse().join("").replace(/^0+(?=\d)/,""),folded_value:value(q).toString(),output_digits:out,moduli:modular});
  }
  equal("mod99 exact cycle",json(derivedRows.map(r=>r.moduli.mod99)),json([88,77,55,11,22,44,88,77,55,11,22,44,88]));
  equal("all rows nonmultiple of three",json(derivedRows.map(r=>r.moduli.mod3)),json([1,2,1,2,1,2,1,2,1,2,1,2,1]));
  equal("all twelve actual growth clocks",derivedRows.slice(0,12).map(r=>r.grow).join(""),"100010000111");
  equal("fixed step count",R.steps.length,12);
  for(let i=0;i<12;i++){
    const r=derivedRows[i],next=derivedRows[i+1],step=R.steps[i];
    equal("numeric step "+i+" direct decimal reversal",step.reverse,r.reverse);
    equal("numeric step "+i+" exact BigInt addition",(BigInt(r.integer)+BigInt(r.reverse)).toString(),next.integer);
    equal("numeric step "+i+" source and target record",json(step),json({row:r.name,from:r.integer,reverse:r.reverse,to:next.integer}));
    equal("numeric step "+i+" width follows actual carry",next.width,r.width+r.grow);
    same("step"+r.name+" exact public Foundation application",declaration("step"+r.name),
      "private theorem step"+r.name+" : Lychrel196.step "+r.integer+" = "+next.integer+" := by\n"+
      "  exact (FoldedDecimal.step_eq_word_value "+r.integer+" digits"+r.name+" q"+r.name+" "+r.width+"\n"+
      "    can"+r.name+" (fun _ _ => rfl)).trans (by decide)");
  }
  same("orbit zero definitional proof",declaration("orbit_0"),"private theorem orbit_0 : orbit "+integers[0]+" 0 = "+integers[0]+" := by\n  rfl");
  for(let i=1;i<=12;i++) {
    same("orbit "+i+" exact same-seed forward transport",declaration("orbit_"+i),
      "private theorem orbit_"+i+" : orbit "+integers[0]+" "+i+" = "+integers[i]+" := by\n"+
      "  change Lychrel196.step (orbit "+integers[0]+" "+(i-1)+") = "+integers[i]+"\n"+
      "  exact (congrArg Lychrel196.step orbit_"+(i-1)+").trans step"+names[i-1]);
  }
  const modularProof=declaration("finite_modular_trace");
  const caseList=integers.map((_,i)=>"k = "+i).join(" ∨ ");
  contains("modular trace exhaustive bounded cases",modularProof,"have hCases : "+caseList+" := by omega");
  contains("modular trace eliminates all thirteen cases",modularProof,"rcases hCases with "+Array(13).fill("rfl").join(" | "));
  for(let i=0;i<=12;i++) contains("modular trace uses exact orbit_"+i,modularProof,
    "· exact ⟨(congrArg (fun n : Nat => n % 11) orbit_"+i+").trans (by decide),\n"+
    "      (congrArg (fun n : Nat => n % 99) orbit_"+i+").trans (by decide)⟩");
  same("complete public row theorem is all thirteen whole rows",type(publicNames[1]),R.rows.map(r=>"("+rowType(r)+")").join(" ∧\n    "));
  same("whole public row proof preserves row order",body(publicNames[1]),"exact ⟨"+names.map(n=>"row"+n).join(", ")+"⟩");
  const seed=integers[0];
  const expectedHistory="0 < "+seed+" ∧ "+seed+" ≠ 196 ∧\n"+
    "    "+seed+" % 3 = 1 ∧ "+seed+" % 9 = 7 ∧\n"+
    "    "+seed+" % 11 = 0 ∧ "+seed+" % 99 = 88 ∧\n"+
    "    ("+integers.map((z,i)=>"orbit "+seed+" "+i+" = "+z).join(" ∧\n      ")+") ∧\n"+
    "    (∀ k, k ≤ 12 → orbit "+seed+" k % 11 = 0 ∧\n"+
    "      orbit "+seed+" k % 99 = (88 * 2^k) % 99)";
  same("whole first public history statement",type(publicNames[0]),expectedHistory);
  same("public history proof uses all same-seed orbit witnesses",body(publicNames[0]),
    "exact ⟨"+Array(6).fill("by decide").join(", ")+", ⟨"+integers.map((_,i)=>"orbit_"+i).join(", ")+"⟩, finite_modular_trace⟩");
  const byName=Object.fromEntries(derivedRows.map(r=>[r.name,r]));
  const prefixRows={X:[10,5,12,11,4,9],W:[1,6,8,5,6,14],V:[2,12,16,10,13,8],S:[5,5,14,2,7,17],M:[10,11,8,5,15,15],K:[1,3,10,13,11,12,9],J:[2,7,1,8,4,5,9],C:[4,14,2,16,8,11,9],B:[9,8,6,12,18,2,9],F:[18,16,13,5,17,6,9],D:[1,7,15,11,6,14,2,9,16,9,9,9]};
  for(const [n,xs] of Object.entries(prefixRows))equal("retained group-three prefix "+n,json(byName[n].q.slice(0,xs.length)),json(xs));
  const centerItems=Object.entries(prefixRows).map(([n,xs])=>"(List.range "+xs.length+").map q"+n+" = "+array(xs));
  centerItems.push("["+derivedRows.slice(0,12).map(r=>"carry q"+r.name+" "+r.width).join(",")+"] = [1,0,0,0,1,0,0,0,0,1,1,1]");
  const pointFields=[["M",6,12],["M",7,15],["F",5,6],["K",5,12],["D",5,14]];
  for(const [n,i,v] of pointFields){equal("retained point q"+n+" "+i,byName[n].q[i],v);centerItems.push("q"+n+" "+i+" = "+v);}
  centerItems.push("(∀ i, 7 ≤ i → i < 15 → qK i = 9)","qK 15 ≠ 9");
  check("every earlier K column in exact interval is nine",byName.K.q.slice(7,15).every(v=>v===9),byName.K.q.slice(7,15));
  equal("first K non-nine from seven is same cut fifteen",byName.K.q.findIndex((v,i)=>i>=7&&v!==9),15);
  equal("same central tuple",json(["K","J","C","B","F"].map(n=>byName[n].q[15])),json([6,14,8,18,16]));
  for(const [n,v] of [["K",6],["J",14],["C",8],["B",18],["F",16]])centerItems.push("q"+n+" 15 = "+v);
  for(const i of [14,15]){equal("matched M at "+i,byName.M.q[i],12);centerItems.push("qM "+i+" = 12");}
  for(const i of [15,16]){equal("actual low M at "+i,byName.M.carry[i],1);centerItems.push("carry qM "+i+" = 1");}
  equal("actual reflected M at cut",byName.M.back[15],1);
  equal("M width is exactly twice SAME cut",byName.M.width,2*15);
  equal("K odd-width center",byName.K.width,2*15+1);
  check("strict original room retained",15<30-5);
  centerItems.push("backCarry qM 30 15 = 1","2*15 = 30","15 < 30-5","DecimalDigits.value qX 29 % 11 = 0",seed+" % 99 = 88");
  same("whole final public center statement",type(publicNames[2]),centerItems.join(" ∧\n    "));
  const cb=body(publicNames[2]);
  contains("earlier-nine proof is bounded Fin 15",cb,"have hFinite : ∀ i : Fin 15, 7 ≤ i.val → qK i.val = 9 := by decide");
  contains("earlier-nine proof preserves strict index",cb,"intro i hLow hHigh\n    exact hFinite ⟨i, hHigh⟩ hLow");
  equal("final center complete conjunct count",chain(type(publicNames[2])).length,33);
  contains("all center fields have one actual proof term",cb,"exact ⟨"+Array(17).fill("by decide").concat(["hBefore"],Array(15).fill("by decide")).join(", ")+"⟩");
  const headers=[];
  for(let i=0;i<publicNames.length;i++){
    const name=publicNames[i],e=ep.endpoints[i];
    equal("endpoint ordered name "+i,e.name,name);
    equal("endpoint fully qualified name "+name,e.fully_qualified_name,moduleName+"."+name);
    equal("no public theorem caller "+name,binders(declaration(name).split(" := by")[0],name).length,0);
    equal("complete public statement metadata "+name,e.complete_type,type(name));
    const literal="example :\n    "+type(name)+" := "+name;
    equal("literal imported full audit example "+name,e.literal_audit_example,literal);
    contains("imported audit contains exact whole example "+name,audit,literal);
    contains("source complete axiom query "+name,src,"#print axioms "+name);
    contains("audit complete type query "+name,audit,"#check @"+moduleName+"."+name);
    contains("audit complete axiom query "+name,audit,"#print axioms "+moduleName+"."+name);
    headers.push({name,explicit_arguments:0,complete_public_header:"theorem "+name+" :\n    "+type(name),literal_imported_audit:literal});
  }
  const prefix="import "+moduleName+"\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap\nopen "+moduleName+"\n\n";
  const suffix=publicNames.map(n=>"#check @"+moduleName+"."+n+"\n#print axioms "+moduleName+"."+n).join("\n")+"\n";
  equal("entire literal audit regenerated from full public source types",audit,prefix+headers.map(x=>x.literal_imported_audit).join("\n\n")+"\n\n"+suffix);
  equal("all private theorem names locally bound",json([...clean.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1])),
    json(names.flatMap(n=>["can"+n,"row"+n]).concat(names.slice(0,12).map(n=>"step"+n),integers.map((_,i)=>"orbit_"+i),["finite_modular_trace"])));
  check("public types do not call private helpers",headers.every(h=>!/\b(?:can[XWVSMKJCBFAED]|row[XWVSMKJCBFAED]|step[XWVSMKJCBFAE]|orbit_\d+|finite_modular_trace)\b/.test(h.complete_public_header)));
  findings.push(
    {id:"scope",finding:"Three closed endpoints certify one fixed positive seed and twelve subsequent reverse-add steps. They do not assert an actual196 time, reachability, arbitrary-width realization, backward predecessor or periodic orbit."},
    {id:"saved_witness",finding:"All thirteen row objects, twelve numeric-step records, path IDs and ending edge are exactly the saved DATA witness. The graph, candidate search and author builder were not executed."},
    {id:"canonical",finding:"Each explicit digit function has positive width, a positive leading digit, bounded decimal digits and its exact numeric value. The local Fin-bound proof matches the public Canonical conjunction."},
    {id:"admissible",finding:"The public NormalizationBridge.canonical_admissible is applied to the same digits and width as each q definition. Independent checks cover positivity, coefficient bounds, reflection symmetry and even middle coefficients."},
    {id:"carries",finding:"Every low carry is independently recomputed from the exact decimal recurrence; every reflected carry uses width minus index. Complete arrays include both endpoints."},
    {id:"reverse_add",finding:"Twelve direct BigInt decimal reversals and additions match the listed integers, folded values and next widths. These are checks of the fixed witness, not a new search."},
    {id:"foundation_step",finding:"Each step proof uses public FoldedDecimal.step_eq_word_value on the same canonical digits. The folded representation premise is definitional rfl and the remaining fixed numeric equality uses ordinary decide."},
    {id:"orbit",finding:"The complete orbit chain keeps one fixed seed at every time from zero through twelve; each successor is congrArg step of the immediately preceding orbit equality."},
    {id:"modular",finding:"The exact mod99 trace is 88,77,55,11,22,44 repeated, ending at 88. Every integer and folded word is zero modulo11; all thirteen integers remain nonzero modulo3."},
    {id:"clock",finding:"Actual overflow bits give the twelve-edge clock 100010000111 and the stated widths 29,30,30,30,30,31,31,31,31,31,32,33,34."},
    {id:"prefix",finding:"All retained group-three prefixes are literal slices of the complete actual folded rows, including current D prefix 1,7,15,11,6,14,2,9,16,9,9,9."},
    {id:"first_exit",finding:"Starting at index7, every K column before15 is nine and K15 is6. The same cut15 has K/J/C/B/F tuple 6/14/8/18/16."},
    {id:"center",finding:"The equality case is retained: M width30 equals twice cut15 and K width31 has its center at15. The statement keeps M14=M15=12, both relevant low carries1 and reflected carry1."},
    {id:"audits",finding:"All three full public types and imported examples are reconstructed from the source exactly; each theorem has zero explicit callers and both complete type and axiom queries."},
    {id:"visibility",finding:"The sole source import is Foundation. Every referenced private row, canonical and orbit helper is declared locally; no imported private helper is required by the proof or public audit."},
    {id:"kernel",finding:"Fixed arithmetic is expressed with ordinary decide, plus the bounded omega split of the thirteen time cases. No sorry, admit, native_decide, extra axiom or unsafe declaration is present."},
    {id:"native_pending",finding:"This is independent source/API/specification and fixed-data verification. Lean compilation, official object replay and the full imported audit have not been executed by this reviewer; native admission remains separate."},
    {id:"no_correction",finding:"The candidate source, audit and public metadata were not modified. Historical author and saved-data evidence remain separately identified."}
  );
  const report={schema:"p196-independent-mod99-finite-history-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
    candidate:input.candidate_packet,module:moduleName,source:pins.source,audit:pins.audit,
    scope:input.scope,checks_passed:checks.length,findings_count:findings.length,checks,findings,
    full_endpoint_table:headers,independently_recomputed_rows:derivedRows,
    exact_complete_audit:audit,inputs:pins,source_corrections:[],reviewer_corrections:input.reviewer_corrections||[],
    execution:{cloud_data_only:true,native:0,graph_search:0,candidate_search:0,author_builder:0,accepted_proof_rerun:0}};
  return {report:json(report)};
}
