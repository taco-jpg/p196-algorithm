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

function reviewForwardCascade(input) {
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


 function pinEqual(label,a,b){for(const k of ["bytes","sha256","git_blob"])equal(label+" "+k,a[k],b[k]);}
 for(const [name,file] of Object.entries(input.files))pinEqual("whole input "+name,U.pin(file.raw),file.pin);
 const packet=JSON.parse(input.files.packet.raw),repro=JSON.parse(input.files.reproduction.raw);
 const foundation=input.files.foundation.raw,baseSource=input.files.parent_source.raw,baseAudit=input.files.parent_audit.raw;
 const peer=JSON.parse(input.files.parent_review.raw),peerRepro=JSON.parse(input.files.parent_reproduction.raw);
 const files={};
 for(const f of packet.files){pinEqual("candidate member "+f.path,U.pin(f.raw),f.pin);files[f.path]=f.raw;}
 const source=files["CurrentSixZeroDepartureThirdPrefix.lean.txt"],audit=files["ImportedAudit.lean.txt"];
 const metadata=JSON.parse(files["ENDPOINTS.json"]),inv=JSON.parse(files["INVERSE.json"]);
 const construction=JSON.parse(files["AUTHOR_INPUT.json"]).construction;
 const proofRecord=JSON.parse(files["PROOF.json"]);
 const module="P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix";
 const oldNames=["physical_current_eight_third_prefix","actual196_current_eight_third_prefix"];
 const newNames=["physical_q1127161715_forward_cascade","actual196_current_eight_forward_cascade"];
 const expectedNames=oldNames.concat(newNames);
 function block(name,src=source){return theoremBlock(src,name);}
 function header(name,src=source){const b=block(name,src),i=b.indexOf(" := by");if(i<0)throw Error("No complete proof delimiter "+name);return b.slice(0,i).trimEnd();}
 function body(name,src=source){const b=block(name,src),i=b.indexOf(" := by");if(i<0)throw Error("No proof "+name);return b.slice(i+6).trim();}
 function signatureText(name,src=source){return header(name,src).replace(new RegExp("^(?:private )?theorem "+name+"\\s*"),"").trim();}
 const clean=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 equal("module identity",packet.module,module);
 equal("source imports only Foundation",json([...clean.matchAll(/^import (.+)$/gm)].map(x=>x[1])),json(["P196.Foundations.LychrelDigitSums"]));
 equal("audit imports only reviewed module",json([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1])),json([module]));
 contains("decimal carry namespaces are explicit",source,"open DecimalDigits FoldedDecimal DecimalZeroGap");
 contains("audit decimal carry namespaces are explicit",audit,"open DecimalDigits FoldedDecimal DecimalZeroGap");
 for(const o of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){contains("unchanged source option "+o,source,"set_option "+o);contains("unchanged audit option "+o,audit,"set_option "+o);}
 check("no unchecked proof escape",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(clean));
 equal("source public endpoints exactly four",json([...clean.matchAll(/^theorem (\w+)/gm)].map(x=>x[1])),json(expectedNames));
 equal("metadata exact arities",json(metadata.endpoints.map(x=>x.arity)),json([5,6,5,6]));
 equal("packet exact arities",json(packet.arities),json([5,6,5,6]));
 equal("metadata full4",metadata.full_count,4);
 equal("metadata total22 explicit arguments",metadata.total_arguments,22);
 equal("packet full4",packet.full_endpoints,4);
 equal("candidate status remains source only",packet.status,"SOURCE_ONLY_UNCOMPILED");
 pinEqual("packet source identity",U.pin(source),packet.source);
 pinEqual("packet audit identity",U.pin(audit),packet.audit);
 pinEqual("author reproduction exact candidate",input.files.packet.pin,repro.packet);
 pinEqual("author reproduction exact source",U.pin(source),repro.source);
 pinEqual("author reproduction exact audit",U.pin(audit),repro.audit);
 pinEqual("parent inverse source identity",U.pin(baseSource),inv.base_source);
 pinEqual("parent inverse audit identity",U.pin(baseAudit),inv.base_audit);
 pinEqual("parent independent source binding",peer.source,U.pin(baseSource));
 pinEqual("parent independent audit binding",peer.audit,U.pin(baseAudit));
 pinEqual("parent complete independent report binding",U.pin(input.files.parent_review.raw),peerRepro.expected_report);
 equal("prior full2 review230 reused",peer.passed,230);
 equal("construction prior peer report",construction.base_peer.report,input.files.parent_review.pin.git_blob);
 equal("construction exact retained old source",construction.base_source,baseSource);
 equal("construction exact retained old audit",construction.base_audit,baseAudit);
 equal("construction Foundation exact body",construction.foundation,foundation);
 const inverseSource=one(one(source,inv.inserted_additions,"","new source addition inverse"),inv.inserted_axiom_suffix,"","new axiom suffix inverse");
 equal("entire old source recovered byte for byte",inverseSource,baseSource);
 equal("entire old imported audit recovered byte for byte",one(audit,inv.appended_audit,"","new audit inverse"),baseAudit);
 for(const n of oldNames)equal("whole unchanged public theorem "+n,block(n),block(n,baseSource));
 const inheritedHelpers=["ng_emission","ng_relation","low_bounds","back_bounds","low_bit","back_bit","small_column_carries","large_column_carries"];
 for(const n of inheritedHelpers)equal("local inherited private supplier "+n,block(n),block(n,baseSource));
 const publicAPI=[
  ["FoldedDecimal.next_column_overflow_interior","next_column_overflow_interior"],
  ["FoldedDecimal.next_column_overflow_outer","next_column_overflow_outer"],
  ["OverflowNormalizationNine.outer_large_overflow","outer_large_overflow"],
  ["NormalizationBridge.admissible_next","admissible_next"],
  ["NormalizationBridge.outer_small_no_overflow","outer_small_no_overflow"],
  ["FoldedDecimal.representation_next","representation_next"],
  ["FoldedDecimal.carry_congr_upto","carry_congr_upto"]
 ];
 const apiBindings=[];
 for(const [qualified,n] of publicAPI){
  const b=theoremBlock(foundation,n);
  check("Foundation public API "+qualified,b.startsWith("theorem "+n));
  apiBindings.push({name:qualified,whole_declaration:b,pin:U.pin(b)});
 }
 contains("Foundation Nat-width definition",foundation,"def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1");
 contains("Foundation actual back-carry definition",foundation,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
 const growth=body("cascade_growth_relation");
 same("exact generic reflected growth relation body",growth,
  "have he := next_column_overflow_interior q L i hi0 hi hq.2.2.2.1 hg\n"+
  "have hind : L-i+1 = L-(i-1) := by omega\nrw [hind] at he\nexact he");
 contains("growth relation retains both index guards",header("cascade_growth_relation"),"(hi0 : 0 < i) (hi : i < L)");
 contains("growth relation actual reflected previous index",header("cascade_growth_relation"),"backCarry q L (i-1)");
 const first=body("cascade_first_growth"),second=body("cascade_second_nongrowth"),third=body("cascade_third_nongrowth");
 const q=[11,2,7,16,17,15],qLow=[0];
 for(const v of q)qLow.push(Math.floor((v+qLow[qLow.length-1])/10));
 equal("Q actual low prefix",json(qLow),json([0,1,0,0,1,1,1]));
 function backward(xs,inner){const c=Array(xs.length+1);c[xs.length]=inner;for(let i=xs.length-1;i>=0;i--)c[i]=Math.floor((xs[i]+c[i+1])/10);return c;}
 const qB0=backward(q,0),qB1=backward(q,1);
 equal("Q reflected prefix independent of inner bit0",json(qB0.slice(0,6)),json([1,0,0,1,1,1]));
 equal("Q reflected prefix independent of inner bit1",json(qB1.slice(0,6)),json([1,0,0,1,1,1]));
 const s=q.map((v,i)=>i===0?v+1-10*qLow[1]:v+q[i-1]+qLow[i]+qB0[i]-10*(qLow[i+1]+qB0[i-1]));
 equal("Q actual growing successor prefix",json(s),json([2,4,9,14,15,14]));
 const sLow=[0];for(const v of s)sLow.push(Math.floor((v+sLow[sLow.length-1])/10));
 equal("S exact low prefix",json(sLow),json([0,0,0,0,1,1,1]));
 for(let i=1;i<=5;i++){
  contains("Q normalized growth specialization "+i,first,"have he := cascade_growth_relation q L "+i+" hq (by omega) (by omega) hqg");
  contains("Q exact numeral-normalized equation "+i,first,
   "change s "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+(i-1)+") =\n"+
   "      q "+i+" + q "+(i-1)+" + carry q "+i+" + backCarry q L "+i+" at he");
 }
 contains("Q exact outer growth specialization",first,"change s 0 + 10 * carry q 1 = q 0 + 1 at he");
 contains("Q global growth uses admissible outer11",first,"OverflowNormalizationNine.outer_large_overflow q L hq (by omega)");
 contains("S admissibility rewrites actual growth width",first,"have he := NormalizationBridge.admissible_next q L hq\n    rw [hwq] at he");
 contains("S global nongrowth derives outer2",first,"NormalizationBridge.outer_small_no_overflow s (L+1) hs (by omega)");
 for(let i=0;i<=5;i++){
  contains("S normalized nongrowing specialization "+i,second,"have he := ng_relation s N "+i+" hs (by omega) hsng");
  contains("S exact numeral-normalized equation "+i,second,
   "change t "+i+" + 10 * (carry s "+(i+1)+" + backCarry s N "+i+") =\n"+
   "      2 * s "+i+" + carry s "+i+" + backCarry s N "+(i+1)+" at he");
 }
 contains("S boundary beta is actual reflected carry6",second,"have ht5 : t 5 = 9 + backCarry s N 6");
 contains("T admissibility uses exact same width",second,"have he := NormalizationBridge.admissible_next s N hs\n    rw [hws] at he");
 contains("T global nongrowth derives outer4",second,"NormalizationBridge.outer_small_no_overflow t N ht (by omega)");
 const correlationRows=[];
 for(const beta of [0,1]){
  const sBack=backward(s,beta);
  equal("S exact reflected prefix beta"+beta,json(sBack.slice(0,6)),json([0,0,1,1,1,1]));
  const t=s.map((v,i)=>2*v+sLow[i]+sBack[i+1]-10*(sLow[i+1]+sBack[i]));
  equal("T prefix from exact NG balances beta"+beta,json(t),json([4,9,9,9,12,9+beta]));
  const tLow=[0];for(const v of t)tLow.push(Math.floor((v+tLow[tLow.length-1])/10));
  equal("T actual low prefix beta"+beta,json(tLow),json([0,0,0,0,0,1,1]));
  for(const theta of [0,1]){
   const tBack=backward(t,theta),gamma=tBack[5];
   equal("actual gamma quotient beta"+beta+" theta"+theta,gamma,Math.floor((9+beta+theta)/10));
   equal("T reflected prefix beta"+beta+" theta"+theta,json(tBack.slice(0,6)),json([0,1,1,1,1,gamma]));
   check("beta gamma necessary order "+beta+theta,beta<=gamma&&gamma<=1);
   check("beta0 exact inner correlation "+beta+theta,beta!==0||gamma===theta);
   check("beta1 exact gamma1 "+beta+theta,beta!==1||gamma===1);
   const w=t.slice(0,5).map((v,i)=>2*v+tLow[i]+tBack[i+1]-10*(tLow[i+1]+tBack[i]));
   equal("W full visible prefix "+beta+theta,json(w),json([9,9,9,9,4+gamma]));
   const wLow=[0];for(const v of w)wLow.push(Math.floor((v+wLow[wLow.length-1])/10));
   equal("W low prefix remains zero "+beta+theta,json(wLow),json([0,0,0,0,0,0]));
   for(const inner of [0,1])equal("W reflected zero propagation "+beta+theta+inner,json(backward(w,inner).slice(0,5)),json([0,0,0,0,0]));
   correlationRows.push({beta,theta,gamma,S:s,T:t,W:w,Q_low:qLow,Q_back:qB0.slice(0,6),S_low:sLow,S_back:sBack,T_low:tLow,T_back:tBack,W_low:wLow,W_back_visible:[0,0,0,0,0],realizability_claim:false});
  }
 }
 equal("only three beta/gamma pairs retained",json([...new Set(correlationRows.map(r=>r.beta+","+r.gamma))]),json(["0,0","0,1","1,1"]));
 for(let i=0;i<=4;i++){
  contains("T normalized NG specialization "+i,third,"have he := ng_relation t N "+i+" ht (by omega) htng");
  contains("T exact numeral-normalized equation "+i,third,
   "change w "+i+" + 10 * (carry t "+(i+1)+" + backCarry t N "+i+") =\n"+
   "      2 * t "+i+" + carry t "+i+" + backCarry t N "+(i+1)+" at he");
 }
 contains("gamma actual back-bound equation",third,
  "change 10 * backCarry t N 5 ≤ t 5 + backCarry t N 6 ∧\n"+
  "    t 5 + backCarry t N 6 ≤ 10 * backCarry t N 5 + 9 at hBackFive");
 contains("gamma actual inner bit bound",third,"have hInner : backCarry t N 6 ≤ 1 := back_bit t N 6 ht");
 contains("gamma actual outer bit bound",third,"have hGamma : backCarry t N 5 ≤ 1 := back_bit t N 5 ht");
 contains("W backward zero start derives small fifth coefficient",third,"have hwc4 := small_column_carries w N 4 hw (by omega) (by omega)");
 for(let i=3;i>=0;i--)contains("W backward zero-chain exact index "+i,third,
  "change 10 * backCarry w N "+i+" ≤ w "+i+" + backCarry w N "+(i+1)+" ∧\n"+
  "      w "+i+" + backCarry w N "+(i+1)+" ≤ 10 * backCarry w N "+i+" + 9 at he");
 contains("W nongrowth from actual backCarry0",third,"have hwng : carry w N = 0 := by\n    change carry w N = 0 at hwb0\n    exact hwb0");
 check("W outer9 not passed to false small-outer rule",!third.includes("outer_small_no_overflow w"));
 for(const [h,L] of [["cascade_first_growth","6 ≤ L"],["cascade_second_nongrowth","7 ≤ N"],["cascade_third_nongrowth","7 ≤ N"]])contains(h+" exact interior room",header(h),L);
 const frameStart=source.indexOf("def QForwardCascadeFrame"),frameEnd=source.indexOf("theorem "+newNames[0]);
 const frameRaw=source.slice(frameStart,frameEnd).trimEnd(),frameBody=frameRaw.slice(frameRaw.indexOf(":=")+2).trim();
 const expectedLets="let N := L+1\n  let s := nextColumns q L\n  let t := nextColumns s N\n  let w := nextColumns t N\n  let beta := backCarry s N 6\n  let gamma := backCarry t N 5";
 contains("frame same iterates and actual bits",frameBody,expectedLets);
 const frameConjunction=frameBody.slice(frameBody.indexOf("carry q L = 1"));
 const frameFields=chain(frameConjunction);
 equal("frame complete correlated conjunction count",frameFields.length,27);
 const expectedFields=[
  "carry q L = 1","nextWidth q L = N","Admissible N s","carry s N = 0","nextWidth s N = N",
  "Admissible N t","carry t N = 0","nextWidth t N = N","Admissible N w","carry w N = 0","nextWidth w N = N",
  "[s 0,s 1,s 2,s 3,s 4,s 5] = [2,4,9,14,15,14]",
  "[t 0,t 1,t 2,t 3,t 4,t 5] = [4,9,9,9,12,9+beta]",
  "[w 0,w 1,w 2,w 3,w 4] = [9,9,9,9,4+gamma]",
  "[carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,carry q 5,carry q 6] = [0,1,0,0,1,1,1]",
  "[backCarry q L 0,backCarry q L 1,backCarry q L 2,backCarry q L 3,backCarry q L 4,backCarry q L 5] = [1,0,0,1,1,1]",
  "[carry s 0,carry s 1,carry s 2,carry s 3,carry s 4,carry s 5,carry s 6] = [0,0,0,0,1,1,1]",
  "[backCarry s N 0,backCarry s N 1,backCarry s N 2,backCarry s N 3,backCarry s N 4,backCarry s N 5] = [0,0,1,1,1,1]",
  "[carry t 0,carry t 1,carry t 2,carry t 3,carry t 4,carry t 5,carry t 6] = [0,0,0,0,0,1,1]",
  "[backCarry t N 0,backCarry t N 1,backCarry t N 2,backCarry t N 3,backCarry t N 4,backCarry t N 5] = [0,1,1,1,1,gamma]",
  "[carry w 0,carry w 1,carry w 2,carry w 3,carry w 4,carry w 5] = [0,0,0,0,0,0]",
  "[backCarry w N 0,backCarry w N 1,backCarry w N 2,backCarry w N 3,backCarry w N 4] = [0,0,0,0,0]",
  "beta ≤ 1","gamma ≤ 1","beta ≤ gamma","beta=0 → gamma=backCarry t N 6","beta=1 → gamma=1"
 ];
 for(let i=0;i<expectedFields.length;i++)same("complete cascade field "+(i+1),frameFields[i],expectedFields[i]);
 const genericProof=body(newNames[0]);
 contains("generic first helper exact full5 call",genericProof,"cascade_first_growth q L hq hL hPrefix");
 contains("generic second helper same S and N",genericProof,"cascade_second_nongrowth s (L+1) hs (by omega) hSP");
 contains("generic third helper uses actual beta",genericProof,"cascade_third_nongrowth t (L+1) (backCarry s (L+1) 6) ht (by omega) hBeta hTP");
 contains("generic keeps all27 fields",genericProof,
  "exact ⟨hqg,hwq,hs,hsng,hws,ht,htng,hwt,hw,hwng,hww,\n"+
  "    hSP,hTP,hWP,hQL,hQB,hSL,hSB,hTL,hTB,hWL,hWB,\n"+
  "    hBeta,hGamma,hBetaGamma,hGammaZero,hGammaOne⟩");
 const oldActual=header(oldNames[1],baseSource),newActual=header(newNames[1]);
 equal("actual public six caller types unchanged",json(binders(newActual,newNames[1])),json(binders(oldActual,oldNames[1])));
 const marker="∃ u r q,",oldPos=oldActual.indexOf(marker),newPos=newActual.indexOf(marker);
 check("same original u r q existential",oldPos>=0&&newPos>=0);
 equal("entire original header and let-frame before witnesses unchanged",
  newActual.slice(0,newPos).replace("theorem "+newNames[1],"theorem "+oldNames[1]),oldActual.slice(0,oldPos));
 const oldRecord=oldActual.slice(oldPos+marker.length).trim(),newAfter=newActual.slice(newPos+marker.length).trim();
 const newTop=X.split(newAfter,"∧");
 same("whole original record first conjunction",X.strip(newTop[0]),oldRecord);
 const addition=X.split(newTop[1],"∧");
 same("new frame is SAME original canonical Q",addition[0],"QForwardCascadeFrame (columnSum q L) L");
 const actualProof=body(newNames[1]);
 contains("actual sole old supplier call exact",actualProof,"actual196_current_eight_third_prefix t d L hd hL hPrefix");
 contains("actual original witness record kept before unpacking",actualProof,"have hParentKeep := hParent");
 contains("actual new frame kept before unpacking",actualProof,"have hFrameKeep := hFrame");
 contains("actual Q admissibility derives from SAME canonical q",actualProof,
  "NormalizationBridge.canonical_admissible (Lychrel196.orbit 196 (t+3)) q L hq");
 contains("actual full5 call on SAME Q0",actualProof,"physical_q1127161715_forward_cascade Q0 L hQadm (by omega) hQP");
 const canonicalSteps=[
  {time:3,next:4,digits:"q",q:"Q0",width:"L",can:"hq",rep:"(fun _ _ => rfl)",out:"s",outCan:"hs",outRep:"hSrep",widthFact:"hwQ",target:"S"},
  {time:4,next:5,digits:"s",q:"S",width:"N",can:"hs",rep:"hSrep",out:"a",outCan:"ha",outRep:"hTrep",widthFact:"hwS",target:"T"},
  {time:5,next:6,digits:"a",q:"T",width:"N",can:"ha",rep:"hTrep",out:"w",outCan:"hw",outRep:"hWrep",widthFact:"hwT",target:"W"}
 ];
 equal("actual exactly three new representation calls",(actualProof.match(/:= representation_next/g)||[]).length,3);
 for(const st of canonicalSteps){
  contains("actual representation call t+"+st.next,actualProof,
   "obtain ⟨"+st.out+","+st.outCan+","+st.outRep+"⟩ := representation_next\n"+
   "    (Lychrel196.orbit 196 (t+"+st.time+")) "+st.digits+" "+st.q+" "+st.width+" "+st.can+" "+st.rep);
  contains("actual width rewrite before canonical next t+"+st.next,actualProof,"rw ["+st.widthFact+"] at "+st.outCan+" "+st.outRep);
  contains("actual canonical time target t+"+st.next,actualProof,"change Canonical (Lychrel196.orbit 196 (t+"+st.next+")) "+st.out+" N at "+st.outCan);
  contains("actual finite-interval representation t+"+st.next,actualProof,"change ∀ i, i < N → columnSum "+st.out+" N i = "+st.target+" i at "+st.outRep);
  contains("actual same-row carry transport t+"+st.next,actualProof,
   "(carry_congr_upto (columnSum "+st.out+" N) "+st.target+" N "+st.outRep+" N (Nat.le_refl N)).trans h"+st.target+"ng");
  const wpos=actualProof.indexOf("rw ["+st.widthFact+"] at"),cpos=actualProof.indexOf("change Canonical (Lychrel196.orbit 196 (t+"+st.next+"))");
  check("actual width established before time rewrite "+st.next,wpos>=0&&wpos<cpos);
 }
 for(const [varName,fact] of [["Q0 L","hwQ"],["S N","hwS"],["T N","hwT"]])contains("actual explicit normalized width "+fact,actualProof,"change nextWidth "+varName+" = N at "+fact);
 contains("actual complete SAME witness tuple",actualProof,"exact ⟨u,r,q,hParentKeep,hFrameKeep,s,a,w,hs,ha,hw,\n    hScarry,hTcarry,hWcarry,hSrep,hTrep,hWrep⟩");
 const targetTail="let N := L+1\n       let S := nextColumns (columnSum q L) L\n       let T := nextColumns S N\n       let W := nextColumns T N\n       ∃ s a w,\n"+
  "         Canonical (Lychrel196.orbit 196 (t+4)) s N ∧\n"+
  "         Canonical (Lychrel196.orbit 196 (t+5)) a N ∧\n"+
  "         Canonical (Lychrel196.orbit 196 (t+6)) w N ∧\n"+
  "         carry (columnSum s N) N = 0 ∧\n"+
  "         carry (columnSum a N) N = 0 ∧\n"+
  "         carry (columnSum w N) N = 0 ∧\n"+
  "         (∀ i, i < N → columnSum s N i = S i) ∧\n"+
  "         (∀ i, i < N → columnSum a N i = T i) ∧\n"+
  "         (∀ i, i < N → columnSum w N i = W i)";
 same("whole actual appended canonical result",X.strip(addition[1]),targetTail);
 const endpoints=[];
 for(let i=0;i<metadata.endpoints.length;i++){
  const e=metadata.endpoints[i],h=header(e.name);
  equal("ordered endpoint "+i,e.name,expectedNames[i]);
  same("complete source type metadata "+e.name,signatureText(e.name),e.type);
  equal("full arity "+e.name,binders(h,e.name).length,e.arity);
  equal("all caller names "+e.name,json(binders(h,e.name).map(x=>x.name)),json(e.arguments));
  contains("source axiom query "+e.name,source,"#print axioms "+e.name);
  contains("audit axiom query "+e.name,audit,"#print axioms "+module+"."+e.name);
  endpoints.push({name:module+"."+e.name,explicit_arguments:e.arity,complete_public_header:h,complete_literal_audit_type:e.expanded_type||e.type});
 }
 const genericMeta=metadata.endpoints[2],actualMeta=metadata.endpoints[3];
 const expectedGenericExpanded=genericMeta.type.replace("QForwardCascadeFrame q L","(\n"+frameBody+"\n)");
 same("generic imported audit exact complete frame expansion",genericMeta.expanded_type,expectedGenericExpanded);
 const expandedActual=actualMeta.type.replace("QForwardCascadeFrame (columnSum q L) L","(\n"+X.subst(frameBody,{q:"(columnSum q L)"})+"\n)");
 same("actual imported audit exact frame expansion with local scope",actualMeta.expanded_type,expandedActual);
 check("expanded actual frame shadowed t scoped inside parentheses",actualMeta.expanded_type.includes("\n) ∧\n      (let N := L+1"));
 const reconstructedAppend=metadata.endpoints.slice(2).map((e,i)=>
  (i===0?"\n":"")+"example\n"+e.expanded_type+" := by\n  exact "+module+"."+e.name+" "+e.arguments.join(" ")+"\n\n#print axioms "+module+"."+e.name+"\n\n").join("");
 equal("entire appended imported audits from full metadata",inv.appended_audit,reconstructedAppend);
 equal("entire imported full4 audit exact",audit,baseAudit+reconstructedAppend);
 equal("new generic caller has no extra Q/history condition",json(binders(header(newNames[0]),newNames[0]).map(x=>x.name)),json(["q","L","hq","hL","hPrefix"]));
 equal("actual caller remains original six",json(binders(newActual,newNames[1]).map(x=>x.name)),json(["t","d","L","hd","hL","hPrefix"]));
 equal("time row metadata exact",json(packet.actual_times),json(["t","t+1","t+2","t+3","t+4","t+5","t+6"]));
 equal("width metadata exact",json(packet.actual_widths),json(["L","L","L","L","L+1","L+1","L+1"]));
 equal("clock metadata exact",json(packet.actual_clocks),json([0,0,0,1,0,0,0]));
 equal("proof-record clocks same",json(proofRecord.clocks),json(packet.actual_clocks));
 contains("limitation preserves nongrowing W",packet.limitation,"W is nongrowing");
 for(const k of ["native","host","provider_original_acquisition","ref_mutations"])equal("candidate no "+k,packet[k],0);
 findings.push(
  {id:"parent",finding:"The entire prior full2 source and audit are recovered byte for byte by the exact inverse. The prior230+16 independent review is bound and not rerun."},
  {id:"imports",finding:"Foundation is the sole import. All eight reused low/back/NG helpers remain literal local private declarations; the new growth helper invokes a public Foundation theorem."},
  {id:"growth_identity",finding:"For0<i<L, L-i+1=L-(i-1) converts the public growth equation to the exact actual reflected previous carry. Both index guards are present."},
  {id:"Q",finding:"Q prefix11,2,7,16,17,15 forces growth and low0,1,0,0,1,1,1/back1,0,0,1,1,1. The resulting S prefix is2,4,9,14,15,14."},
  {id:"S",finding:"S is admissible at L+1 and nongrowing. Its actual NG balances give T prefix4,9,9,9,12,9+beta with beta equal to actual S reflected carry6."},
  {id:"T",finding:"T stays at the same width and nongrowing. The exact backward equation at5 gives gamma=floor((9+beta+theta)/10), theta being actual T reflected carry6."},
  {id:"bits",finding:"The two actual bit bounds yield beta<=gamma, beta0 implies gamma=theta, and beta1 implies gamma1. The four small arithmetic evaluations certify these necessary correlations, not realizability of arbitrary free bits."},
  {id:"W",finding:"W prefix9,9,9,9,4+gamma has low carries0 through5 and reflected carries0 through4. Nongrowth follows from the actual reflected zero chain; outer9 is not incorrectly passed to the small-outer<=8 theorem."},
  {id:"normalization",finding:"Every new specialized column equation uses explicit numeral indices before omega. The source keeps actual low and reflected carry atoms aligned."},
  {id:"room",finding:"The physical endpoint keeps only6<=L. Derived N=L+1 gives7<=N for both NG helpers. The actual endpoint retains the old8<=L domain without an additional room premise."},
  {id:"frame",finding:"The public frame contains all27 width/admissibility/prefix/carry/correlation fields. It uses exact nextColumns iterates rather than unrelated supplied rows."},
  {id:"same_parent",finding:"The actual endpoint returns the same u/r/q witnesses and the complete old record unchanged, then appends the cascade on columnSum q L."},
  {id:"canonical",finding:"Three public representation_next calls create canonical rows at t+4,t+5,t+6. Each actual nextWidth is rewritten before the time/type change, and all three widths are L+1."},
  {id:"carry_transport",finding:"The actual S/T/W clocks are transported through carry_congr_upto on the complete finite interval. No infinite-tail equality is assumed."},
  {id:"times",finding:"The resulting times are t through t+6, widths L,L,L,L,L+1,L+1,L+1, and clocks0001000."},
  {id:"audits",finding:"All four public signatures and complete literal audits match; both new QForwardCascadeFrame occurrences expand exactly. The inner frame's local t is confined to its parentheses, leaving the outer actual time intact."},
  {id:"scope",finding:"The full5 physical endpoint and full6 actual transport add no selected-exit, recurrence, contradiction, occurrence or growing-nine-tail assertion."},
  {id:"execution",finding:"This review is source/API/specification plus direct local carry arithmetic. Native, host, original intake, source producer, prior230 proof review and graph/candidate search were not executed."},
  {id:"history",finding:"A reviewer preparation comparison originally included publication metadata in a minimal pin equality; named bytes/SHA/Git comparisons resolved it. The first saved checker inserted one extra blank line between the new audit examples; its exact separator was corrected. Candidate sources and audits were unchanged."}
 );
 return {report:json({schema:"p196-forward-cascade-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",packet:input.files.packet.pin,module,source:U.pin(source),audit:U.pin(audit),checks_passed:checks.length,findings_count:findings.length,checks,findings,full_endpoint_table:endpoints,complete_literal_audit:audit,new_frame_definition:frameRaw,correlated_local_arithmetic:correlationRows,public_foundation_api_bindings:apiBindings,canonical_steps:canonicalSteps,reused_parent:{report:input.files.parent_review.pin,reproduction:input.files.parent_reproduction.pin,checks:230,findings:16,rerun:false},input_pins:Object.fromEntries(Object.entries(input.files).map(([k,v])=>[k,v.pin])),reviewer_preparation:input.reviewer_preparation,source_corrections:[],operations:input.counters})};
}
