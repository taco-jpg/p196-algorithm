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



const P=JSON.parse(input.packet), I=JSON.parse(P.files["author/INPUTS.json"].content);
const S=P.files["OlderThirdZeroDepartureShortWindow.lean.txt"].content,A=P.files["ImportedAudit.lean.txt"].content;
const E=JSON.parse(P.files["ENDPOINTS.json"].content),B=I.bodies,EP="physical_zero_departure_short_exit";
const pins={packet:"07ffbe1abbe3159a117aa1a0f26a5e6c40dca3b5",source:"32d7357636e1e57a3070a9777875be3524e23c02",audit:"aff6773ae77d9c899de9f621b683ed232caa443f",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",future:"52c63b8df32814d4783e935156b7c5f57dfe7978",first_exit:"6abe587bb84a524b185cd90a75b4c5a6ae2f72c2",fourteen:"d1675dc3e4ebb25c33a0801a6cc9fb9573f465e7",bounded_incoming:"a5b423d76fd07e20c2e34464463d3bb1737dec32",future313:"b84f6f7ff322e8aae3392e2bb5bd85dc6b905a21",first198:"cde0774978167707ee8669a05c710cc6f4ebd731",forward333:"5a273fda4f285d6fc1ba82284d94b08886e0158c"};
function pinText(name,raw,id){const p=U.pin(raw);equal(name+" Git identity",p.git_blob,id);return p;}
pinText("packet",input.packet,pins.packet);
equal("packet bytes",U.pin(input.packet).bytes,734486);
equal("packet SHA256",U.pin(input.packet).sha256,"81b10c238195b7b0d33ef84e18ae188b3186ac5e4c204ed7edad63eba5c427e2");
equal("packet full arity",P.full_arity,71);equal("packet member count",Object.keys(P.files).length,12);
for(const [path,f] of Object.entries(P.files)){const p=U.pin(f.content);equal(path+" bytes",p.bytes,f.bytes);equal(path+" SHA256",p.sha256,f.sha256);equal(path+" Git",p.git_blob,f.git_blob);}
for(const [n,raw] of Object.entries(B)){const p=U.pin(raw);equal(n+" body bytes",p.bytes,I.pins[n].bytes);equal(n+" body SHA256",p.sha256,I.pins[n].sha256);equal(n+" body Git",p.git_blob,I.pins[n].git_blob);}
for(const n of ["source","audit","foundation","future","first_exit","fourteen","bounded_incoming"])pinText("selected "+n,n==="source"?S:n==="audit"?A:B[n],pins[n]);
equal("input source exactly current",B.source,S);equal("input audit exactly current",B.audit,A);
const reused={};
for(const [n,c] of [["future313",313],["first198",198],["forward333",333]]){
 pinText("existing peer "+n,input.peer_reports[n],pins[n]);const r=JSON.parse(input.peer_reports[n]);
 equal(n+" checks",r.passed,c);equal(n+" status",r.status,"PASS_SOURCE_ONLY_UNCOMPILED");
 reused[n]={pin:U.pin(input.peer_reports[n]),checks:r.passed,findings:r.findings.length,source:r.source,audit:r.audit};
}
equal("future bound by313",reused.future313.source.git_blob,pins.future);
equal("first-exit bound by198",reused.first198.source.git_blob,pins.first_exit);
equal("retained333 supplier",reused.forward333.source.git_blob,"eccf2927a7034dac4808edf813b66214567a65b8");
contains("313 retains333",input.peer_reports.future313,pins.forward333);
function declaration(src,name){const re=new RegExp("^(?:private )?(?:theorem|def|abbrev|structure) "+name+"\\b","m"),m=re.exec(src);if(!m)throw Error("Missing declaration "+name);const t=src.slice(m.index),next=/\n(?:(?:private )?(?:theorem|def|abbrev|structure)|namespace|end|#print)\b/.exec(t);return t.slice(0,next?next.index:t.length).trimEnd();}
function header(src,name){return declaration(src,name).split(":=")[0].trimEnd();}
const pub=(src,name)=>X.signature(src,name);
const sig=pub(S,EP),asig=X.signature(A,"example",true),args=binders(sig.header,EP),aa=binders(asig.header,"example");
equal("public count",args.length,71);equal("audit count",aa.length,71);
equal("all public/audit binder bytes",sig.binders,asig.binders);equal("complete result bytes",sig.result,asig.result);
equal("metadata domain",E.endpoints[0].full_domain,sig.binders.trim());equal("metadata result",E.endpoints[0].full_result,sig.result);
equal("metadata names",json(E.endpoints[0].argument_names),json(args.map(x=>x.name)));equal("metadata arguments",E.endpoints[0].arguments,71);
equal("one public theorem",json([...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1])),json([EP]));
equal("audit full application",words(A.split(":=")[1].split("#print")[0].trim().replace(/^by\s+exact\s+/,"")).join(" "),[EP,...args.map(x=>x.name)].join(" "));


for(const [tag,raw] of [["source",S],["audit",A]]){
 equal(tag+" single axiom request",json([...raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1])),json([EP]));
 for(const option of ["autoImplicit false","Elab.async false","maxHeartbeats 4000000","maxRecDepth 100000"])contains(tag+" option "+option,raw,"set_option "+option);
 contains(tag+" carry scope",raw,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
 check(tag+" no holes/new axioms/native proof",!/\b(?:sorry|admit|native_decide|unsafe|by_contra)\b|^\s*(?:axiom|opaque)\s/m.test(raw.replace(/\/-[\s\S]*?-\//g,"")));
}
equal("exact direct imports",json([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1])),json(["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.OlderThirdZeroDepartureNineBlock","P196.Direct196Nongrowth.OlderThirdZeroDepartureFirstNonzero"]));
const future=pub(B.future,"physical_zero_zero_future_frame"),fargs=binders(future.header,"physical_zero_zero_future_frame");
equal("future48",fargs.length,48);
for(let i=0;i<48;i++){equal("future arg"+i+" name",args[i].name,fargs[i].name);same("future arg"+i+" type",args[i].type,i===18?"13 ≤ N":fargs[i].type);}
same("supplier room",fargs[18].type,"8 < N");same("caller room",args[18].type,"13 ≤ N");
const cut=X.split(sig.result,"∧");same("entire future first conjunct",X.strip(cut[0]),X.strip(future.result));
const remaining=chain(cut[1]);equal("new result groups",remaining.length,4);
same("reflection result",remaining[0],"17≤N ∧ (N=17 → m 8=18)");
same("B pair exclusion",remaining[1],"¬ (b 9=9 ∧ b 10=9)");same("F pair exclusion",remaining[2],"¬ (f 9=0 ∧ f 10=0)");
const origExit=pub(B.first_exit,"physical_first_nonzero_after_zero_pair"),origRoom=pub(B.first_exit,"physical_zero_pair_reflected_room");
const outEx=ex(remaining[3]),oldEx=ex(origExit.result),added=X.split(outEx.body,"∧");
equal("same exit binder",outEx.binders,"q");same("only new exit bound",added[0],"q≤10");
same("entire old exit retained",added[1],X.subst(oldEx.body,{j:"q",P:"(N+1)"}));
equal("exit API12",binders(origExit.header,"physical_first_nonzero_after_zero_pair").length,12);
equal("room API9",binders(origRoom.header,"physical_zero_pair_reflected_room").length,9);
const body=declaration(S,EP).slice(declaration(S,EP).indexOf(":=")+2);
contains("same witness",body,"obtain ⟨q,hq⟩ := hExit");contains("same witness return",body,"exact ⟨hFuture,hWidth,hNoBNines,hNoFZeroPair,⟨q,hQUpper,hq⟩⟩");
const futureCall=body.match(/have hFuture := ([^\n]+)/)[1];
equal("old48 exact call",words(futureCall).join(" "),["OlderThirdZeroDepartureNineBlock.physical_zero_zero_future_frame",...args.slice(0,48).map(x=>x.name==="hRoom"?"(by omega)":x.name)].join(" "));
contains("room exact call",body,"m N g hm hRoom hM5 hM6 hM7 hM8");
contains("exit exact call",body,"b f (N+1) hb hf hBZero hBF (by omega) hB7 hF6 hF7 hF8");
const base=chain(X.split(future.result,"∧")[0]);equal("old block32",base.length,32);
const projections={hF6:[4,"f 6=7"],hB7:[8,"b 7=9"],hM8:[13,"m 8=9 ∨ m 8=18"],hK8:[15,"k 8=9"],hJ8:[16,"j 8=9"],hC8:[17,"c 8=9"],hF8:[19,"f 8=0"],hKL9:[24,"carry k 9=0"],hJL9:[25,"carry j 9=0"],hCL9:[26,"carry c 9=0"],hKB9:[28,"backCarry k (N+1) 9=1"],hJB9:[29,"backCarry j (N+1) 9=1"],hCB9:[30,"backCarry c (N+1) 9=1"]};
for(const [n,[ix,term]] of Object.entries(projections)){
 same(n+" inherited field",base[ix],term);const m=body.match(new RegExp("have "+n+" : ([^\\n]+) := hBase((?:\\.[12])+)"));check(n+" projection exists",!!m);same(n+" field type",m[1],term);equal(n+" path",m[2],"."+Array(ix).fill(2).concat(1).join("."));
}
same("B-prefix projection",X.project(oldEx.body,[2,2,2,2,1]),"∀ i, 7 ≤ i → i < j → b i=9");
same("nonzero projection",X.project(oldEx.body,[2,2,1]),"f j≠0");
for(const t of ["hq.2.2.2.2.1 9 (by decide) (by omega)","hq.2.2.2.2.1 10 (by decide) (by omega)","have hQCases : q=9 ∨ q=10 := by omega","apply hq.2.2.1"])contains("exit contradiction",body,t);
const copies=[];
for(const [donor,names] of [["fourteen",["incoming_a_base","growth_identity"]],["bounded_incoming",["IncomingBaseCases","incoming_a_complete"]],["future",["ng_emission","low_bounds","back_bounds","ng_relation","low_bit","back_bit"]]])
 for(const name of names){equal("literal copy "+name,declaration(S,name),declaration(B[donor],name));copies.push({name,donor:pins[donor],pin:U.pin(declaration(S,name))});}


const predicates={
 Cell:String.raw`private structure Cell where
  value : Nat low : Nat back : Nat nextLow : Nat nextBack : Nat
  value_bound : value ≤ 18 low_bit : low ≤ 1 back_bit : back ≤ 1 nextLow_bit : nextLow ≤ 1 nextBack_bit : nextBack ≤ 1
  low_lower : 10*nextLow ≤ value+low low_upper : value+low ≤ 10*nextLow+9
  back_lower : 10*back ≤ value+nextBack back_upper : value+nextBack ≤ 10*back+9`,
 NG:"private def NG (a : Cell) (n : Nat) : Prop := n+10*(a.nextLow+a.back)=2*a.value+a.low+a.nextBack",
 Matched:"private def Matched (a : Cell) (base : Nat) : Prop := a.value=base+9*a.back ∧ a.nextLow=a.back",
 Linked:"private def Linked (a b : Cell) : Prop := b.low=a.nextLow ∧ b.back=a.nextBack",
 Growth:"private def Growth (a b : Cell) (n : Nat) : Prop := n+10*(b.nextLow+a.back)=b.value+b.low+a.value+b.back",
 Snap:"private def Snap (a : Cell) (q l b : Nat) : Prop := a.value=q ∧ a.nextLow=l ∧ a.nextBack=b",
 Window:"private structure Window where x : Cell w : Cell v : Cell s : Cell m : Cell k : Cell j : Cell c : Cell b : Nat",
 WindowStep:"private structure WindowStep (p q : Window) : Prop where lx : Linked p.x q.x lw : Linked p.w q.w lv : Linked p.v q.v ls : Linked p.s q.s lm : Linked p.m q.m lk : Linked p.k q.k lj : Linked p.j q.j lc : Linked p.c q.c xw : Growth p.x q.x q.w.value wv : NG q.w q.v.value vs : NG q.v q.s.value sm : NG q.s q.m.value mk : Growth p.m q.m q.k.value kj : NG q.k q.j.value jc : NG q.j q.c.value cb : NG q.c q.b",
 Seed:"private def Seed (p : Window) : Prop := Snap p.k 9 0 1 ∧ Snap p.j 9 0 1 ∧ Snap p.c 9 0 1 ∧ ((Matched p.x 3 ∧ Snap p.w 10 1 1 ∧ Snap p.v 2 0 0 ∧ Snap p.s 4 0 1 ∧ Snap p.m 9 0 0) ∨ (Matched p.x 4 ∧ Snap p.w 11 1 1 ∧ Snap p.v 4 0 1 ∧ Snap p.s 9 0 0 ∧ p.m.value=18))",
 FirstCore:"private def FirstCore (q : Window) : Prop := (q.k.value=18 ∧ q.j.value=17 ∧ q.c.value=14 ∧ Matched q.m 9) ∨ (q.w.value=12 ∧ q.v.value=6 ∧ q.s.value=12 ∧ q.m.value=5 ∧ q.k.value=14 ∧ q.j.value=9 ∧ q.c.value=9 ∧ Matched q.x 9) ∨ (q.w.value=12 ∧ q.v.value=5 ∧ q.s.value=10 ∧ q.m.value=0 ∧ q.k.value=9 ∧ q.j.value=9 ∧ q.c.value=9 ∧ Matched q.x 9) ∨ (q.w.value=13 ∧ q.v.value=7 ∧ q.s.value=14 ∧ q.m.value=8 ∧ q.k.value=17 ∧ q.j.value=14 ∧ q.c.value=9) ∨ (q.w.value=14 ∧ q.v.value=10 ∧ q.s.value=0 ∧ q.m.value=0 ∧ q.k.value=9 ∧ q.j.value=9 ∧ q.c.value=9 ∧ q.x.value=9 ∧ q.x.back=1 ∧ q.x.nextLow=0)",
 FirstCases:"private def FirstCases (q : Window) : Prop := (q.w.low=1 ∧ q.w.back=1 ∧ q.v.low=0 ∧ q.s.low=0 ∧ q.k.low=0 ∧ q.k.back=1 ∧ q.j.low=0 ∧ q.j.back=1 ∧ q.c.low=0 ∧ q.c.back=1) ∧ (NG q.w q.v.value ∧ NG q.v q.s.value ∧ NG q.s q.m.value ∧ NG q.k q.j.value ∧ NG q.j q.c.value ∧ NG q.c 9) ∧ FirstCore q",
 Terminal:"private def Terminal (q : Window) : Prop := (Matched q.m 3 ∧ q.k.nextLow=1 ∧ q.k.nextBack=1 ∧ q.j.nextBack=1) ∨ (q.m.value=9 ∧ q.m.back=0 ∧ q.m.nextLow=0 ∧ q.m.nextBack=0 ∧ q.k.nextBack=0 ∧ q.s.nextLow=1 ∧ q.s.nextBack=0) ∨ (Matched q.x 5 ∧ q.m.value=18 ∧ q.k.nextBack=0 ∧ q.w.nextLow=1 ∧ q.w.nextBack=0 ∧ q.v.nextLow=0 ∧ q.v.nextBack=0 ∧ q.s.nextLow=1 ∧ q.s.nextBack=1)"
};
for(const [n,expected] of Object.entries(predicates))same("literal scalar interpretation "+n,declaration(S,n),expected);
const linkProof=declaration(S,"actual_window_step"),physicalCells=declaration(S,"actualCell"),physicalWindows=declaration(S,"actualWindow");
for(const [field,exp] of Object.entries({value:"q i",low:"carry q i",back:"backCarry q L i",nextLow:"carry q (i+1)",nextBack:"backCarry q L (i+1)"}))contains("actualCell "+field,physicalCells,field+" := "+exp);
for(const [f,exp] of Object.entries({value_bound:"hq.2.2.1 i hi",low_bit:"low_bit q L i hq (Nat.le_of_lt hi)",back_bit:"back_bit q L i hq",nextLow_bit:"low_bit q L (i+1) hq (by omega)",nextBack_bit:"back_bit q L (i+1) hq",low_lower:"(low_bounds q i).1",low_upper:"(low_bounds q i).2",back_lower:"(back_bounds q L i hq hi).1",back_upper:"(back_bounds q L i hq hi).2"}))contains("actualCell bound "+f,physicalCells,f+" := "+exp);
for(const [r,width,h] of [["x","(N-1)","hi"],["w","N","(by omega)"],["v","N","(by omega)"],["s","N","(by omega)"],["m","N","(by omega)"],["k","(N+1)","(by omega)"],["j","(N+1)","(by omega)"],["c","(N+1)","(by omega)"]])contains("SAME window "+r,physicalWindows,r+" := actualCell "+r+" "+width+" i h"+r+" "+h);
contains("actual B",physicalWindows,"b := b i");contains("X interior",physicalWindows,"(hi : i<N-1)");
equal("eight exact links",(linkProof.match(/⟨rfl,rfl⟩/g)||[]).length,8);


const physicalEdges=[["growing_relation x (N-1) i hx hi hXG","hXW"],["ng_relation w N (i+1) hw (by omega) hW0","hWV"],["ng_relation v N (i+1) hv (by omega) hV0","hVS"],["ng_relation s N (i+1) hs (by omega) hS0","hSM"],["growing_relation m N i hm (by omega) hM1","hMK"],["ng_relation k (N+1) (i+1) hk (by omega) hK0","hKJ"],["ng_relation j (N+1) (i+1) hj (by omega) hJ0","hJC"],["ng_relation c (N+1) (i+1) hc (by omega) hC0","hCB"]];
for(const [application,map] of physicalEdges){contains("physical equation "+map,linkProof,"have he := "+application);contains("actual map "+map,linkProof,"rw ["+map+" (i+1) (by omega)] at he");}
equal("eight physical returns",(linkProof.match(/    exact he/g)||[]).length,8);
for(const t of ["q (i+1)+carry q (i+1)+q i+backCarry q L (i+1)","simp only [Nat.add_sub_cancel] at he","change nextColumns q L (i+1)+10*backCarry q L i=","column_equation q (i+1)"])contains("growing actual indexing",declaration(S,"growing_relation"),t);
for(const [name,term] of [["column_equation","output q i + 10 * carry q (i + 1) = q i + carry q i"],["back_column_equation","backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)"]])same("Foundation "+name,pub(B.foundation,name).result,term);
contains("reflected carry definition",B.foundation,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
for(let i=5;i<=11;i++)contains("derived column"+i,body,"let p"+i+" := R "+i+" (by omega)");
for(let i=5;i<=10;i++)contains("consecutive step"+i,body,"hStep "+i+" (by omega)");
for(const r of ["w","v","s"])contains("fifth carry specialization "+r,body,"low_bounds "+r+" 5");
equal("three numeral specializations",(body.match(/simp only \[Nat.reduceAdd\] at h/g)||[]).length,3);
contains("actual seed",body,"zero_seed p5 p6 p7 p8 h56 h67 h78 hX5Matched");
contains("third column unconditional",body,"seed_forbids_two_nines p8 p9 p10 p11 hSeed h89 h910 h1011 hNine.1 hNine.2");
same("terminal no B premise",header(S,"terminal_no_successor"),"private theorem terminal_no_successor (p q : Window) (hp : Terminal p) (h : WindowStep p q) : False");
contains("analytic local composition",declaration(S,"seed_forbids_two_nines"),"terminal_no_successor c d (second_window b c (first_window a b ha hab hb) hbc hc) hcd");
const cells=[];
for(let v=0;v<=18;v++)for(let l=0;l<=1;l++)for(let nb=0;nb<=1;nb++)cells.push({v,l,b:Math.floor((v+nb)/10),nl:Math.floor((v+l)/10),nb});
const tuple=a=>[a.v,a.l,a.b,a.nl,a.nb], ng=a=>2*a.v+a.l+a.nb-10*(a.nl+a.b), linked=(a,b)=>b.l===a.nl&&b.b===a.nb;
const matched=(a,n)=>a.v===n+9*a.b&&a.nl===a.b, grow=(a,b)=>b.v+b.l+a.v+b.b-10*(b.nl+a.b);
const at=(v,l=null,b=null)=>cells.filter(c=>(v===null||c.v===v)&&(l===null||c.l===l)&&(b===null||c.b===b));
const ports=(l,b)=>at(null,l,b), unique=a=>[...new Set(a.map(x=>JSON.stringify(x)))].sort().map(JSON.parse);
equal("complete individual cells",cells.length,76);
let completeCount=0;
for(let v=0;v<=18;v++)for(let l=0;l<=1;l++)for(let b=0;b<=1;b++)for(let nl=0;nl<=1;nl++)for(let nb=0;nb<=1;nb++)
 if(10*nl<=v+l&&v+l<=10*nl+9&&10*b<=v+nb&&v+nb<=10*b+9){completeCount++;check("cell completeness "+[v,l,b,nl,nb].join(","),cells.some(c=>tuple(c).join(",")===[v,l,b,nl,nb].join(",")));}
equal("complete floor representation count",completeCount,76);
for(const a of cells){
 const n=ng(a);
 check("cell NG implications "+tuple(a).join(","),n>=0&&n<=18&&
 (a.l!==0||a.b!==0||(a.v<=9&&a.nl===0&&n===2*a.v+a.nb))&&
 (a.l!==1||a.b!==1||(a.v>=9&&a.nl===1&&n+19===2*a.v+a.nb))&&
 (a.l!==0||a.b!==1||((a.v===9&&a.nl===0&&a.nb===1&&n===9)||(a.v>=10&&a.nl===1&&n+20===2*a.v+a.nb)))&&
 (a.l!==1||a.b!==0||((a.v===9&&a.nl===1&&a.nb===0&&n===9)||(a.v<=8&&a.nl===0&&n===2*a.v+1+a.nb))));
 for(let offset=1;offset<=10;offset++)if(a.v+a.b===offset+10*a.nl)
  check("offset "+offset+" "+tuple(a).join(","),offset<=9?matched(a,offset):(a.v===9&&a.b===1&&a.nl===0));
}
const growthCases=[];
for(const p of cells){const off=p.v-9*p.b;if(off<0||!matched(p,off))continue;for(const q of cells)if(linked(p,q)&&grow(p,q)>=0){const n=grow(p,q);growthCases.push([tuple(p),tuple(q),off,n]);}}
check("complete matched-growth cancellation/bounds",growthCases.length>0&&growthCases.every(([p,q,off,n])=>n+10*q[3]===q[0]+off+q[2]&&off<=n+1&&n<=off+10),{states:growthCases.length,pin:U.pin(json(growthCases))});
function tails(p){const rows=[];for(const c of ports(...p[2]).filter(c=>ng(c)===9))for(const j of ports(...p[1]).filter(j=>ng(j)===c.v))for(const k of ports(...p[0]).filter(k=>ng(k)===j.v))rows.push({k,j,c});return rows;}
const corners={zero:tails([[0,1],[0,1],[0,1]]),one:tails([[1,1],[1,0],[1,1]]),middle:tails([[1,1],[0,1],[0,1]]),upper:tails([[1,0],[1,1],[0,1]])};
equal("corner000 exact coefficients",json(unique(corners.zero.map(r=>[r.k.v,r.j.v,r.c.v]))),json([[14,9,9],[17,14,9],[18,17,14],[9,9,9]].sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b)))));
check("corner111 full correlated ports",corners.one.length>0&&corners.one.every(r=>json([tuple(r.k),tuple(r.j),tuple(r.c)])===json([[12,1,1,1,1],[6,1,0,0,1],[14,1,1,1,0]])));
equal("corner100 exact coefficients",json(unique(corners.middle.map(r=>[r.k.v,r.j.v,r.c.v]))),json([[14,9,9],[16,14,9],[18,17,14]]));
check("corner110 upper7",corners.upper.length>0&&corners.upper.every(r=>r.k.v<=7),corners.upper.map(r=>[r.k.v,r.j.v,r.c.v]));
function upstream(wp,vp,sp,target){const out=[];for(const w of ports(...wp))for(const v of at(ng(w),...vp))for(const s of at(ng(v),...sp))if(target.includes(ng(s)))out.push({w,v,s,m:ng(s)});return out;}


function firstLabels(q){
 const {x,w,v,s,m,k,j,c}=q,tag=[];
 if(k.v===18&&j.v===17&&c.v===14&&matched(m,9))tag.push(1);
 if(w.v===12&&v.v===6&&s.v===12&&m.v===5&&k.v===14&&j.v===9&&c.v===9&&matched(x,9))tag.push(2);
 if(w.v===12&&v.v===5&&s.v===10&&m.v===0&&k.v===9&&j.v===9&&c.v===9&&matched(x,9))tag.push(3);
 if(w.v===13&&v.v===7&&s.v===14&&m.v===8&&k.v===17&&j.v===14&&c.v===9)tag.push(4);
 if(w.v===14&&v.v===10&&s.v===0&&m.v===0&&k.v===9&&j.v===9&&c.v===9&&x.v===9&&x.b===1&&x.nl===0)tag.push(5);
 return tag;
}
const firstCases=[];
for(const mode of [0,1]){
 const off=mode===0?3:4;
 for(const u of upstream([1,1],[0,mode],[0,1-mode],Array.from({length:19},(_,i)=>i)))
 for(const m of at(u.m,mode,mode===0?0:null)){
  const kValue=mode===0?m.v+9:m.v+9+m.b-10*m.nl;
  for(const tail of corners.zero.filter(t=>t.k.v===kValue))
  for(const x of cells.filter(x=>u.w.v+10*x.nl===x.v+off+x.b)){
   const q={x,w:u.w,v:u.v,s:u.s,m,...tail},labels=firstLabels(q);
   check("first case complete "+firstCases.length,labels.length===1,{mode,labels,values:[x.v,u.w.v,u.v.v,u.s.v,m.v,tail.k.v,tail.j.v,tail.c.v]});
   firstCases.push({seed:mode+1,case:labels[0],cells:["x","w","v","s","m","k","j","c"].map(n=>tuple(q[n]))});
  }
 }
}
equal("all five first alternatives occur",json(unique(firstCases.map(r=>r.case))),json([1,2,3,4,5]));
const inferences=[];
function infer(name,value,low,back,output,next){
 const a=at(value,low,back).filter(c=>ng(c)===output);
 check(name,a.length>0&&a.every(c=>c.nl===next[0]&&c.nb===next[1]),a.map(tuple));inferences.push({name,cells:a.map(tuple),next});
}
infer("case1 K18 toJ17",18,0,1,17,[1,1]);infer("case1 J17 toC14",17,0,1,14,[1,0]);infer("case1 C14 toB9",14,0,1,9,[1,1]);
infer("case2 K14 toJ9",14,0,1,9,[1,1]);infer("case2 J9 toC9",9,0,1,9,[0,1]);infer("case2 C9 toB9",9,0,1,9,[0,1]);
infer("case2 W12 toV6",12,1,1,6,[1,1]);infer("case2 V6 toS12",6,0,null,12,[0,0]);infer("case2 S12 toM5",12,0,null,5,[1,1]);
infer("case3 W12 toV5",12,1,1,5,[1,0]);infer("case3 V5 toS10",5,0,null,10,[0,0]);infer("case3 S10 toM0",10,0,null,0,[1,0]);
infer("case4 K17 toJ14",17,0,1,14,[1,0]);infer("case4 J14 toC9",14,0,1,9,[1,1]);infer("case4 C9 toB9",9,0,1,9,[0,1]);
infer("case5 W14 toV10",14,1,1,10,[1,1]);infer("case5 V10 toS0",10,0,null,0,[1,0]);infer("case5 S0 toM0",0,0,null,0,[0,0]);
function growPairs(pred,test){const out=[];for(const p of cells.filter(pred))for(const q of cells)if(linked(p,q)){const n=grow(p,q);if(n>=0&&test(p,q,n))out.push({p,q,n});}return out;}
const gCase1=growPairs(p=>matched(p,9),(_p,_q,n)=>n===12);
check("second case1 derives matched M3",gCase1.length>0&&gCase1.every(r=>matched(r.q,3)),gCase1.map(r=>[tuple(r.p),tuple(r.q),r.n]));
const gCase2=growPairs(p=>p.v===5,(_p,_q,n)=>[14,16,18].includes(n));
check("second case2 excludes K16/K18, preserves M9/M18",gCase2.length>0&&gCase2.every(r=>r.n===14&&matched(r.q,9)),gCase2.map(r=>[tuple(r.p),tuple(r.q),r.n]));
const middleNext=upstream([1,1],[0,0],[1,1],[9,18]);
check("second case2 exact terminal carry implications",middleNext.length>0&&middleNext.every(r=>r.m===9?(r.s.nl===1&&r.s.nb===0):(r.w.v===14&&r.w.nl===1&&r.w.nb===0&&r.v.v===9&&r.v.nl===0&&r.v.nb===0&&r.s.v===18&&r.s.nl===1&&r.s.nb===1)),middleNext.map(r=>[tuple(r.w),tuple(r.v),tuple(r.s),r.m]));
check("case2 M9 complete zero outgoing cuts",gCase2.filter(r=>r.q.v===9).every(r=>r.q.b===0&&r.q.nl===0&&r.q.nb===0));
check("case2 K14 nextBack0",corners.middle.filter(r=>r.k.v===14).every(r=>r.k.nb===0));
const gCase3=growPairs(p=>p.v===0,(_p,_q,n)=>corners.zero.some(t=>t.k.v===n));
check("second case3 tail forces matched M9",gCase3.length>0&&gCase3.every(r=>r.n===9&&matched(r.q,9)));
const zeroNext=upstream([1,0],[0,0],[1,0],[9,18]);
check("second case3 W upper1 versus matched9 lower8",zeroNext.length>0&&zeroNext.every(r=>r.w.v<=1),zeroNext.map(r=>[tuple(r.w),tuple(r.v),tuple(r.s),r.m]));
const gCase4=growPairs(p=>p.v===8,()=>true);
check("second case4 growing lower8 versus corner upper7",gCase4.length>0&&gCase4.every(r=>r.n>=8),unique(gCase4.map(r=>r.n)));
const xCase5=growPairs(p=>p.v===9&&p.b===1&&p.nl===0,()=>true);
check("second case5 W upper9",xCase5.length>0&&xCase5.every(r=>r.n<=9),unique(xCase5.map(r=>r.n)));
const lastNext=upstream([1,1],[1,0],[0,0],Array.from({length:19},(_,i)=>i)).filter(r=>r.w.v<=9);
check("second case5 exact V0 and M upper5",lastNext.length>0&&lastNext.every(r=>r.w.v===9&&r.v.v===0&&r.m<=5),lastNext.map(r=>[tuple(r.w),tuple(r.v),tuple(r.s),r.m]));
const lastGrowth=growPairs(p=>p.v===0,(_p,q)=>q.v<=5);
check("second case5 K upper6 versus back1 lower9",lastGrowth.length>0&&lastGrowth.every(r=>r.n<=6)&&ports(null,1).every(c=>c.v>=9));
const terminalA=growPairs(p=>matched(p,3),()=>true);
check("terminalA growth upper13",terminalA.length>0&&terminalA.every(r=>r.n<=13));
check("terminalA K/J lower14",ports(1,1).filter(k=>ng(k)>=9).every(k=>k.v>=14)&&ports(null,1).every(j=>j.v>=9));
const terminalB=growPairs(p=>p.v===9&&p.b===0&&p.nl===0&&p.nb===0,(_p,_q,n)=>n<=9);
check("terminalB current M0",terminalB.length>0&&terminalB.every(r=>r.q.v===0));
check("terminalB S10 cannot output0",ports(1,0).every(s=>ng(s)!==0));
const terminalC=growPairs(p=>p.v===18,(_p,_q,n)=>n<=9);
check("terminalC M0/M9",terminalC.length>0&&terminalC.every(r=>r.q.v===0||r.q.v===9));
const thirdNext=upstream([1,0],[0,0],[1,1],[0,9]);
check("terminalC W upper3 versus matched5 lower4",thirdNext.length>0&&thirdNext.every(r=>r.w.v<=3),thirdNext.map(r=>[tuple(r.w),tuple(r.v),tuple(r.s),r.m]));
check("terminalB/C back0 coefficient upper9",ports(null,0).every(c=>c.v<=9));


const zeroChain=upstream([1,1],[0,0],[0,0],[0]);
check("zero columns unique W9/V0/S0 and linked ports",zeroChain.length>0&&zeroChain.every(r=>r.w.v===9&&r.w.nl===1&&r.w.nb===1&&r.v.v===0&&r.v.nl===0&&r.v.nb===0&&r.s.v===0&&r.s.nl===0&&r.s.nb===0),zeroChain.map(r=>[tuple(r.w),tuple(r.v),tuple(r.s)]));
for(const [oldBase,newBase] of [[7,2],[2,7]]){
 const rows=growPairs(p=>matched(p,oldBase),(_p,_q,n)=>n===9);
 check("zero-column X phase "+oldBase+" to"+newBase,rows.length>0&&rows.every(r=>matched(r.q,newBase)),rows.map(r=>[tuple(r.p),tuple(r.q)]));
}
const seedGrowth=growPairs(p=>p.v===0,(_p,q,n)=>[9,18].includes(q.v)&&n===9);
check("M8 nine branch keeps zero cuts",seedGrowth.filter(r=>r.q.v===9).length>0&&seedGrowth.filter(r=>r.q.v===9).every(r=>r.q.b===0&&r.q.nl===0&&r.q.nb===0));
equal("M8 eighteen reflected carry stays free",json(unique(seedGrowth.filter(r=>r.q.v===18).map(r=>r.q.nb))),json([0,1]));
const seedUp=upstream([1,1],[0,0],[0,0],[9,18]);
check("two full eighth-column upstream seeds",seedUp.length>0&&seedUp.every(r=>r.m===9?json([tuple(r.w).filter((_,i)=>[0,3,4].includes(i)),tuple(r.v).filter((_,i)=>[0,3,4].includes(i)),tuple(r.s).filter((_,i)=>[0,3,4].includes(i))])===json([[10,1,1],[2,0,0],[4,0,1]]):json([tuple(r.w).filter((_,i)=>[0,3,4].includes(i)),tuple(r.v).filter((_,i)=>[0,3,4].includes(i)),tuple(r.s).filter((_,i)=>[0,3,4].includes(i))])===json([[11,1,1],[4,0,1],[9,0,0]])),seedUp.map(r=>[tuple(r.w),tuple(r.v),tuple(r.s),r.m]));
for(const [n,off] of [[10,3],[11,4]]){
 const rows=growPairs(p=>matched(p,7),(_p,_q,k)=>k===n);
 check("eighth X matched "+off,rows.length>0&&rows.every(r=>matched(r.q,off)));
}
const extra=[
 ["x","Nat → Nat"],["w","Nat → Nat"],["v","Nat → Nat"],["s","Nat → Nat"],
 ["hx","Admissible (N-1) x"],["hw","Admissible N w"],["hv","Admissible N v"],["hs","Admissible N s"],
 ["hXGrow","carry x (N-1)=1"],["hWZero","carry w N=0"],["hVZero","carry v N=0"],["hSZero","carry s N=0"],
 ["hXW","∀ i, i<N → nextColumns x (N-1) i=w i"],["hWV","∀ i, i<N → nextColumns w N i=v i"],["hVS","∀ i, i<N → nextColumns v N i=s i"],["hSM","∀ i, i<N → nextColumns s N i=m i"],
 ["hX5","x 5=7 ∨ x 5=16"],["hW5","w 5=10"],["hV5","v 5=1"],["hS5","s 5=3"],
 ["hWBack6","backCarry w N 6=1"],["hVBack6","backCarry v N 6=0"],["hSBack6","backCarry s N 6=0"]];
for(let i=0;i<extra.length;i++){equal("new explicit arg"+(i+48),args[i+48].name,extra[i][0]);same("new explicit type"+(i+48),args[i+48].type,extra[i][1]);}
for(const [name,snippets] of [
 ["first_window",["corner_zero_zero_zero q.k q.j q.c","rcases hRest with hn | he","rcases ht with ht | ht | ht | ht","offset_nine q.x","offset_ten q.x"]],
 ["second_window",["rcases hCases with hTail | hMiddle | hZero | hEight | hLast","corner_one_one_one q.k q.j q.c","corner_one_zero_zero q.k q.j q.c","corner_one_one_zero_upper q.k q.j q.c","have hSmall : q.w.value≤1","have hKUpper : q.k.value≤6"]],
 ["terminal_no_successor",["rcases hp with ha | hb | hc","matched_growth_bounds p.m q.m 3","have hKLower : 14≤q.k.value","have hM0 : q.m.value=0","have hMCases : q.m.value=0 ∨ q.m.value=9","have hWUpper : q.w.value≤3","matched_growth_bounds p.x q.x 5"]],
 ["zero_seed",["rcases hM8 with hm9 | hm18","offset_regular p6.x 2","offset_regular p7.x 7","offset_regular p8.x 3","offset_regular p8.x 4"]]
]) for(const t of snippets)contains("reviewed analytic proof "+name,declaration(S,name),t);
const codeScope={
 source_pins:U.pin(S),audit_pins:U.pin(A),graph_program_executed:false,
 new_local_verification:"Complete individual Cell constraints and factorized analytic implication tables only; no 1040-state graph, saved projection, author checker, previous source suite, or native execution.",
 cells:cells.map(tuple),matched_growth:{count:growthCases.length,pin:U.pin(json(growthCases))},
 corners:Object.fromEntries(Object.entries(corners).map(([k,rs])=>[k,rs.map(r=>[tuple(r.k),tuple(r.j),tuple(r.c)])])),
 first_alternatives:firstCases,previous_column_inferences:inferences,
 second_case2:middleNext.map(r=>[tuple(r.w),tuple(r.v),tuple(r.s),r.m]),
 second_case3:zeroNext.map(r=>[tuple(r.w),tuple(r.v),tuple(r.s),r.m]),
 second_case5:lastNext.map(r=>[tuple(r.w),tuple(r.v),tuple(r.s),r.m]),
 terminal_case3:thirdNext.map(r=>[tuple(r.w),tuple(r.v),tuple(r.s),r.m]),
 zero_columns:zeroChain.map(r=>[tuple(r.w),tuple(r.v),tuple(r.s)]),
 seed_growth:seedGrowth.map(r=>[tuple(r.p),tuple(r.q),r.n]),
 seed_upstream:seedUp.map(r=>[tuple(r.w),tuple(r.v),tuple(r.s),r.m])
};
findings.push(
 "The frozen full71 source and literal audit are unchanged. This is an independent source/API/mathematics review, not Lean compilation, official replay, axiom acceptance, or an actual196 admission.",
 "All12 original packet members and all supplied context bodies are hash-bound; previous333+20,313+18 and198+20 reports are reused without executing their checkers or proofs.",
 "All71 caller arguments match the literal audit. The first48 retain the future supplier interface, with explicit caller room13<=N discharging its weaker8<N premise. The extra23 specify actual X/W/V/S rows, clocks, maps and existing group-zero fifth cuts.",
 "The complete old32-field block and future F/A/E frame are retained as the first result. No inherited carry, matched-case alternative, or equality is dropped.",
 "The previously reviewed reflection endpoint supplies17<=N and N=17 implies M8=18 internally. X has widthN-1, so every constructed Cell at5 through11 is strictly interior without any new width premise.",
 "Cell records exactly the coefficient bound and both decimal carry inequalities. Its76 scalar instances are exhaustive; the independent checker verifies NG cases, regular offsets, nine/ten wraps, and complete matched-growing bounds.",
 "The reflected carry is the actual Foundation carry atL-i. The actualCell bounds use the exact Foundation symmetry and admissibility projections; no arbitrary reflected-port identification is inserted.",
 "WindowStep carries all eight Linked relations, two growing edges X->W and M->K with the previous coefficient, and six current-column nongrowing relations. The actual realization uses exact map direction and actual row widths.",
 "The growing helper explicitly reduces(i+1)-1 to i before changing reflected terms. Fifth-column bounds use Nat.reduceAdd before omega, so the public proof does not rely on unmatched numeral atoms.",
 "The two zero columns force W9,V0,S0 with the same outgoing cuts. The matched X base alternates7->2->7, then reaches base3 or4 at column8.",
 "Both eighth-column seeds are retained. M8=18 permits both reflected outgoing carry values in the independent local checks; no free M-back6 premise is introduced.",
 "The first-column proof uses the complete four downstream NG tail possibilities and covers all five FirstCore alternatives. Independent factorized Cell checks validate the complete source predicate, without traversing the saved graph.",
 "The second-column proof preserves the full FirstCases assumptions and reduces to exactly the stated three Terminal alternatives. The preceding port inferences, matched offsets, and each rejected arm are checked separately.",
 "TerminalA combines matched M-base3, giving followingK<=13, with K-low/back11 and J-back1, giving followingK>=14.",
 "TerminalB uses previousM9 with zero cuts and K-back0 to force currentM0; the actual S-low1/back0 equation cannot emit zero.",
 "TerminalC uses previousM18 and K-back0 to leave currentM0 or9, forcing followingW<=3; matched X-base5 simultaneously gives followingW>=4.",
 "The final contradiction uses the existence of column11 but no value hypothesis on B11 or F11. It therefore excludes B9=B10=9 directly.",
 "The first-F-nonzero supplier's SAME witness is retained with its entire zero/nine prefixes, closed carries, exit balance, reflected upper bound and odd-center condition. Only q<=10 is appended.",
 "The source uses the correct B-prefix projection from that witness to contradict q>10. Its original9<=q and newq<=10 then exclude F9=F10=0 through the exact nonzero projection.",
 "The exit witness is not substituted for a selected-Q certificate, and no actual canonical-history wrapper is part of this generic packet.",
 "Four donor declarations and six carry helpers are copied literally with exact source provenance. The bounded-base donor remains source-reviewed/native-pending; existing acceptance is not enlarged.",
 "The public audit contains the complete expanded statement, all71 arguments in order, retained options and exactly one endpoint axiom request. No private Cell/Window predicate leaks into the public result.",
 "Saved graph and unrestricted-third DATA are hash-preserved only. The1040-state graph, author suite and prior certificates were not rerun.",
 "All computations here are pure data checks. Native, host, provider-original, activation, ref and admission actions are zero; compiler elaboration remains a separate gate."
);
return {schema:"p196-independent-full71-short-window-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"verification_route",passed:checks.length,findings,checks,packet:U.pin(input.packet),module:P.module,source:U.pin(S),audit:U.pin(A),arguments:args,complete_public_header:sig.header,complete_public_result:sig.result,complete_literal_audit:A,whole_future_result:future.result,same_exit_supplier_result:origExit.result,reused_reviews:reused,literal_copies:copies,physical_predicates:predicates,independent_local_data:codeScope,qualification:{native:0,host:0,provider_original:0,ref:0,activation:0,admission:false,source_or_audit_changed:false,old_graph_reexecuted:false,old_source_suites_reexecuted:false},preparation_history:input.preparation_history};
