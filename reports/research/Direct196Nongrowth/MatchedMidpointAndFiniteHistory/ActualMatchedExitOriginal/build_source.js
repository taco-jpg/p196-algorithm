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



const B=input.bodies, PS=B.phaseSource, PA=B.phaseAudit, GS=B.exitSource, GA=B.exitAudit, CS=B.currentSource, MS=B.midpointSource, MA=B.midpointAudit;
const CALLED_MODULE="ResidualThirdMatchedNineMidpoint",CALLED_NAME="physical_matched_nine_first_exit_midpoint";
const parentModule="P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeMatchedNinePhase";
const parentName="actual196_older_third_group3_matched_nine_phase";
const module="P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeMatchedNineExit";
const name="actual196_older_third_group3_matched_nine_exit";
const genericModule="P196.Direct196Nongrowth.ResidualThirdMatchedNineExit",genericName="physical_matched_nine_first_exit";
const expectedPins={"phaseSource":"dd45bc18c54093ed11d2e5f0da5ba1d8139ab1c6","phaseAudit":"9c7df6510ef697fee051ba263ceca69444f72084","phaseReview":"8ce875b6ac49f9db494e7c928a5b9976dc3d4a41","exitSource":"60a36d598cb38e1036cb4195067e540a844eaff5","exitAudit":"6b03d9728390c7baebe131f5584555e5b97a1c2f","exitReview":"4a19e32cdf323099e92c972213a07a882b71fd7e","exitPacket":"69f12fec0a097a928009115ffd12d87780ffeeeb","currentSource":"303eaf571b1e1b77d43416c8ff470e9959ecffad","foundation":"8a865176625283648a8a20dd2411ed77670eb0a2","midpointSource":"449693998abb1d1b399baaf21c260748bcff7564","midpointAudit":"00d639fe19581d7fdf098beb06a24abc80c496bc"};
for(const [k,id] of Object.entries(expectedPins))equal("immutable "+k,U.pin(B[k]).git_blob,id);
equal("exact proof template",json(U.pin(input.proof_template)),json(input.proof_template_pin));
equal("midpoint review raw pin",json(U.pin(B.midpointReview)),json(input.midpoint_review_pin));
const pr=JSON.parse(B.phaseReview),gr=JSON.parse(B.exitReview),mr=JSON.parse(B.midpointReview);
const MIDPOINT_METADATA={module:"P196.Direct196Nongrowth."+CALLED_MODULE,source:U.pin(MS),audit:U.pin(MA),peer:U.pin(B.midpointReview),qualification:"Source-only reviewed supplier; no native acceptance."};
equal("parent peer93",pr.passed,93);equal("parent findings14",pr.findings.length,14);
equal("generic peer168",gr.passed,168);equal("generic findings16",gr.findings.length,16);
equal("parent reviewed source",pr.source.git_blob,expectedPins.phaseSource);equal("parent reviewed audit",pr.audit.git_blob,expectedPins.phaseAudit);
equal("generic reviewed source",gr.source.git_blob,expectedPins.exitSource);equal("generic reviewed audit",gr.audit.git_blob,expectedPins.exitAudit);
const p=X.signature(PS,parentName),pa=X.signature(PA,"example",true),g=X.signature(GS,genericName),ga=X.signature(GA,"example",true);
const current=X.signature(CS,"actual196_older_third_group3_current_seventh");
equal("parent24 arguments",binders(p.header,parentName).length,24);
same("parent original domain versus literal audit",p.binders,pa.binders);
equal("generic37 arguments",binders(g.header,genericName).length,37);
same("generic literal audit full type",g.type,ga.type);
same("complete current-seventh parent",X.strip(X.project(p.result,[1])),X.strip(current.result));
const ms=X.signature(MS,CALLED_NAME),ma=X.signature(MA,"example",true);
same("midpoint exact37 caller",ms.binders,g.binders);
same("midpoint full literal audit",ms.type,ma.type);
same("whole reviewed37 midpoint parent",X.strip(X.project(ms.result,[1])),X.strip(g.result));
equal("midpoint peer source",mr.source.git_blob,expectedPins.midpointSource);
equal("midpoint peer audit",mr.audit.git_blob,expectedPins.midpointAudit);
check("midpoint peer completed source review",Number.isInteger(mr.passed)&&mr.passed>0&&Array.isArray(mr.findings));
const oldOuter=X.split(p.result,"∧")[1],auditOuter=X.split(pa.result,"∧")[1];
function parenAt(text,marker){const start=text.indexOf(marker);if(start<0||text.indexOf(marker,start+1)>=0)throw Error("Unique target "+marker);const stack=[],C={")":"(","]":"[","}":"{"};for(let at=start;at<text.length;at++){const c=text[at];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)){if(stack.pop()!==C[c])throw Error("Target delimiter");if(!stack.length)return text.slice(start,at+1);}}throw Error("Target unclosed");}
const oldPhase=parenAt(oldOuter,"(∃ matchedStop,"),auditOldPhase=parenAt(auditOuter,"(∃ matchedStop,");
same("same literal old phase source/audit",oldPhase,auditOldPhase);
const [old35,gRest]=X.split(g.result,"∧"),[gPhase,gRich]=X.split(gRest,"∧");
const map={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",cut:"matchedStop",i:"matchedColumn",n:"matchedCount",h:"matchedHalf"};
const literal35=X.subst(X.strip(old35),map),rich=X.subst(X.strip(gRich),map);
const freshPhase=X.subst(X.strip(gPhase),{m:map.m,k:map.k,j:"matchedStop",i:"matchedColumn",n:"matchedCount",h:"matchedHalf"});
same("generic phase matches parent old witness",freshPhase,X.strip(oldPhase));
const richEx=ex(rich),oldEx=ex(oldPhase);
equal("rich stop exact original name",richEx.binders,"matchedStop");
same("rich first record exact old record",X.project(richEx.body,[1]),oldEx.body);
const strengthenedRich="∃ matchedStop, ("+richEx.body+") ∧ 2*matchedStop≤N";
const newLeaf="("+literal35+" ∧\n                    "+oldPhase+" ∧\n                    ("+strengthenedRich+"))";
const newAuditLeaf="("+literal35+" ∧\n                    "+auditOldPhase+" ∧\n                    ("+strengthenedRich+"))";
const newOuter=one(oldOuter,oldPhase,newLeaf,"source phase strengthening");
const newAuditOuter=one(auditOuter,auditOldPhase,newAuditLeaf,"audit phase strengthening");
equal("whole outer source inverse",newOuter.replace(newLeaf,oldPhase),oldOuter);
equal("whole outer audit inverse",newAuditOuter.replace(newAuditLeaf,auditOldPhase),auditOuter);
const result="("+p.result+") ∧\n    ("+newOuter+")",auditResult="("+pa.result+") ∧\n    ("+newAuditOuter+")";
const globalNames=["hUB","hBC","hBZero","hCZero"],globalProofs=[],globalRecords=[];
const baseType=X.project(p.result,[1,1]);
for(const n of globalNames){
 const match=CS.match(new RegExp("^  have "+n+" : ([^\\n]+) := hCurrent((?:\\.[12])+)\\s*$","m"));check(n+" exact current donor",!!match);
 const path=match[2].slice(1).split(".").map(Number);
 same(n+" actual parent projection",X.project(baseType,path),match[1]);
 const original=match[0].trimEnd(),copy=original.replace(":= hCurrent",":= hBase");
 globalProofs.push(copy);globalRecords.push({name:n,old:original,new:copy,type:match[1],path});
}
const proof=input.proof_template.replace("__GLOBAL_LINES__",globalProofs.join("\n"));
check("proof placeholder resolved",!proof.includes("__GLOBAL"));
const oldPrefix=PS.slice(0,PS.indexOf("theorem "+parentName)),scope=oldPrefix.slice(oldPrefix.indexOf("namespace ")).replace(parentModule,module);
const introduction="import "+parentModule+"\nimport P196.Direct196Nongrowth."+CALLED_MODULE+"\n\n/-!\nSOURCE_ONLY_UNCOMPILED. Author construction; independent review pending.\nThe entire actual24 matched-phase parent and all original callers are retained.\nOnly its existing group3/F5=6 guard receives the complete reviewed full37\nclassification. The parent matchedStop is retained and aligned by first-exit\nuniqueness; no selected witness, current row, free carry or F5 alternative is replaced.\nThe independently reviewed all-parity midpoint consequence is applied to that\nSAME retained matchedStop, without an additional caller hypothesis.\n-/\n";
const source=introduction+scope+"theorem "+name+p.binders+":\n    "+result+" := by\n"+proof+"\n#print axioms "+name+"\nend "+module+"\n";
const auditPrefix=PA.slice(0,PA.indexOf("example")).split(parentModule).join(module).split(parentName).join(name);
const callNames=binders(p.header,parentName).map(r=>r.name);
const audit=auditPrefix+"example"+pa.binders+":\n    "+auditResult+" := by\n  exact "+module+"."+name+"\n    "+callNames.join(" ")+"\n";


const expectedRows=["Canonical (orbit 196 (t-6)) j J","Canonical (orbit 196 (t-7)) k K","J = C","K = J","wordPrefix (columnSum j J) 5 = [2,7,1,8,4]","wordPrefix (columnSum k K) 5 = [1,3,10,13,11]","carry (columnSum j J) J = 0","carry (columnSum k K) K = 0","columnSum k K 5 = 12","carry (columnSum k K) 6 = 1","carry (columnSum j J) 6 = 0","carry (columnSum c C) 6 = 1","carry (columnSum b B) 6 = 0","backCarry (columnSum j J) J 6 = 1","(columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧\n          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧\n          backCarry (columnSum k K) K 6 = 0 ∧\n          backCarry (columnSum c C) C 6 = 0 ∧\n          backCarry (columnSum b B) B 6 = 1) ∨\n         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧\n          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧\n          backCarry (columnSum k K) K 6 = 1 ∧\n          backCarry (columnSum c C) C 6 = 1 ∧\n          backCarry (columnSum b B) B 6 = 0)"],expectedM=["Canonical (orbit 196 (t-8)) m N","K = N+1","L = N+4","13 ≤ N","17 ≤ L","wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources","carry (columnSum m N) N = 1","∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i","carry (columnSum m N) 5 = backCarry (columnSum m N) N 4","columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5","carry (columnSum m N) 6 = backCarry (columnSum m N) N 5","(columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧\n            backCarry (columnSum m N) N 5 = 0) ∨\n           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧\n            backCarry (columnSum m N) N 5 = 1)"];
let outerBody=oldOuter;const guards=[];
for(let i=0;i<3;i++){const pair=X.split(outerBody,"→");guards.push(pair[0]);outerBody=pair[1];}
same("guard r6",guards[0],"r=6");same("guard D5",guards[1],"columnSum d L 5=14");
same("guard H-third",guards[2],"wordPrefix (columnSum c C) 5=[4,14,2,16,8]");
const outerFields=chain(outerBody),jRecord=ex(outerFields[2]),jBody=chain(jRecord.body),mRecord=ex(jBody[1]),mBody=chain(mRecord.body);
const rowFields=chain(jBody[0]),mFields=chain(mBody[0]);
equal("same four J/K witness binders",jRecord.binders,"(j k : Nat → Nat) (J K : Nat)");
equal("same M/N witness binders",mRecord.binders,"(m : Nat → Nat) (N : Nat)");
equal("complete J/K fields",rowFields.length,expectedRows.length);
equal("complete M fields",mFields.length,expectedM.length);
for(let i=0;i<expectedRows.length;i++)same("actual J/K field "+i,rowFields[i],expectedRows[i]);
for(let i=0;i<expectedM.length;i++)same("actual M field "+i,mFields[i],expectedM[i]);
const fCases=X.split(rowFields[14],"∨"),f6=chain(fCases[0]),f15=chain(fCases[1]);
equal("both F5 cases",f6.length,7);equal("both F15 cases",f15.length,7);
same("F6 guard supplies K back",f6[4],"backCarry (columnSum k K) K 6=0");
same("F6 guard supplies C back",f6[5],"backCarry (columnSum c C) C 6=0");
same("F6 guard supplies B back",f6[6],"backCarry (columnSum b B) B 6=1");
same("F15 remains old result",f15[0],"columnSum f U 5=15");
const actualArgs=["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","(backCarry (columnSum m N) N 5)","hmAdm","hkN","hjN","hcN","hbN","(by omega)","hMGrow","hKZeroN","hJZeroN","hCZeroN","hBZeroN","hMKAt","hKJAt","hJCAt","hCBAt","hBFAt","hMFive","hMLowMatch","hKLow","hJLow","hCLow","hBLow","hKBackN","hJBackN","hCBackN","hBBackN","hM6","hN13","hK5"];
const genericBinderList=binders(g.header,genericName),callStart=proof.indexOf(CALLED_MODULE+"."+CALLED_NAME);
check("exact generic application exists",callStart>=0);
const callText=proof.slice(callStart+CALLED_MODULE.length+1+CALLED_NAME.length,proof.indexOf("\n  have hRich :=",callStart)>=0?proof.indexOf("\n  have hRich :=",callStart):proof.indexOf("\n  obtain ⟨cut",callStart)).trim();
const applied=words(callText);equal("actual37 application count",applied.length,37);equal("actual37 ordered arguments",json(applied),json(actualArgs));
const APIMap=genericBinderList.map((b,i)=>({index:i+1,parameter:b.name,generic_type:b.type,actual_argument:actualArgs[i]}));
const sSig=X.signature(source,name),aSig=X.signature(audit,"example",true);
equal("new caller count24",binders(sSig.header,name).length,24);
equal("full24 caller text exact",sSig.binders,p.binders);
equal("full24 audit caller text exact",aSig.binders,pa.binders);
equal("whole source parent literal",X.strip(X.split(sSig.result,"∧")[0]),X.strip(p.result));
equal("whole literal audit parent retained",X.strip(X.split(aSig.result,"∧")[0]),X.strip(pa.result));
equal("source new outer exact",X.strip(X.split(sSig.result,"∧")[1]),X.strip(newOuter));
equal("audit new outer exact",X.strip(X.split(aSig.result,"∧")[1]),X.strip(newAuditOuter));
equal("public declaration count1",(source.match(/^theorem /gm)||[]).length,1);
equal("no private scalar declarations",(source.match(/^private theorem /gm)||[]).length,0);
equal("literal full audit count1",(audit.match(/^example\b/gm)||[]).length,1);
const proofParentArgs=words(proof.split(parentName)[1].split("\n")[1].trim());
equal("exact parent24 application",json(proofParentArgs),json(callNames));
contains("whole same x row reconstruction",proof,"hQT, hClocks, hNT, hLT, hForbidden, hSurvives,\n    hUniform, hExistingFifteen, hSeventh, ?_");
contains("old matchedStop obtained first",proof,"obtain ⟨matchedStop, hMatched⟩ := hPhaseExisting hGroup hF6");
check("old stop before supplier call",proof.indexOf("obtain ⟨matchedStop")<callStart);
contains("no reselection first ordering contradiction",proof,"hCut.2.2.1 (hMatched.2.2.2.1 cut hCut.1 hEarlier)");
contains("no reselection second ordering contradiction",proof,"hMatched.2.2.1 (hCut.2.2.2.1 matchedStop hMatched.1 hLater)");
contains("same stop substitution",proof,"  subst cut\n");
contains("M3/12 from same seventh",proof,"(hSeventh hGroup).1 hF6");
contains("opposite F5 branch eliminated by typed equality",proof,"(by decide : (15 : Nat) ≠ 6)\n        (hFifteen.1.symm.trans hF6)");
const originalWindow=CS.slice(CS.indexOf("have ht27 : 27 ≤ t"),CS.indexOf("have hFAMap :="));
for(const call of ["same_actual_adjacent_columns t 7 k j K J","same_actual_adjacent_columns t 6 j c J C","same_actual_adjacent_columns t 5 c b C B","same_actual_adjacent_columns t 4 b f B U"]){
 contains("existing adjacent API "+call,CS,call);contains("same adjacent API "+call,proof,call);
}
const widths=[["hJN","J"],["hCN","C"],["hBN","B"],["hUN","U"]];
for(const [h,w] of widths)contains(w+" normalized same width",proof,"have "+h+" : "+w+" = N+1 := by omega");
for(const [n,w] of [["hm","N"],["hk","K"],["hj","J"],["hc","C"],["hb","B"]])contains(n+" canonical admissibility",proof,"NormalizationBridge.canonical_admissible");
for(const h of ["hKN","hJN","hCN","hBN"])contains(h+" exact rewriting",proof,"simpa only ["+h+"] using");
contains("time from exact numeric width bound",proof,"DecimalWidthGrowth.numeric196_width_bounds t");
contains("time uses same current D",proof,"(orbit 196 t) d z L D hd hz");
contains("time27 internal",proof,"have ht27 : 27 ≤ t := by omega");
check("no new actual caller room or carry",!p.binders.includes("matchedStop")&&!sSig.binders.includes("hN13"));
check("no native imports or axioms introduced",!/^\s*(?:axiom|unsafe|opaque)\b/m.test(source)&&!/\b(?:sorry|admit)\b/.test(proof));
equal("inherited options literal",json(source.match(/^set_option .+$/gm)),json(PS.match(/^set_option .+$/gm)));
equal("inherited lexical opens literal",json(source.match(/^open .+$/gm)),json(PS.match(/^open .+$/gm)));
contains("DecimalZeroGap lexical scope",source,"open DecimalDigits FoldedDecimal DecimalZeroGap");
const auditCall=audit.slice(audit.indexOf(" := by")+6);
contains("audit exact endpoint",auditCall,module+"."+name);
contains("audit ordered24 arguments",auditCall,callNames.join(" "));
check("audit no helper proposition abbreviation",!/^abbrev /m.test(audit));
const inverse={schema:"p196-actual24-matched-exit-parent-inverse-v1",parent_source:U.pin(PS),parent_audit:U.pin(PA),same_full24_binder_text:true,parent_result:p.result,parent_literal_audit_result:pa.result,source_old_outer:oldOuter,audit_old_outer:auditOuter,old_phase:oldPhase,audit_old_phase:auditOldPhase,new_leaf:newLeaf,new_audit_leaf:newAuditLeaf,source_inverse:"Extract first conjunction as the entire parent; replace the one new leaf in the second conjunction by old_phase.",audit_inverse:"Extract first conjunction as entire literal parent audit; replace the one new leaf by audit_old_phase.",generic_function_map:map,old_generic_phase_alpha_map:{m:map.m,k:map.k,j:"matchedStop",i:"matchedColumn",n:"matchedCount",h:"matchedHalf"},global_projections:globalRecords};
const endpoint={schema:"p196-full-type-endpoint-v1",module,endpoint:name,full_endpoints:1,arguments:24,source:U.pin(source),audit:U.pin(audit),complete_public_header:sSig.header,complete_literal_audit:audit,status:"SOURCE_ONLY_UNCOMPILED",independent_review:"PENDING",native_acceptance:null};
findings.push(
"All original24 hypotheses are byte-identical to the reviewed actual phase parent.",
"The entire source parent result and its fully expanded literal audit are retained as the first conjunct.",
"Every retained J/K/M/S/V/W/X row remains on the same existential witnesses; no canonical row is reselected.",
"The only strengthened branch uses the original r6, D5=14, third-prefix, M1=11, group3 and F5=6 guards.",
"All F5=15 current-seventh and finite M8 frontier alternatives remain in the unchanged whole parent.",
"The same parent matchedStop is obtained before the full37 supplier and retained after first-exit uniqueness.",
"Two strict-order contradictions use the exact non-nine value and earlier-nine prefixes; no stronger first-exit premise is added.",
"The generic37 application receives all37 arguments in their declared order, with actual columnSum functions.",
"The complete35 profile, full interval carry frame, all earlier five-column nines, three K exits and all eight port families are preserved.",
"Both matched-M phases, including phase6 M0 and M9 exits and free actual carries, are preserved.",
"F6 reflected K/C/B cuts come from the original seven-field F5=6 record; the F5=15 alternative is eliminated by a typed numeral inequality.",
"K=J=C=B=U=N+1 follows from the existing same-history width equalities.",
"All five adjacent column relations refer to the same canonical rows; no future Q or new map hypothesis is introduced.",
"The existing numeric width bound and L=N+4, N>=13 establish t>=27 internally.",
"The source adds no scalar census or private arithmetic theorem and reuses the reviewed supplier proofs.",
"The source and audit preserve lexical scopes, options and complete literal type evidence.",
"Parent93/14 and generic168/16 are reused as source reviews; neither supplier is promoted to native acceptance.",
"This is an author DATA construction with independent review and all native compilation still pending."
);
same("rich old record inverse",X.project(ex(strengthenedRich).body,[1]),richEx.body);
same("new all-parity bound exact",X.project(ex(strengthenedRich).body,[2]),"2*matchedStop≤N");
contains("midpoint on same existing stop",proof,"hWrapped.2 matchedStop hExit.1 hMatched.2.2.1 hMatched.2.2.2.1");
contains("same retained stop in final tuple",proof,"matchedStop, ⟨hMatched, hExit⟩, hMid");
findings.push("The separately reviewed all-parity midpoint supplier is applied to the same matchedStop using its existing strict-room, non-nine and earlier-nine fields; equality at the midpoint is retained.");
const provenance={schema:"p196-actual24-matched-exit-provenance-v1",status:"SOURCE_ONLY_UNCOMPILED",author:"verification_route",parent:{module:parentModule,source:U.pin(PS),audit:U.pin(PA),peer:U.pin(B.phaseReview),checks:93,findings:14},generic37:{module:genericModule,source:U.pin(GS),audit:U.pin(GA),peer:U.pin(B.exitReview),checks:168,findings:16},midpoint:MIDPOINT_METADATA,unchanged_scope:{actual_callers:24,public_endpoints:1,whole_parent:true,same_existing_stop:true,new_native:0,old_native:0,new_graph_search:0,old_certificate_replay:0,provider_original_reads:0,ref_actions:0},proof_template:U.pin(input.proof_template),qualification:"All numeric/type construction checks are DATA-only. No Lean elaboration, kernel audit, native object, independent new-source verdict or admission is claimed."};
const report={schema:"p196-actual24-matched-exit-author-review-v1",status:"PASS_SOURCE_CONSTRUCTION_ONLY",author:"verification_route",passed:checks.length,findings,checks,source:U.pin(source),audit:U.pin(audit),arguments:24,full_endpoints:1,supplier_arguments:APIMap,global_projection_checks:globalRecords,same_existing_stop:true,midpoint:MIDPOINT_METADATA,qualification:provenance.qualification};
return {files:{"ActualElevenOlderThirdGroupThreeMatchedNineExit.lean":source,"full_type_audit.lean":audit,"ENDPOINTS.json":json(endpoint),"API_MAP.json":json({schema:"p196-actual37-application-v1",arguments:APIMap,same_matched_stop:true,normalization_widths:{K:"N+1",J:"N+1",C:"N+1",B:"N+1",U:"N+1"},canonical_steps:[["m","k",8,7],["k","j",7,6],["j","c",6,5],["c","b",5,4],["b","f",4,3]]}),"PARENT_INVERSE.json":json(inverse),"PROVENANCE.json":json(provenance),"AUTHOR_REVIEW.json":json(report)},report};
