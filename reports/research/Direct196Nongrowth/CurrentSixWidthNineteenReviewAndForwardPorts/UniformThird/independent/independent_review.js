const H=(()=>{
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function textPin(s){const a=utf8(s);return {bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}
;return {textPin,b64decode,sha256,gitBlob};})();
const U=(()=>{function p196TwelveTools(H) {
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const esc = x => x.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const count = (s,x) => s.split(x).length-1;
  function one(s,oldText,newText,label) {
    if (count(s,oldText)!==1) throw Error(label+": expected one occurrence");
    return s.replace(oldText,newText);
  }
  function balanced(s) {
    const stack=[], close={")":"(","]":"[","}":"{"};
    for (let i=0;i<s.length;i++) {
      const c=s[i];
      if ("([{".includes(c)) stack.push(c);
      else if (")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("unbalanced delimiters at "+i);
      }
    }
    if(stack.length) throw Error("unclosed delimiters");
    return true;
  }
  function signature(s, name, kind="theorem") {
    const re = kind==="example" ? /^example\b/gm : new RegExp("^(?:private )?"+kind+" "+esc(name)+"\\b","gm");
    const m=re.exec(s); if(!m) throw Error("declaration absent "+name);
    const start=m.index, after=start+m[0].length;
    const stack=[], close={")":"(","]":"[","}":"{"};
    let colon=-1, end=-1;
    for(let i=after;i<s.length;i++) {
      const c=s[i];
      if(!stack.length && colon<0 && c===":" && s[i+1]!=="=") colon=i;
      if(!stack.length && s.slice(i,i+5)===":= by") { end=i; break; }
      if("([{".includes(c)) stack.push(c);
      else if(")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("header mismatch "+name+" at "+i);
      }
    }
    if(colon<0||end<0) throw Error("header boundary "+name);
    const binderText=s.slice(after,colon), names=[], groups=[];
    for(let i=0;i<binderText.length;) {
      if(/\s/.test(binderText[i])) {i++;continue;}
      if(!"([{".includes(binderText[i])) throw Error("unexpected binder token "+name);
      const b=i, st=[binderText[i++]];
      while(st.length && i<binderText.length) {
        const c=binderText[i++];
        if("([{".includes(c)) st.push(c);
        else if(")]}".includes(c) && st.pop()!==close[c]) throw Error("binder mismatch");
      }
      const g=binderText.slice(b,i), j=g.indexOf(":");
      if(j<0) throw Error("untyped binder "+g);
      const ns=g.slice(1,j).trim().split(/\s+/);
      names.push(...ns);groups.push(g);
    }
    return {start,after,colon,end,header:s.slice(start,end),binderText,groups,names,
      source_type:s.slice(after,end).trim(),returnType:s.slice(colon+1,end).trim()};
  }
  function decl(s,name) {
    const re=new RegExp("^(?:private )?(?:theorem|def) "+esc(name)+"\\b","gm");
    const m=re.exec(s);if(!m) throw Error("missing helper "+name);
    const n=/^(?:(?:private )?(?:theorem|def)\b|#print\b|end\b)/gm;
    n.lastIndex=m.index+m[0].length;
    const next=n.exec(s),end=next?next.index:s.length;
    return s.slice(m.index,end).trimEnd()+"\n";
  }
  function replaceNames(s,map) {
    return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.prototype.hasOwnProperty.call(map,x)?map[x]:x);
  }
  function exactPin(text,pin,label) {
    const a=H.textPin(text);
    for(const k of ["bytes","sha256","git_blob"]) if(pin[k]!==undefined&&a[k]!==pin[k]) throw Error(label+" "+k);
    return a;
  }
  return {json,esc,count,one,balanced,signature,decl,replaceNames,exactPin};
}
;return p196TwelveTools;})()(H);



return function reviewUniformColumnSeven(input){
 const checks=[],findings=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=H.textPin;
 const ck=(name,ok,evidence={})=>{if(!ok)throw Error(name+": "+JSON.stringify(evidence));checks.push({name,passed:true,evidence});};
 const bind=(name,text,p)=>{const a=pin(text);ck(name,["bytes","sha256","git_blob"].every(k=>p[k]===undefined||a[k]===p[k]),a);return a;};
 const norm=s=>s.replace(/\s+/g," ").trim();
 function splitTop(s,token){
   const out=[];let depth=0,start=0;const close={")":"(","]":"[","}":"{"},stack=[];
   for(let j=0;j<s.length;j++){const c=s[j];if("([{".includes(c))stack.push(c);
     else if(")]}".includes(c)){if(stack.pop()!==close[c])throw Error("split delimiters");}
     else if(!stack.length&&s.slice(j,j+token.length)===token){out.push(s.slice(start,j).trim());start=j+token.length;j+=token.length-1;}}
   if(stack.length)throw Error("split unclosed");out.push(s.slice(start).trim());return out;
 }
 function strip(s){s=s.trim();while(s.startsWith("(")&&s.endsWith(")")){let d=0,last=-1;for(let j=0;j<s.length;j++){if(s[j]==="(")d++;if(s[j]===")"&&--d===0){last=j;break;}}if(last!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
 function project(s,path){for(const k of path){const a=splitTop(strip(s),"∧");if(a.length<2)throw Error("projection has no conjunction");s=k===1?a[0]:a.slice(1).join(" ∧ ");}return strip(s);}
 function afterExists(s,names){s=strip(s);if(!s.startsWith("∃ "))throw Error("not exists");const a=splitTop(s,",");const h=a.shift();if(!names.every(n=>new RegExp("\\b"+n+"\\b").test(h)))throw Error("wrong existential names");return a.join(",").trim();}
 function literalTable(s,name){const d=U.decl(s,name),at=d.indexOf(":="),raw=d.slice(at+2).trim();if(!/^[\s\d,\[\]()]+$/.test(raw))throw Error("nonliteral table "+name);return JSON.parse(raw.replace(/\(/g,"[").replace(/\)/g,"]"));}
 const P=JSON.parse(input.packet_raw),F=input.files,I=JSON.parse(F["AUTHOR_INPUTS.json"]),E=JSON.parse(F["ENDPOINTS.json"]);
 bind("packet",input.packet_raw,{bytes:8524,sha256:"b1f75faa4b9e71c16c774b0b88f0924422a968ef49dc4ac21d1d635f7a38c900",git_blob:"0a72db55990d3916fc5cb565f134dbf0f1a82566"});
 for(const [name,text]of Object.entries(F)){const d=P.files.find(x=>x.name===name);ck("member.registered."+name,!!d,{name});bind("member.identity."+name,text,d);}
 ck("packet.scope",P.scope.full_endpoints===2&&eq(P.scope.public_arguments,[26,24])&&P.qualification.native===0&&P.qualification.ref===0,P.scope);
 const names={gs:"ResidualThirdColumnSeven.lean.txt",ga:"ResidualThirdColumnSeven.full_imported_audit.lean.txt",as:"ActualElevenOlderThirdColumnSeven.lean.txt",aa:"ActualElevenOlderThirdColumnSeven.full_imported_audit.lean.txt"};
 const gs=F[names.gs],ga=F[names.ga],as=F[names.as],aa=F[names.aa],parent=I.build_input.parent_source,parentAudit=I.build_input.parent_audit;
 bind("current.generic.source",gs,{git_blob:"33125dacccdaf4874dd1522b1428fbd35e5dc9d4"});
 bind("current.generic.audit",ga,{git_blob:"7b23bebb5c23a6ecddb73150f90b1e925e63c8ad"});
 bind("current.actual.source",as,{git_blob:"6af78a2180f34a39240437cb235efde8675001a1"});
 bind("current.actual.audit",aa,{git_blob:"80aa7c402a329163cae811b965d073d76bf30b87"});
 bind("parent.source",parent,{git_blob:"9be14b5663f834663354b3457aafb26716f09d68"});
 bind("parent.audit",parentAudit,{git_blob:"bcd8719a7d4ed57e67179662e8eda7adbc3e7e7d"});
 for(const[k,g]of Object.entries({foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",helper_source:"e8ce32de39cc2be83fc6b2aee7b1b8cb44fce645",W_parent_source:"5d3e7b3e908776d373f3241f496e984f3c627e18",parent_review:"2519e0d7eb74d2e9028596f25c424a9fba3cce37"}))bind("context."+k,I.context[k],{git_blob:g});
 const peer=JSON.parse(I.context.parent_review);
 ck("parent.authoritative.review",peer.status==="PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING"&&peer.passed===289&&peer.findings.length===14,{status:peer.status,passed:peer.passed,findings:peer.findings.length});
 ck("parent.current.source.bound",eq(peer.source_pins.actual_source,pin(parent)),peer.source_pins.actual_source);
 ck("parent.current.audit.bound",eq(peer.source_pins.actual_audit,pin(parentAudit)),peer.source_pins.actual_audit);
 const g=U.signature(gs,"residual_third_column_seven"),ag=U.signature(ga,"audit","example"),a=U.signature(as,"actual196_older_third_column_seven"),aaSig=U.signature(aa,"audit","example"),ps=U.signature(parent,"actual196_older_third_seventh_exclusion"),pa=U.signature(parentAudit,"audit","example");
 const expectedNames=["x","w","v","s","m","P","Q","hx","hw","hv","hs","hroom","hwidth","hxg","hwng","hvng","hsng","hxw","hwv","hvs","hsm","hwp","hvp","hsp","hm5","hxlast"];
 ck("generic.26.arguments",eq(g.names,expectedNames),g.names);
 ck("actual.24.original.arguments",eq(a.names,["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"]),a.names);
 ck("generic.full.literal.audit",g.source_type===ag.source_type,{full_type:pin(g.source_type)});
 ck("actual.original.source.domain",a.binderText===ps.binderText,{domain:pin(a.binderText)});
 ck("actual.original.audit.domain",aaSig.binderText===pa.binderText,{domain:pin(aaSig.binderText)});
 const domain=[
 "(x w v s m : Nat → Nat)","(P Q : Nat)","(hx : Admissible P x)","(hw : Admissible Q w)","(hv : Admissible Q v)","(hs : Admissible Q s)",
 "(hroom : 7 < P)","(hwidth : Q = P + 1)","(hxg : carry x P = 1)","(hwng : carry w Q = 0)","(hvng : carry v Q = 0)","(hsng : carry s Q = 0)",
 "(hxw : ∀ i, i < P → nextColumns x P i = w i)","(hwv : ∀ i, i < Q → nextColumns w Q i = v i)","(hvs : ∀ i, i < Q → nextColumns v Q i = s i)","(hsm : ∀ i, i < Q → nextColumns s Q i = m i)",
 "(hwp : [w 0,w 1,w 2,w 3,w 4,w 5] = [1,6,8,5,6,14])","(hvp : [v 0,v 1,v 2,v 3,v 4,v 5] = [2,12,16,10,13,8])","(hsp : [s 0,s 1,s 2,s 3,s 4,s 5] = [5,5,14,2,7,17])","(hm5 : m 5 = 15)","(hxlast : x 4 = 4 ∧ x 5 = 9)"
 ];
 ck("generic.complete.domain",eq(g.groups.map(norm),domain.map(norm)),g.groups);
 const conclusion=String.raw`
(x 6 = 9 ∨ x 6 = 11 ∨ x 6 = 12 ∨ x 6 = 13 ∨ x 6 = 14) ∧
(w 6 = 1 ∨ w 6 = 2 ∨ w 6 = 3 ∨ w 6 = 4 ∨ w 6 = 9) ∧
m 6 ≠ 9 ∧
(m 6 = 0 → x 6 = 11 ∧ w 6 = 1 ∧ v 6 = 4 ∧ s 6 = 9 ∧
 w 7 = 9 ∧ v 7 = 9 ∧ s 7 = 9 ∧ m 7 = 0 ∧
 x 7 = 7 + 9 * backCarry x P 7 ∧ carry x 8 = backCarry x P 7 ∧
 carry w 8 = 0 ∧ carry v 8 = 0 ∧ carry s 8 = 1 ∧
 backCarry w Q 8 = 1 ∧ backCarry v Q 8 = 1 ∧ backCarry s Q 8 = 1) ∧
(x 6 = 14 → m 6 = 18 ∧ x 7 = 9 ∧ w 7 = 4 ∧
 backCarry x P 7 = 0 ∧ backCarry x P 8 = 0 ∧
 carry x 8 = 1 ∧ carry w 8 = 0 ∧ carry v 8 = 0 ∧ carry s 8 = 1 ∧
 v 7 = 8 + backCarry w Q 8 ∧
 s 7 = 16 + 2 * backCarry w Q 8 + backCarry v Q 8 ∧
 m 7 = 13 + 4 * backCarry w Q 8 + 2 * backCarry v Q 8 + backCarry s Q 8 ∧
 backCarry w Q 8 + backCarry v Q 8 ≤ 1 ∧ 13 ≤ m 7 ∧ m 7 ≤ 18)
`;
 ck("generic.complete.correlated.conclusion",norm(g.returnType)===norm(conclusion),{return_type:pin(g.returnType),conjuncts:splitTop(g.returnType,"∧").length});
 for(const text of [gs,as])ck("source.policy."+pin(text).git_blob,!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|by_contra)\b/.test(text)&&!/#(?:eval|run)/.test(text),{source:pin(text),qualification:"Static policy and API inspection, not elaboration"});
 ck("generic.only.Foundation.import",eq(gs.match(/^import .*$/gm),["import P196.Foundations.LychrelDigitSums"]),gs.match(/^import .*$/gm));
 ck("actual.only.two.imports",eq(as.match(/^import .*$/gm),["import P196.Direct196Nongrowth.ActualElevenOlderThirdSeventhExclusion","import P196.Direct196Nongrowth.ResidualThirdColumnSeven"]),as.match(/^import .*$/gm));
 for(const [label,text]of [["generic",gs],["actual",as]])for(const option of ["set_option autoImplicit false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])ck("source.option."+label+"."+option,text.includes(option),option);
 for(const [ix,sg,sa,src,aud]of [[0,g,ag,gs,ga],[1,a,aaSig,as,aa]]){
  const m=E.modules[ix];ck("endpoint."+ix+".arity",eq(m.arguments,sg.names),m.arguments);
  ck("endpoint."+ix+".source.header",m.complete_public_header===sg.header,m.endpoint);
  ck("endpoint."+ix+".audit.header",m.complete_literal_audit===sa.header,m.module);
  ck("endpoint."+ix+".pins",eq(m.source,pin(src))&&eq(m.audit,pin(aud)),{source:m.source,audit:m.audit});
  ck("audit."+ix+".full.application",norm(aud).includes("exact "+m.module+"."+m.endpoint+" "+sg.names.join(" ")),m.endpoint);
  ck("audit."+ix+".axioms",U.count(aud,"#print axioms "+m.module+"."+m.endpoint)===1,m.endpoint);
 }
 const ss=splitTop(a.returnType,"∧"),ats=splitTop(aaSig.returnType,"∧");
 ck("actual.whole.parent.source",ss.length===2&&strip(ss[0])===ps.returnType,pin(ps.returnType));
 ck("actual.whole.parent.literal.audit",ats.length===2&&strip(ats[0])===pa.returnType,pin(pa.returnType));
 const mapping={x:"(columnSum x T)",w:"(columnSum w Q)",v:"(columnSum v R)",s:"(columnSum s P)",m:"(columnSum m N)",P:"T",Q:"Q"};
 const extra=" ∧\n                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →\n                    "+U.replaceNames(g.returnType,mapping)+")";
 const oldTail=splitTop(ps.returnType,"∧").at(-1),oldAuditTail=splitTop(pa.returnType,"∧").at(-1);
 ck("actual.same.witness.source.inverse",U.count(ss[1],extra)===1&&ss[1].replace(extra,"")===oldTail,{extra:pin(extra),old_tail:pin(oldTail)});
 ck("actual.same.witness.audit.inverse",U.count(ats[1],extra)===1&&ats[1].replace(extra,"")===oldAuditTail,{extra:pin(extra),old_tail:pin(oldAuditTail)});
 const tables=literalTable(parent,"survivingPairs"),quadruples=literalTable(I.context.W_parent_source,"fiveQuadruples");
 ck("parent.19.pairs",tables.length===19&&new Set(tables.map(JSON.stringify)).size===19,{pairs:tables});
 const selected=tables.filter(r=>eq(r[0],[1,6,8,5,6,14])),selectedQuad=quadruples.filter(r=>eq(r[3],[1,6,8,5,6,14]));
 ck("same.group.three.X.prefixes",eq(selected.map(x=>x[1]),[[10,5,3,11,4,9],[10,5,12,2,4,9],[10,5,12,11,4,9]]),selected);
 ck("same.group.unique.quadruple",eq(selectedQuad,[[[10,11,8,5,15,15],[5,5,14,2,7,17],[2,12,16,10,13,8],[1,6,8,5,6,14]]]),selectedQuad);
 ck("actual.private.table.projections",as.includes("p.2[4]! = 4 ∧ p.2[5]! = 9")&&as.includes("p.1 = [10,11,8,5,15,15] ∧")&&as.includes("p.2.1 = [5,5,14,2,7,17] ∧")&&as.includes("p.2.2.1 = [2,12,16,10,13,8]"),{closed_decide_only:true});
 ck("audit.new.membership.expanded",!/\b(?:survivingPairs|fiveQuadruples)\b/.test(aaSig.returnType),{parent_expansion_retained:true});
 for(const guard of ["r = 6 →","columnSum d L 5 = 14 →","wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →","columnSum m N 1 = 11 →"] )ck("actual.guard."+guard,ss[1].includes(guard)&&oldTail.includes(guard),guard);
 ck("actual.no.new.caller.assumption",a.binderText===ps.binderText&&!a.binderText.includes("hGroup")&&!a.binderText.includes("backCarry"),{original24:true});
 ck("actual.free.M.back6",!extra.includes("backCarry (columnSum m N) N 6"),{free_port_retained:true});

 const foundationNames=["column_equation","back_column_equation","carry_bounded","backCarry_bounded","output_bounded","folded_emission_overflow","canonical_admissible"];
 for(const n of foundationNames)bind("Foundation.API."+n,U.decl(I.context.foundation,n),input.reviewed_declarations.foundation[n]);
 for(const n of ["ng_emission","growing_emission_five","growing_emission_six"]){
  const current=U.decl(gs,n).trim(),prior=U.decl(I.context.helper_source,n).trim();
  ck("literal.helper."+n,current===prior,{current:pin(current),prior_source:pin(I.context.helper_source)});
 }
 const helperNames=["ng_emission","growing_emission_five","growing_emission_six","growing_emission_seven","low_bounds","back_bounds","ng_relation","fourteen_eight_cut","eight_seventeen_cut","seventeen_fifteen_cut","growing_four_nine_cut","zero_cuts_make_small"];
 ck("generic.declaration.inventory",eq(Array.from(gs.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)/gm),m=>m[1]),[...helperNames,"residual_third_column_seven"]),{private_helpers:12,public:1});
 for(const n of helperNames)bind("reviewed.private.proof."+n,U.decl(gs,n),input.reviewed_declarations.generic[n]);
 bind("reviewed.actual.table.proof.fourth_quadruple",U.decl(as,"fourth_quadruple"),input.reviewed_declarations.actual.fourth_quadruple);
 bind("reviewed.actual.table.proof.fourth_x_last",U.decl(as,"fourth_x_last"),input.reviewed_declarations.actual.fourth_x_last);
 const growth7=U.decl(gs,"growing_emission_seven");
 ck("growing.shift.exact",growth7.includes("folded_emission_overflow q L 7 hL hg")&&growth7.includes("have hind : L - 7 = L - 1 - 6 := by omega")&&growth7.includes("output q 7 + backOutput q L 6"),pin(growth7));
 ck("generic.low.identity",U.decl(gs,"low_bounds").includes("have he := column_equation q i")&&U.decl(gs,"low_bounds").includes("have ho := output_bounded q i"),{equation:"output_i + 10 low_(i+1) = q_i + low_i",output_bounds:[0,9]});
 ck("generic.reflected.identity",U.decl(gs,"back_bounds").includes("back_column_equation q L i ha.2.2.2.1 hi")&&U.decl(gs,"back_bounds").includes("change backOutput q L i ≤ 9 at ho"),{equation:"backOutput_i + 10 back_i = q_i + back_(i+1)",output_bounds:[0,9]});
 ck("generic.NG.balance",U.decl(gs,"ng_relation").includes("nextColumns q L i + 10 * (carry q (i+1) + backCarry q L i)")&&U.decl(gs,"ng_relation").includes("2 * q i + carry q i + backCarry q L (i+1)"),{derived_from_both_column_equations:true});
 const gp=gs.slice(g.end),ap=as.slice(a.end);
 for(const z of ["x","w","v","s"])for(const n of [6,7]){
  const L=z==="x"?"P":"Q",c=n+1;
  ck("generic.normalized.low."+z+n,gp.includes("10 * carry "+z+" "+c+" ≤ "+z+" "+n+" + carry "+z+" "+n+" ∧"),{index:n,next_index:c});
  ck("generic.normalized.back."+z+n,gp.includes("10 * backCarry "+z+" "+L+" "+n+" ≤ "+z+" "+n+" + backCarry "+z+" "+L+" "+c+" ∧"),{index:n,next_index:c,width:L});
  ck("generic.bounded.actual.cuts."+z+c,gp.includes("carry_bounded "+z+" "+L+" h"+z+".2.2.1 "+c+" (by omega)")&&gp.includes("backCarry_bounded "+z+" "+L+" "+c+" h"+z+".2.2.1"),{room:"7<P and Q=P+1"});
 }
 for(const [z,target,edge]of [["w","v","hwv"],["v","s","hvs"],["s","m","hsm"]])for(const n of[6,7]){
  ck("generic.exact.NG.edge."+z+n,gp.includes("ng_relation "+z+" Q "+n+" h"+z+" (by omega) h"+z+"ng")&&gp.includes("rw ["+edge+" "+n+" (by omega)]"),{source:z,target,index:n});
 }
 ck("generic.growing.column6",gp.includes("rw [hxw 6 (by omega), hX.2.2.2] at ex6"),{high_output_at5:0});
 ck("generic.growing.column7",gp.includes("growing_emission_seven x P hroom hxg")&&gp.includes("rw [hxw 7 hroom] at ex7"),{same_map:true,room:"7<P"});
 ck("generic.nine.contradiction",gp.includes("have hNotNine : m 6 ≠ 9 := by")&&gp.includes("have hSmall := zero_cuts_make_small w v s Q hw hv hs hQ hwng hvng")&&gp.includes("have hx13 : x 6 = 13 := by omega"),{upper_W7:2,lower_W7:3});
 ck("generic.zero.result.assembled",gp.includes("exact ⟨hx11, hw1', hv4', hs9, hw9, hv9, hs9', hm0,\n      hx7, hxl8, hwl8, hvl8, hsl8, hwb8, hvb8, hsb8⟩"),{fields:16,backX8:"unassigned"});
 ck("generic.fourteen.result.assembled",gp.includes("exact ⟨hm18, hx9', hw4, hxb7, hxb8, hxl8, hwl8, hvl8, hsl8,\n      hvAt, hsAt, hmAt, hBits, hmBounds.1, hmBounds.2⟩"),{fields:15,free_back8:"W,V,S subject to W+V<=1"});
 const tail=strip(oldTail);
 function record(needle,nms){const at=tail.indexOf(needle);if(at<0)throw Error("missing record "+needle);return splitTop(afterExists(tail.slice(at),nms),"∧")[0];}
 const records={hM:record("∃ (m :",["m","N"]),hSRecord:record("∃ (s :",["s","P"]),hVRecord:record("∃ (v :",["v","R"]),hWRecord:record("∃ (w :",["w","Q"])};
 for(const p of I.context.parent_projections){
  const observed=project(records[p.record],p.path);
  ck("actual.project."+p.record+"."+p.path.join("."),norm(observed)===norm(p.type),{type:observed});
 }
 ck("actual.same.records.reconstructed",ap.includes("hQT, hClocks, hNT, hLT, hForbidden, hSurvives, ?_")&&ap.includes("w, Q, hWRecord, ?_")&&U.count(ap,"ActualElevenOlderThirdSeventhExclusion.actual196_older_third_seventh_exclusion")===1,{same_X:true,same_prior_records:true});
 ck("actual.single.parent.call",norm(ap).includes("ActualElevenOlderThirdSeventhExclusion.actual196_older_third_seventh_exclusion "+a.names.join(" ")),{arguments:a.names});
 for(const [varname,width,time,proof]of [["x","T",12,"hx"],["w","Q",11,"hWRecord.1"],["v","R",10,"hVRecord.1"],["s","P",9,"hSRecord.1.1"]]){
  ck("actual.canonical."+varname,norm(ap).includes("NormalizationBridge.canonical_admissible (orbit 196 (t-"+time+")) "+varname+" "+width+" "+proof),{same_time:"t-"+time,width});
 }
 ck("actual.derive.PQ",ap.includes("have hPQ : P = Q := by")&&ap.includes("rcases hSRecord.2.2 with hGrowing | hNongrowing")&&ap.includes("have hPN := hNongrowing.2.2"),{nongrowing_guard:"M1=11",other_branch:"M1=2"});
 ck("actual.derive.RQ",ap.includes("have hRQ : R = Q := hWRecord.2.1.symm"),{source:"Q=R"});
 ck("actual.derive.V.clock",ap.includes("rcases hVRecord.2.2.2.2.2.2 with hGrowing | hNongrowing")&&ap.includes("exact hNongrowing.2.1"),{guard:"M1=11"});
 ck("actual.exact.width.transports",ap.includes("simpa only [hRQ] using hvAdm")&&ap.includes("simpa only [hPQ] using hsAdm")&&ap.includes("simpa only [hRQ] using hVZero")&&ap.includes("simpa only [hPQ] using hSZero"),{functions_unchanged:true});
 ck("actual.edge.WV",ap.includes("hWRecord.2.2.1 i (by omega)"),{old_domain:"i<R",new_domain:"i<Q",width:"R=Q"});
 ck("actual.edge.VS",ap.includes("simpa only [hRQ] using hVRecord.2.2.2.1 i (by omega)"),{old_domain:"i<P",new_domain:"i<Q",widths:"P=Q=R"});
 ck("actual.edge.SM",ap.includes("simpa only [hPQ] using hSRecord.1.2.2.1 i (by omega)"),{old_domain:"i<N",new_domain:"i<Q",widths:"N=T+1=Q=P"});
 ck("actual.M5.from.same.quadruple",ap.includes("congrArg (fun l : List Nat => l[5]!) hMPrefix")&&ap.includes("change columnSum m N 5 = 15 at hIndex"),{M5:15});
 const call=String.raw`exact ResidualThirdColumnSeven.residual_third_column_seven
    (columnSum x T) (columnSum w Q) (columnSum v R) (columnSum s P) (columnSum m N)
    T Q hxAdm hwAdm hvAdmQ hsAdmQ (by omega) hQT
    hXGrow hWRecord.2.2.2.1 hvZeroQ hsZeroQ
    (fun i hi => hXW i (by omega)) hWV hVS hSM
    hGroup hVPrefix hSPrefix hM5 hLast`;
 ck("actual.complete.generic.application",ap.includes(call),{arguments:26,room:"12<=T supplies 7<T",growing_edge_domain_restriction:"i<T implies i<Q=T+1"});
 ck("actual.static.namespace",as.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory")&&gs.includes("open OverflowCarryNormalization CarryHistory DecimalZeroGap"),{local_names_bound:true});

 const floor10=n=>Math.floor(n/10),bit=b=>b===0||b===1,coeff=n=>Number.isInteger(n)&&0<=n&&n<=18;
 const ng=(q,low,back,nextBack)=>{if(!coeff(q)||!bit(low)||!bit(back)||!bit(nextBack)||floor10(q+nextBack)!==back)return null;const nextLow=floor10(q+low),next=2*q+low+nextBack-10*(nextLow+back);if(!coeff(next))throw Error("NG output digits not bounded");return{next,nextLow};};
 const prefixLow=q=>q.reduce((a,c)=>(a.push(floor10(c+a.at(-1))),a),[0]);
 for(const [label,word,l5]of [["W",[1,6,8,5,6,14],0],["V",[2,12,16,10,13,8],1],["S",[5,5,14,2,7,17],0]])ck("initial.low."+label,prefixLow(word)[5]===l5,{word,low:prefixLow(word)});
 const cutCases=[];
 for(const[q,l,target]of [[14,0,8],[8,1,17],[17,0,15]]){
  const rows=[];for(let b=0;b<=1;b++)for(let nb=0;nb<=1;nb++){const z=ng(q,l,b,nb);if(z&&z.next===target)rows.push([z.nextLow,nb]);}
  cutCases.push(rows);ck("initial.cut."+q+"."+target,eq(rows,q===14?[[1,0]]:q===8?[[0,0]]:[[1,1]]),{q,low:l,next:target,cuts:rows});
 }
 const initialX=[];
 for(let l4=0;l4<=1;l4++)for(let b4=0;b4<=1;b4++)for(let b5=0;b5<=1;b5++)for(let b6=0;b6<=1;b6++){
  const l5=floor10(4+l4),l6=floor10(9+l5);
  if(floor10(4+b5)!==b4||floor10(9+b6)!==b5)continue;
  if((9+l5-10*l6)+(4+b5-10*b4)!==14)continue;
  initialX.push({l4,l5,l6,b4,b5,b6,backOutput5:9+b6-10*b5});
 }
 ck("initial.growing.X",initialX.length===2&&initialX.every(r=>r.l5===0&&r.l6===0&&r.b5===1&&r.b6===1&&r.backOutput5===0),initialX);
 const six=[];
 for(let X6=0;X6<=18;X6++)for(let bX7=0;bX7<=1;bX7++){
  if(floor10(X6+bX7)!==1)continue;
  const lx=floor10(X6),W6=X6-10*lx;
  for(let bW7=0;bW7<=1;bW7++){const w=ng(W6,1,0,bW7);if(!w)continue;
   for(let bV7=0;bV7<=1;bV7++){const v=ng(w.next,0,0,bV7);if(!v)continue;
    for(let bS7=0;bS7<=1;bS7++){const s=ng(v.next,1,1,bS7);if(!s)continue;
     six.push({X6,W6,V6:w.next,S6:v.next,M6:s.next,low6:{X:0,W:1,V:0,S:1},back6:{X:1,W:0,V:0,S:1},low7:{X:lx,W:w.nextLow,V:v.nextLow,S:s.nextLow},back7:{X:bX7,W:bW7,V:bV7,S:bS7}});
    }
   }
  }
 }
 const seven=[];
 for(const r of six)for(let W7=0;W7<=18;W7++)for(let bW8=0;bW8<=1;bW8++){
  const w=ng(W7,r.low7.W,r.back7.W,bW8);if(!w)continue;
  for(let bV8=0;bV8<=1;bV8++){const v=ng(w.next,r.low7.V,r.back7.V,bV8);if(!v)continue;
   for(let bS8=0;bS8<=1;bS8++){const s=ng(v.next,r.low7.S,r.back7.S,bS8);if(!s)continue;
    const highX6=r.X6+r.back7.X-10;
    for(let lX8=0;lX8<=1;lX8++){
     const X7=W7-highX6-r.low7.X+10*lX8;
     if(!coeff(X7)||floor10(X7+r.low7.X)!==lX8)continue;
     for(let bX8=0;bX8<=1;bX8++){
      if(floor10(X7+bX8)!==r.back7.X)continue;
      seven.push({six:r,X7,W7,V7:w.next,S7:v.next,M7:s.next,low8:{X:lX8,W:w.nextLow,V:v.nextLow,S:s.nextLow},back8:{X:bX8,W:bW8,V:bV8,S:bS8}});
     }
    }
   }
  }
 }
 const key6=r=>[r.X6,r.W6,r.V6,r.S6,r.M6,...["X","W","V","S"].map(k=>r.low7[k]),...["X","W","V","S"].map(k=>r.back7[k])].join(",");
 const key7=r=>key6(r.six)+";"+[r.X7,r.W7,r.V7,r.S7,r.M7,...["X","W","V","S"].map(k=>r.low8[k]),...["X","W","V","S"].map(k=>r.back8[k])].join(",");
 const authorMath=new Function(I.math_program)()(),authorMathRaw=U.json(authorMath);
 const mathDesc=P.files.find(r=>r.name==="COLUMN67_ANALYSIS.json"),mathCodeDesc=P.files.find(r=>r.name==="COLUMN67_ANALYSIS.js");
 bind("supplemental.math.code",I.math_program,mathCodeDesc);
 bind("supplemental.math.whole.reproduction",authorMathRaw,mathDesc);
 const K6=six.map(key6).sort(),K7=seven.map(key7).sort();
 ck("independent.local6.complete",six.length===40&&new Set(K6).size===40&&eq(K6,authorMath.column6.rows.map(key6).sort()),{count:six.length,sorted_keys:pin(U.json(K6)),method:"X coefficient first; linear balance and reflected quotient"});
 ck("independent.local7.complete",seven.length===688&&new Set(K7).size===688&&eq(K7,authorMath.column7.rows.map(key7).sort()),{count:seven.length,sorted_keys:pin(U.json(K7)),method:"W coefficient first; inverse growing emission; independent traversal"});
 const extending=new Set(seven.map(r=>key6(r.six))),dead=six.filter(r=>!extending.has(key6(r)));
 ck("independent.extending.local6",extending.size===34&&dead.length===6,{extending:extending.size,nonextending:dead});
 for(let j=0;j<six.length;j++){const r=six[j];ck("local6.boundary."+j,[9,11,12,13,14].includes(r.X6)&&[1,2,3,4,9].includes(r.W6)&&r.low7.V===0&&r.low7.S===1,{key:key6(r)});}
 function zeroResult(r){const z=r.six;return z.X6===11&&z.W6===1&&z.V6===4&&z.S6===9&&r.W7===9&&r.V7===9&&r.S7===9&&r.M7===0&&r.X7===7+9*z.back7.X&&r.low8.X===z.back7.X&&r.low8.W===0&&r.low8.V===0&&r.low8.S===1&&r.back8.W===1&&r.back8.V===1&&r.back8.S===1;}
 function fourteenResult(r){const b=r.back8;return r.six.M6===18&&r.X7===9&&r.W7===4&&r.six.back7.X===0&&b.X===0&&r.low8.X===1&&r.low8.W===0&&r.low8.V===0&&r.low8.S===1&&r.V7===8+b.W&&r.S7===16+2*b.W+b.V&&r.M7===13+4*b.W+2*b.V+b.S&&b.W+b.V<=1&&13<=r.M7&&r.M7<=18;}
 for(let j=0;j<seven.length;j++){const r=seven[j];ck("local7.correlated.contract."+j,r.six.M6!==9&&(r.six.M6!==0||zeroResult(r))&&(r.six.X6!==14||fourteenResult(r)),{key:key7(r)});}
 const zeros=seven.filter(r=>r.six.M6===0),fourteens=seven.filter(r=>r.six.X6===14),nines=six.filter(r=>r.M6===9);
 ck("zero.valid.W1.boundary",zeros.length===4&&zeros.every(zeroResult),zeros);
 ck("zero.free.X.back8",eq([...new Set(zeros.map(r=>r.six.back7.X+","+r.back8.X))].sort(),["0,0","0,1","1,0","1,1"]),{free_actual_ports:["backX7","backX8"],no_full_word_realization_claim:true});
 ck("fourteen.full.six.correlations",fourteens.length===6&&fourteens.every(fourteenResult),fourteens);
 ck("fourteen.free.WVS.back8",eq([...new Set(fourteens.map(r=>[r.back8.W,r.back8.V,r.back8.S].join(",")))].sort(),["0,0,0","0,0,1","0,1,0","0,1,1","1,0,0","1,0,1"]),{backW8_plus_backV8_at_most:1});
 ck("nine.local6.premise.nonempty",nines.length>0&&nines.every(r=>r.X6===13&&r.W6===3&&r.V6===7&&r.S6===14&&r.low7.W===0&&r.low7.V===0&&r.back7.W===0&&r.back7.V===0&&r.back7.S===0),nines);
 ck("nine.no.local7.extension",!seven.some(r=>r.six.M6===9),{analytic_upper:"backW7=backV7=backS7=0 and lowW7=lowV7=0 give S7>=4 W7 and S7<=9",upper_W7:2,growing_lower_W7:3});
 ck("zero.analytic.return",zeros.every(r=>r.W7<=11&&r.W7>=9&&r.V7>=9&&r.S7>=9),{reason:"W7=10 or11 would give V7<=3, contradict backV7=1; W7=V7=S7=9 and next back bits1 then force M7=0"});
 ck("fourteen.analytic.collapse",fourteens.every(r=>r.W7<=4&&r.W7>=4+r.six.back7.X),{reason:"NG W/V bounds give W7<=4; growing emission gives W7>=4+backX7; X7=9 forces backX8=0"});
 ck("M.output.bounds.derived",six.every(r=>coeff(r.M6))&&seven.every(r=>coeff(r.M7)),{Admissible_M_assumed:false,source:"two decimal outputs of admissible S"});
 const built=new Function(F["build_source.js"])()(I.build_input);
 const outputNames={generic_source:names.gs,generic_audit:names.ga,actual_source:names.as,actual_audit:names.aa,endpoints:"ENDPOINTS.json"};
 ck("author.builder.raw.bound",F["build_source.js"]===I.builder,pin(I.builder));
 for(const[k,n]of Object.entries(outputNames))ck("author.output.exact."+k,built[k]===F[n],pin(built[k]));
 const authorReport=new Function(F["author_check.js"])()(I);
 ck("author.report.whole.exact",U.json(authorReport)===F["AUTHOR_DATA_REVIEW.json"],pin(U.json(authorReport)));
 ck("author.report.distinct.scope",authorReport.passed===775&&authorReport.findings.length===18&&authorReport.qualification.author_only===true,{passed:authorReport.passed,findings:authorReport.findings.length});
 ck("author.history.retained",Array.isArray(JSON.parse(F["AUTHOR_HISTORY.json"]))&&F["AUTHOR_HISTORY.json"].includes("parent_projections"),pin(F["AUTHOR_HISTORY.json"]));
 findings.push(
 "Generic full26 and actual full24 have complete public types and literal imported audits. The actual public binders are exactly the reviewed parent binders.",
 "The entire source parent and fully expanded audit parent are retained. Independent exact inverses remove only the new guarded SAME-witness conclusion.",
 "All19 surviving pairs and the five correlated quadruples stay intact; only W=[1,6,8,5,6,14] receives the new conditional conclusions.",
 "The same J/K/M/S/V/W/X witnesses, original time indices, both F5 alternatives and free global M-back6 are preserved. No witness is reselected.",
 "The actual wrapper derives P=Q=R=N and Q=T+1 from the original M1=11 branch. It transports the existing canonical functions and all four pointwise edges.",
 "The growing edge is correctly shifted: column7 uses the reflected output at6. The new helper follows the accepted folded emission identity and exact index equality.",
 "Three earlier emission helpers are literal copies. Remaining arithmetic uses accepted Foundation column equations, bounded outputs and actual carries; no new scalar table is imported into Lean.",
 "The known column5 prefixes force cut6 X=(0,1), W=(1,0), V=(0,0), S=(1,1); these are derived, not added to the public domain.",
 "Independent balance-first local arithmetic reproduces exactly40 column6 states and688 next-column states, with34 extending column6 states. This is supplemental DATA, not a proof of full-word or orbit realization.",
 "The M6=9 branch forces W7<=2 from nongrowing W/V/S bounds, while the shifted growing X emission forces W7>=3. This is a width-uniform analytic obstruction.",
 "The valid W6=1/X6=11/M6=0 boundary remains. Its four local continuations retain both X-back7 and X-back8 choices.",
 "Under M6=0, W7=V7=S7=9 and M7=0, X7=7+9 backX7, lowX8=backX7, and the stated W/V/S low/back cuts are all retained.",
 "Under X6=14, W7=4 forces backX7=0, X7=9, backX8=0 and M6=18. The full V7/S7/M7 formulas and all six admissible back8 triples are present.",
 "The X6=14 bound backW8+backV8<=1 is required; no independent choice of the excluded (1,1) pair is introduced.",
 "No Admissible M premise is added. M6/M7 bounds follow from the two decimal outputs of the admitted-domain S function.",
 "Every specialized 6-to7 and7-to8 carry equation is explicitly normalized before arithmetic. Static namespace/API inspection found no new concrete blocker.",
 "The actual full26 call supplies all four admissible rows, internally derived room, the exact clocks, the SAME maps and the projected prefix facts.",
 "The generic proof uses linear omega in a substantial context. Source review does not establish elaboration success, resource usage or a native acceptance.",
 "Parent289+14 is bound to exact current source/audit and reused without rerunning its earlier mathematical certificate.",
 "The original author775+18 report and all five generated source/audit/metadata outputs reproduce byte-for-byte separately from this independent review.",
 "The author's earlier checker-only projection-count correction remains immutable history. It does not change any source, audit or public contract.",
 "No whole group is excluded, no persistent complete-word cycle is inferred, and no actual196 realization is claimed for the supplemental local rows.",
 "Root's forward-port coupling, the separate backward recurrence and L18 arguments are neither assumptions nor duplicated research in this review.",
 "This is independent source/API/mathematical DATA review only: host, Lean/native, provider-original, ref and admission actions are all zero."
 );
 return{schema:"p196-independent-uniform-group3-column7-review-v1",status:"PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING",reviewer:"support_witness_lean",passed:checks.length,findings,checks,packet:pin(input.packet_raw),modules:E.modules,source_pins:{generic_source:pin(gs),generic_audit:pin(ga),actual_source:pin(as),actual_audit:pin(aa)},parent:{source:pin(parent),audit:pin(parentAudit),report:pin(I.context.parent_review),passed:289,findings:14,reused_without_rerun:true},exact_inverses:{source_parent:pin(ps.returnType),audit_parent:pin(pa.returnType),appended_same_witness_conclusion:pin(extra)},independent_math:{method:"balance-first independent traversal; no full-word census",column6:six.length,column7:seven.length,extending_column6:extending.size,nonextending:dead,zero_cases:zeros,fourteen_cases:fourteens,sorted_keys6:pin(U.json(K6)),sorted_keys7:pin(U.json(K7)),author_data:pin(authorMathRaw)},reproduced_author:{report:pin(U.json(authorReport)),passed:775,findings:18,whole_generated_outputs:Object.fromEntries(Object.entries(built).map(([k,v])=>[k,pin(v)]))},qualification:{source_only:true,native:0,host:0,provider_original:0,ref:0,admission:false,no_binary_reads:true,no_global_group_exclusion:true,no_full_word_realizability:true,no_new_inverse_graph:true,fixed15_unchanged:true}};
};
