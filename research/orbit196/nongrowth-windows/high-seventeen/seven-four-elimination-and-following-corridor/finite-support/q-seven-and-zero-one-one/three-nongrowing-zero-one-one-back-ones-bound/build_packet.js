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






const I=input;
const items=[];
function ok(label,value,detail=null){if(!value)throw Error(label);items.push({label,pass:true,...(detail===null?{}:{detail})});}
U.exactPin(I.helper_source.raw,I.helper_source.pin,"literal helper source");
ok("strict single Foundation import",I.foundation.module==="P196.Foundations.LychrelDigitSums");
ok("three exact helpers",I.helpers.map(x=>x.name).join(",")==="back_bit,nongrowing_balance,column_constraints");
for(const h of I.helpers)ok("literal helper "+h.name,h.raw===U.decl(I.helper_source.raw,h.name));
ok("no new K or M inlet",!I.header.includes("Admissible L k")&&!I.header.includes("Admissible L m"));
ok("strict current-index domain",I.header.includes("(hi : i<L)"));
ok("exact lower011 inlet",I.header.includes("carry j i=0 ∧ carry c i=1 ∧ carry b i=1"));
ok("exact reflected111 inlet",I.header.includes("backCarry j L i=1 ∧ backCarry c L i=1 ∧ backCarry b L i=1"));
ok("no lower bound on J supplied",!I.header.slice(0,I.header.lastIndexOf(":")).includes("17≤j i"));
const source="import "+I.foundation.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nnamespace "+I.module+"\n\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n\n"+
  I.helpers.map(h=>h.raw.trimEnd()).join("\n\n")+"\n\n"+I.header+" := "+I.proof+"\n\nend "+I.module+"\n";
U.balanced(source);
const sig=U.signature(source,I.name);
ok("full18",sig.names.length===I.arity&&I.arity===18,sig.names);
ok("full three maps",["hJC","hCB","hBF"].every(x=>sig.names.includes(x)));
ok("three nongrowth clocks",["hJNG","hCNG","hBNG"].every(x=>sig.names.includes(x)));
ok("no proof holes",!/(^|\W)(sorry|admit|native_decide)(\W|$)/.test(source));
ok("no axiom declaration",!/^axiom /m.test(source));
ok("exact public header",sig.header.trim()===I.header.trim());
for(const token of ["hJNextCases : carry j (i+1)=0 ∨ carry j (i+1)=1","rcases hJNextCases with hZero | hOne <;> omega","hCMax : c i≤17","hCMin : 9≤c i","hBMax : b i≤16","hCStronger : 14≤c i","hJMin : 17≤j i","hFMax : f i≤14"])ok("proof step "+token,I.proof.includes(token));
for(const token of ["rw [hJC] at hJAt","rw [hCB] at hCAt","rw [hBF] at hBAt"])ok("SAME map "+token,I.proof.includes(token));
const literalExample="example "+sig.source_type+" := by\n  exact @"+I.module+"."+I.name+" "+sig.names.join(" ")+"\n";
const audit="import "+I.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\nopen P196\nopen P196.Lychrel196 P196.DecimalDigits P196.FoldedDecimal\nopen P196.DecimalZeroGap P196.OverflowCarryNormalization\nopen P196.Direct196Nongrowth\n\n"+literalExample+"\n#print axioms "+I.module+"."+I.name+"\n";
U.balanced(audit);
ok("fully applied example",literalExample.trimEnd().endsWith("exact @"+I.module+"."+I.name+" "+sig.names.join(" ")));
ok("source zero axiom reports",(source.match(/^#print axioms /gm)||[]).length===0);
ok("audit one axiom report",(audit.match(/^#print axioms /gm)||[]).length===1);
ok("qualified audit namespace",audit.includes("open P196.Direct196Nongrowth"));
const states=[],rejections=[];
let considered=0;
for(let j=0;j<=18;j++)for(let aj=0;aj<=1;aj++)for(let ac=0;ac<=1;ac++)for(let ab=0;ab<=1;ab++){
  considered++;
  const jl=Math.floor(j/10),c=2*j+aj-10*(jl+1),cl=Math.floor((c+1)/10),b=2*c+1+ac-10*(cl+1),bl=Math.floor((b+1)/10),f=2*b+1+ab-10*(bl+1);
  const row={j,c,b,f,next_low:[jl,cl,bl],after:[aj,ac,ab]};
  const failures=[];
  if(Math.floor((j+aj)/10)!==1)failures.push("J reflected");
  if(c<0||c>18)failures.push("C admissible");
  if(Math.floor((c+ac)/10)!==1)failures.push("C reflected");
  if(b<0||b>18)failures.push("B admissible");
  if(Math.floor((b+ab)/10)!==1)failures.push("B reflected");
  if(f<0)failures.push("F natural");
  if(failures.length){rejections.push({row,failures});continue;}
  ok("necessary row "+states.length+" target",j>=17&&j<=18&&c>=14&&c<=17&&b>=9&&b<=16&&f<=14&&jl===1&&cl===1&&bl===1,row);
  states.push(row);
}
ok("complete new reduced domain",considered===19*8&&considered===states.length+rejections.length);
ok("nonempty necessary local frame",states.length>0);
const fValues=[...new Set(states.map(x=>x.f))].sort((a,b)=>a-b);
ok("all fifteen bounded F coefficients retained",U.json(fValues)===U.json(Array.from({length:15},(_,i)=>i)));
ok("all three after bits remain caller-free",!sig.names.some(x=>/^h.*NextBack|^hAfter/.test(x)));
const metadata={schema:"p196-support-236-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,source:H.textPin(source),audit:H.textPin(audit),source_print_axioms:0,imported_audit_print_axioms:1,endpoints:[{name:I.name,fully_qualified_name:I.module+"."+I.name,argument_count:sig.names.length,arguments:sig.names,statement:sig.source_type,literal_example:literalExample}]};
const data={schema:"p196-support-236-local-balances-v1",status:"NECESSARY_LOCAL_VALUATIONS_ONLY",inputs:{range_j:[0,18],after_bits:3,lower:[0,1,1],back:[1,1,1]},considered,necessary_states:states.length,rejected:rejections.length,states,rejections,coefficient_values:fValues,completeness:"Every actual admitted J value and three actual reflected-after bits occurs in these152 reduced inputs. The three nongrowing equations uniquely determine C/B/F. Bounds and reflected recurrences filter the necessary states; no realization is asserted.",old_classifier_or_history_replays:0};
const provenance={schema:"p196-support-236-provenance-v1",status:"SOURCE_ONLY_UNCOMPILED",imports:[I.foundation.module],foundation:I.foundation,helpers:I.helpers.map(h=>({name:h.name,literal_source:I.helper_source.pin,body:H.textPin(h.raw)})),ordinary_proof:"Three existing column-constraint/balance bodies; explicit J-next carry0/1 split proves C≤17, then the actual reflected carries successively force C≥14,J≥17 and F≤14. All remaining ports stay actual.",source_claims:{compiled:false,native:false,actual196_occurrence:false,finite_word_realization:false},scope:I.scope};
const findings=[
"Full18 keeps exactly three nongrowing maps and admissible J/C/B.",
"F is an arbitrary Nat-valued output and has no added admissibility premise.",
"The lower011/reflected111 frame is explicit.",
"Current-index room is i<L; no index0 exclusion is added.",
"The three existing helper bodies are literal.",
"J-next0/1 is split explicitly before the first upper bound.",
"Reflected C and B force their coefficients at least9.",
"Those reflected bounds force C at least14 and J at least17.",
"The exact three maps imply F at most14.",
"All three next lower carries are1.",
"All reflected-after bits remain unconstrained caller data.",
"The152 new reduced valuations are complete for this exact local inlet.",
"F coefficients0 through14 remain in the necessary state set.",
"No necessary local state is claimed realized by an admissible complete word.",
"No old graph, producer, source suite or native execution is invoked.",
"Direct386 alone owns the actual24 attachment and all SAME-row joins."
];
const report={schema:"p196-support-236-author-report-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:items.length,findings:findings.length,items,findings_detail:findings,arithmetic:{considered,necessary:states.length,rejected:rejections.length,f_values:fValues},outputs:{source:H.textPin(source),audit:H.textPin(audit)},activity:{native:0,host:0,refs:0,old_classifier:0,old_producers:0,actual24_edits:0}};
return {source,audit,metadata:U.json(metadata),data:U.json(data),provenance:U.json(provenance),report:U.json(report)};
