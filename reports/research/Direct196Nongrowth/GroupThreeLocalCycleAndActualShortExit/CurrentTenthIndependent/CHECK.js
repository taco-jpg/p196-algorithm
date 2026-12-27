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





function independentReview(input){
 const checks=[],findings=[];
 const check=(name,ok,evidence)=>{checks.push({name,passed:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);};
 const T=new Function(input.balanced_parser+"return T;")();
 const P=new Function("U",input.signature_parser+"return {sig,body,args};")(U);
 const packet=JSON.parse(input.packet_raw),parentMeta=JSON.parse(input.parent_metadata_raw);
 const source=input.source_raw,audit=input.audit_raw,parent=input.parent_source_raw;
 const pins={
  packet:"9e679ea5961337aa5fc4cff0d495019c545d4a75",
  source:"98151b4597756a37ea9f8949434460ab0906eb10",
  audit:"cb89fbee221606c1fd8cc4b2655872bacebed430",
  parent_packet:"07ffbe1abbe3159a117aa1a0f26a5e6c40dca3b5",
  parent_source:"32d7357636e1e57a3070a9777875be3524e23c02",
  parent_audit:"aff6773ae77d9c899de9f621b683ed232caa443f",
  foundation:"8a865176625283648a8a20dd2411ed77670eb0a2"
 };
 for(const [label,raw] of [["packet",input.packet_raw],["source",source],["audit",audit],
   ["parent_source",parent],["parent_audit",input.parent_audit_raw],["foundation",input.foundation_raw]])
   check("Exact immutable identity: "+label,H.textPin(raw).git_blob===pins[label],H.textPin(raw));
 check("Parent packet identity retained by current authority",packet.dependency.git_blob===pins.parent_packet);
 const members=packet.files;
 check("Complete current eight-file packet",Object.keys(members).length===8);
 for(const [path,x]of Object.entries(members)){
  const pin=H.textPin(x.content);
  check("Complete current member: "+path,pin.bytes===x.bytes&&pin.sha256===x.sha256&&pin.git_blob===x.git_blob,pin);
 }
 check("Standalone source equals packet raw source",source===members["OlderThirdZeroDepartureCurrentTenth.lean.txt"].content);
 check("Standalone audit equals packet raw audit",audit===members["ImportedAudit.lean.txt"].content);
 const meta=JSON.parse(members["ENDPOINTS.json"].content);
 const s=P.sig(source,"physical_zero_departure_current_tenth"),
       old=P.sig(parent,"physical_zero_departure_short_exit"),
       a=P.sig(audit,"","example");
 check("Exact full74 endpoint",s.names.length===74);
 check("Exact inherited full71 endpoint",old.names.length===71);
 check("First71 argument names are literal",s.names.slice(0,71).join("|")===old.names.join("|"));
 check("Every inherited binder group is literal",s.groups.slice(0,old.groups.length).join("\n")===old.groups.join("\n"));
 check("Only three new binders",s.groups.slice(old.groups.length).join("\n")===
   "(d : Nat → Nat)\n(hEGrow : carry e (N+3)=1)\n(hED : nextColumns e (N+3) 9=d 9)");
 const resultParts=T.split(s.returnType,"∧");
 check("Entire full71 result is returned literally",T.strip(resultParts[0])===old.returnType);
 const consequence="(f 9=0 ∨ (1≤f 9 ∧ f 9≤4 ∧ k 9=18 ∧ j 9=17 ∧ c 9=15 ∧\n      (b 9=10 ∨ b 9=11))) ∧\n    a 9=f 9 ∧ e 9=f 9 ∧ d 9=f 9+7 ∧ 7≤d 9 ∧ d 9≤11";
 check("Complete new consequence has the required correlations",T.compact(resultParts.slice(1).join(" ∧ "))===T.compact(consequence));
 check("Audit preserves all74 binder groups",a.groups.join("\n")===s.groups.join("\n"));
 check("Audit checks the entire literal conclusion",a.returnType===s.returnType);
 check("Metadata names all74 source arguments",meta.endpoints[0].argument_names.join("|")===s.names.join("|")&&meta.endpoints[0].arguments===74);
 check("Metadata binds exact full caller domain",T.compact(meta.endpoints[0].full_domain)===T.compact(s.binderText));
 check("Metadata binds exact full result",meta.endpoints[0].full_result===s.returnType);
 check("Metadata source/audit pins match raw bytes",meta.source.git_blob===pins.source&&meta.audit.git_blob===pins.audit);
 check("Current dependency source/audit pins are exact",meta.dependency.source.git_blob===pins.parent_source&&meta.dependency.audit.git_blob===pins.parent_audit);
 check("Parent metadata identifies the expected71 interface",parentMeta.endpoints.some(x=>(x.arguments===71||x.argument_count===71)&&x.name==="physical_zero_departure_short_exit"));
 const proof=P.body(source,"physical_zero_departure_current_tenth");
 const call=proof.match(/have hOld := OlderThirdZeroDepartureShortWindow\.physical_zero_departure_short_exit ([^\n]+)/);
 check("One full71 call uses the original71 arguments",!!call&&P.args(call[1]).join("|")===old.names.join("|"));
 check("Parent theorem is called once",U.count(proof,"OlderThirdZeroDepartureShortWindow.physical_zero_departure_short_exit")===1);
 const auditBody=P.body(audit,"","example"),auditCall=auditBody.match(/exact physical_zero_departure_current_tenth ([^\n]+)/);
 check("Audit applies all74 arguments exactly",!!auditCall&&P.args(auditCall[1]).join("|")===s.names.join("|"));
 check("Audit prints exact endpoint axioms",audit.includes("#print axioms physical_zero_departure_current_tenth"));
 const helperNames=["ng_emission","low_bounds","back_bounds","ng_relation","low_bit","back_bit","growth_identity"];
 for(const name of helperNames)check("Literal inherited helper: "+name,U.decl(source,name)===U.decl(parent,name),H.textPin(U.decl(source,name)));
 const newNames=["positive_tail","actual_positive_tail","small_successor_nine"];
 const allNames=[...source.matchAll(/^(?:private )?theorem (\w+)/gm)].map(x=>x[1]);
 check("Exactly seven literal helpers, three new private proofs, one public theorem",allNames.join("|")===helperNames.concat(newNames,["physical_zero_departure_current_tenth"]).join("|"));
 const env={hOld:old.returnType};
 for(const name of ["hFuture","hBase","hWidth"]){
  const m=proof.match(new RegExp("have "+name+" := (h\\w+)((?:\\.[12])+)"));
  check("Existing conjunction projection syntax: "+name,!!m);
  env[name]=T.at(env[m[1]],m[2].slice(1).split(".").map(Number));
 }
 check("Retained current width is17<=N",T.compact(env.hWidth)==="17≤N");
 const projections=[...proof.matchAll(/have (h\w+) : ([^\n]+) := (hOld|hFuture|hBase)((?:\.[12])+)/g)].map(m=>{
  const path=m[4].slice(1).split(".").map(Number);
  return {name:m[1],claimed:m[2],path,actual:T.at(env[m[3]],path)};
 });
 check("Nine named inherited coefficient/carry projections",projections.length===9);
 for(const x of projections)check("Exact inherited projection: "+x.name,T.compact(x.claimed)===T.compact(x.actual),x);
 const stopType=T.at(old.returnType,[2,2,2,2]);
 check("The original first-F-exit witness is reused",stopType.startsWith("∃ q,")&&proof.includes("obtain ⟨q,hqUpper,hq⟩ := hOld.2.2.2.2"));
 const stopBody=stopType.replace(/^∃ q,\s*/,""),stopParts=T.split(stopBody,"∧");
 check("Same q upper bound is10",T.compact(stopParts[0])==="q≤10");
 const hqType=stopParts.slice(1).join(" ∧ ");
 check("Same q lower bound is9",T.compact(T.at(hqType,[1]))==="9 ≤ q");
 const expectedStopFields=[
 {label:"positive B at q",path:[2,2,2,2,2,2,1],type:"10 ≤ b q"},
 {label:"exact positive exit equation",path:[2,2,2,2,2,2,2,2,1],type:"f q+20=2*b q+1+backCarry b (N+1) (q+1)"},
 {label:"retained zero interval",path:[2,2,2,1],type:"∀ i, 7 ≤ i → i < q → f i=0"}
 ];
 for(const e of expectedStopFields)check("Exact same-stop field: "+e.label,T.compact(T.at(hqType,e.path))===T.compact(e.type),e);
 check("Both q=9 and q=10 cases are retained",proof.includes("have hQCases : q=9 ∨ q=10")&&proof.includes("rcases hQCases with hNine | hTen"));
 check("q=10 uses the actual zero-prefix at9",proof.includes("exact Or.inl (hq.2.2.2.1 9 (by decide) (by omega))"));
 const pos=U.decl(source,"positive_tail"),actualPos=U.decl(source,"actual_positive_tail"),small=U.decl(source,"small_successor_nine");
 check("Scalar positive tail has exactly26 binders",P.sig(pos,"positive_tail").names.length===26);
 check("Physical positive tail has exactly22 binders",P.sig(actualPos,"actual_positive_tail").names.length===22);
 check("Small growing transport has exactly7 binders",P.sig(small,"small_successor_nine").names.length===7);
 check("Positive tail conclusion keeps B10/B11",T.compact(P.sig(pos,"positive_tail").returnType)==="k=18 ∧ j=17 ∧ c=15 ∧ (b=10 ∨ b=11)");
 check("New tail uses three actual nongrowing maps",["ng_relation k P 9 hk hRoom hK0","ng_relation j P 9 hj hRoom hJ0","ng_relation c P 9 hc hRoom hC0"].every(x=>actualPos.includes(x)));
 check("All three lower9 inputs are zero",["hKL : carry k 9=0","hJL : carry j 9=0","hCL : carry c 9=0"].every(x=>actualPos.includes(x)));
 check("All three reflected9 inputs are one",["hKB : backCarry k P 9=1","hJB : backCarry j P 9=1","hCBk : backCarry c P 9=1"].every(x=>actualPos.includes(x)));
 check("Actual tail normalizes numeric index9+1 before the scalar call",actualPos.includes("simp only [Nat.reduceAdd] at ek ej ec lk lj lc bk bj bc"));
 for(const line of ["have hCTen : 10≤c","have hUC : uc=1","have hC15 : 15≤c","have hJTen : 10≤j","have hUJ : uj=1","have hJ17 : 17≤j","have hKTen : 10≤k","have hUK : uk=1","have hJExact : j=17"])
  check("Analytic backward interval step: "+line,pos.includes(line));
 const analytic=[
  {label:"C9 with zero next carry forces B at most9",actual:2*9+1-10,expected:9},
  {label:"B>=10 forces C>=15 once uc=1",actual:Math.ceil((10+20-1)/2),expected:15},
  {label:"J9 with zero next carry forces C at most9",actual:2*9+1-10,expected:9},
  {label:"C>=15 forces J>=17 once uj=1",actual:Math.ceil((15+20-1)/2),expected:17},
  {label:"K9 with zero next carry forces J at most9",actual:2*9+1-10,expected:9},
  {label:"K<=18 bounds J above by17 once uk=1",actual:2*18+1-20,expected:17},
  {label:"J17 forces K>=18",actual:Math.ceil((17+20-1)/2),expected:18},
  {label:"J17 makes C=14+vj",actual:2*17-20,expected:14},
  {label:"C15 makes B=10+vc",actual:2*15-20,expected:10}
 ];
 for(const x of analytic)check(x.label,x.actual===x.expected,x);
 const exitValues=[];
 for(const B of [10,11])for(const inner of [0,1]){
  const F=2*B+1+inner-20,D=F+7;
  check("Necessary positive F/D port B="+B+", inner="+inner,1<=F&&F<=4&&8<=D&&D<=11,{B,inner,F,D});
  exitValues.push({B,inner,F,D});
 }
 check("Zero case retains D9=7",0+7===7);
 const smallSig=P.sig(small,"small_successor_nine");
 check("Growing transport needs only two adjacent small coefficients",smallSig.names.join("|")==="q|L|hq|hRoom|hGrow|hEight|hNine");
 check("Growing transport result is the exact adjacent sum",T.compact(smallSig.returnType)==="nextColumns q L 9=q 9+q 8");
 check("Every auxiliary carry has its actual admissible bound",["low_bit q L 8 hq","back_bit q L 9 hq","back_bit q L 10 hq"].every(x=>small.includes(x)));
 for(const fact of ["carry q 9=0","carry q 10=0","backCarry q L 8=0","backCarry q L 9=0"])
  check("Small growing proof derives actual zero carry: "+fact,small.includes(fact));
 check("Eight plus one remains strictly below the radix",8+1<10);
 check("No center or reflected index alias is assumed",small.includes("growth_identity q L 9 hq hGrow")&&small.includes("change nextColumns q L 9+10*backCarry q L 8="));
 check("F->A transport uses actual F8=0",proof.includes("rw [hFA 9 (by omega),hF8] at heq"));
 check("A->E transport uses actual A8=0",proof.includes("rw [hAE 9 (by omega),hA8] at heq"));
 check("E->D transport uses only the new exact column9 map",proof.includes("rw [hED,hE8,hE9] at heq"));
 check("Exactly three uses of the new growing transport",U.count(proof,"small_successor_nine ")===3);
 check("All three source row widths are correct",proof.includes("small_successor_nine f (N+1)")&&proof.includes("small_successor_nine a (N+2)")&&proof.includes("small_successor_nine e (N+3)"));
 check("Whole parent and every new conjunct are returned",proof.includes("exact ⟨hOld,hF9Rows,hA9,hE9,hD9,by omega,by omega⟩"));
 check("No D admissibility or unrelated D column premise is introduced",s.groups.slice(old.groups.length).every(x=>!x.includes("Admissible"))&&s.groups.slice(old.groups.length).join(" ").includes("9=d 9"));
 const imports=source.split("\n").filter(x=>x.startsWith("import "));
 check("Only Foundation plus the exact parent module are imported",imports.join("|")==="import P196.Foundations.LychrelDigitSums|import P196.Direct196Nongrowth.OlderThirdZeroDepartureShortWindow");
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])
  check("Resource/source option retained: "+option,source.includes("set_option "+option)&&audit.includes("set_option "+option));
 check("Required lexical namespaces are explicit",source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization")&&audit.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"));
 const stripped=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 check("No admitted proof or evaluator",!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(stripped));
 check("No known unavailable induction/contradiction shorthand",!/\b(?:by_contra|Nat\.strong_induction_on)\b/.test(stripped));
 check("No native or actual196 claim is introduced",packet.native_runs===0&&packet.host_executions===0&&packet.provider_original_acquisitions===0&&packet.ref_changes===0);
 if(!input.parent_review_raw)throw Error("Independent full71 authority must be bound before final review");
 const peer=JSON.parse(input.parent_review_raw), peerPin=H.textPin(input.parent_review_raw);
 check("Genuine independent full71 report is exact",peerPin.git_blob===input.parent_review_pin.git_blob&&peerPin.sha256===input.parent_review_pin.sha256);
 const scalars=[];
 function walk(x){if(x===null||x===undefined)return;if(typeof x==="object"){for(const v of Object.values(x))walk(v);}else scalars.push(x);}
 walk(peer);
 check("Independent parent report explicitly binds source32d735",scalars.includes(pins.parent_source));
 check("Independent parent report explicitly binds full71 audit",scalars.includes(pins.parent_audit));
 check("Independent parent authority has a PASS status",scalars.some(x=>typeof x==="string"&&/^PASS(?:$|[_ :])/.test(x)));
 const add=(id,text)=>findings.push({id,text});
 add("scope","Independent review covers only the new full74 consequence. Full71 proof and its1040 graph are not reexecuted.");
 add("binding","The current packet, source, audit and all eight exact raw members are bound; current metadata is unchanged.");
 add("domain","All71 inherited binder groups are literal. Exactly d, E growth and the actual E->D column9 equality are appended.");
 add("parent","The entire original full71 result, first-nonzero witness, zero interval, carry interval, reflection room and odd-center arm remain.");
 add("witness","The same first-F-exit q is projected. Its interval9<=q<=10 supplies the two cases; no new witness or selected-Q identification is introduced.");
 add("positive_tail","Backward bounds across the three real nongrowing rows force C>=15 and J>=17; K<=18 closes the tail to18/17/15 with B10/11.");
 add("zero_case","At q10, the retained zero interval gives F9=0. This alternative remains explicit.");
 add("positive_F","At q9, the actual exit equation and one bounded inner carry give F9 in1..4. The four arithmetic ports are necessary, not realizability claims.");
 add("growth","For growing admissible q with q8,q9<=8, actual low9/10 and back8/9 vanish; growing emission at9 equals q9+q8.");
 add("same_rows","F->A, A->E and E->D use the same row functions with widths N+1,N+2,N+3; E growth is explicit.");
 add("current_word","The output is a coefficient condition A9=E9=F9 and D9=F9+7, hence7<=D9<=11; it is not a single decimal digit assertion.");
 add("room","Parent N>=17 is sufficient for every column9/interior application and all carry bounds; no extra center condition is assumed.");
 add("helpers","Seven private helper bodies are literal parent copies; three new private proofs were inspected separately.");
 add("indices","The physical tail normalizes fixed9+1 to10 explicitly. The small-row proof uses typed reflected indices8/9 with no symbolic v+1+1 alias.");
 add("audit","The imported example contains all74 arguments and the complete literal result, followed by the exact axiom query.");
 add("free_carry","The inner B carry at10 is only bounded, never fixed. Both B10/B11 and both q9/q10 arms remain.");
 add("qualifications","No concrete source correction is identified by this review; elaboration remains untested here.");
 add("execution","Only pure-JS DATA checks run. No host, Lean, native, provider-original, ref, admission or parent graph execution.");
 return{
  schema:"p196-independent-zero-departure-current-tenth-review-v1",
  status:"PASS_SOURCE_ONLY",module:packet.module,endpoint:packet.endpoint,
  source:H.textPin(source),audit:H.textPin(audit),packet:H.textPin(input.packet_raw),
  arguments:74,full_endpoints:1,passed:checks.length,failed:0,finding_count:findings.length,
  checks,findings,positive_ports:exitValues,analytic_interval_certificate:analytic,
  parent:{source:H.textPin(parent),audit:H.textPin(input.parent_audit_raw),packet:packet.dependency,
    independent_report:peerPin,reused_without_reexecution:true,graph1040_executions:0},
  source_changed:false,audit_changed:false,author_checker_reexecuted:false,
  host_runs:0,native_runs:0,provider_original_reads:0,ref_changes:0,
  recovery:input.recovery
 };
}
