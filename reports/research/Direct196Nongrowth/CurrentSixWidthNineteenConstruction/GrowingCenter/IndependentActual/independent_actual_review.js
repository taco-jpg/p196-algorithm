const H=(()=>{const H=(()=>{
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


return H;})();
function compact(s){return s.replace(/\s/g,"");}
function declaration(s,mark){let p=s.indexOf(mark);if(p<0)throw Error("missing "+mark);p+=mark.length;const groups=[];while(true){while(/\s/.test(s[p]||""))p++;if(s[p]!=="(")break;const a=p;let d=0;do{if(s[p]==="(")d++;if(s[p]===")")d--;p++;}while(d>0);groups.push(s.slice(a,p));}while(/\s/.test(s[p]||""))p++;if(s[p]!==":")throw Error("colon");const end=s.indexOf(":=",p);return{groups,args:groups.flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/)),result:s.slice(p+1,end).trim()};}
function firstConj(s){s=s.trim();if(s[0]!=="(")throw Error("outer");let d=0,p=0;do{if(s[p]==="(")d++;if(s[p]===")")d--;p++;}while(d>0);return{first:s.slice(1,p-1).trim(),tail:s.slice(p).trim()};}
function privatePart(s,name){const a=s.indexOf("private theorem "+name);if(a<0)throw Error(name);let end=s.length;for(const key of["\nprivate theorem ","\ntheorem "]){const p=s.indexOf(key,a+1);if(p>=0)end=Math.min(end,p);}return s.slice(a,end).trim();}
function between(s,a,b){const x=s.indexOf(a);if(x<0)throw Error(a);const y=s.indexOf(b,x+a.length);if(y<0)throw Error(b);return s.slice(x,y).trim();}
function argumentsOf(s){const xs=[];let d=0,word="";for(const c of s.trim()){if(/\s/.test(c)&&d===0){if(word){xs.push(word);word="";}continue;}word+=c;if(c==="(")d++;if(c===")")d--;}if(word)xs.push(word);return xs;}


function run(I) {
 const checks=[],findings=[];
 const ck=(label,ok,evidence)=>{if(!ok)throw Error("REVIEW FAILURE: "+label);checks.push({label,passed:true,...(evidence===undefined?{}:{evidence})});};
 const eq=(label,a,b)=>ck(label,a===b);
 const norm=compact;
 const src=I.raw.actual_source,aud=I.raw.actual_audit,par=I.raw.parent_source,pau=I.raw.parent_audit;
 for(const [name,raw] of Object.entries(I.raw))for(const key of["bytes","sha256","git_blob"])eq(name+" exact "+key,H.textPin(raw)[key],I.pins[name][key]);
 for(const [name,x] of Object.entries(I.api))for(const key of["bytes","sha256","git_blob"])eq(name+" bound API "+key,H.textPin(x.text)[key],x.pin[key]);
 const ds=declaration(src,"theorem "+I.expected.actual_endpoint),da=declaration(aud,"example"),dp=declaration(par,"theorem "+I.expected.parent_endpoint),dpa=declaration(pau,"example");
 eq("Actual endpoint retains all 24 public arguments in original order",JSON.stringify(ds.args),JSON.stringify(I.expected.args));
 eq("All complete public binder types are unchanged",norm(ds.groups.join("")),norm(dp.groups.join("")));
 eq("Audit exposes every public argument and complete binder type",norm(da.groups.join("")),norm(ds.groups.join("")));
 eq("Exactly one actual public theorem",(src.match(/^theorem /gm)||[]).length,1);
 eq("Exactly one full imported audit",(aud.match(/^example\b/gm)||[]).length,1);
 const cs=firstConj(ds.result),ca=firstConj(da.result);
 eq("Entire reviewed clock parent remains first conjunct",norm(cs.first),norm(dp.result));
 eq("Entire expanded clock parent remains first audit conjunct",norm(ca.first),norm(dpa.result));
 const suffix=String.raw`∃ (q18 : Nat → Nat) (Q18 : Nat),
 Canonical (orbit 196 (t-18)) q18 Q18 ∧ 8 ≤ Q18 ∧
 Q18 = Q17 ∧ carry (columnSum q18 Q18) Q18 = 0 ∧
 (∀ i, i < Q17 → nextColumns (columnSum q18 Q18) Q18 i = columnSum q17 Q17 i) ∧
 (wordPrefix (columnSum u U0) 6, wordPrefix (columnSum q16 Q16) 6,
  wordPrefix (columnSum q17 Q17) 6, wordPrefix (columnSum q18 Q18) 6)
   ∈ twentyTwoQuadruples ∧ L ≠ 18`;
 function extendQ17(tail,suf) {
  const marker="∃ (q17 : Nat → Nat) (Q17 : Nat),";
  const pos=tail.lastIndexOf(marker);if(pos<0)throw Error("q17 binder missing");
  const start=pos+marker.length;let depth=0,end=-1;
  for(let i=start;i<tail.length;i++){if(tail[i]==="(")depth++;if(tail[i]===")"){if(depth===0){end=i;break;}depth--;}}
  if(end<0)throw Error("q17 scope boundary missing");
  return tail.slice(0,start)+" ("+tail.slice(start,end).trim()+") ∧ "+suf+tail.slice(end);
 }
 eq("SAME entire J K M S V W X Y Z U q16 q17 history retained with only q18 extension",
  norm(cs.tail),norm(extendQ17(firstConj(dp.result).tail,suffix)));
 const qm=/^def twentyTwoQuadruples[^\n]*:= (.+)$/m.exec(src);ck("Literal quadruple declaration present",!!qm);
 const expandedSuffix=suffix.replace("twentyTwoQuadruples",qm[1]);
 eq("Complete expanded audit tail independently reconstructed from parent and exact q18 suffix",
  norm(ca.tail),norm(extendQ17(firstConj(dpa.result).tail,expandedSuffix)));
 const application=I.expected.actual_module+"."+I.expected.actual_endpoint+" "+I.expected.args.join(" ");
 ck("Audit applies the whole endpoint to all 24 arguments",norm(aud).includes(":="+norm(application)));
 eq("Audit axiom inquiry is exactly the public actual endpoint",(aud.match(/^#print axioms .+$/gm)||[]).join("\n"),"#print axioms "+I.expected.actual_module+"."+I.expected.actual_endpoint);
 const imports=src.split("\n").filter(x=>x.startsWith("import "));
 eq("Actual imports exactly the clock parent, new cut supplier, and existing outer18 adapter",JSON.stringify(imports),JSON.stringify([
  "import P196.Direct196Nongrowth.ActualElevenOlderThirdGrowingClockFork",
  "import P196.Direct196Nongrowth.OlderThirdGrowingCenterCuts",
  "import P196.Direct196Nongrowth.ActualElevenFifthIncomingClock0111"
 ]));
 for(const [name,raw] of Object.entries({actual:src,audit:aud,generic:I.raw.generic_source,genericAudit:I.raw.generic_audit})){
  const code=raw.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  ck(name+" contains no sorry admit axiom native_decide unsafe or IO proof escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b|Lean\.ofReduceBool|run_tac|ofReduceNat/.test(code));
 }
 for(const name of["canonical_previous_six","outer_nine_to_ten_grows"])eq("Reviewed R1 helper copied literally: "+name,privatePart(src,name),privatePart(par,name));
 const gen=declaration(I.raw.generic_source,"theorem numeric_after_four_excludes");
 eq("Generic interface has exactly eight public arguments",JSON.stringify(gen.args),JSON.stringify(["n","t","hn","ht","d","L","hd","hL"]));
 eq("Generic temporal premise is four or later",norm(gen.groups[2]),"(ht:4≤t)");
 const proof=src.slice(src.indexOf(":= by",src.indexOf("theorem "+I.expected.actual_endpoint)));
 const has=(label,s)=>ck(label,norm(proof).includes(norm(s)));
 has("All original arguments supplied to parent","t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent");
 has("Parent remains the first returned conjunct","refine ⟨hCurrent, ?_⟩");
 has("Only original conclusion guards introduced","intro hr6 hD5 hThird");
 has("Same M branch guard used to open retained growing history","hGrowing hM2");
 has("Original q17 record repackaged without choosing a new q17","q17, Q17, ⟨h17, hQ17, h17Width, h1716, hTriples, hFork⟩, ?_⟩");
 has("Canonical width comparison derives the time premise","(DecimalPrefixObstruction.canonical_columns_agree (orbit 196 t) d d0 L L0 hd hd0).1");
 has("Width17 is used internally to derive t at least27","time_lower_from_seventeen t L L0 hL17 hLL0 hUpper");
 has("q18 constructed as predecessor of SAME q17","canonical_previous_six (t-17) q17 Q17 hTime.1 h17");
 has("Time subtraction is normalized to exactly t minus18","simpa only [Nat.sub_sub] using h18Before");
 has("New rank exclusion uses actual196 and actual q18","OlderThirdGrowingCenterCuts.numeric_after_four_excludes 196 (t-18) (by decide) hTime.2.1 q18 Q18 h18 hQ18Six");
 has("Incoming enumeration consumes retained triples","(List.all_eq_true.mp incoming_quadruples)");
 has("Quadruple inference consumes actual predecessor membership","(wordPrefix (columnSum q18 Q18) 6) h18Pred");
 has("Rank exclusion is applied to same predecessor","hQAt hNo18");
 has("Parity form consumes same correlated quadruple","(List.all_eq_true.mp center_forms)");
 has("No-growth widths identified through actual nextWidth equalities","have hQ1817 : Q18 = Q17 := by simpa [nextWidth, h18Zero] using h18Width");
 has("Growth case supplies actual canonical successor to outer18 adapter","change Canonical (orbit 196 (t-18+1)) q17 Q17");
 has("Existing outer18 adapter keeps both actual supplied rows","ActualElevenFifthIncomingClock0111.numeric_outer_eighteen_predecessor (orbit 196 (t-18)) q18 q17 Q18 Q17 h18 h17Step");
 has("Current-width assumption occurs only inside conclusion proof","intro hL18");
 has("No-growth center widths are actual eleven","have h18Eleven : Q18 = 11 := hQ1817.trans h17Eleven");
 has("Growth center width is actual nine","have h18Nine : Q18 = 9 := hQ1817.trans h17Nine");
 has("Returned q18 preserves its actual edge, complete quadruple, and width exclusion","exact ⟨q18, Q18, h18, (by simpa only [hFinal.1] using hQ17), hFinal.1, hFinal.2.1, h1817, hQuads, hFinal.2.2⟩");

 const foundation=I.api["P196.Foundations.LychrelDigitSums"].text;
 ck("Admissible parity field is the fifth actual record component",norm(foundation).includes(norm("def Admissible (L : Nat) (q : Nat → Nat) : Prop := 0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧ (∀ i, i < L → q i = q (L - 1 - i)) ∧ (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)")));
 for(const [row,width,adm,time]of[["u","U0","hAU",15],["q16","Q16","hA16",16],["q17","Q17","hA17",17],["q18","Q18","hA18",18]]){
  has("Actual admissibility for "+row,"NormalizationBridge.canonical_admissible (orbit 196 (t-"+time+")) "+row+" "+width);
  has("Actual odd-center parity field at eleven for "+row,adm+".2.2.2.2 5");
 }
 has("Actual q18 parity field at width nine","hA18.2.2.2.2 4");
 for(const[k,L]of[[5,11],[4,9]]){
  ck("Center index is in range "+k+"/"+L,k<L);
  eq("Center mirror identity "+k+"/"+L,k,L-1-k);
 }
 eq("Exactly two local L18 contradiction assumptions",(proof.match(/intro hL18\b/g)||[]).length,2);
 for(const name of["time_lower_from_seventeen","earlier_eighteen_time_room","u_width_at_current_eighteen"]){
  const helper=privatePart(src,name);ck(name+" closes with ordinary omega",/\somega\s*$/.test(helper));
 }
 const outer=declaration(I.api["P196.Direct196Nongrowth.ActualElevenFifthIncomingClock0111"].text,"theorem numeric_outer_eighteen_predecessor");
 eq("Outer18 API retains both numeric canonical rows",JSON.stringify(outer.args),JSON.stringify(["n","b","f","X","U","hb","hf","hU","houter"]));
 eq("Outer18 API equality and carry selectors match the adapter",norm(outer.result),norm("6 ≤ X ∧ U = X ∧ columnSum b X 0 = 9 ∧ carry (columnSum b X) X = 0 ∧ carry (columnSum b X) (X-1) = 0"));
 has("Width selector of outer18 adapter uses symmetric U=X","have hQ1817 : Q18 = Q17 := h18At.2.1.symm");
 has("Carry selector of outer18 adapter is exact","have h18Zero : carry (columnSum q18 Q18) Q18 = 0 := h18At.2.2.2.1");
 const previous=declaration(src,"private theorem canonical_previous_six");
 eq("Canonical predecessor helper has six supplied arguments",JSON.stringify(previous.args),JSON.stringify(["jtime","d","L","ht","hd","hL"]));
 ck("Predecessor helper retains all forward columns and complete inverse membership",norm(previous.result).includes(norm("(∀ i, i < L → nextColumns (columnSum e E) E i = columnSum d L i) ∧ wordPrefix (columnSum e E) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6)")));
 ck("Both F5 alternatives remain in extended SAME row record",norm(cs.tail).includes("columnSumfU5=6")&&norm(cs.tail).includes("columnSumfU5=15"));
 ck("Local growing guard remains M1=2",norm(cs.tail).includes("(columnSummN1=2→"));
 ck("Free M-back6 has no new equality in the added q18 suffix",!suffix.includes("backCarry"));
 const unadmitted={native_compile:0,same_object_replay:0,full_type_axiom_audit_execution:0,host:0,provider_original:0,admission:false};
 findings.push(
  {statement:"The full24 public inputs are unchanged; current r6, D5=14, third-history, and M1=2 guards remain conclusion-side.",status:"SOURCE_TYPE_REVIEWED"},
  {statement:"The whole clock R1 result is the first conjunct. The second conjunct preserves every earlier witness and wraps the original q17 record before adding q18.",status:"SOURCE_TYPE_REVIEWED"},
  {statement:"The literal imported audit is reconstructed from the prior expanded parent and the exact new q18 record, including the full22 quadruple literal.",status:"SOURCE_TYPE_REVIEWED"},
  {statement:"q18 is constructed at t-18 as the canonical predecessor of the same q17. It is not an independently chosen prefix witness.",status:"SOURCE_API_REVIEWED"},
  {statement:"Existing width17 plus the actual numeric196 upper-width inequality supplies t≥27 internally, hence t-18≥4 for the new rank exclusion.",status:"SOURCE_MATHEMATICS_REVIEWED"},
  {statement:"The new generic full8 interface is pinned. Its 88-node certificate, 54 incoming candidates, 32 cuts, and 22 center rows are reviewed separately by verification_route.",status:"SEPARATE_INDEPENDENT_REVIEW_ASSIGNED"},
  {statement:"For the no-growth fork, L=18 forces U0=Q16=Q17=Q18=11. Each of the four actual center coefficients at5 is even.",status:"SOURCE_MATHEMATICS_REVIEWED"},
  {statement:"For the growth-growth fork, L=18 forces U0=11, Q16=10, Q17=Q18=9. The actual q18 center coefficient at4 is even.",status:"SOURCE_MATHEMATICS_REVIEWED"},
  {statement:"The outer18 predecessor API uses supplied actual q18/q17, and its width and nongrowth projections match the exact source type.",status:"SOURCE_API_REVIEWED"},
  {statement:"Both F5 alternatives remain available and no new M-back6 equality is introduced.",status:"SOURCE_TYPE_REVIEWED"},
  {statement:"This leaf excludes L=18 only under the retained growing guard. The nongrowing branch and global current-six width19 still require complementary results.",status:"SCOPE_REVIEWED"},
  {statement:"No prior R1 1714-check or six-prefix 1766-check certificate is rerun. Their immutable source bindings are reused.",status:"REUSE_NOT_NEW_ADMISSION"},
  {statement:"The report is a source/API/type review. Native compile, same-object replay, and literal full-type/axiom execution remain pending.",status:"NOT_LEAN_VERIFICATION"}
 );
 return {schema:"p196-growing-l18-actual-bridge-independent-report-v1",status:"PASS_SOURCE_API_TYPE_NATIVE_PENDING",checks_passed:checks.length,findings_count:findings.length,checks,findings,inputs:H.textPin(JSON.stringify(I,null,2)+"\n"),source_pins:I.pins,reused_reviews:I.reused_reviews,full_endpoint:{name:I.expected.actual_endpoint,argument_count:ds.args.length,argument_names:ds.args,complete_binders:ds.groups,complete_result:ds.result,complete_expanded_audit_result:da.result},qualification:unadmitted};
}
return run(INPUT);
