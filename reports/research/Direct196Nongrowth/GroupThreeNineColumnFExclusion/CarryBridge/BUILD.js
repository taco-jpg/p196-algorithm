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




return function build(I) {
  const checks=[];
  function ok(name,v){if(!v)throw Error(name);checks.push({name,passed:true});}
  U.exactPin(I.foundation,I.foundation_pin,"Foundation");
  U.exactPin(I.donor,I.donor_pin,"Primitive donor");
  const source="import P196.Foundations.LychrelDigitSums\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+I.module+"\n\n"+
    I.helper_names.map(n=>U.decl(I.donor,n)).join("\n")+"\n"+I.public_statement+I.public_proof+"\n#print axioms "+I.public_name+"\nend "+I.module+"\n";
  const audit="import "+I.module+"\n\nset_option autoImplicit false\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+I.public_statement.replace("theorem "+I.public_name,"example")+" := by\n  exact "+I.module+"."+I.public_name+" f L hf hRoom hOuter hSix hLow hBack\n\n#print axioms "+I.module+"."+I.public_name+"\n";
  const sig=U.signature(source,I.public_name),asig=U.signature(audit,"","example");
  ok("Actual accepted Foundation module",source.startsWith("import P196.Foundations.LychrelDigitSums\n"));
  ok("Exact Foundation body",I.foundation_pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  ok("Original eight caller arguments",JSON.stringify(sig.names)===JSON.stringify(["f","L","hf","hRoom","hOuter","hSix","hLow","hBack"]));
  ok("Full8 literal audit",sig.source_type===asig.source_type);
  ok("Full imported argument application",audit.includes(" f L hf hRoom hOuter hSix hLow hBack\n"));
  ok("Source delimiters",U.balanced(source));ok("Audit delimiters",U.balanced(audit));
  ok("No placeholders",!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(source));
  ok("No actual196 or future premise",!/\borbit\b|\bPalindrome\b|FullProfiledRun/.test(sig.source_type));
  for(const n of I.helper_names)ok("Literal helper "+n,U.decl(source,n)===U.decl(I.donor,n));
  for(const name of ["column_equation","output_bounded","back_column_equation","admissible_next"])ok("Held Foundation public API "+name,I.foundation.includes("theorem "+name+" "));
  const obligations=[
    ["Growing outer clock from actual outer18","back_high f L 0 hf"],
    ["Actual next width","exact if_neg (by omega)"],
    ["Actual next row admissibility","NormalizationBridge.admissible_next f L hf"],
    ["Only binary reflected assumption","have hOne : backCarry a (L + 1) 7 = 1"],
    ["Finite invariant retains previous F coefficient","f (6 + n) = 9 ∧ carry f (7 + n) = 0"],
    ["Finite invariant retains both actual reflected carries","backCarry f L (7 + n) = 1 ∧"],
    ["Terminal finite range","have hWalk : ∀ n, 7 + n ≤ L →"],
    ["Induction step strictly inside original width","have hi : 7 + n < L := by omega"],
    ["Explicit previous index normalization","have hPrevious : 7 + n - 1 = 6 + n := by omega"],
    ["Explicit next index normalization","have hNext : 7 + n + 1 = 7 + (n + 1) := by omega"],
    ["Actual growing balance","growing_balance f L (7 + n) hf"],
    ["Actual forward column equation","column_equation f (7 + n)"],
    ["Actual output bounded by nine","output_bounded f (7 + n)"],
    ["Derived next-row digit equals actual output","have hAValue : a (7 + n) = output f (7 + n)"],
    ["Reflected next-row equation","back_column_equation a (L + 1) (7 + n)"],
    ["Actual input bound18","have hBound := hf.2.2.1 (7 + n) hi"],
    ["Derived F nine rather than hypothesized tail","have hFNine : f (7 + n) = 9 := by omega"],
    ["Derived next low zero","have hLowNext : carry f (7 + n + 1) = 0 := by omega"],
    ["Derived next reflected state","have hBackNext : backCarry f L (7 + n + 1) = 1 := by omega"],
    ["Terminal index chosen from exact width","have hFinal := (hWalk (L - 7) (by omega)).1"],
    ["Terminal reflection normalization","have hFinalIndex : 6 + (L - 7) = L - 1 := by omega"],
    ["Actual admissible reflection","have hSym := hf.2.2.2.1 0 (by omega)"],
    ["Typed numeral contradiction","(hOuter.symm.trans (hSym.trans hFinal))"]
  ];
  for(const [n,t] of obligations)ok(n,source.includes(t));
  const findings=[
    "The theorem is uniform over arbitrary admissible finite words of width at least7.",
    "Actual F0=18 establishes growth and the terminal outer contradiction.",
    "F6=9, lowF7=0 and backF6=1 are retained separately; no longer nine prefix is assumed.",
    "Assumed A-back7=1 would propagate a nine ray through the same actual F and nextColumns F.",
    "At each interior step, A_i=outputF_i follows from two exact Foundation column equations.",
    "The next-row reflected equation forces A_i=9 and the next actual reflected carry1.",
    "F_i<=18 then forces F_i=9 and the next forward carry0.",
    "The induction stops at the actual finite width, where admissible symmetry contradicts F0=18.",
    "No census, producer, model search, chosen-width simulation or tail completion is used.",
    "All four private helpers are literal from the reviewed corrected pre-center source.",
    "The result remains source-only and uncompiled; data checks do not claim Lean elaboration."
  ];
  return {source,audit,metadata:{schema:"p196-short-carry-bridge-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,imports:["P196.Foundations.LychrelDigitSums"],source:H.textPin(source),audit:H.textPin(audit),endpoints:[{name:I.public_name,argument_count:sig.names.length,arguments:sig.names,complete_type:sig.source_type}],helper_provenance:I.helper_names.map(n=>({name:n,donor:I.donor_pin,copy:H.textPin(U.decl(I.donor,n))})),scope:I.scope},report:{schema:"p196-short-carry-bridge-author-source-review-v1",status:"PASS_SOURCE_DATA_ONLY",checks:checks.length,findings:findings.length,source:H.textPin(source),audit:H.textPin(audit),details:checks,interpretation:findings,native:false}};
};
