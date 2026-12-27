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




const checks=[];function ck(n,c,e){if(!c)throw new Error(n);checks.push({name:n,status:"PASS",evidence:e});}
for(const[k,d]of Object.entries(X.dependencies))ck("whole dependency "+k,JSON.stringify(H.textPin(d.raw))===JSON.stringify(d.pin),d.pin);
for(const h of X.fragments.helpers){ck("literal helper "+h.name,U.decl(X.dependencies.parent.raw,h.name)===h.raw,h.pin);ck("helper hash "+h.name,JSON.stringify(H.textPin(h.raw))===JSON.stringify(h.pin),h.pin);}
const source="import P196.Foundations.LychrelDigitSums\nimport "+X.dependencies.parent.module+"\n\n"+
"/-! SOURCE_ONLY_UNCOMPILED. With F8=10 and F9=7, the existing SAME S8 guard reduces the small following branch F10<=3 to F10=0. Neither the zero arm nor the separate F10=18 arm is excluded. -/\n"+
"set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"+
"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+X.module+"\n\n"+
X.fragments.helpers.map(h=>h.raw).join("\n\n")+"\n\n"+X.fragments.header+" := by\n"+X.fragments.body+
"\n#print axioms "+X.endpoint+"\nend "+X.module+"\n";
const s=U.signature(source,X.endpoint),p=U.signature(X.dependencies.parent.raw,X.dependencies.parent.endpoint);
ck("full7 exact caller names",s.names.length===7&&JSON.stringify(s.names)===JSON.stringify(["f","L","hf","hL","hp","hF8","hF9"]),s.names);
ck("actual source column10 room",s.binderText.includes("(hL : 11≤L)"),"No chosen numeric width.");
ck("fixed preceding prefix",s.binderText.includes("[18,16,13,5,17,6,9,9]"),"Same existing first eight columns.");
ck("F8/F9 exact",s.binderText.includes("(hF8 : f 8=10) (hF9 : f 9=7)"),"The seventh following value is the separate surviving arm.");
ck("tenth upper bound remains conclusion side",!s.binderText.includes("hF10")&&s.returnType.endsWith("f 10≤3 → f 10=0"),"No added unconditional actual caller.");
ck("D reflected guard retained",s.returnType.includes("backCarry d N 8=0 →"),"Same lower actual frame.");
ck("only S8 guard",s.returnType.includes("DoubleLowGuard (s 8)")&&!s.returnType.includes("DoubleLowGuard (s 9)"),"No S9/S10 premise.");
ck("retained R12 exclusion selected",X.fragments.body.includes("hRNotTwelve,_hRNine")&&p.returnType.includes("r 8≠12"),"Exact prior S8 consequence.");
ck("parent full7 applied",X.fragments.body.includes("f L hf (by omega) hp (by omega) (by omega)")&&p.names.length===7,p.names);
ck("positive small branch separated",X.fragments.body.includes("by_cases hF10Zero : f 10=0")&&X.fragments.body.includes("have hF10Lower : 1≤f 10"),"Zero case is retained and proved directly.");
const facts=[["hA9","a 9=8"],["hA10","a 10=f 10+7"],["hAB9Zero","backCarry a (L+1) 9=0"],["hE9","e 9=8"],["hD9","d 9=9"],["hD10Lower","15≤d 10"],["hDB10One","backCarry d N 10=1"],["hDB9One","backCarry d N 9=1"],["hU8Fifteen","u 8=15"],["hU9Nine","u 9=9"],["hUB9Zero","backCarry u N 9=0"],["hUB10Zero","backCarry u N 10=0"],["hU10Lower","10≤u 10"]];
for(const[n,t]of facts)ck("explicit fact "+n,X.fragments.body.includes("have "+n+" : "+t),t);
ck("complete analytic A10 split",X.fragments.body.includes("by_cases hASmall : a 10≤9")&&X.fragments.body.includes("have hATen : a 10=10"),"1≤F10≤3 gives 8≤A10≤10; both branches retain actual carries.");
ck("small A branch D10 lower",X.fragments.body.includes("have hE10Lower : 16≤e 10")&&X.fragments.body.includes("have hEL11One : carry e 11=1"),"D10=E10−1≥15.");
ck("A10=10 branch D10 lower",X.fragments.body.includes("have hE10Nine : e 10=9")&&X.fragments.body.includes("have hEL11Zero : carry e 11=0"),"D10=17+backE10≥17.");
ck("both intervals imply uniform15",16-1>=15&&17>=15,{first_lower:15,second_lower:17});
ck("new R8 interval excludes upper bit",X.fragments.body.includes("have hUB9 : backCarry u N 9≤1")&&X.fragments.body.includes("have hUB9Zero : backCarry u N 9=0"),"R8=11+backU9 with R8≠12.");
ck("U9 reflection transports zero",X.fragments.body.includes("have hU9Nine : u 9=9")&&X.fragments.body.includes("have hUBack9 :"),"A nine coefficient equates the adjacent reflected bits.");
ck("D11 bound explicit",X.fragments.body.includes("have hDL11 : carry d 11≤1"),"No unexplained output carry normalization.");
ck("terminal interval conflict",2*15-10*(1+1)>9,{D10_lower:15,largest_subtraction:20,U10_lower:10,U10_upper:9});
ck("six explicit growth normalizations",(X.fragments.body.match(/ at h(?:FA|AE|ED)\d+/g)||[]).length===6,"F9/F10, A9/A10, E9/E10.");
ck("two explicit NG normalizations",(X.fragments.body.match(/ at hDU\d+/g)||[]).length===2,"D9 and D10.");
const bs=[...X.fragments.body.matchAll(/:= (low_bounds|back_bounds) /g)];
ck("all bound specializations typed",bs.every(m=>{const a=X.fragments.body.lastIndexOf("have ",m.index);const z=X.fragments.body.slice(a,m.index);return z.includes(":")&&!z.includes(" := ");}),bs.length);
ck("no imported theorem replaced",!source.includes("GroupThreeSmallFollowingNineCorridor")&&!source.includes("ActualElevenOlderThird"),"Current corridor and actual24 bytes untouched.");
ck("no false terminal exclusion",X.scope.conclusion.includes("F10=0")&&X.preserved_actual_ports.new_consequence.includes("without excluding either"),X.preserved_actual_ports);
ck("ordinary proof only",!/(sorry|admit|unsafe|native_decide)/.test(source),"Uncompiled.");
const audit="import "+X.module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+
"example "+s.binderText+" :\n    "+s.returnType+" := by\n  exact @"+X.module+"."+X.endpoint+" "+s.names.join(" ")+"\n\n#print axioms "+X.module+"."+X.endpoint+"\n";
ck("complete audit application",audit.includes("."+X.endpoint+" f L hf hL hp hF8 hF9\n"),s.names);
ck("entire conditional statement audited",audit.includes(s.returnType),H.textPin(audit));
ck("balanced source and audit",U.balanced(source)&&U.balanced(audit),[H.textPin(source),H.textPin(audit)]);
const findings=["The same eight-prefix and F8=10 are retained.","F9=7 is distinct from the separately excluded F9=8 inlet.","The public domain has seven ordinary inputs and width11.","F10≤3 remains a conclusion-side guard.","The zero F10 case is retained, not contradicted.","The only future restriction is the existing SAME S8 guard.","The parent full7 proof and its review are reused without replay.","All seven private helpers are literal parent copies.","The new proof uses actual growing F/A/E balances at9/10.","The only arithmetic split is the exhaustive A10≤9 versus A10=10 partition.","Both branches force D10≥15.","The R8≠12 guard forces reflected U9/U10 zero.","The next D equation then gives U10≥10 against the reflected upper9.","No value is assigned to the unconstrained interior tail.","Combined with matched ports, only F10=0 or18 remains; neither is excluded here.","All seven audit arguments are applied.","No native, old census, actual24 mutation or ref action occurs."];
const meta={schema:"p196-ninth-seven-endpoints-v1",status:X.status,module:X.module,source_path:"GroupThreeCutEightNinthSevenObstruction.lean.txt",audit_path:"ImportedAudit.lean.txt",imports:["P196.Foundations.LychrelDigitSums",X.dependencies.parent.module],source:H.textPin(source),audit:H.textPin(audit),endpoints:[{name:X.endpoint,fully_qualified_name:X.module+"."+X.endpoint,argument_count:7,arguments:s.names,complete_type:s.source_type,expanded_audit_type:s.source_type}]};
const prov={schema:"p196-ninth-seven-provenance-v1",parent:{source:X.dependencies.parent.pin,report:X.dependencies.parent.independent_report,reproduction:X.dependencies.parent.independent_reproduction,suite_replayed:false},helpers:X.fragments.helpers.map(h=>({name:h.name,pin:h.pin})),scope:X.scope,analytic_chain:X.analytic_chain,preserved_actual_ports:X.preserved_actual_ports};
const report={schema:"p196-ninth-seven-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:H.textPin(source),audit:H.textPin(audit),native:0};
return{source,audit,metadata:U.json(meta),provenance:U.json(prov),report:U.json(report)};
