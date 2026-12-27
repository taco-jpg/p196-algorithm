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




const checks=[];function ck(name,c,evidence){if(!c)throw new Error(name);checks.push({name,status:"PASS",evidence});}
for(const[k,d]of Object.entries(X.dependencies))ck("exact dependency "+k,JSON.stringify(H.textPin(d.raw))===JSON.stringify(d.pin),d.pin);
for(const h of X.fragments.helpers){ck("literal helper "+h.name,U.decl(X.dependencies.parent.raw,h.name)===h.raw,h.pin);ck("helper pin "+h.name,JSON.stringify(H.textPin(h.raw))===JSON.stringify(h.pin),h.pin);}
const lines=[];
for(const [r,w,adm]of X.schedule.rows){
 for(const i of X.schedule.bit_columns){
  lines.push("    have hLowBit_"+r+"_"+i+" : carry "+r+" "+i+"≤1 := low_bit "+r+" "+w+" "+i+" "+adm+" (by omega)");
  lines.push("    have hBackBit_"+r+"_"+i+" : backCarry "+r+" "+w+" "+i+"≤1 := back_bit "+r+" "+w+" "+i+" "+adm);
 }
 for(const i of X.schedule.bound_columns){
  lines.push("    have hLowBounds_"+r+"_"+i+" : 10*carry "+r+" "+(i+1)+"≤"+r+" "+i+"+carry "+r+" "+i+" ∧");
  lines.push("        "+r+" "+i+"+carry "+r+" "+i+"≤10*carry "+r+" "+(i+1)+"+9 := low_bounds "+r+" "+i);
  lines.push("    have hBackBounds_"+r+"_"+i+" : 10*backCarry "+r+" "+w+" "+i+"≤"+r+" "+i+"+backCarry "+r+" "+w+" "+(i+1)+" ∧");
  lines.push("        "+r+" "+i+"+backCarry "+r+" "+w+" "+(i+1)+"≤10*backCarry "+r+" "+w+" "+i+"+9 := back_bounds "+r+" "+w+" "+i+" "+adm+" (by omega)");
  lines.push("    have hColumn_"+r+"_"+i+" : output "+r+" "+i+"+10*carry "+r+" "+(i+1)+"="+r+" "+i+"+carry "+r+" "+i+" := column_equation "+r+" "+i);
 }
}
lines.push("    have hQL7Bit : carry q 7≤1 := low_bit q N 7 hAdmQ (by omega)");
lines.push("    have hQL7Bounds : 10*carry q 8≤q 7+carry q 7 ∧ q 7+carry q 7≤10*carry q 8+9 := low_bounds q 7");
lines.push("    have hQB7Bounds : 10*backCarry q N 7≤q 7+backCarry q N 8 ∧ q 7+backCarry q N 8≤10*backCarry q N 7+9 := back_bounds q N 7 hAdmQ (by omega)");
lines.push("    have hSL8Bit : carry s 8≤1 := low_bit s (N+1) 8 hAdmS (by omega)");
lines.push("    have hSL8Bounds : 10*carry s 9≤s 8+carry s 8 ∧ s 8+carry s 8≤10*carry s 9+9 := low_bounds s 8");
lines.push("    have hSL9Bounds : 10*carry s 10≤s 9+carry s 9 ∧ s 9+carry s 9≤10*carry s 10+9 := low_bounds s 9");
lines.push("    have hSB11Bit : backCarry s (N+1) 11≤1 := back_bit s (N+1) 11 hAdmS");
for(const [r,w,adm,clock,out,cols]of X.schedule.growth)for(const i of cols){
 const n="hGrowth_"+r+"_"+i;
 lines.push("    have "+n+" := growth_identity "+r+" "+w+" "+i+" "+adm+" "+clock+" (by decide) (by omega)");
 lines.push("    change "+out+" "+i+"+10*backCarry "+r+" "+w+" "+(i-1)+"=output "+r+" "+i+"+"+r+" "+(i-1)+"+backCarry "+r+" "+w+" "+i+" at "+n);
}
for(const [r,w,adm,clock,out,cols]of X.schedule.nongrowth)for(const i of cols){
 const n="hNG_"+r+"_"+i;
 lines.push("    have "+n+" := ng_relation "+r+" "+w+" "+i+" "+adm+" (by omega) "+clock);
 lines.push("    change "+out+" "+i+"+10*(carry "+r+" "+(i+1)+"+backCarry "+r+" "+w+" "+i+")=2*"+r+" "+i+"+carry "+r+" "+i+"+backCarry "+r+" "+w+" "+(i+1)+" at "+n);
}
const block=lines.join("\n")+"\n";
const source="import P196.Foundations.LychrelDigitSums\nimport "+X.dependencies.old.module+"\n\n"+
"/-! SOURCE_ONLY_UNCOMPILED. Both retained F10=0/18 alternatives share one forward frame. SAME S8/S9/S10 guards leave four correlated inner ports; no finite-word realization or actual196 exclusion is asserted. -/\n"+
"set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"+
"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+X.module+"\n\n"+
X.fragments.helpers.map(h=>h.raw).join("\n\n")+"\n\n"+X.fragments.header+" := by\n"+X.fragments.pre+block+X.fragments.proof+
"\n#print axioms "+X.endpoint+"\nend "+X.module+"\n";
const s=U.signature(source,X.endpoint),old=U.signature(X.dependencies.old.raw,X.dependencies.old.endpoint);
ck("same seven caller names",JSON.stringify(s.names)===JSON.stringify(old.names),s.names);
ck("same entire caller block",s.binderText.trim()===old.binderText.trim(),H.textPin(s.binderText));
ck("whole previous result literal",s.returnType.startsWith("("+old.returnType+") ∧"),H.textPin(old.returnType));
ck("old full7 application",source.includes("f L hf hL hp hF8 hF9\n"),old.names);
ck("same width11",s.binderText.includes("(hL : 11≤L)"),"All F9/F10 source equations are interior; no numeric width selected.");
ck("only conclusion-side F10 choice",!s.binderText.includes("hF10")&&s.returnType.includes("(f 10=0 ∨ f 10=18) →"),X.scope.tenth_choice);
ck("same three guard indices",[8,9,10].every(i=>s.returnType.includes("DoubleLowGuard (s "+i+")")),X.scope.guards);
ck("typed inherited R12 fact",source.includes("have hR8NotTwelve : r 8≠12 := (hGen.2 hD0 hGuard8).2.2.2.2.1"),"Exact fifth field of retained guard result.");
ck("typed inherited R11 reflected inlet",source.includes("have hREleven : r 8=11 → backCarry r N 9=1"),"Exact second field of retained adjacent guard result.");
ck("literal caller choice both arms",source.includes("hA10Zero")&&source.includes("hA10Eighteen")&&source.includes("rcases hF10 with hz | he"),"No branch discarded.");
ck("all new growth equations normalized",(block.match(/ at hGrowth_/g)||[]).length===9,"F/A/E at9,10; Q at8,9,10.");
ck("all new NG equations normalized",(block.match(/ at hNG_/g)||[]).length===6,"D/U/R at9,10.");
ck("all bound specializations typed",(block.match(/have h(?:LowBounds|BackBounds)_/g)||[]).length===42,"Each printed index is a literal, including the successor.");
ck("complete carry bounds schedule",X.schedule.rows.length===7&&X.schedule.bit_columns.join(",")==="8,9,10,11","All current and next low/reflected ports have explicit bit bounds.");
const facts=[
["hA9","a 9=8"],["hE9","e 9=8"],["hE10","e 10=15"],["hD9","d 9=9"],["hD10","d 10=14"],
["hU8Fifteen","u 8=15"],["hU9Nine","u 9=9"],["hUB10Zero","backCarry u N 10=0"],
["hU10","u 10=8+backCarry d N 11"],["hR8Eleven","r 8=11"],["hR9Nine","r 9=9"],
["hRB10One","backCarry r N 10=1"],["hQ8Four","q 8=4"],["hQ9Zero","q 9=0"],
["hS8Eleven","s 8=11"],["hS9Four","s 9=4"],["hSL10","carry s 10=0"]];
for(const[n,t]of facts)ck("explicit new fact "+n,source.includes("have "+n+" : "+t),t);
for(const p of X.terminal_ports){
 const ul=Math.floor((p.u10+1)/10),rl=Math.floor((p.r10+1)/10),ql=Math.floor(p.q10/10),qb=Math.floor((p.q10+0)/10);
 ck("affine correlated port "+p.s10,
  p.u10===8+p.d_back11&&p.r10+10*ul===2*p.u10+1+p.u_back11&&
  p.q10+10*(rl+1)===2*p.r10+1+p.r_back11&&p.s10===p.q10-10*ql+qb,p);
}
const bad=X.rejected_local_port;
ck("rejected port gives residue3",bad.q10===17&&bad.s10===8&&bad.s10%5===3,bad);
ck("four surviving S10 coefficients",X.terminal_ports.map(p=>p.s10).join(",")==="0,6,7,9","Necessary ports only; no converse claim.");
ck("seven guard requires zero source reflection",source.includes("have hSInnerZero : backCarry s (N+1) 11=0"),"S10=7 and lowS10=0.");
ck("nine guard requires positive source reflection",source.includes("have hSInnerOne : backCarry s (N+1) 11=1"),"S10=9, lowS10=0, actual reflection bounded by1.");
ck("exact reflected guard index",source.includes("have hIndex : N+1-1-10=N+1-11"),"Both sides retain the actual same S width.");
ck("ordinary proof only",!/(sorry|admit|unsafe|native_decide)/.test(source),"No native action.");
ck("no actual24 mutation",!source.includes("ActualElevenOlderThird")&&X.scope.actual24_changes===0,X.scope);
const audit="import "+X.module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+
"example "+s.binderText+" :\n    "+s.returnType+" := by\n  exact @"+X.module+"."+X.endpoint+" "+s.names.join(" ")+"\n\n#print axioms "+X.module+"."+X.endpoint+"\n";
ck("complete seven-argument audit",audit.includes("."+X.endpoint+" f L hf hL hp hF8 hF9\n"),s.names);
ck("whole expanded result audited",audit.includes(s.returnType),H.textPin(audit));
ck("balanced full source/audit",U.balanced(source)&&U.balanced(audit),[H.textPin(source),H.textPin(audit)]);
const findings=[
"The seven original ordinary callers and full previous result remain exact.",
"Both F10=0 and F10=18 remain conclusion-side alternatives.",
"No arbitrary interior value or M8 phase is assigned.",
"The inherited S8 and S9 guards fix R8=11 and reflected R9=1.",
"The F/A/E growth equations give the same E10=15 and D10=14 in both arms.",
"The actual D/U/R equations force U9=R9=9, Q9=0, S9=4.",
"The next U value is exactly 8+backD11.",
"The reflected U10 zero excludes the combination U10=9/backU11=1.",
"The reflected R10 one forces the repeated R10=9 branch to carry backR11=1.",
"The nonrepeating U10=8 branch has R10=17+backU11 and Q10=15+2*backU11+backR11.",
"The SAME S10 guard removes exactly the local S10=8 combination.",
"The four retained S10 values are0,6,7,9 with complete D/U/R correlations.",
"The S10=7 branch retains source reflected carry0 and next carry sum≤1.",
"The S10=9 branch retains source reflected carry1 and next carry sum≥1.",
"All arithmetic helper copies are literal and all numeric equation indices are explicit.",
"The public audit applies all seven arguments to the complete expanded statement.",
"This is a necessary-frame theorem, not a realization or global exclusion.",
"Existing source reviews are referenced without replay; native/host/census/ref actions are zero."
];
const metadata={schema:"p196-ninth-seven-tenth-frame-endpoints-v1",status:X.status,module:X.module,source_path:"GroupThreeCutEightNinthSevenTenthFrame.lean.txt",audit_path:"ImportedAudit.lean.txt",imports:["P196.Foundations.LychrelDigitSums",X.dependencies.old.module],source:H.textPin(source),audit:H.textPin(audit),endpoints:[{name:X.endpoint,fully_qualified_name:X.module+"."+X.endpoint,argument_count:7,arguments:s.names,complete_type:s.source_type,expanded_audit_type:s.source_type}]};
const provenance={schema:"p196-ninth-seven-tenth-frame-provenance-v1",status:X.status,old:{source:X.dependencies.old.pin,audit:X.dependencies.old.audit_pin,packet:X.dependencies.old.packet,reproduction:X.dependencies.old.reproduction,independent_status:X.dependencies.old.independent_status},parent:{source:X.dependencies.parent.pin,independent_report:X.dependencies.parent.independent_report,independent_reproduction:X.dependencies.parent.independent_reproduction,suite_replayed:false},helpers:X.fragments.helpers.map(h=>({name:h.name,pin:h.pin})),schedule:X.schedule,scope:X.scope,terminal_ports:X.terminal_ports,rejected_local_port:X.rejected_local_port};
const report={schema:"p196-ninth-seven-tenth-frame-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:H.textPin(source),audit:H.textPin(audit),native:0,host:0,census:0,refs:0};
return {source,audit,metadata:U.json(metadata),provenance:U.json(provenance),report:U.json(report)};
