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
for(const[k,d]of Object.entries(X.dependencies)){ck("exact source "+k,JSON.stringify(H.textPin(d.raw))===JSON.stringify(d.pin),d.pin);ck("exact audit "+k,JSON.stringify(H.textPin(d.audit_raw))===JSON.stringify(d.audit_pin),d.audit_pin);}
const source="import "+X.dependencies.parent.module+"\nimport "+X.dependencies.generic.module+"\n\n"+
"/-! SOURCE_ONLY_UNCOMPILED. Same canonical seven callers, complete previous result and SAME S8/S9/S10 guards. Both F10=0/18 alternatives remain. -/\n"+
"set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"+
"open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\nnamespace "+X.module+"\n\n"+
X.fragments.header+" := by\n"+X.fragments.body+"\n#print axioms "+X.endpoint+"\nend "+X.module+"\n";
const s=U.signature(source,X.endpoint),p=U.signature(X.dependencies.parent.raw,X.dependencies.parent.endpoint),g=U.signature(X.dependencies.generic.raw,X.dependencies.generic.endpoint);
ck("same exact full7 caller block",s.binderText.trim()===p.binderText.trim(),s.names);
ck("same seven names",JSON.stringify(s.names)===JSON.stringify(p.names)&&s.names.length===7,s.names);
ck("entire previous result literal",s.returnType.startsWith("("+p.returnType+") ∧"),H.textPin(p.returnType));
ck("complete generic conclusion substitution",U.replaceNames(X.fragments.generic_conclusion,{f:"(columnSum f W)",L:"W"})===X.fragments.conclusion,H.textPin(X.fragments.conclusion));
ck("generic exact conclusion present",g.returnType.includes(X.fragments.generic_conclusion),X.dependencies.generic.pin);
ck("retained no-eight consequence",p.returnType.includes("columnSum f W 9=8 → columnSum f W 10≠9"),"No prior actual consequence dropped.");
ck("retained small-seven consequence",p.returnType.includes("columnSum f W 10≤3 → columnSum f W 10=0"),"No prior actual consequence dropped.");
ck("no added actual premise",!s.binderText.includes("hF10")&&!s.binderText.includes("hGuard"),X.scope);
ck("exact parent application",source.includes("t W f ht hf hRoom hPrefix\n"),p.names);
ck("exact generic application",source.includes("(columnSum f W) W hAdm hWidthEleven hPrefix hF8 hF9"),g.names);
ck("parent width projection",source.includes("hParent.1.1.2 hPal"),"Parent143.1=actual141; its .1=actual124; .2 is width.");
ck("parent actual guard projection",source.includes("hParent.1.1.1 hPal"),"The original same canonical lower frame supplies all future guards.");
ck("width11 from same symmetry",source.includes("hAdm.2.2.2.1 0")&&source.includes("have hIndex : W-1-0=9"),"F0=18 and F9=7 exclude width10; width10 was already derived.");
ck("no arithmetic source width copied as new premise",s.binderText.includes("(hRoom : 9≤W)"),"Original hRoom remains9.");
ck("same three actual guard calls",[8,9,10].every(i=>source.includes("hGuards "+i+" (by dsimp only [N]; omega)")),X.scope.same_guards);
ck("same exact generic branch projection",source.includes("exact hNew.2 hD0 hGuard8 hGuard9 hGuard10 hF10"),"All generic conclusion-side prerequisites discharged internally except the explicitly retained F10 choice.");
ck("both F10 choices retained",s.returnType.includes("(columnSum f W 10=0 ∨ columnSum f W 10=18) →"),X.scope.remaining_cases);
ck("ordinary proof only",!/(sorry|admit|unsafe|native_decide)/.test(source),"Uncompiled, no native.");
const audit="import "+X.module+"\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n\n"+
"example "+s.binderText+" :\n    "+s.returnType+" := by\n  exact @"+X.module+"."+X.endpoint+" "+s.names.join(" ")+"\n\n#print axioms "+X.module+"."+X.endpoint+"\n";
ck("all seven audit arguments applied",audit.includes("."+X.endpoint+" t W f ht hf hRoom hPrefix\n"),s.names);
ck("whole actual type audited",audit.includes(s.returnType),H.textPin(audit));
ck("balanced source/audit",U.balanced(source)&&U.balanced(audit),[H.textPin(source),H.textPin(audit)]);
const findings=["The original seven canonical inputs remain exact.","The complete previous actual source result is retained as first conjunct.","All new F8/F9/F10 conditions remain under the same future Palindrome implication.","Both F10=0 and18 remain possible necessary alternatives.","No M8 phase or unknown interior tail is assigned.","Width11 is derived from the retained width10 and actual canonical symmetry.","The original same S supplies every guard at8,9,10.","The generic seven-argument theorem receives the same columnSum function and width.","The new four-way frame is substituted literally from the generic conclusion.","No actual24 source is changed; Direct retains that sole integration chain.","Source/API checks are author-only and no native or occurrence claim is made.","Parent source and imported mathematical proofs are reused without producer replay."];
const metadata={schema:"p196-actual-ninth-seven-tenth-frame-endpoints-v1",status:X.status,module:X.module,source_path:"GroupThreeCutEightActualNinthSevenTenthFrame.lean.txt",audit_path:"ImportedAudit.lean.txt",imports:[X.dependencies.parent.module,X.dependencies.generic.module],source:H.textPin(source),audit:H.textPin(audit),endpoints:[{name:X.endpoint,fully_qualified_name:X.module+"."+X.endpoint,argument_count:7,arguments:s.names,complete_type:s.source_type,expanded_audit_type:s.source_type}]};
const provenance={schema:"p196-actual-ninth-seven-tenth-frame-provenance-v1",parent:{source:X.dependencies.parent.pin,audit:X.dependencies.parent.audit_pin,packet:X.dependencies.parent.packet,current_generic_binding:X.dependencies.parent.current_generic_binding,independent_status:X.dependencies.parent.independent_status},generic:{source:X.dependencies.generic.pin,audit:X.dependencies.generic.audit_pin,packet:X.dependencies.generic.packet,reproduction:X.dependencies.generic.reproduction,independent_status:X.dependencies.generic.independent_status},whole_parent_inverse:p.returnType,scope:X.scope};
const report={schema:"p196-actual-ninth-seven-tenth-frame-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:H.textPin(source),audit:H.textPin(audit),native:0,host:0,census:0,refs:0,actual24_source_changes:0};
return{source,audit,metadata:U.json(metadata),provenance:U.json(provenance),report:U.json(report)};
