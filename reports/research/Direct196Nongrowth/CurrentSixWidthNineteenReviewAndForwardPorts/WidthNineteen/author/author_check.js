const H=(()=>{const H=(()=>{const H=(()=>{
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
return H;})();

function run(I) {
 const P=new Function(I.helpers+";return {compact,declaration,firstConj};")(),C=P.compact,checks=[];
 const ck=(label,ok)=>{if(!ok)throw Error("AUTHOR FAILURE: "+label);checks.push({label,passed:true});};
 const eq=(label,a,b)=>ck(label,a===b);
 for(const[n,raw,pin]of[["source",I.source,I.source_pin],["audit",I.audit,I.audit_pin]])for(const k of["bytes","sha256","git_blob"])eq(n+" "+k,H.textPin(raw)[k],pin[k]);
 for(const[n,d]of Object.entries(I.dependencies))for(const k of["bytes","sha256","git_blob"]){eq(n+" source "+k,H.textPin(d.source_raw)[k],d.source_pin[k]);eq(n+" audit "+k,H.textPin(d.audit_raw)[k],d.audit_pin[k]);}
 const rebuilt=new Function("P","INPUT",I.builder)(P,I.builder_inputs);
 eq("Whole source reconstructs exactly",rebuilt.source,I.source);eq("Whole audit reconstructs exactly",rebuilt.audit,I.audit);
 const name="actual196_current_six_width_nineteen",module="P196.Direct196Nongrowth.ActualElevenCurrentSixWidthNineteen";
 const main=P.declaration(I.source,"theorem "+name),direct=P.declaration(I.source,"theorem "+name+"_direct");
 const base=P.declaration(I.dependencies.width18.source_raw,"theorem actual196_current_six_width_eighteen");
 const oldDirect=P.declaration(I.dependencies.width18.source_raw,"theorem actual196_current_six_width_eighteen_direct");
 const ex=[...I.audit.matchAll(/^example\b/gm)].map(m=>P.declaration(I.audit.slice(m.index),"example"));
 eq("Public endpoint count",(I.source.match(/^theorem /gm)||[]).length,2);eq("Complete imported audit count",ex.length,2);
 eq("Main full24 argument count",main.args.length,24);eq("Direct full6 argument count",direct.args.length,6);
 eq("Main complete public binders unchanged",C(main.groups.join("")),C(base.groups.join("")));
 eq("Direct complete public binders unchanged",C(direct.groups.join("")),C(oldDirect.groups.join("")));
 const first=P.firstConj(main.result);eq("Whole width18 parent preserved",C(first.first),C(base.result));
 eq("Only original guards in added conclusion",C(first.tail),C("∧ (r = 6 → columnSum d L 5 = 14 → 19 ≤ L)"));
 eq("Direct keeps complete older-third witness",C(direct.result),C(oldDirect.result.replace("18 ≤ L","19 ≤ L")));
 const oldAudit=P.declaration(I.dependencies.width18.audit_raw,"example"),expanded=P.firstConj(ex[0].result);
 eq("Full24 audit binders exact",C(ex[0].groups.join("")),C(main.groups.join("")));
 eq("Full6 audit binders exact",C(ex[1].groups.join("")),C(direct.groups.join("")));
 eq("Whole expanded parent audit preserved",C(expanded.first),C(oldAudit.result));
 eq("Complete expanded added conclusion exact",C(expanded.tail),C(first.tail));
 eq("Complete direct imported result exact",C(ex[1].result),C(direct.result));
 for(const[d,n]of[[main,name],[direct,name+"_direct"]])ck(n+" full audit application",C(I.audit).includes(":="+C(module+"."+n+" "+d.args.join(" "))));
 for(const[k,d]of Object.entries(I.dependencies))eq(k+" complete supplier public24 binder types",C(P.declaration(d.source_raw,"theorem "+d.name).groups.join("")),C(base.groups.join("")));
 const code=I.source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("No proof escape or new axiom",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b|run_tac|ofReduceBool/.test(code));
 const proof=C(I.builder_inputs.actual_proof);
 for(const[label,text]of[
 ["Retained original width18 result","refine ⟨hCurrent, ?_⟩"],
 ["Existing width18 lower bound","have hAtLeast18 : 18 ≤ L := hCurrent.2 hr6 hD5"],
 ["Only residual L18 case","have hL18 : L = 18 := by omega"],
 ["Original M1 branch split","rcases hSRecord.2.2 with hG | hNG"],
 ["Actual growing M identity","(orbit 196 (t-8)) m mG N NG hm hMG.1"],
 ["Actual forward M identity","(orbit 196 (t-8)) m mF N NF hm hMF.1"],
 ["Correct M1=2 transfer","(hMColumnsG 1 (by omega)).symm.trans hM2"],
 ["Correct M1=11 transfer","(hMColumnsF 1 (by omega)).symm.trans hM11"],
 ["Correct center transfer","have hM6 : columnSum m N 6 = columnSum mF NF 6 := hMColumnsF 6 (by omega)"],
 ["Grouped q17 record","q17G, Q17G, _h17RecordG, q18G, Q18G"],
 ["Same current width in growing contradiction","exact hNot18G hL18"],
 ["Same current width in backward constraint","hCenterBackward hL18"],
 ["Same current width in forward constraint","rcases hCenterForward hL18 with h3 | h12"],
 ["Center3 contradiction","exact hExcluded.1 (hM6.trans h3)"],
 ["Center12 contradiction","exact hExcluded.2 (hM6.trans h12)"]
 ])ck(label,proof.includes(C(text)));

 const tail=k=>P.firstConj(P.declaration(I.dependencies[k].source_raw,"theorem "+I.dependencies[k].name).result).tail;
 function after(s,marker){const p=s.lastIndexOf(marker);if(p<0)throw Error("marker "+marker);return s.slice(p+marker.length).trim();}
 function parts(s){let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")")depth--;if(depth===0&&s[i]==="∧"){out.push(s.slice(start,i).trim());start=i+1;}}out.push(s.slice(start).trim());return out;}
 function body(s,marker){const t=after(s,marker);let depth=0;for(let i=0;i<t.length;i++){if(t[i]==="(")depth++;if(t[i]===")"){if(depth===0)return t.slice(0,i).trim();depth--;}}return t;}
 const m=parts(P.firstConj(after(tail("backward"),"∃ (m : Nat → Nat) (N : Nat),")).first);
 eq("M.1 exact canonical time",C(m[0]),C("Canonical (orbit 196 (t-8)) m N"));
 eq("M.2.2.2.1 exact width premise",C(m[3]),C("13 ≤ N"));
 const s=parts(P.firstConj(after(tail("backward"),"∃ (s : Nat → Nat) (P : Nat),")).first);
 eq("S record projection arity",s.length,3);
 ck("S.2.2 is the retained complete M1 fork",C(s[2]).startsWith("((columnSummN1=2∧")&&C(s[2]).includes("∨(columnSummN1=11∧"));
 const q18=parts(body(tail("growing"),"∃ (q18 : Nat → Nat) (Q18 : Nat),"));
 eq("Growing q18 tuple has seven conjuncts",q18.length,7);eq("Last q18 conjunct excludes exact L18",C(q18[6]),"L≠18");
 for(const[k,last]of[["backward","(L = 18 → columnSum m N 6 ≠ 3 ∧ columnSum m N 6 ≠ 12)"],["forward","(L = 18 → columnSum m N 6 = 3 ∨ columnSum m N 6 = 12)"]]){
  const x=parts(body(tail(k),"∃ (x : Nat → Nat) (T : Nat),"));
  eq(k+" X tuple has thirteen conjuncts",x.length,13);eq(k+" exact last center condition",C(x[12]),C(last));
 }
 ck("Both comparison indices are below retained N lower bound",1<13&&6<13);
 ck("Both F5 alternatives retained",C(first.first).includes("columnSumfU5=6")&&C(first.first).includes("columnSumfU5=15"));
 ck("Added conclusion leaves M-back6 free",!first.tail.includes("backCarry"));
 const findings=[
 "The proposed bound is19≤L for the specified current-six actual196 pattern; P196 remains undecided.",
 "The whole width18 result and every one of the24 public inputs remain unchanged.",
 "The direct6 endpoint preserves its actual older-third witness and L=C+3.",
 "The case split uses the retained SAME S-record M1 fork.",
 "Each separately chosen ancestor is aligned by canonical column agreement at actual time t-8 before any value is transferred.",
 "The retained N≥13 premise covers indices1 and6.",
 "The growing tuple preserves the grouped q17 record and reads L≠18 from q18's seventh conjunct.",
 "Both nongrowing X records have13 conjuncts, exposing complementary center claims under the same L18 condition.",
 "Both F5 alternatives remain and no new M-back6 equality is imposed.",
 "The composition performs no new inverse graph search or scalar orbit census.",
 "Forward namespace repairs change neither public interfaces nor the imported actual audit.",
 "Source and complete audit reconstruction are exact; native compile, same-object replay and full imported type/axiom execution are pending."
 ];
 return {schema:"p196-width19-composition-author-review-v1",status:"PASS_SOURCE_API_TYPE_NATIVE_PENDING",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:I.source_pin,audit:I.audit_pin,inputs:H.textPin(JSON.stringify(I,null,2)+"\n"),full_endpoints:[{name,args:main.args,binders:main.groups,result:main.result,audit_result:ex[0].result},{name:name+"_direct",args:direct.args,binders:direct.groups,result:direct.result,audit_result:ex[1].result}],dependencies:Object.fromEntries(Object.entries(I.dependencies).map(([k,v])=>[k,{source:v.source_pin,audit:v.audit_pin,reused_review:v.review}])),native:0,host:0,provider_original:0,admission:false};
}
return run(INPUT);
