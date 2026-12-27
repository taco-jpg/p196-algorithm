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


const checks=[],findings=[];
function check(name,condition,details=null){if(!condition)throw Error(name);checks.push({name,pass:true,...(details===null?{}:{details})});}
const source=input.source,audit=input.audit,foundation=input.foundation;
for(const [key,raw] of [["source",source],["audit",audit],["foundation",foundation]]){const p=H.textPin(raw);check(key+"_whole_pin",p.git_blob===input.pins[key],p);}
const pub=declaration(source,"theorem physical_zero_one_zero_one_forward_cases");
const aud=declaration(audit,"example");
check("complete_30_arguments",pub.args.length===30,pub.args);
check("entire_literal_audit_domain",compact(pub.groups.join(" "))===compact(aud.groups.join(" ")));
check("entire_literal_audit_result",compact(pub.result)===compact(aud.result));
check("one_full_public_endpoint",(source.match(/^theorem /gm)||[]).length===1);
check("one_actual_import",source.match(/^import .+$/gm)?.join("\n")==="import P196.Foundations.LychrelDigitSums");
const clean=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
check("no_admission_holes",!/\b(sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(clean));
check("actual_m_carry_derives_g_bit",source.includes("have hGBit : g ≤ 1")&&source.includes("low_bit m N 6 hm"));
check("no_F_A_E_premises",!pub.groups.some(x=>/\b[fFAaEe]\b/.test(x)));
check("no_M_back6_hypothesis",!pub.groups.some(x=>/backCarry m N 6/.test(x)));
check("both_M9_reflected_modes_retained",compact(pub.result).includes(compact("(backCarry m N 6=0 ∧ k 6=5 ∧ backCarry m N 7=0) ∨ (backCarry m N 6=1 ∧ k 6=6 ∧ backCarry m N 7=1)")));
check("growing_reflection_is_column5",source.includes("nextColumns q L 6 = output q 6 + backOutput q L 5"));
check("growing_balance_uses_M5_back6",compact(source).includes(compact("nextColumns q L 6 + 10*(carry q 7 + backCarry q L 5) = q 6 + carry q 6 + q 5 + backCarry q L 6")));
check("only_required_adjacent_maps",[...pub.groups.filter(x=>/nextColumns/.test(x))].length===4);
for(const lemma of ["column_equation","back_column_equation","output_bounded","carry_bounded","folded_emission_overflow"]){check("pinned_Foundation_"+lemma,foundation.includes("theorem "+lemma));}
check("actual_admissible_projection",source.includes("hm.2.2.1 6 hRoom")&&source.includes("ha.2.2.2.1"));
check("reflection_indices_in_range",source.includes("(Nat.sub_le _ _)")&&source.includes("have hind : L - 6 = L - 1 - 5 := by omega"));
const bits=[0,1];const bound=(q,incoming,outgoing)=>10*outgoing<=q+incoming&&q+incoming<=10*outgoing+9;
const rows=[];
for(const g of bits)for(let m=0;m<=18;m++)for(const ml of bits)for(const mb of bits)for(const mi of bits){
 if(!bound(m,g,ml)||!bound(m,mi,mb))continue;
 const k=m+6+mb-10*ml;if(k<0||k>18)continue;
 for(const kl of bits)for(const ki of bits){
  if(!bound(k,1,kl)||!bound(k,ki,0))continue;
  const j=2*k+1+ki-10*kl;if(j<0||j>18)continue;
  for(const jl of bits)for(const ji of bits){
   if(!bound(j,0,jl)||!bound(j,ji,1))continue;
   const c=2*j+ji-10*(jl+1);if(c<0||c>18)continue;
   for(const cl of bits)for(const ci of bits){
    if(!bound(c,1,cl)||!bound(c,ci,0))continue;
    const b=2*c+1+ci-10*cl;if(b<0||b>18)continue;
    for(const bi of bits){if(!bound(b,bi,1))continue;rows.push({g,m,k,j,c,b,ml,mb,mi,kl,ki,jl,ji,cl,ci,bi});}
   }
  }
 }
}
function formula(text,row){
 const pairs=[["backCarry m N 6",row.mb],["backCarry m N 7",row.mi],["carry m 7",row.ml],["m 6",row.m],["k 6",row.k]];
 let s=text;for(const [a,b]of pairs)s=s.split(a).join(String(b));s=s.replace(/\bg\b/g,String(row.g));
 const ts=s.match(/\d+|[()=≤∧∨+*]/g)||[];if(ts.join("")!==s.replace(/\s+/g,""))throw Error("Unparsed formula "+s);
 let p=0;
 function atom(){if(ts[p]==="("){p++;const x=or();if(ts[p++]!==")")throw Error("Paren");return x;}const t=ts[p++];if(!/^\d+$/.test(t))throw Error("Atom");return Number(t);}
 function product(){let v=atom();while(ts[p]==="*"){p++;v*=atom();}return v;}
 function sum(){let v=product();while(ts[p]==="+"){p++;v+=product();}return v;}
 function cmp(){const a=sum();if(ts[p]==="="){p++;return a===sum();}if(ts[p]==="≤"){p++;return a<=sum();}return a;}
 function and(){let v=cmp();while(ts[p]==="∧"){p++;const w=cmp();v=Boolean(v)&&Boolean(w);}return v;}
 function or(){let v=and();while(ts[p]==="∨"){p++;const w=and();v=Boolean(v)||Boolean(w);}return v;}
 const result=or();if(p!==ts.length)throw Error("Unconsumed formula");return result===true;
}
check("nonempty_complete_local_enumeration",rows.length>0);
for(let n=0;n<rows.length;n++){const r=rows[n];check("whole_declared_result_state_"+n,formula(pub.result,r));check("whole_audit_result_state_"+n,formula(aud.result,r));check("back5_equals_g_state_"+n,bound(6+9*r.g,r.mb,r.g));}
const byG=bits.map(g=>({g,states:rows.filter(r=>r.g===g).length,m_values:[...new Set(rows.filter(r=>r.g===g).map(r=>r.m))].sort((a,b)=>a-b)}));
check("g0_no_nine",JSON.stringify(byG[0].m_values)===JSON.stringify([0,3,12]),byG[0]);
check("g1_all_four",JSON.stringify(byG[1].m_values)===JSON.stringify([0,3,9,12]),byG[1]);
check("both_M9_modes_have_witnesses",bits.every(bit=>rows.some(r=>r.m===9&&r.mb===bit&&r.mi===bit&&r.k===5+bit)));
const corner=[];
for(let k=0;k<=9;k++)for(const lk of bits)for(const bk of bits){
 if(!bound(k,1,lk))continue;const j=2*k+1+bk-10*lk;if(j<9)continue;
 for(let lj=0;lj<=2;lj++)for(const bj of bits){
  if(!bound(j,0,lj))continue;const c=2*j+bj-10*(lj+1);if(c<0||c>9)continue;
  for(const lc of bits)for(const bc of bits){if(!bound(c,1,lc))continue;const b=2*c+1+bc-10*lc;if(b<9)continue;corner.push({k,j,c,b,lk,lj,lc,bk,bj,bc});}
 }
}
check("all_corner_states_preserve_four_cases",corner.every(r=>[4,5,6,9].includes(r.k)),{states:corner.length,k_values:[...new Set(corner.map(r=>r.k))].sort((a,b)=>a-b)});
check("all_corner_states_have_C_lower4",corner.every(r=>r.c>=4));
let scalarCount=0;
for(let q=0;q<=18;q++)for(const g of bits)for(const inner of bits)for(let lo=0;lo<=2;lo++)for(let back=0;back<=2;back++){
 if(!bound(q,g,lo)||!bound(q,inner,back))continue;
 const out=q+6+back-10*lo;if(![4,5,6,9].includes(out))continue;
 scalarCount++;const r={m:q,k:out,g,ml:lo,mb:back,mi:inner};if(!formula(pub.result,r))throw Error("Scalar helper counterexample "+JSON.stringify(r));
}
check("complete_scalar_window",scalarCount>0,{states:scalarCount});
findings.push(
"The full30 public domain retains five actual admissible rows and four column6 maps. F/A/E assumptions are absent.",
"The actual low M carry and admissibility derive g≤1; g is not a free unrestricted scalar in the proof.",
"The overflow emission uses reflected column5, while its balance retains backM6. This shift is required for the growing M row.",
"BackM5=g follows from M5=6+9g and the binary incoming reflected carry; no backM6 value is assumed.",
"Actual NG K/J/C balances have low6 1/0/1 and reflected6 0/1/0. B reflected6=1 supplies the final lower cut.",
"The scalar corner proof leaves K6 in {4,5,6,9}; K6=5 survives only in the exceptional M6=9, g=1 branch.",
"Both M6=9 reflected modes survive. Removing either mode would strengthen the endpoint without justification.",
"The entire public result and entire imported audit result are evaluated on every reconstructed local state.",
"These finite local states are necessary carry constraints; none asserts a complete admissible word or actual196 realization.",
"Only pinned Foundation APIs and checked linear arithmetic are used in the source. Lean compilation, official replay, and imported axiom audit remain pending."
);
return {schema:"p196-commonF6-full30-root-independent-review-v1",status:"SOURCE_ONLY_UNCOMPILED_INDEPENDENT_REVIEWED",pins:input.pins,endpoint:"P196.Direct196Nongrowth.OlderThirdZeroDepartureNineBlock.physical_zero_one_zero_one_forward_cases",arguments:pub.args,passed:checks.length,findings:findings.length,checks,finding_details:findings,complete_local_states:rows,by_g:byG,complete_corner_states:corner,scalar_states:scalarCount,native:0,admission:false,whole_P196:"UNDECIDED"};
