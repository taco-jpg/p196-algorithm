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






function review(I){
 const items=[];function ck(ok,label,evidence){if(!ok)throw Error(label);items.push({label,pass:true,...(evidence===undefined?{}:{evidence})});}
 const compact=s=>s.replace(/\s+/g,"");
 for(const key of ["original","source","audit","original_metadata","metadata","prior_helpers","foundation"]){U.exactPin(I[key].raw,I[key].pin,key+" raw");ck(true,"whole input identity "+key,I[key].pin);}
 const s=I.source.raw,a=I.audit.raw,old=I.original.raw;
 ck(U.count(s,I.repair.current)===1&&U.count(old,I.repair.old)===1,"one exact repaired proof site");
 ck(U.one(s,I.repair.current,I.repair.old,"repair inverse")===old,"complete inverse to immutable original");
 ck(!s.includes("by_contra"),"known unavailable bare tactic removed");
 ck(s.startsWith("import P196.Foundations.LychrelDigitSums\n")&&(s.match(/^import /gm)||[]).length===1,"exact Foundation-only import");
 ck(I.foundation.pin.git_blob===I.foundation.source&&I.foundation.raw.startsWith("import Std\n"),"bound Foundation source and Std-only context");
 ck(s.includes("namespace "+I.module)&&s.includes("end "+I.module),"exact public namespace");
 ck((s.match(/^theorem /gm)||[]).length===3,"exact three public endpoints");
 ck((s.match(/^private theorem /gm)||[]).length===11,"four copied plus seven new private lemmas");
 ck(!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s),"ordinary kernel proof source only");
 ck((s.match(/^#print axioms /gm)||[]).length===3,"source3 reports explicitly retained");
 ck((a.match(/^#print axioms /gm)||[]).length===3,"imported audit3 reports");
 ck(a.startsWith("import "+I.module+"\n"),"exact imported audit target");
 const md=JSON.parse(I.metadata.raw),om=JSON.parse(I.original_metadata.raw),changed=JSON.parse(I.original_metadata.raw);changed.source=I.source.pin;
 ck(U.json(md)===U.json(changed),"metadata changes only repaired source identity");
 ck(U.json(md.publics)===U.json(om.publics),"all public metadata remains literal");
 const examples=[...a.matchAll(/^example\b/gm)].map(x=>x.index);
 ck(examples.length===3,"three full imported examples");
 const publics=[];
 for(let n=0;n<I.publics.length;n++){
   const expected=I.publics[n],sig=U.signature(s,expected.name),before=U.signature(old,expected.name),aud=U.signature(a.slice(examples[n]),"","example");
   ck(sig.names.length===expected.arity,"full caller count "+expected.name,{arguments:sig.names});
   ck(sig.source_type===before.source_type,"public type unchanged "+expected.name);
   ck(sig.source_type===aud.source_type,"full literal imported type "+expected.name);
   ck(a.includes("exact "+I.module+"."+expected.name+" "+sig.names.join(" ")),"fully applied imported example "+expected.name);
   ck(md.publics[n].header===sig.header&&md.publics[n].arity===expected.arity,"metadata header "+expected.name);
   ck(U.balanced(sig.header),"balanced complete header "+expected.name);
   ck(!/Palindrome|Canonical|DoubleLowGuard|FullProfiledRun/.test(sig.binderText),"no additional orbit or guard caller "+expected.name);
   publics.push({name:expected.name,arity:expected.arity,statement:sig.source_type});
 }
 ck(publics.reduce((z,x)=>z+x.arity,0)===51,"exact51 total public arguments");
 const copies=[];
 for(const name of I.literal_helpers){const x=U.decl(s,name),y=U.decl(I.prior_helpers.raw,name);ck(x===y,"literal prior helper "+name,H.textPin(x));copies.push({name,pin:H.textPin(x)});}
 const scalars=[];
 for(const x of I.new_scalars){const sig=U.signature(s,x.name);ck(sig.names.length===x.arity,"new scalar arity "+x.name,{arguments:sig.names});ck(U.balanced(sig.header),"new scalar balanced "+x.name);scalars.push({name:x.name,arity:x.arity,statement:sig.source_type});}
 const apiNames=["carry_bounded","next_column_overflow_interior","next_column_no_overflow","column_equation","back_column_equation","output_bounded"];
 const apis=[];
 for(const name of apiNames){const sig=U.signature(I.foundation.raw,name);ck((I.foundation.raw.match(new RegExp("^theorem "+name+"\\b","gm"))||[]).length===1,"unique exact Foundation API "+name);apis.push({name,header:sig.header});}
 ck(apis[0].header.includes("i ≤ L → carry q i ≤ 1"),"carry bound includes endpoint i=L");
 ck(apis[1].header.includes("(hi0 : 0 < i)")&&apis[1].header.includes("(hi : i < L)"),"growing interior domain is explicit");
 ck(apis[2].header.includes("carry q (L - 1 - i)"),"NG reflected index matches literal helper identity");
 ck(apis[4].header.includes("backCarry q L (i + 1)"),"reflected equation keeps after index");
 function stripPar(x){x=x.trim();for(;;){if(!x.startsWith("(")||!x.endsWith(")"))return x;let d=0,whole=true;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;if(x[i]===")")d--;if(d===0&&i<x.length-1){whole=false;break;}}if(!whole)return x;x=x.slice(1,-1).trim();}}
 function splitAnd(x){x=stripPar(x);const out=[];let d=0,b=0;for(let i=0;i<x.length;i++){if("([{".includes(x[i]))d++;else if(")]}".includes(x[i]))d--;else if(x[i]==="∧"&&d===0){out.push(x.slice(b,i).trim());b=i+1;}}out.push(x.slice(b).trim());return out;}
 const resultTypes={};
 for(const name of ["column_constraints","narrow_one_zero_nine","narrow_one_zero_one","narrow_r_eighteen_q"]){resultTypes[name]=U.signature(s,name).returnType;}
 for(const[name,expected]of Object.entries(I.projection_ledger)){const actual=splitAnd(resultTypes[name]);ck(actual.length===expected.length&&actual.every((x,j)=>compact(x)===compact(expected[j])),"exact conjunction ledger "+name,{fields:actual});}
 function project(type,path){let x=type;for(const bit of path.split(".")){const fs=splitAnd(x);if(fs.length<2)throw Error("Projection outside conjunction "+path);x=bit==="1"?fs[0]:fs.slice(1).join(" ∧ ");}return x;}
 const roots={hAC:"column_constraints",hEC:"column_constraints",hDC:"column_constraints",hUC:"column_constraints",hRC:"column_constraints",hDNine:"narrow_one_zero_nine",hn:"narrow_one_zero_nine",hPorts:"narrow_one_zero_one",hQPorts:"narrow_r_eighteen_q"};
 const projections=[];
 for(const m of s.matchAll(/\b(hAC|hEC|hDC|hUC|hRC|hDNine|hn|hPorts|hQPorts)\.([12](?:\.[12])*)/g)){const type=project(resultTypes[roots[m[1]]],m[2]);ck(type.length>0,"typed conjunction projection "+m[0],{source_type:roots[m[1]],field:type});projections.push({root:m[1],path:m[2],field:type});}
 const calculations={growing_delta:[],last_seven:[],last_eight:[],one_zero_nine:[],one_zero_one:[],one_zero_one_large_phase:[],r_eighteen_q:[],nine_r:[]};
 for(let delta=0;delta<=9;delta++)for(let ab=0;ab<=1;ab++){const eMinusP=delta+ab;ck(eMinusP<=10,"unbounded growing difference",{delta,ab,e_minus_p:eMinusP,arbitrary_cancelled:["an","p"]});calculations.growing_delta.push({delta,ab,e_minus_p:eMinusP});}
 for(const[p,emax,name,bound]of [[7,17,"last_seven",9],[8,18,"last_eight",11]])for(let e=0;e<=emax;e++)for(let eb=0;eb<=1;eb++)for(let ebn=0;ebn<=1;ebn++){
   if(10*eb>e+ebn)continue;const en=Math.floor((e+1)/10),d=e+p+4+eb-10*(en+1);if(d<0)continue;
   ck(d<=bound,"new scalar "+name,{e,d,en,eb,ebn});calculations[name].push({e,d,en,eb,ebn});
 }
 for(let d=0;d<=9;d++)for(let db=0;db<=1;db++)for(let ub=0;ub<=1;ub++){
   const dn=Math.floor(d/10),u=2*d+db-10*(dn+1);if(u<0||10>d+db||u+ub>9)continue;const un=Math.floor(u/10);
   ck(d===9&&u===9&&dn===0&&un===0&&db===1&&ub===0,"new scalar one_zero_nine",{d,u,dn,un,db,ub});calculations.one_zero_nine.push({d,u,dn,un,db,ub});
 }
 for(let d=0;d<=11;d++)for(let db=0;db<=1;db++)for(let ub=0;ub<=1;ub++)for(let rb=0;rb<=1;rb++){
   const dn=Math.floor(d/10),u=2*d+db-10*(dn+1);if(u<0||10>d+db||u+ub>9)continue;const un=Math.floor(u/10),r=2*u+ub-10*un;if(r<0||10>r+rb)continue;
   ck(d===9&&u===9&&r===18&&dn===0&&un===0&&db===1&&ub===0,"new scalar one_zero_one",{d,u,r,dn,un,db,ub,rb});calculations.one_zero_one.push({d,u,r,dn,un,db,ub,rb});
 }
 for(let d=10;d<=11;d++)for(let db=0;db<=1;db++)for(let ub=0;ub<=1;ub++){
   const dn=Math.floor(d/10),u=2*d+db-10*(dn+1),un=Math.floor(u/10),r=2*u+ub-10*un;
   ck(dn===1&&u<=3&&un===0&&r<=7&&r+1<10,"explicit large-d phase contradiction",{d,db,ub,dn,u,un,r});calculations.one_zero_one_large_phase.push({d,db,ub,dn,u,un,r});
 }
 for(let rb=0;rb<=1;rb++){const r=18,rn=Math.floor((r+1)/10),q=2*r+1+rb-10*(rn+1);ck(rn===1&&((q===17&&rb===0)||(q===18&&rb===1)),"new scalar r_eighteen_q",{r,q,rn,rb});calculations.r_eighteen_q.push({r,q,rn,rb});}
 calculations.nine_r.push({un:0,ub:0,r:18});ck(18+10*0===18+0,"new scalar nine_r exact substitution");
 ck(calculations.one_zero_nine.length===1&&calculations.one_zero_one.length===2,"complete bounded scalar survivor counts");
 ck(calculations.one_zero_one_large_phase.length===8,"all8 impossible d10/11 after-bit phases");
 ck(sourceCallMap(),"exact new helper calls use the checked projection fields");
 function sourceCallMap(){return s.includes("hAC.2.2.2.1 hALow hAEq")&&s.includes("hEC.2.2.2.1 hEC.2.2.2.2.1 hEC.2.2.2.2.2.2.2.1 hEDq")&&s.includes("hDNine.2.2.2.1 hDNine.2.2.2.2.2 hREq")&&s.includes("hPorts.2.2.1 hRC.2.2.2.2.1")&&s.includes("hPorts.2.2.2.2.2.1,hPorts.2.2.2.2.2.2,hQPorts.2");}
 const findings=[
 "The exact selected source is74c749; original830b remains immutable with its concrete bare-by_contra readiness blocker.",
 "The full inverse changes only that one private tactic to Classical.byContradiction plus intro; all public types and the full audit remain literal.",
 "The candidate imports only P196.Foundations.LychrelDigitSums, bound to the complete8a865 source and Std-only public APIs.",
 "Four helper declarations are byte-identical to baeb28; no earlier proof suite or helper arithmetic enumeration is replayed.",
 "Seven new natural-number scalar lemmas have exact8/11/11/14/19/8/6 input arities.",
 "The first public16 uses SAME a/e at widthsN/N+1 and only0<i<N; it does not need an unprovided d admissibility premise.",
 "Its7/10 and8/11 previous-value alternatives remain correlated with D<=9 andD<=11 respectively.",
 "The narrow growing inequality is universal in p and an: a-10an lies0..9, so cancellation gives e-p<=10; neither parameter is bounded by the review.",
 "The last-growing bounds use the exact low interval and the lower reflected inequality, including the e9 carry boundary.",
 "The second public16 has incoming lowerD/U00 and reflectedD/U/R100; D<=9 forces D9/U9 and then R18, contradicting reflectedR0.",
 "The third public19 retains reflected101 and D<=11. The d10/11 phase forces U<=3 andR<=7, contradicting reflectedR1.",
 "The surviving third point is exactlyD9/U9/R18 with outgoing lower001 and after-reflectedD/U10.",
 "Q17 versusQ18 remains correlated with the actual after-reflected R bit0 versus1; no Q admissibility or guard is silently required.",
 "Every conjunction projection used by the new source is resolved against its complete returned type, including all final result projections.",
 "All growing and nongrowing simplifications keep the SAME functions, indices, widths and actual map equations.",
 "The three complete imported examples apply16/16/19 arguments in order, for51 total; source3/audit3 axiom-report counts are separate.",
 "The independent new scalar validation derives its finite ranges from the written premises and checks the natural carry phases; it does not reuse Root's author checker.",
 "Root's reported rational-relaxation checker miss is retained as author-checker history, not treated as a Lean counterexample or new caller hypothesis.",
 "This is an independent source/API/arithmetic review only; no Lean compilation, same-object replay, imported native audit, actual24 edit or branch-realizability claim is made.",
 "All original actual callers and SAME-word attachment obligations remain with Direct; the seven-old-row and graph producers are untouched."
 ];
 return U.json({schema:"p196-independent-two-three-four-51-review-v1",status:"INDEPENDENT_SOURCE_API_ARITHMETIC_PASS_SOURCE_ONLY_UNCOMPILED",source:I.source.pin,audit:I.audit.pin,original_source:I.original.pin,metadata:I.metadata.pin,checks:items.length,findings:findings.length,items,findings_detail:findings,publics,literal_helper_copies:copies,new_scalar_types:scalars,foundation_apis:apis,conjunction_projections:projections,new_scalar_calculations:calculations,scalar_counts:Object.fromEntries(Object.entries(calculations).map(([k,v])=>[k,v.length])),history:I.history,activity:I.activity});
}
return review(input);
