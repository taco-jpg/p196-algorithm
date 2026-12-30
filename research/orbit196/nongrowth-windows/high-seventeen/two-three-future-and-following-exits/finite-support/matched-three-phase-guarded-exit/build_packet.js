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






function build(I){
 const checks=[],findings=[],generated=[];
 function check(ok,label){if(!ok)throw Error(label);checks.push({label,pass:true});}
 function note(label,text){findings.push({label,text});}
 U.exactPin(I.helpers.raw,I.helpers.pin,"primitive source");
 U.exactPin(I.matched.raw,I.matched.pin,"existing matched-offset source");
 U.exactPin(I.nines.raw,I.nines.pin,"unchanged224 source");
 const helpers=[
  ...I.matched.helper_names.map(name=>({name,raw:U.decl(I.matched.raw,name),source:I.matched.pin})),
  ...I.helper_names.map(name=>({name,raw:U.decl(I.helpers.raw,name),source:I.helpers.pin})),
  {name:I.nines.helper,raw:U.decl(I.nines.raw,I.nines.helper),source:I.nines.pin}
 ];
 check(new Set(helpers.map(h=>h.name)).size===helpers.length,"ten distinct literal helpers");
 const old=U.decl(I.matched.raw,"physical_matched_growing_offset");
 check(old===I.matched.original,"whole held matched declaration");
 const copied=old.replace(/^theorem /,"private theorem ");
 check(copied.replace(/^private theorem /,"theorem ")===old,"one-keyword exact matched inverse");
 let facts="";
 for(const [q,out,adm,clock,map]of [["k","j","hk","hKNG","hKJ"],["j","c","hj","hJNG","hJC"],["c","b","hc","hCNG","hCB"],["b","f","hb","hBNG","hBF"]]){
  const blocks=[
   ["next-bit","  have hAfterBit_"+q+" : backCarry "+q+" (N+1) (i+1)≤1 := back_bit "+q+" (N+1) (i+1) "+adm+"\n"],
   ["low","  have hRawLow_"+q+" :\n      10*carry "+q+" (i+1)≤"+q+" i+carry "+q+" i ∧\n      "+q+" i+carry "+q+" i≤10*carry "+q+" (i+1)+9 := low_bounds "+q+" i\n"],
   ["back","  have hRawBack_"+q+" :\n      10*backCarry "+q+" (N+1) i≤"+q+" i+backCarry "+q+" (N+1) (i+1) ∧\n      "+q+" i+backCarry "+q+" (N+1) (i+1)≤10*backCarry "+q+" (N+1) i+9 :=\n    back_bounds "+q+" (N+1) i "+adm+" (by omega)\n"],
   ["map","  have hRawMap_"+q+" :\n      "+out+" i+10*(carry "+q+" (i+1)+backCarry "+q+" (N+1) i)=\n        2*"+q+" i+carry "+q+" i+backCarry "+q+" (N+1) (i+1) := by\n    simpa only ["+map+"] using (ng_relation "+q+" (N+1) i "+adm+" (by omega) "+clock+")\n"]
  ];
  for(const [kind,raw]of blocks){facts+=raw;generated.push({q,kind,pin:H.textPin(raw)});check(raw.includes("have "),"explicit actual "+q+" "+kind);}
 }
 const proof=U.one(I.endpoint.proof_template,"  -- CURRENT FACTS\n",facts,"one current-mask fact insertion");
 const source="import "+I.foundation+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nnamespace "+I.module+"\n\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n\n"+
  helpers.map(h=>h.raw).join("\n")+"\n"+copied+"\n"+I.endpoint.header+" := by\n"+proof+"\nend "+I.module+"\n";
 const sig=U.signature(source,I.endpoint.name),full=I.module+"."+I.endpoint.name;
 check(sig.names.length===30,"full30 endpoint");
 check(sig.header===I.endpoint.header+" ","exact complete authored type");
 const example="example "+sig.source_type+" := by\n  exact @"+full+" "+sig.names.join(" ")+"\n";
 const audit="import "+I.module+"\n\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen P196.Direct196Nongrowth\n\n"+example+"\n#print axioms "+full+"\n";
 check(U.signature(example,"","example").source_type===sig.source_type,"whole literal imported statement");
 check(example.includes("exact @"+full+" "+sig.names.join(" ")),"all30 imported arguments applied");
 check((source.match(/^import /gm)||[]).length===1&&source.startsWith("import P196.Foundations.LychrelDigitSums\n"),"Foundation-only exact import");
 check((source.match(/^theorem /gm)||[]).length===1,"one new public declaration only");
 check((source.match(/^#print axioms /gm)||[]).length===0&&(audit.match(/^#print axioms /gm)||[]).length===1,"zero source/one imported report");
 check(!/\b(?:sorry|admit|axiom|native_decide|by_contra)\b/.test(source),"no proof placeholder or native evaluator");
 for(const h of helpers)check(U.decl(source,h.name)===h.raw,"literal helper "+h.name);
 check(U.decl(source,"physical_matched_growing_offset")===copied,"whole copied matched declaration");
 check(proof.includes("physical_matched_growing_offset m N i 3 1")&&proof.includes("physical_matched_growing_offset m N i 3 6"),"reuse old exact offset1/6 specializations");
 check(proof.includes("four_nines_values (k i)")&&proof.includes("hLarge hAfterBit_k"),"unchanged224 scalar reuse only after K>=5");
 for(const k of [2,3,4,9])check(sig.returnType.includes("k i="+k+" ∧"),"explicit retained K"+k+" arm");
 check(sig.returnType.includes("carry k (i+1),carry j (i+1),carry c (i+1),carry b (i+1)]=[0,1,0,0]"),"K4 distinct outgoing lower0100");
 check(sig.binderText.includes("carry k i=1 ∧ carry j i=1 ∧ carry c i=0 ∧ carry b i=0"),"exact incoming lower1100");
 check(sig.binderText.includes("backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=0"),"first incoming reflected bits00");
 check(sig.binderText.includes("backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=1"),"last incoming reflected bits11");
 check(sig.binderText.includes("m (i-1)=3+9*backCarry m N (i-1)"),"actual preceding M phase bit");
 check(sig.binderText.includes("carry m i=backCarry m N (i-1)"),"same matching lowerM bit");
 check(!sig.binderText.includes("k i≥")&&!sig.binderText.includes("2≤k i"),"K lower bound derived from actual M map");
 const backOK=(x,b,bb)=>10*b<=x+bb&&x+bb<=10*b+9;
 const valid=x=>Number.isInteger(x)&&0<=x&&x<=18;
 const rows=[],mRows=[];let attempts=0;
 for(let k=2;k<=9;k++)for(let mask=0;mask<16;mask++){
  attempts++;
  const [bk,bj,bc,bb]=Array.from({length:4},(_,n)=>(mask>>n)&1);
  if(!backOK(k,0,bk))continue;
  const lk=Math.floor((k+1)/10),j=2*k+1+bk-10*lk;
  if(!valid(j)||!backOK(j,0,bj))continue;
  const lj=Math.floor((j+1)/10),c=2*j+1+bj-10*lj;
  if(!valid(c)||!backOK(c,1,bc))continue;
  const lc=Math.floor(c/10),b=2*c+bc-10*(lc+1);
  if(!valid(b)||!backOK(b,1,bb))continue;
  const lb=Math.floor(b/10),f=2*b+bb-10*(lb+1);
  if(!valid(f)||f>9||f===4||f===5)continue;
  const row={values:[k,j,c,b,f],lower_after:[lk,lj,lc,lb],reflected_after:[bk,bj,bc,bb]};
  let ok=false;
  if(k===2)ok=j===6&&c===14&&b===9&&f===9&&U.json(row.lower_after)==="[\n  0,\n  0,\n  1,\n  0\n]\n"&&[bk,bj,bc,bb].every(x=>x===1);
  if(k===3)ok=j===7+bk&&c===15+2*bk+bj&&b===10+4*bk+2*bj+bc&&f===8*bk+4*bj+2*bc+bb&&lk===0&&lj===0&&lc===1&&lb===1&&((bk===0&&(bj===0||bc===1))||(bk===1&&bj===0&&bc===0));
  if(k===4||k===9)ok=j===9&&c===9&&b===9&&f===9&&lk===(k===9?1:0)&&lj===1&&lc===0&&lb===0&&bk===0&&bj===0&&bc===1&&bb===1;
  check(ok,"new actual-mask local row "+k+"/"+mask);
  rows.push(row);
  for(let m=0;m<=18;m++)for(const h of [0,1])for(const mb of [0,1])for(const after of [0,1]){
   if(!backOK(m,mb,after))continue;
   const low=Math.floor((m+h)/10),out=(m+h)%10;
   if(k+10*h!==out+(3+9*h)+mb)continue;
   let phase=false;
   if(k===2)phase=h===1&&m===9&&mb===0&&low===1&&after===0;
   if(k===3)phase=(m===0&&mb===0&&low===0)||(h===1&&m===9&&mb===1&&low===1&&after===1);
   if(k===4)phase=m===1+9*mb&&low===mb;
   if(k===9)phase=m===6+9*mb&&low===mb;
   check(phase,"new original-phase balance "+k+"/"+mask+"/"+m+"/"+h+"/"+mb+"/"+after);
   mRows.push({row:rows.length-1,M_previous:3+9*h,M_current:m,M_low:[h,low],M_back:[h,mb,after]});
  }
 }
 check(attempts===128,"all128 new current-mask coefficient/after-bit candidates");
 check(rows.length===11,"eleven complete four-NG rows after F constraints");
 check(mRows.length===57,"fifty-seven local combined M balances");
 check(U.json([...new Set(rows.map(x=>x.values[0]))])===U.json(I.data.expected_k),"all four K exits remain");
 check(rows.filter(x=>x.values[0]===3).length===8,"all eight correlated K3 rows retained");
 for(const [label,text]of [
 ["inlet","The incoming lower1100/reflected0011 frame is exactly224's outgoing frame after M3/12, with the actual preceding reflectedM bit also used as the incoming lowerM bit."],
 ["lower","The actual growing balance derives K>=2. The previously used M6/15 lower bound>=5 is not imported."],
 ["K2","The K2 arm has J/C/B/F6/14/9/9 and complete outgoing0010/1111; it forces preceding M12 and current M9 with lower1/reflected0, retaining the actual zero after-bit."],
 ["K3","The K3 arm keeps the full affine J/C/B/F expressions in all four actual after-reflected bits. It preserves both M0 and the wrapped M9 phase."],
 ["F-intersection","F<=9 and F!=4,5 impose only the recorded K3 bit restriction. The final B after-bit stays free in all eight K3 rows."],
 ["K4","K4 remains explicit, with J/C/B/F allnine, outgoing lower0100/reflected0011 and actual M1/10 from the old offset1 theorem."],
 ["K9","K9 has allnine values and outgoing1100/0011; old offset6 yields M6/15. No perpetual repetition or next lower bound is asserted."],
 ["reuse","The whole matched-offset14 declaration and its three helpers are copied literally with one private keyword. The exact224 four_nines_values helper is reused only for K>=5."],
 ["boundary","K2 and K3 boundary cases use ordinary natural column/reflected equations and explicit bit partitions; no division classifier is reproved."],
 ["free-ports","The eleven four-NG rows and57 combined M balances preserve every local free after-bit. These are necessary local states, never full-word or orbit realizations."],
 ["room","Only0<i and i<N appears. No next-coordinate strict room or guard range is silently added; actual24 must supply the generic current room and F constraints."],
 ["old-scope","Neither the old54b87 corridor nor RootSmall60's different inlet is reused. Their headers were inspected without producer or source-suite replay."],
 ["audit","The full30 imported example expands every correlated arm and applies all30 arguments. Source0/audit1 reports are explicit."],
 ["status","SOURCE_ONLY_UNCOMPILED author result. Direct owns actual24. No host/native/ref, old graph/census or old proof suite."],
 ["history","A long draft write was aborted before dispatch and produced no artifact or mathematical output; the complete saved code/input precede these new local calculations."]
 ])note(label,text);
 const out={source,audit};
 out.metadata=U.json({schema:"p196-source-endpoints-v1",status:I.status,module:I.module,source:H.textPin(source),audit:H.textPin(audit),endpoints:[{name:I.endpoint.name,fully_qualified_name:full,argument_count:30,arguments:sig.names,statement:sig.source_type,literal_audit:audit}],source_print_axioms:0,imported_audit_print_axioms:1});
 out.data=U.json({schema:"p196-support-227-local-ports-v1",scope:"New exact current-mask projection only; no full-word realization.",attempts,rows,mRows});
 out.provenance=U.json({schema:"p196-support-227-provenance-v1",helpers:helpers.map(h=>({name:h.name,source:h.source,pin:H.textPin(h.raw)})),matched_copy:{source:I.matched.pin,original:H.textPin(old),copy:H.textPin(copied),inverse:"Remove the single added private keyword."},generated,scope:I.scope,history:I.history});
 out.report=U.json({schema:"p196-support-227-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,findings_detail:findings,outputs:Object.fromEntries(Object.entries(out).map(([k,v])=>[k,H.textPin(v)])),activity:{host:0,native:0,refs:0,actual24_edits:0,old_census:0,old_suite:0}});
 return out;
}
return build(input);
