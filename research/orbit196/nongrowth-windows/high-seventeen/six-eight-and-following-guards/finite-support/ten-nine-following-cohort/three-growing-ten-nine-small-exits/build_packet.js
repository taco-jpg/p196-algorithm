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
 U.exactPin(I.parent.raw,I.parent.pin,"unchanged225 source");
 U.exactPin(I.helpers.raw,I.helpers.pin,"unchanged helper source");
 const helpers=I.helper_names.map(name=>({name,raw:U.decl(I.helpers.raw,name)}));
 let proof=I.endpoint.proof_template;
 const norm=index=>index==="i"?null:index==="(i+1)"?"hAfterIndex":index==="(i+2)"?"hThirdIndex":index==="(i-1)"?"hBeforeIndex":(()=>{throw Error("unknown index");})();
 function emitFact(row,kind){
  const {id,q,W,index:x,after:y}=row,adm="h"+q,p="h_"+id+"_"+kind;
  let type,rhs;
  if(kind==="lowbit"){type="carry "+q+" "+x+"≤1";rhs="low_bit "+q+" "+W+" "+x+" "+adm+" (by omega)";}
  if(kind==="backbit"){type="backCarry "+q+" "+W+" "+x+"≤1";rhs="back_bit "+q+" "+W+" "+x+" "+adm;}
  if(kind==="afterbackbit"){type="backCarry "+q+" "+W+" "+y+"≤1";rhs="back_bit "+q+" "+W+" "+y+" "+adm;}
  if(kind==="out"){type="output "+q+" "+x+"≤9";rhs="output_bounded "+q+" "+x;}
  if(kind==="low"){
   type="10*carry "+q+" "+y+"≤"+q+" "+x+"+carry "+q+" "+x+" ∧\n        "+q+" "+x+"+carry "+q+" "+x+"≤10*carry "+q+" "+y+"+9";
   rhs="low_bounds "+q+" "+x;
  }
  if(kind==="back"){
   type="10*backCarry "+q+" "+W+" "+x+"≤"+q+" "+x+"+backCarry "+q+" "+W+" "+y+" ∧\n        "+q+" "+x+"+backCarry "+q+" "+W+" "+y+"≤10*backCarry "+q+" "+W+" "+x+"+9";
   rhs="back_bounds "+q+" "+W+" "+x+" "+adm+" (by omega)";
  }
  if(kind==="column"){
   type="output "+q+" "+x+"+10*carry "+q+" "+y+"="+q+" "+x+"+carry "+q+" "+x;
   rhs="column_equation "+q+" "+x;
  }
  if(!type||!rhs)throw Error("unknown fact kind "+kind);
  const n=norm(x),rewrite=n&&["low","back","column"].includes(kind);
  const raw="    have "+p+" :\n        "+type+" := "+(rewrite?"by\n      simpa only ["+n+"] using ("+rhs+")\n":rhs+"\n");
  generated.push({kind:"bound",id:id+"/"+kind,pin:H.textPin(raw)});
  check(!rewrite||raw.includes("simpa only ["+n+"]"),"explicit normalized bound "+id+"/"+kind);
  return raw;
 }
 for(const row of I.rows){
  const raw=row.kinds.map(k=>emitFact(row,k)).join("");
  proof=U.one(proof,"    -- FACTS "+row.id+"\n",raw,"unique bounds marker "+row.id);
 }
 for(const g of I.growths){
  const inside=g.index.slice(1,-1),past="("+inside+"-1)",name="hGrowth_"+g.id;
  const raw="    have "+name+" := growth_identity "+g.q+" "+g.W+" "+g.index+" "+g.adm+" "+g.clock+" (by omega) (by omega)\n"+
   "    change nextColumns "+g.q+" "+g.W+" "+g.index+"+10*backCarry "+g.q+" "+g.W+" "+past+"=\n"+
   "      output "+g.q+" "+g.index+"+"+g.q+" "+past+"+backCarry "+g.q+" "+g.W+" "+g.index+" at "+name+"\n"+
   "    rw ["+g.rewrite+","+g.map+"] at "+name+"\n";
  proof=U.one(proof,"    -- GROWTH "+g.id+"\n",raw,"unique growth marker "+g.id);
  generated.push({kind:"growth",id:g.id,pin:H.textPin(raw)});
  check(raw.includes("rw ["+g.rewrite+","+g.map+"]"),"exact actual growing map and predecessor index "+g.id);
 }
 for(const g of I.ng){
  const list=[g.normalization,g.map].filter(Boolean).join(",");
  const raw="    have hBalance_"+g.id+" :\n"+
   "        "+g.out+" "+g.index+"+10*(carry "+g.q+" "+g.after+"+backCarry "+g.q+" "+g.W+" "+g.index+")=\n"+
   "          2*"+g.q+" "+g.index+"+carry "+g.q+" "+g.index+"+backCarry "+g.q+" "+g.W+" "+g.after+" := by\n"+
   "      simpa only ["+list+"] using\n"+
   "        (ng_relation "+g.q+" "+g.W+" "+g.index+" "+g.adm+" (by omega) "+g.clock+")\n";
  proof=U.one(proof,"    -- NG "+g.id+"\n",raw,"unique nongrowing marker "+g.id);
  generated.push({kind:"nongrowing",id:g.id,pin:H.textPin(raw)});
  check(raw.includes("simpa only ["+list+"]"),"actual normalized nongrowing map "+g.id);
 }
 check(!/-- (?:FACTS|GROWTH|NG)/.test(proof),"all exact proof markers replaced");
 const source="import "+I.import_module+"\n\n"+
  "set_option autoImplicit false\nset_option Elab.async false\n"+
  "set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
  "namespace "+I.module+"\n\n"+
  "open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"+
  "open Direct196Nongrowth\n\n"+
  helpers.map(x=>x.raw).join("\n")+"\n"+
  I.endpoint.header+" := by\n"+proof+"\nend "+I.module+"\n";
 const sig=U.signature(source,I.endpoint.name),full=I.module+"."+I.endpoint.name;
 check(sig.names.length===I.endpoint.arity,"complete public full38");
 check(sig.header===I.endpoint.header+" ","public type is exactly authored input");
 const example="example "+sig.source_type+" := by\n  exact @"+full+" "+sig.names.join(" ")+"\n";
 const audit="import "+I.module+"\n\n"+
  "open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"+
  "open P196.Direct196Nongrowth\n\n"+example+"\n#print axioms "+full+"\n";
 check(U.signature(example,"","example").source_type===sig.source_type,"literal complete imported statement");
 check(example.includes("exact @"+full+" "+sig.names.join(" ")),"all38 imported arguments applied");
 check((source.match(/^import /gm)||[]).length===1&&source.startsWith("import "+I.import_module+"\n"),"exact225 dependency only");
 check((source.match(/^theorem /gm)||[]).length===1,"one new public endpoint");
 check((source.match(/^#print axioms /gm)||[]).length===0,"zero source reports");
 check((audit.match(/^#print axioms /gm)||[]).length===1,"one complete imported report");
 check(!/\b(?:sorry|admit|axiom|native_decide|by_contra)\b/.test(source),"no proof placeholder or native evaluator");
 for(const h of helpers)check(U.decl(source,h.name)===h.raw,"literal existing helper "+h.name);
 check(sig.binderText.includes("0<i ∧ i+2<N"),"all new next-coordinate room explicit");
 check(sig.binderText.includes("s i≠3 ∧ s (i+1)≠8"),"both SAME guard coordinates explicit");
 check(!sig.binderText.includes("f (i+2)=4")&&!sig.binderText.includes("f (i+2)=5"),"small alternatives are excluded in conclusion, never assumed as public callers");
 check(proof.includes("hNextF hGuards.1"),"225 consumer uses SAME current guard");
 check(proof.includes("⟨hDU.1,hDU.2.1⟩ ⟨hUR.1,hUR.2.1⟩"),"225 maps preserve same paired coordinates");
 check(proof.includes("exact hGuards.2 hS1"),"new contradiction uses SAME following guard only");
 check(generated.filter(x=>x.kind==="growth").length===7,"seven exact growing identity instances");
 check(generated.filter(x=>x.kind==="nongrowing").length===8,"eight exact nongrowing identity instances");
 const rows=[];
 const lowOK=(v,l,ll)=>10*ll<=v+l&&v+l<=10*ll+9;
 const backOK=(v,b,bb)=>10*b<=v+bb&&v+bb<=10*b+9;
 for(const fv of I.data.following_F)for(let mask=0;mask<16;mask++){
  const [db,ub,rb,qb]=Array.from({length:4},(_,n)=>(mask>>n)&1);
  const values={F:[10,9,fv],A:[9,0,fv+10],E:[18,9,fv+1],D:[12,8,fv+11],U:[4,18,2*fv+2+db],R:[10,17,4*fv-15+2*db+ub],Q:[2,15],S:[2,8]};
  const low={F:[0,1,1,0],A:[0,0,0,1],E:[1,1,1,0],D:[0,1,0,1],U:[1,0,1,1],R:[1,1,1,0],Q:[0,0,1]};
  const back={F:[1,0,0],A:[0,0,1],E:[1,0,0],D:[1,0,1,db],U:[0,1,1,ub],R:[1,1,0,rb],Q:[0,1,qb]};
  let ok=true;
  for(const row of ["F","A","E","D","U","R"]){
   for(let n=0;n<3;n++)ok=ok&&values[row][n]>=0&&values[row][n]<=18&&lowOK(values[row][n],low[row][n],low[row][n+1]);
   for(let n=0;n+1<back[row].length;n++)ok=ok&&backOK(values[row][n],back[row][n],back[row][n+1]);
  }
  for(const [p,t]of [["F","A"],["A","E"],["E","D"]]){
   for(const n of [1,2]){
    const value=(values[p][n]+low[p][n])%10+values[p][n-1]+back[p][n]-10*back[p][n-1];
    ok=ok&&value===values[t][n];
   }
  }
  for(const [p,t]of [["D","U"],["U","R"],["R","Q"]]){
   for(let n=0;n<(p==="R"?2:3);n++){
    const value=2*values[p][n]+low[p][n]+back[p][n+1]-10*(low[p][n+1]+back[p][n]);
    ok=ok&&value===values[t][n];
   }
  }
  ok=ok&&backOK(15,1,qb)&&((15+0)%10)+2+1===8&&values.U[2]>=10&&values.U[2]<=13&&values.R[2]>=1&&values.R[2]<=8;
  check(ok,"new reduced four/five forward balance "+fv+"/"+mask);
  rows.push({F_following:fv,free_bits:[db,ub,rb,qb],values,lower:low,reflected:back});
 }
 check(rows.length===32,"all32 declared reduced assignments");
 check(rows.every(x=>x.values.S[1]===8),"all reduced states force following S8");
 const texts=[
 ["unchanged-parent","The frozen225 point is used once through its guarded endpoint; its source, public types, proof and author-only status remain unchanged."],
 ["room","The generic theorem explicitly requires0<i and i+2<N. Actual24 room and exact guard transport remain separately owned by Direct."],
 ["same-guards","Only SAME S at i and i+1 occur. The first guard gives the retained F reflected zeros; the second excludes S8. No tail guard is presumed."],
 ["new-small-case","The public conclusion excludes F-after4 and5. The proof temporarily assumes their disjunction and uses only its interval4..5."],
 ["first-following","F-following9 with the zero reflected pair yields A0/E9 at that coordinate; no interior completion is selected."],
 ["second-growth","The next F4/5 forces A14/15 and E5/6. Small E forces both relevant E reflected bits zero, yielding preceding D8 and next D15/16."],
 ["D-U","The actual D maps force preceding U18 and next U10..13 with every after-D reflected bit retained."],
 ["U-R","The next U range forces its reflected bit one; actual U maps give preceding R17 and next R1..8."],
 ["R-Q-S","The next R range forces reflectedR0. The same two R maps give Q2/Q15, and the growing Q map gives following S8."],
 ["correlations","No free after-D/U/R/Q bit is fixed. The32 reduced local rows preserve all16 declared bit choices for each F alternative."],
 ["local-data","These rows check the new fixed equations only; omitted irrelevant reflected bits remain free in the Lean proof. No full-word, canonical split or orbit occurrence is asserted."],
 ["older-lane","Both M phases and all original K exits remain. Any older-frame intersection is a separate actual or generic application."],
 ["helpers","All seven primitive balance/bound helpers are literal from the held source; no previous scalar classification is rerun."],
 ["indices","Every i-1/i+1/i+2 normalization is explicit, and every generated shifted bound has a typed normalized result."],
 ["audit","One complete full38 imported example applies all arguments and prints one report; the source prints none."],
 ["status","Author-only source/data result, uncompiled. No host/native/ref/actual24 edit, old graph/census or old proof suite."]
 ];
 texts.forEach(x=>note(...x));
 const out={source,audit};
 out.metadata=U.json({schema:"p196-source-endpoints-v1",status:I.status,module:I.module,source:H.textPin(source),audit:H.textPin(audit),endpoints:[{name:I.endpoint.name,fully_qualified_name:full,argument_count:sig.names.length,arguments:sig.names,statement:sig.source_type,literal_audit:audit}],source_print_axioms:0,imported_audit_print_axioms:1});
 out.data=U.json({schema:"p196-support-226-reduced-balances-v1",scope:"Only the new fixed local carry projection; not a realization or old census.",free_bits:I.data.free_bits,rows});
 out.provenance=U.json({schema:"p196-support-226-provenance-v1",parent:{pin:I.parent.pin,packet:I.parent.packet,reproduction:I.parent.reproduction,status:I.parent.status},helpers:helpers.map(x=>({name:x.name,source:I.helpers.pin,pin:H.textPin(x.raw)})),generated,ownership:I.ownership,history:I.history});
 out.report=U.json({schema:"p196-support-226-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,findings_detail:findings,generated_blocks:generated.length,outputs:Object.fromEntries(Object.entries(out).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,actual24_edits:0,old_census:0,old_suite:0}});
 return out;
}
return build(input);
