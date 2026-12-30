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
 const check=(v,name)=>{if(!v)throw Error(name);checks.push({name,pass:true});},note=(name,statement)=>findings.push({name,statement});
 check(H.textPin(I.helpers.raw).git_blob===I.helpers.expected_git,"helper source identity");
 check(U.json(H.textPin(I.helpers.raw))===U.json(I.helpers.pin),"complete helper source pin");
 check(I.foundation==="P196.Foundations.LychrelDigitSums","exact Foundation import");
 const helpers=I.helper_names.map(name=>({name,raw:U.decl(I.helpers.raw,name)})),blocks=[];
 function add(kind,name,raw){blocks.push(raw);generated.push({kind,name,raw,pin:H.textPin(raw)});}
 for(const[q,w,a]of I.endpoint.rows){
  for(const[t,tag]of [["i","current"],["(i+1)","next"]]){
   add("back_bit","hBackBit_"+q+"_"+tag,"  have hBackBit_"+q+"_"+tag+" : backCarry "+q+" "+w+" "+t+"≤1 := back_bit "+q+" "+w+" "+t+" "+a+"\n");
   add("low_bit","hLowBit_"+q+"_"+tag,"  have hLowBit_"+q+"_"+tag+" : carry "+q+" "+t+"≤1 := low_bit "+q+" "+w+" "+t+" "+a+" (by omega)\n");
  }
  add("coefficient","hCoeff_"+q,"  have hCoeff_"+q+" : "+q+" i≤18 := "+a+".2.2.1 i (by omega)\n");
  add("output","hOutput_"+q,"  have hOutput_"+q+" : output "+q+" i≤9 := output_bounded "+q+" i\n");
  add("low_bounds","hLow_"+q,"  have hLow_"+q+" :\n      10*carry "+q+" (i+1)≤"+q+" i+carry "+q+" i ∧\n      "+q+" i+carry "+q+" i≤10*carry "+q+" (i+1)+9 := low_bounds "+q+" i\n");
  add("back_bounds","hBack_"+q,"  have hBack_"+q+" :\n      10*backCarry "+q+" "+w+" i≤"+q+" i+backCarry "+q+" "+w+" (i+1) ∧\n      "+q+" i+backCarry "+q+" "+w+" (i+1)≤10*backCarry "+q+" "+w+" i+9 :=\n    back_bounds "+q+" "+w+" i "+a+" (by omega)\n");
  add("column","hColumn_"+q,"  have hColumn_"+q+" :\n      output "+q+" i+10*carry "+q+" (i+1)="+q+" i+carry "+q+" i := column_equation "+q+" i\n");
 }
 const obtains=Array.from(I.endpoint.start.matchAll(/obtain ⟨([^⟩]+)⟩/g)).flatMap(x=>x[1].split(",").map(x=>x.trim()));
 for(const[q,n,w,a,clock,map,mode]of I.endpoint.edges){
  check(!obtains.includes(map),"pointwise map not shadowed "+map);
  const raw=mode==="growth"?
   "  have hStep_"+q+" := growth_identity "+q+" "+w+" i "+a+" "+clock+" hi0 (by omega)\n  change nextColumns "+q+" "+w+" i+10*backCarry "+q+" "+w+" (i-1)=\n    output "+q+" i+"+q+" (i-1)+backCarry "+q+" "+w+" i at hStep_"+q+"\n  rw ["+map+"] at hStep_"+q+"\n":
   "  have hStep_"+q+" := ng_relation "+q+" "+w+" i "+a+" (by omega) "+clock+"\n  rw ["+map+"] at hStep_"+q+"\n";
  add(mode,"hStep_"+q,raw);
 }
 const opens="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n\n";
 const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
 const source="import "+I.foundation+"\n\n"+options+"namespace "+I.module+"\n\n"+opens+helpers.map(h=>h.raw).join("\n")+"\n"+I.scalar+"\n"+
  I.endpoint.header+I.endpoint.start+blocks.join("")+I.endpoint.finish+"\nend "+I.module+"\n";
 const sig=U.signature(source,I.endpoint.name),full=I.module+"."+I.endpoint.name;
 const literal="example "+sig.source_type+" := by\n  exact @"+full+" "+sig.names.join(" ")+"\n\n#print axioms "+full+"\n";
 const audit="import "+I.module+"\n\n"+opens.replace("open Direct196Nongrowth\n","open P196.Direct196Nongrowth\n")+literal;
 check(sig.names.length===I.endpoint.arity,"exact full"+I.endpoint.arity);
 check(U.signature(literal,"","example").source_type===sig.source_type,"complete literal imported type");
 check(literal.includes("exact @"+full+" "+sig.names.join(" ")+"\n"),"all imported arguments applied");
 check((source.match(/^import /gm)||[]).length===1,"Foundation-only import");
 check(U.balanced(source)&&U.balanced(audit),"complete delimiter scope");
 check(!/\bsorry\b|\badmit\b|\bsorryAx\b|\bunsafe\b|native_decide|\baxiom\b|\bby_contra\b/.test(source),"ordinary source proof");
 check(!source.includes("#print")&&(audit.match(/#print axioms/g)||[]).length===1,"source zero and audit one report");
 check(audit.includes("open P196.Direct196Nongrowth\n")&&!audit.includes("\nopen Direct196Nongrowth\n"),"qualified imported namespace");
 for(const h of helpers)check(U.decl(source,h.name)===h.raw,"literal helper "+h.name);
 for(const g of generated){
  check(source.includes(g.raw),"complete specialization "+g.name);
  if(["low_bounds","back_bounds","column"].includes(g.kind))check(g.raw.includes(" :\n"),"explicit complete scalar type "+g.name);
  if(g.kind==="back_bit")check(!g.raw.includes("(by omega)"),"back helper exact four arguments "+g.name);
  if(g.kind==="growth")check(g.raw.includes("change "),"normalized growing identity "+g.name);
 }
 check(I.scalar.includes("private theorem")&&I.scalar.includes("by_cases"),"explicit private Nat carry partition");
 check(!I.scalar.includes("Nat → Nat"),"private arithmetic has scalar Nat variables only");
 const backOK=(x,b,n)=>10*b<=x+n&&x+n<=10*b+9;
 let data;
 if(I.mode==="three_growth"){
  const rows=[];
  for(let f=0;f<=18;f++)for(let fn=0;fn<=1;fn++)for(let an=0;an<=1;an++)for(let en=0;en<=1;en++)for(let dn=0;dn<=1;dn++){
   const bf=Math.floor((f+fn)/10),lf=Math.floor(f/10),a=f%10+8+bf;
   if(bf>1||!backOK(8,0,bf)||a>18||!backOK(a,0,an))continue;
   const la=Math.floor(a/10),e=a%10+9;
   if(e>18)continue;
   const be=Math.floor((e+en)/10),le=Math.floor((e+1)/10),d=(e+1)%10+12+be-10;
   if(be>1||d<0||d>18||!backOK(12,1,be)||!backOK(d,1,dn))continue;
   const projected=[f,a,e,d,lf,bf],row={values:[f,a,e,d],next_low:[lf,la,le],current_back:[bf,0,be,1],after_back:[fn,an,en,dn]};
   check(I.data.expected_rows.some(x=>U.json(x)===U.json(projected)),"exact growth projected row "+rows.length);
   check(la===0&&le===1&&be===1,"common growth carries "+rows.length);
   rows.push(row);
  }
  const unique=Array.from(new Set(rows.map(x=>U.json([x.values[0],x.values[1],x.values[2],x.values[3],x.next_low[0],x.current_back[0]])))).map(x=>JSON.parse(x));
  check(rows.length===32&&unique.length===3,"complete32 growth balances and three projected rows");
  check(U.json(unique)===U.json(I.data.expected_rows),"exact ordered growth alternatives");
  check(sig.names.join(" ")==="f a e d N i hf ha he hd hi0 hi hFGrow hAGrow hEGrow hFA hAE hED hPrevious hLow hPreviousBack hDBack","full22 exact argument order");
  check(I.endpoint.finish.includes("rw [hPreviousIndex] at hPreviousA"),"actual previous-index normalization");
  check(!I.endpoint.header.includes("(hAB"),"current reflectedA not a caller");
  check(I.endpoint.finish.includes("hAB : backCarry a (N+1) i=0"),"current reflectedA derived internally");
  check((I.scalar.match(/by_cases/g)||[]).length===3,"three explicit private growth partitions");
  data={mode:I.mode,rows,projected:unique};
  note("growth-current-back","Previous A9 with its actual reflected predecessor carry zero forces current reflectedA zero through the reflected recurrence.");
  note("growth-range","That actual zero gives A<=9. The current growing F edge plus current lowerFzero admits exactly Fzero, Fone or Ften.");
  note("growth-correlation","The three values retain their exact current reflectedF and next lowerF bits; no independent choices are introduced.");
  note("growth-following","The same A-to-E and E-to-D edges give E17/D11 or E18/D12, common reflectedEone and next lowerA/E01.");
  note("growth-widths","The point retains the exact widths N,N+1,N+2,N+3, all four admissibilities and the requested current reflectedD one field.");
 }else if(I.mode==="two_ng_eleven"){
  const rows=[];
  for(let db=0;db<=1;db++)for(let ub=0;ub<=1;ub++)for(let rb=0;rb<=1;rb++){
   const d=11,dl=Math.floor(d/10),u=2*d+db-10*(dl+1),ul=Math.floor((u+1)/10),r=2*u+1+ub-10*ul;
   check(u===2+db&&u<=3&&ul===0&&r<=8,"exact eleven balance "+rows.length);
   check(!backOK(r,1,rb),"reflectedRone contradiction "+rows.length);
   rows.push({values:[d,u,r],next_low:[dl,ul],after_back:[db,ub,rb],required_reflected_R:1,actual_reflected_R:Math.floor((r+rb)/10)});
  }
  check(rows.length===8,"all eight after-bit choices rejected");
  check(sig.names.join(" ")==="d u r N i hd hu hr hi hDNG hUNG hDU hUR hLow hBack","full15 exact argument order");
  check(!I.endpoint.header.includes("0<i")&&!I.endpoint.header.includes("11≤")&&!I.endpoint.header.includes("≤d i"),"no extra positive-index or coefficient bound");
  check(I.scalar.includes("by_cases hZero : db=0"),"explicit private D-after bit split");
  data={mode:I.mode,rows,survivors:[]};
  note("eleven-small","Assuming Deleven forces nextlowerDone and Utwo-or-three through the actual first nongrowing edge.");
  note("eleven-following","Current lowerUone then has nextlowerUzero; the second edge bounds R by eight.");
  note("eleven-conflict","The retained reflectedRone and its actual next bit require Rat leastnine, producing the contradiction.");
  note("eleven-domain","No new bound on D, no growth clock on R, and no positive-index assumption are added.");
 }else if(I.mode==="four_ng"){
  const rows=[],chosen=[];
  for(let k=0;k<=18;k++)for(let bits=0;bits<16;bits++){
   const after=[bits&1,(bits>>1)&1,(bits>>2)&1,(bits>>3)&1],low=I.data.low,back=I.data.back,values=[k],nextlow=[];let ok=true;
   for(let z=0;z<4;z++){
    const x=values[z];
    if(x<0||x>18||!backOK(x,back[z],after[z])){ok=false;break;}
    const l=Math.floor((x+low[z])/10),y=2*x+low[z]+after[z]-10*(l+back[z]);
    nextlow.push(l);values.push(y);
   }
   if(!ok)continue;
   const row={values,next_low:nextlow,next_back:after};rows.push(row);
   if(I.data.F_choices.includes(values[4])){
    chosen.push(row);
    check(U.json(values)===U.json(I.data.expected_values),"four-NG exact values");
    check(U.json(nextlow)===U.json(I.data.expected_next_low),"four-NG exact next lower carries");
    check(U.json(after)===U.json(I.data.expected_next_back),"four-NG exact next reflected carries");
   }
  }
  check(chosen.length===1,"unique one-or-ten correlated scalar row");
  check(sig.names.join(" ")==="k j c b f N i hk hj hc hb hi hKNG hJNG hCNG hBNG hKJ hJC hCB hBF hLow hBack hF","full23 exact argument order");
  check(!I.endpoint.header.includes("8≤k")&&!I.endpoint.header.includes("0<i"),"no extra K lower bound or positive-index premise");
  check(I.endpoint.start.includes("hCBCarry")&&!I.endpoint.start.includes("hCB,hBB"),"actual hCB map preserved from local carry shadow");
  check((I.scalar.match(/by_cases/g)||[]).length>=6,"explicit private parity and lower-carry partitions");
  data={mode:I.mode,all_local_rows:rows,selected_rows:chosen};
  note("four-NG-boundary","The reflected C/B zero bounds retain the nine boundaries; the Fone-or-ten condition excludes Bnine and hence the Cnine wrap.");
  note("four-NG-output","The actual B-to-F balance then forces Ften and Bfour, with its after reflected bit one.");
  note("four-NG-parity","Explicit actual-bit partitions force C1/J10/K15 and after reflectedK/J/C/B0011.");
  note("four-NG-lower","The full result retains next lowerK/J/C/B1100 on the same four rows.");
  note("four-NG-domain","No K>=8 hypothesis or freely chosen carry is supplied; all after bits are consequences of the exact local equations.");
 }else throw Error("unknown mode");
 for(const[n,s]of [
 ["same-maps","Every map and coefficient in the public theorem refers to the same functions and index."],
 ["scalar-proof","The private proof uses ordinary Nat variables and explicit small carry partitions before the linear arithmetic."],
 ["literal-helpers","Only the necessary literal helper bodies from the held adjacent-guard source are copied."],
 ["data-scope","The complete new local balance data checks necessary scalar constraints. It does not assert whole-function realization or orbit reachability."],
 ["audit","The complete public type is retained in a fully applied imported example and one exact axiom query; source reports are zero."],
 ["status","Source-only uncompiled author construction, independent review pending. No old graph/source suite, native, host, ref, or actual24 edit."]
 ])note(n,s);
 const O={source,audit,metadata:U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,source:H.textPin(source),audit:H.textPin(audit),source_print_axioms:0,imported_audit_print_axioms:1,endpoints:[{name:I.endpoint.name,fully_qualified_name:full,argument_count:sig.names.length,arguments:sig.names,statement:sig.source_type,literal_audit:literal}]}),data:U.json({schema:"p196-new-local-balances-v1",status:"NECESSARY_SCALAR_DATA_ONLY",...data}),provenance:U.json({schema:"p196-support-point-provenance-v1",number:I.number,foundation:I.foundation,helper_source:I.helpers.pin,helpers:helpers.map(h=>({name:h.name,pin:H.textPin(h.raw)})),generated,scalar:H.textPin(I.scalar),history:I.history})};
 O.report=U.json({schema:"p196-support-point-author-v1",number:I.number,status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,findings_detail:findings,generated_blocks:generated.length,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{host:0,native:0,refs:0,old_census:0,old_suite:0,actual24_edits:0}});
 return O;
}
return build(input);
