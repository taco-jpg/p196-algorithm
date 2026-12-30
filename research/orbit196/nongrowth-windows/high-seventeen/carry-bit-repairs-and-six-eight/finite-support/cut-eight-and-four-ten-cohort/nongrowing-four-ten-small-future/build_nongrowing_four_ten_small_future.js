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
 const check=(v,name)=>{if(!v)throw Error(name);checks.push({name,pass:true});};
 const note=(name,statement)=>findings.push({name,statement});
 check(H.textPin(I.helpers.raw).git_blob===I.helpers.expected_git,"literal helper source Git identity");
 check(U.json(H.textPin(I.helpers.raw))===U.json(I.helpers.pin),"complete helper source pin");
 check(I.foundation.module==="P196.Foundations.LychrelDigitSums","exact supplied Foundation module");
 const helpers=I.names.map(name=>({name,raw:U.decl(I.helpers.raw,name)}));
 const blocks=[];
 function add(kind,name,raw){blocks.push(raw);generated.push({kind,name,raw,pin:H.textPin(raw)});}
 for(const[q,h]of I.primary.rows){
  for(const[term,tag]of [["i","current"],["(i+1)","next"]]){
   add("back_bit","hBackBit_"+q+"_"+tag,"  have hBackBit_"+q+"_"+tag+" : backCarry "+q+" N "+term+"≤1 := back_bit "+q+" N "+term+" "+h+"\n");
   add("low_bit","hLowBit_"+q+"_"+tag,"  have hLowBit_"+q+"_"+tag+" : carry "+q+" "+term+"≤1 := low_bit "+q+" N "+term+" "+h+" (by omega)\n");
  }
  add("coefficient","hCoeff_"+q,"  have hCoeff_"+q+" : "+q+" i≤18 := "+h+".2.2.1 i hi\n");
  add("output","hOutput_"+q,"  have hOutput_"+q+" : output "+q+" i≤9 := output_bounded "+q+" i\n");
  add("low_bounds","hLow_"+q,"  have hLow_"+q+" :\n      10*carry "+q+" (i+1)≤"+q+" i+carry "+q+" i ∧\n      "+q+" i+carry "+q+" i≤10*carry "+q+" (i+1)+9 := low_bounds "+q+" i\n");
  add("back_bounds","hBack_"+q,"  have hBack_"+q+" :\n      10*backCarry "+q+" N i≤"+q+" i+backCarry "+q+" N (i+1) ∧\n      "+q+" i+backCarry "+q+" N (i+1)≤10*backCarry "+q+" N i+9 :=\n    back_bounds "+q+" N i "+h+" hi\n");
  add("column","hColumn_"+q,"  have hColumn_"+q+" :\n      output "+q+" i+10*carry "+q+" (i+1)="+q+" i+carry "+q+" i := column_equation "+q+" i\n");
 }
 for(const[q,n,h,c,map]of I.primary.edges){
  add("nongrowth","hStep_"+q,"  have hStep_"+q+" := ng_relation "+q+" N i "+h+" hi "+c+"\n  rw ["+map+"] at hStep_"+q+"\n");
 }
 add("growth","hStep_q","  have hStep_q := growth_identity q N i hq hQGrow hi0 hi\n  change nextColumns q N i+10*backCarry q N (i-1)=\n    output q i+q (i-1)+backCarry q N i at hStep_q\n  rw [hQS,hPrevious,hPreviousBack] at hStep_q\n");
 const opens="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n\n";
 const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
 const source="import "+I.foundation.module+"\n\n"+options+"namespace "+I.module+"\n\n"+opens+helpers.map(h=>h.raw).join("\n")+"\n"+
  I.primary.header+I.primary.start+blocks.join("")+I.primary.finish+"\n"+I.secondary.raw+"\nend "+I.module+"\n";
 let audit="import "+I.module+"\n\n"+opens.replace("open Direct196Nongrowth\n","open P196.Direct196Nongrowth\n");
 const endpoints=[];
 for(const E of [I.primary,I.secondary]){
  const sig=U.signature(source,E.name),full=I.module+"."+E.name,literal="example "+sig.source_type+" := by\n  exact @"+full+" "+sig.names.join(" ")+"\n\n#print axioms "+full+"\n";
  check(sig.names.length===E.arity,E.name+" exact full"+E.arity);
  check(U.signature(literal,"","example").source_type===sig.source_type,E.name+" complete literal type");
  check(literal.includes("exact @"+full+" "+sig.names.join(" ")+"\n"),E.name+" fully applied imported example");
  audit+=literal+"\n";endpoints.push({name:E.name,fully_qualified_name:full,argument_count:E.arity,arguments:sig.names,statement:sig.source_type,literal_audit:literal});
 }
 check(source.match(/^import /gm).length===1,"Foundation-only source import");
 check(U.balanced(source)&&U.balanced(audit),"complete delimiter scope");
 check(!/\bsorry\b|\badmit\b|\bsorryAx\b|\bunsafe\b|native_decide|\baxiom\b|\bby_contra\b/.test(source),"ordinary source proof");
 check(!source.includes("#print"),"zero source axiom reports");
 check((audit.match(/#print axioms/g)||[]).length===2,"two imported audit axiom reports");
 check(audit.includes("open P196.Direct196Nongrowth\n")&&!audit.includes("\nopen Direct196Nongrowth\n"),"correct imported namespace");
 for(const h of helpers)check(U.decl(source,h.name)===h.raw,"literal helper "+h.name);
 check(U.signature(U.decl(I.helpers.raw,"back_bit").replace(" :=\n"," := by\n"),"back_bit").names.length===4,"back_bit exact four arguments");
 check(U.signature(U.decl(I.helpers.raw,"low_bit").replace(" :=\n"," := by\n"),"low_bit").names.length===5,"low_bit exact five arguments");
 for(const g of generated){
  check(source.includes(g.raw),"complete specialization "+g.name);
  if(["low_bounds","back_bounds","column"].includes(g.kind))check(g.raw.includes(" :\n"),"explicit specialization type "+g.name);
  if(g.kind==="back_bit")check(!g.raw.includes("(by omega)"),"unstrengthened reflected bit "+g.name);
 }
 check(endpoints[0].arguments.join(" ")==="d u r q s N i hd hu hr hq hi0 hi hDNG hUNG hRNG hQGrow hDU hUR hRQ hQS hD hLow hBack hPrevious hPreviousBack hSmall","complete full27 argument order");
 check(endpoints[1].arguments.join(" ")==="s v N i hs hv hi hNG hSV hLow hSBack hVBack","complete full12 argument order");
 check(I.primary.header.includes("(hSmall : s i≤4)"),"essential small-output hypothesis explicit");
 check(I.primary.header.includes("(hPrevious : q (i-1)=10)")&&I.primary.header.includes("(hPreviousBack : backCarry q N (i-1)=1)"),"actual predecessor coefficient and carry");
 check(I.primary.header.includes("(hi0 : 0<i) (hi : i<N)"),"growing reflected index domain explicit");
 check(!I.primary.header.includes("Admissible N s"),"no unnecessary output admissibility caller");
 for(const token of ["hUForm : u i=8+backCarry d N (i+1)","hRForm : r i=17+backCarry u N (i+1)","hQLower : 15≤q i","hQOutputLower : 6≤output q i","hQB : backCarry q N i=1","hUNine : u i=9","hRNine : r i=9","hQZero : q i=0","hSOne : s i=1"])
  check(I.primary.finish.includes(token),"primary analytic step "+token);
 for(const token of ["hSUpper : s i≤9","hVUpper : v i≤9","hNextLow : carry s (i+1)=0","hValue : v i=2*s i+backCarry s N (i+1)","hSmall : s i≤4"])
  check(I.secondary.raw.includes(token),"secondary analytic step "+token);
 const pre=[],kept=[];
 const backOK=(x,b,a)=>10*b<=x+a&&x+a<=10*b+9;
 for(let db=0;db<=1;db++)for(let ub=0;ub<=1;ub++)for(let rb=0;rb<=1;rb++)for(let qb=0;qb<=1;qb++){
  const d=4,dl=0,un=2*d+db-10*dl;
  if(!backOK(d,0,db)||un>18||!backOK(un,0,ub))continue;
  const ul=Math.floor((un+1)/10),rn=2*un+1+ub-10*ul;
  if(rn<0||rn>18||!backOK(rn,1,rb))continue;
  const rl=Math.floor((rn+1)/10),qn=2*rn+1+rb-10*(rl+1);
  if(qn<0||qn>18)continue;
  const bq=Math.floor((qn+qb)/10),ql=Math.floor((qn+1)/10),out=(qn+1)%10,sn=out+10+bq-10;
  if(bq>1||!backOK(qn,bq,qb))continue;
  const row={values:[d,un,rn,qn,sn],low_after:[dl,ul,rl,ql],back_after:[db,ub,rb,qb],q_back:bq};
  pre.push(row);
  if(sn<=I.data.primary.S_upper){
   kept.push(row);
   check(U.json(row.values)===U.json([4,9,9,0,1]),"primary retained values "+kept.length);
   check(U.json(row.low_after)===U.json([0,1,1,0]),"primary retained lower carries "+kept.length);
   check(U.json(row.back_after.slice(0,3))===U.json([1,0,1])&&bq===0,"primary retained reflected carries "+kept.length);
  }else check(un===8&&sn>=7,"all rejected local branches need small-output bound "+pre.length);
 }
 check(pre.length===10&&kept.length===2,"complete ten local primary balances and two small rows");
 check(kept.some(x=>x.back_after[3]===0)&&kept.some(x=>x.back_after[3]===1),"unused Q after-bit remains free");
 const witness=pre.find(x=>U.json(x.values)===U.json([4,8,17,15,7]));
 check(!!witness,"local balance counterexample to silently dropping S bound");
 const small=[];
 for(let s=0;s<=18;s++)for(let sb=0;sb<=1;sb++)for(let vb=0;vb<=1;vb++){
  if(!backOK(s,0,sb))continue;
  const sl=Math.floor(s/10),v=2*s+sb-10*sl;
  if(v<0||v>18||!backOK(v,0,vb))continue;
  const row={s,v,next_low:sl,s_back_after:sb,v_back_after:vb};small.push(row);
  check(s<=4&&sl===0&&v<=9&&v===2*s+sb,"complete secondary local valuation "+small.length);
 }
 check(small.length===19,"complete nineteen secondary local balances");
 for(const[n,s]of [
 ["same-rows","All four transition maps in the first theorem refer to the same functions, width and index."],
 ["domain","The growing Q edge has explicit positive/interior index; the nongrowing edges use the same interior domain."],
 ["initial-frame","Dfour and current lower0111/reflected001 are explicit correlated inputs; after-carry bits are not additional callers."],
 ["smallness","S<=4 is an essential explicit first-endpoint hypothesis. The Ueight local branch otherwise permits large S."],
 ["U-eight","Ueight gives Rseventeen-or-eighteen, Qat leastfifteen, outputQat leastsix and reflectedQone, so the actual Q-to-S balance contradicts S<=4."],
 ["exact-values","The remaining branch forces Unine, Rnine, Qzero and Sone."],
 ["exact-carries","The same actual balances give next lower0110, next reflectedD/U/R101 and current reflectedQzero."],
 ["free-bit","The next reflectedQ bit is not fixed; both values survive the complete local balance check."],
 ["secondary","The second endpoint consumes one same nongrowing S-to-V map with admissibility and current lowerS/reflectedS/reflectedV all zero."],
 ["secondary-bound","ReflectedVzero gives V<=9; reflectedSzero and lowerSzero give nextlowerSzero, then V=2S+actual nextbackS forces S<=4."],
 ["data","All ten primary local balance rows and all nineteen secondary rows are included. These are scalar necessity checks, not complete admissible histories or actual196 realizations."],
 ["helpers","Seven private helper bodies are literal from the held reviewed adjacent-guard source, with exact pin provenance."],
 ["audit","Full27 and full12 types are literal in fully applied imported examples, followed by exact axiom queries; source reports are zero."],
 ["scope","Foundation-only new source; no growing-prefix proof, actual24 edit, old graph or source-suite replay."],
 ["status","Author source/data construction is uncompiled and independent-review pending. No native or admission is claimed."]
 ])note(n,s);
 const O={source,audit,metadata:U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,source:H.textPin(source),audit:H.textPin(audit),source_print_axioms:0,imported_audit_print_axioms:2,endpoints}),data:U.json({schema:"p196-support-219-local-balances-v1",status:"NECESSARY_SCALAR_DATA_ONLY",primary_before_small:pre,primary_small:kept,local_no_small_example:witness,secondary:small,scope:I.data.domain}),provenance:U.json({schema:"p196-support-219-provenance-v1",foundation:I.foundation,helper_source:I.helpers.pin,helpers:helpers.map(h=>({name:h.name,pin:H.textPin(h.raw)})),generated,history:I.history})};
 O.report=U.json({schema:"p196-support-219-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,findings_detail:findings,generated_blocks:generated.length,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{host:0,native:0,refs:0,old_census:0,old_suite:0,actual24_edits:0}});
 return O;
}
return build(input);
