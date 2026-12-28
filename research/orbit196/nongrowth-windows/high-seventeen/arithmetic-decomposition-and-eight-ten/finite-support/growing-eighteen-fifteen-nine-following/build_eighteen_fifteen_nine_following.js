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
 const checks=[],findings=[],generated=[],check=(v,name)=>{if(!v)throw Error(name);checks.push({name,pass:true});},note=(name,statement)=>findings.push({name,statement});
 const D=Object.fromEntries(I.dependencies.map(d=>[d.id,d]));
 for(const d of I.dependencies){check(H.textPin(d.raw).git_blob===d.expected_git,"exact dependency "+d.id);check(U.json(H.textPin(d.raw))===U.json(d.pin),"whole dependency pin "+d.id);}
 check(I.foundation==="P196.Foundations.LychrelDigitSums","exact accepted Foundation module");
 const helpers=[];
 for(const [id,names]of Object.entries(I.helper_names))for(const name of names)helpers.push({name,id,raw:U.decl(D[id].raw,name)});
 check(new Set(helpers.map(h=>h.name)).size===helpers.length,"no duplicate private helper");
 check(U.decl(D.helpers.raw,"growth_identity")===U.decl(D.matched_offset.raw,"growth_identity"),"shared growth helper exact");
 check(I.matched_copy.original===U.decl(D.matched_offset.raw,"physical_matched_growing_offset"),"entire prior public offset declaration retained");
 check(U.one(I.matched_copy.replacement,"private theorem physical_matched_growing_offset","theorem physical_matched_growing_offset","private copy inverse")===I.matched_copy.original,"exact private-keyword inverse");
 const blocks=[];function add(kind,name,raw){blocks.push(raw);generated.push({kind,name,raw,pin:H.textPin(raw)});}
 for(const [q,adm]of I.endpoint.rows){
  for(const [term,tag]of [["(i+1)","current"],["(i+2)","after"]]){
   add("back_bit","hBackBit_"+q+"_"+tag,"  have hBackBit_"+q+"_"+tag+" : backCarry "+q+" (N+1) "+term+"≤1 := back_bit "+q+" (N+1) "+term+" "+adm+"\n");
   add("low_bit","hLowBit_"+q+"_"+tag,"  have hLowBit_"+q+"_"+tag+" : carry "+q+" "+term+"≤1 := low_bit "+q+" (N+1) "+term+" "+adm+" (by omega)\n");
  }
  add("coefficient","hCoeff_"+q,"  have hCoeff_"+q+" : "+q+" (i+1)≤18 := "+adm+".2.2.1 (i+1) (by omega)\n");
  add("low_bounds","hLow_"+q,"  have hLow_"+q+" :\n      10*carry "+q+" (i+2)≤"+q+" (i+1)+carry "+q+" (i+1) ∧\n      "+q+" (i+1)+carry "+q+" (i+1)≤10*carry "+q+" (i+2)+9 := by\n    simpa only [hStepIndex] using (low_bounds "+q+" (i+1))\n");
  add("back_bounds","hBack_"+q,"  have hBack_"+q+" :\n      10*backCarry "+q+" (N+1) (i+1)≤"+q+" (i+1)+backCarry "+q+" (N+1) (i+2) ∧\n      "+q+" (i+1)+backCarry "+q+" (N+1) (i+2)≤10*backCarry "+q+" (N+1) (i+1)+9 := by\n    simpa only [hStepIndex] using (back_bounds "+q+" (N+1) (i+1) "+adm+" (by omega))\n");
  add("column","hColumn_"+q,"  have hColumn_"+q+" :\n      output "+q+" (i+1)+10*carry "+q+" (i+2)="+q+" (i+1)+carry "+q+" (i+1) := by\n    simpa only [hStepIndex] using (column_equation "+q+" (i+1))\n");
 }
 for(const[q,next,adm,clock,map]of I.endpoint.edges)add("nongrowth","hStep_"+q,"  have hStep_"+q+" := ng_relation "+q+" (N+1) (i+1) "+adm+" (by omega) "+clock+"\n  rw [hStepIndex,"+map+"] at hStep_"+q+"\n");
 const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
 const opens="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n\n";
 const source="import "+I.foundation+"\n\n"+options+"namespace "+I.module+"\n\n"+opens+helpers.map(h=>h.raw).join("\n")+"\n"+I.matched_copy.replacement+"\n"+I.scalar+"\n"+I.endpoint.header+I.endpoint.start+blocks.join("")+I.endpoint.finish+"\nend "+I.module+"\n";
 const sig=U.signature(source,I.endpoint.name),full=I.module+"."+I.endpoint.name;
 const audit="import "+I.module+"\n\n"+opens.replace("open Direct196Nongrowth\n","open P196.Direct196Nongrowth\n")+"example "+sig.source_type+" := by\n  exact @"+full+" "+sig.names.join(" ")+"\n\n#print axioms "+full+"\n";
 check(sig.names.length===31&&I.endpoint.arity===31,"full31 exact");
 check(sig.names.join(" ")==="m k j c b f N i hm hk hj hc hb hRoom hMGrow hKNG hJNG hCNG hBNG hMK hMKNext hKJ hJC hCB hBF hPrevious hLowM hPreviousBack hK hLowNext hBackNext","full caller order");
 check(U.signature(audit,"","example").source_type===sig.source_type,"complete literal imported type");
 check(audit.includes("exact @"+full+" "+sig.names.join(" ")+"\n"),"all31 imported arguments applied");
 check((source.match(/^import /gm)||[]).length===1&&source.startsWith("import P196.Foundations.LychrelDigitSums\n"),"Foundation-only closure");
 check(!source.includes("#print")&&(audit.match(/#print axioms/g)||[]).length===1,"source0 audit1 report convention");
 check(audit.includes("open P196.Direct196Nongrowth\n"),"qualified audit namespace");
 check(U.balanced(source)&&U.balanced(audit),"source and full audit delimiters");
 check(!/\bsorry\b|\badmit\b|\bsorryAx\b|\bunsafe\b|native_decide|\baxiom\b|\bby_contra\b/.test(source),"ordinary proof source");
 for(const h of helpers)check(U.decl(source,h.name)===h.raw,"literal helper "+h.name);
 check(source.includes(I.matched_copy.replacement),"entire exact offset proof reused");
 for(const g of generated){
  check(source.includes(g.raw),"complete next-index specialization "+g.name);
  if(["low_bounds","back_bounds","column"].includes(g.kind))check(g.raw.includes("simpa only [hStepIndex]"),"explicit next-index normalization "+g.name);
  if(g.kind==="nongrowth")check(g.raw.includes("rw [hStepIndex,"),"explicit next-map normalization "+g.name);
  if(g.kind==="back_bit")check(!g.raw.includes("(by omega)"),"exact four-argument reflected helper "+g.name);
 }
 check(I.endpoint.start.includes("m N i 9 6 1 hm"),"current existing offset specialization9/6/1");
 check(I.endpoint.finish.includes("m N (i+1) 6 3"),"following existing offset specialization6/3");
 check(I.endpoint.start.includes("hRoom.2")&&sig.binderText.includes("0<i ∧ i+1<N"),"next M room explicit");
 check(I.endpoint.start.includes("rw [hPreviousIndex,hMKNext]"),"actual adjacent growing map normalized");
 check(I.endpoint.finish.includes("hMKNext.trans hKNine"),"same nine output passed to existing offset");
 check(I.endpoint.finish.includes("simpa only [hStepIndex] using hFollowing.2"),"next matched carry normalized");
 check((I.scalar.match(/by_cases/g)||[]).length===1,"one explicit Nat scalar partition");
 check(!I.scalar.includes("Nat → Nat"),"new arithmetic is scalar Nat");
 check(sig.returnType.includes("m i=6")&&sig.returnType.includes("m i=15")&&sig.returnType.includes("m (i+1)=3")&&sig.returnType.includes("m (i+1)=12"),"all four matched coefficient alternatives retained");
 check(!sig.returnType.includes("backCarry m N (i+2)="),"M after-next reflected bit stays free");
 check(sig.returnType.includes("[1,1,0,0]")&&sig.returnType.includes("[0,0,1,1]"),"entire nine frame reproduced");
 const frameRows=[];let attempts=0;
 const bit=[0,1],backOK=(x,b,n)=>10*b<=x+n&&x+n<=10*b+9,valid=x=>0<=x&&x<=18;
 for(const k of I.data.following_K_domain)for(const bk of bit)for(const bj of bit)for(const bc of bit)for(const bb of bit){
  attempts++;if(!backOK(k,0,bk))continue;
  const lk=Math.floor((k+1)/10),j=2*k+1+bk-10*lk;
  if(!valid(j)||!backOK(j,0,bj))continue;
  const lj=Math.floor((j+1)/10),c=2*j+1+bj-10*lj;
  if(!valid(c)||!backOK(c,1,bc))continue;
  const lc=Math.floor(c/10),b=2*c+bc-10*(lc+1);
  if(!valid(b)||!backOK(b,1,bb))continue;
  const lb=Math.floor(b/10),f=2*b+bb-10*(lb+1);if(!valid(f))continue;
  const row={values:[k,j,c,b,f],next_low:[lk,lj,lc,lb],next_back:[bk,bj,bc,bb]};
  check(U.json(row)===U.json(I.data.expected_row),"new unique following row "+frameRows.length);
  frameRows.push(row);
 }
 check(attempts===80&&frameRows.length===1,"all80 new local scalar candidates and unique row");
 const matchedRows=[];
 for(const beta of bit)for(const gamma of bit)for(const delta of bit){
  const mi=6+9*beta,mn=3+9*gamma,ki=((mi+1)%10)+18+beta-10,kn=((mn+beta)%10)+mi+gamma-10*beta;
  check(ki===15&&kn===9,"exact two matched balances "+beta+gamma+delta);
  check(Math.floor((mi+1)/10)===beta&&Math.floor((mn+beta)/10)===gamma,"exact matched lower bits "+beta+gamma+delta);
  check(backOK(mi,beta,gamma)&&backOK(mn,gamma,delta),"free after-next reflected bit "+beta+gamma+delta);
  matchedRows.push({M_current:mi,M_following:mn,K_current:ki,K_following:kn,M_low:[1,beta,gamma],M_back:[1,beta,gamma,delta]});
 }
 check(matchedRows.length===8,"both current and following M phases with both free after-next bits");
 for(const[n,s]of [
 ["reuse","The two matched-offset applications reuse the entire previously reviewed declaration and its three literal helper bodies, with only a private keyword added."],
 ["current-phase","The existing base9/offset6/h1 theorem gives current M6/15 with actual reflectedM0/1 and next lowerM equal to that same bit."],
 ["next-lower","The following growing equation and matched current M identity give Knext+current reflectedM=outputMnext+6+next reflectedM, hence Knext>=5."],
 ["next-upper","Actual reflectedKnext zero bounds Knext by9. No added K lower or upper caller appears."],
 ["small-exit","If Knext were5..8, its incoming lowerone would give next lowerzero and the actual K-to-J equation would force Jnext>=11, contradicting reflectedJnext zero."],
 ["nine-chain","Thus Knext=9; the four actual nongrowing balances force J,C,B,Fnext allnine."],
 ["carry-frame","The complete outgoing K/J/C/B lower1100 and reflected0011 frame repeats at the following cut."],
 ["following-phase","The existing base6/offset3 theorem on the same M and next map gives following M3/12, next reflectedM0/1 and after-next lowerM matching that same bit."],
 ["free-M","Neither current M phase is discarded. The after-next reflectedM bit is unrestricted; eight local balance assignments demonstrate both free values without claiming whole-word realization."],
 ["room","The generic caller states 0<i and i+1<N explicitly. Any actual24 composition must supply this room internally from its retained history."],
 ["scope","This is a generic necessary point, not an actual196 occurrence, an infinite corridor, a first-hit claim, or a new actual24 hypothesis."],
 ["ownership","The current issue's bounded latest-page check and Direct386 ownership confirmation found no overlapping exact point in the checked scope; no global absence claim is made."],
 ["audit","The complete full31 imported example applies every argument and prints one axiom report; source prints none."],
 ["status","Source-only/uncompiled author construction. New local scalar balances only; no old graph/census, old proof suite, host, native, ref or actual24 edit."]
 ])note(n,s);
 const O={source,audit};
 O.metadata=U.json({schema:"p196-source-endpoints-v1",status:I.status,module:I.module,source:H.textPin(source),audit:H.textPin(audit),endpoints:[{name:I.endpoint.name,fully_qualified_name:full,argument_count:31,arguments:sig.names,statement:sig.source_type,literal_audit:audit}],source_print_axioms:0,imported_audit_print_axioms:1});
 O.data=U.json({schema:"p196-support-224-local-balances-v1",scope:"Complete new four-NG point projection and direct checks of the two held matched-offset specializations. No full realization claim.",attempts,frameRows,matchedRows});
 O.provenance=U.json({schema:"p196-support-224-provenance-v1",dependencies:I.dependencies.map(({id,module,pin})=>({id,module,pin})),helpers:helpers.map(h=>({name:h.name,source:D[h.id].pin,pin:H.textPin(h.raw)})),matched_offset_copy:{original_pin:H.textPin(I.matched_copy.original),copy_pin:H.textPin(I.matched_copy.replacement),inverse:"Remove the single added private keyword; entire declaration/header/proof then equals the held source."},generated,ownership:I.ownership,history:I.history});
 O.report=U.json({schema:"p196-support-224-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,findings_detail:findings,generated_blocks:generated.length,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,old_census:0,old_suite:0,actual24_edits:0}});
 return O;
}
return build(input);
