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




function buildActualMatchedFollowing(X) {
  const checks=[];
  function ok(name,value,detail){if(!value)throw Error(name+(detail?": "+detail:""));checks.push({name,pass:true,...(detail?{detail}:{})});}
  const D=X.dependencies;
  for(const [name,d] of Object.entries(D)) {
    const p=H.textPin(d.raw);
    for(const k of ["bytes","sha256","git_blob"])ok("dependency "+name+" "+k,p[k]===d.source_pin[k]);
  }
  const parent=U.signature(D.parent.raw,X.parent_endpoint);
  const names=parent.names.join(" ");
  ok("exact original24 arguments",parent.names.length===24);
  ok("original24 order",names==="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent");
  const alias={mm:"(columnSum m N)",kk:"(columnSum k K)",jj:"(columnSum j J)",cc:"(columnSum c C)",bb:"(columnSum b B)",ff:"(columnSum f U)"};
  const replace=s=>U.replaceNames(s,alias);
  const six=replace("kk 8=6 ∧ jj 8=13 ∧ cc 8=7 ∧ bb 8=15+backCarry cc (N+1) 9 ∧\n      ff 8=10+2*backCarry cc (N+1) 9+backCarry bb (N+1) 9 ∧\n      carry kk 9=0 ∧ carry jj 9=1 ∧ carry cc 9=0 ∧ carry bb 9=1 ∧\n      backCarry kk (N+1) 9=0 ∧ backCarry jj (N+1) 9=1");
  const mExit=replace("(mm 8=0 ∧ backCarry mm N 8=0 ∧ carry mm 9=0) ∨\n      (mm 8=9 ∧ carry mm 9=1 ∧ backCarry mm N 8=1 ∧ backCarry mm N 9=1)");
  const followingSig=U.signature(D.following.raw,"cut_eight_sixth_family_following");
  const fourSig=U.signature(D.matched.raw,"matched_fourth_following_impossible");
  const fiveSig=U.signature(D.matched.raw,"matched_fifth_following_tightens_bounds");
  const jointSig=U.signature(D.joint.raw,"actual_seventh_joint_residual_constraints");
  const highSig=U.signature(D.high.raw,"high_exit_older_following_bounds");
  for(const [name,sig,n]of[["following",followingSig,26],["matched4",fourSig,29],["matched5",fiveSig,28],["joint",jointSig,8],["high",highSig,14]])ok("complete supplier arity "+name,sig.names.length===n);
  const concrete={m:alias.mm,k:alias.kk,j:alias.jj,c:alias.cc,b:alias.bb,f:alias.ff};
  const followingType=U.replaceNames(followingSig.returnType,concrete);
  const fiveType=U.replaceNames(fiveSig.returnType,{...concrete,i:"9"});
  const jointType=U.replaceNames(jointSig.returnType,{W:"U"});
  const highType=replace("((ff 7=14 ∨ ff 7=16) → 1≤ff 8) ∧\n    (ff 7=17 → ff 8≤16)");
  const remaining=replace("ff 9=6 ∨ ff 9=7 ∨ ff 9=8 ∨ ff 9=9 ∨ ff 9=11 ∨\n        ff 9=14 ∨ ff 9=15 ∨ ff 9=16 ∨ ff 9=17 ∨ ff 9=18");
  const tightPrefix=replace("kk 9=5 ∧ (mm 9=5 ∨ mm 9=14) ∧\n        mm 9=5+9*backCarry mm N 9 ∧ (mm 8=9 → mm 9=14)");
  const stopEightType="("+six+") ∧\n    ("+mExit+") ∧\n    ("+followingType+") ∧\n    ("+replace("ff 8=10")+" →\n      "+tightPrefix+" ∧\n      ("+fiveType+") ∧\n      ("+remaining+") ∧\n      ("+replace("ff 9=18 → mm 8=0")+"))";
  const additions=replace("ff 7≤17")+" ∧\n    ("+jointType+") ∧\n    ("+highType+") ∧\n    (matchedStop=8 →\n      "+stopEightType+")";
  function palSpan(s) {
    const start=s.lastIndexOf("(Palindrome (orbit 196 (t+7)) →");
    if(start<0)throw Error("last SAME palindrome implication absent");
    let depth=0,end=-1;
    for(let i=start;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")"&&--depth===0){end=i+1;break;}}
    if(end<0)throw Error("unclosed last palindrome implication");
    const old=s.slice(start,end),arrow=old.indexOf("→");
    return {start,end,old,head:old.slice(0,arrow+1),body:old.slice(arrow+1,-1)};
  }
  function append(s,extra) {
    const b=palSpan(s);
    const newer=b.head+" ("+b.body+") ∧\n    "+extra+")";
    return {text:s.slice(0,b.start)+newer+s.slice(b.end),old:b.old,new:newer};
  }
  const srcType=append(parent.returnType,additions);
  ok("whole original24 return inverse",U.one(srcType.text,srcType.new,srcType.old,"source type inverse")===parent.returnType);
  const opts=D.parent.raw.slice(D.parent.raw.indexOf("set_option"),D.parent.raw.indexOf("\nnamespace "));
  const imports=[
    X.parent_module,
    "P196.Direct196Nongrowth.GroupThreeShortStopResidualActual",
    "P196.Direct196Nongrowth.GroupThreeCutEightFollowingFrame",
    "P196.Direct196Nongrowth.GroupThreeCutEightMatchedFollowing",
    "P196.Direct196Nongrowth.GroupThreeHighOlderFollowing"
  ];
  let edges="";
  for(const [i,e]of X.row_edges.entries()) {
    ok("canonical edge "+i+" shift",e.shift===8-i);
    const sh=e.shift,idx=sh-1,q=alias[e.fromAlias],r=alias[e.toAlias];
    edges+="  have "+e.nextStep+" : Canonical (step (orbit 196 (t-"+sh+"))) "+e.to+" "+e.toWidth+" := by\n";
    edges+="    have hTime : orbit 196 (t-"+idx+")=step (orbit 196 (t-"+sh+")) :=\n      same_actual_previous_step t "+sh+" (by decide) (by omega)\n";
    edges+="    simpa only [hTime] using "+e.canonTo+"\n";
    edges+="  have "+e.map+"Raw := same_canonical_next_columns (orbit 196 (t-"+sh+"))\n    "+e.from+" "+e.to+" "+e.fromWidth+" "+e.toWidth+" "+e.canonFrom+" "+e.nextStep+"\n";
    edges+="  have "+e.map+" : ∀ i, i<N+1 → nextColumns "+q+" "+(e.growth?"N":"(N+1)")+" i="+r+" i := by\n";
    edges+="    intro i hi\n    have hMap := "+e.map+"Raw i (by omega)\n";
    edges+="    simpa only ["+e.widthRewrites.join(",")+"] using hMap\n";
    edges+="  have "+e.clock+"Width : nextWidth "+q+" "+(e.growth?"N":"(N+1)")+"=N+1 := by\n";
    edges+="    have hWidth := same_canonical_next_width (orbit 196 (t-"+sh+"))\n      "+e.from+" "+e.to+" "+e.fromWidth+" "+e.toWidth+" "+e.canonFrom+" "+e.nextStep+"\n";
    edges+="    simpa only ["+e.widthRewrites.join(",")+"] using hWidth\n";
    edges+="  have "+e.clock+" : carry "+q+" "+(e.growth?"N":"(N+1)")+"="+(e.growth?"1":"0")+" :=\n";
    edges+=e.growth?"    growing_next_width_carry_one "+q+" N hmA "+e.clock+"Width\n":"    equal_next_width_carry_zero "+q+" (N+1) "+e.clock+"Width\n";
  }
  const proof=replace(X.fragments.proof_open)+edges+replace(X.fragments.proof_middle);
  const helpers=D.canonical_helper.raw+"\n"+X.fragments.new_helpers;
  const source=imports.map(x=>"import "+x).join("\n")+
    "\n\n/-!\nSOURCE_ONLY_UNCOMPILED. Additive original24 consumer. The complete inherited statement, all eight canonical witnesses and the identical matchedStop are retained. Only the existing future-palindrome conclusion is strengthened. Every M/K/J/C/B/F map and growth clock is derived from those SAME canonical adjacent rows and their retained widths. No new caller, selected exit, tail, carry bit or actual occurrence premise is introduced.\n-/\n"+
    opts+"\nnamespace "+X.module+"\n\n"+helpers+
    "\ntheorem "+X.endpoint+parent.binderText+":\n    "+srcType.text+" := by\n"+proof+
    "\n#print axioms "+X.endpoint+"\nend "+X.module+"\n";
  const guard="_root_.Direct196Nongrowth.DoubleLowGuard (s i)\n        (carry s i+carry s (U+4-1-i))\n        (carry v i+carry v (U+4-1-i))";
  const a="(s i)",b="(carry s i+carry s (U+4-1-i))",c="(carry v i+carry v (U+4-1-i))";
  const guardExpanded="("+a+" % 5=0 ∨\n        ("+a+" % 5=1 ∧ 2*"+b+"+"+c+"≤5) ∨\n        ("+a+" % 5=2 ∧ "+b+"=0 ∧ "+c+"≤1) ∨\n        ("+a+" % 5=4 ∧ ("+b+"=2 ∨ ("+b+"=1 ∧ 1≤"+c+"))))";
  ok("one new literal guard occurrence",U.count(additions,guard)===1);
  const auditAdd=U.one(additions,guard,guardExpanded,"literal DoubleLowGuard expansion");
  const audAppend=append(D.parent.audit,auditAdd);
  const parentQName=X.parent_module+"."+X.parent_endpoint,qname=X.module+"."+X.endpoint;
  const oldAuditEnd=":= @"+parentQName;
  const newAuditEnd=":= by\n  intro "+names+"\n  exact "+qname+" "+names;
  let audit=U.one(audAppend.text,"import "+X.parent_module,"import "+X.module,"audit import");
  audit=U.one(audit,oldAuditEnd,newAuditEnd,"fully applied literal audit");
  audit=U.one(audit,"#print axioms "+parentQName,"#print axioms "+qname,"axiom endpoint");
  let inverseAudit=U.one(audit,"import "+X.module,"import "+X.parent_module,"audit inverse import");
  inverseAudit=U.one(inverseAudit,newAuditEnd,oldAuditEnd,"audit inverse application");
  inverseAudit=U.one(inverseAudit,"#print axioms "+qname,"#print axioms "+parentQName,"audit inverse axioms");
  inverseAudit=U.one(inverseAudit,audAppend.new,audAppend.old,"audit inverse appended result");
  ok("complete inherited expanded audit inverse",inverseAudit===D.parent.audit);
  ok("all current public24 binders unchanged",U.signature(source,X.endpoint).binderText===parent.binderText);
  ok("single public theorem",Array.from(source.matchAll(/^theorem /gm)).length===1);
  ok("canonical map helper literal",source.includes(D.canonical_helper.raw));
  ok("five SAME adjacent maps",X.row_edges.length===5&&U.count(proof,"Raw := same_canonical_next_columns")===5);
  ok("five SAME next-width clocks",U.count(proof,"have hWidth := same_canonical_next_width")===5);
  ok("one actual original parent application",U.count(proof,"ActualElevenOlderThirdResidualConstraints."+X.parent_endpoint)===1);
  ok("same eight witnesses returned",U.count(proof,"⟨j, k, m, w, J, K, N, Q, hj, hk, hm, hw,")===2);
  ok("same stop returned",U.count(proof,"⟨matchedStop, hRich, hMid, hAdmF, hPrefixSix,")===2);
  ok("unchanged branch guards",proof.includes("intro hr6 hD5 hThird")&&proof.includes("intro hM11 hGroup hF6"));
  ok("Pal only before additional deductions",proof.indexOf("intro hPal")<proof.indexOf("have hJoint"));
  ok("internal original time bound",proof.includes("numeric196_width_bounds t")&&proof.includes("have ht : 8≤t := by omega"));
  ok("midpoint derives M room",proof.includes("have hN : 14≤N := by omega"));
  ok("actual carry clocks from widths",proof.includes("hMGrowWidth")&&["hKNGWidth","hJNGWidth","hCNGWidth","hBNGWidth"].every(x=>proof.includes(x)));
  ok("ordinary predecessor timing",helpers.includes("LychrelCertificates.orbit_add"));
  ok("actual high14 map at8",proof.includes("(hCB 8 (by omega)) (hBF 8 (by omega))"));
  ok("unguarded rich exit projection",proof.includes("have hPorts := hRich.2.2.2.2.2.1"));
  ok("no selected13 refinement used",!proof.includes("hSelected ")&&!proof.includes("hSelected\n"));
  ok("F7 upper17",srcType.text.includes("(columnSum f U) 7≤17"));
  ok("complete joint8 conclusion retained",srcType.text.includes(jointType));
  ok("complete following26 conclusion retained",srcType.text.includes(followingType));
  ok("complete matched28 conclusion retained",srcType.text.includes(fiveType));
  ok("both M8 phases explicit",srcType.text.includes(mExit));
  ok("phase6 at SAME stop8",proof.includes("hRich.2.2.2.2.2.2.2 hPhase")&&proof.includes("rw [hAtEight]"));
  ok("K4 contradiction consumes actual M10 map",proof.includes("hMGrow hKNG hJNG hCNG hBNG (hMK 10 (by omega))"));
  ok("K4 uses first three actual F9 exclusions",proof.includes("⟨hExcluded.1,hExcluded.2.1,hExcluded.2.2.1⟩ hMatched"));
  ok("matched premise recovered at SAME9",proof.includes("have hMatched : (columnSum m N) 9=(columnSum k K) 9+9*backCarry (columnSum m N) N 9 := by omega"));
  ok("K5 unchanged full28 application",proof.includes("hLow9 hBack9 hK9Five hMatched"));
  ok("F18 only conclusion-side phase exclusion",srcType.text.includes("((columnSum f U) 9=18 → (columnSum m N) 8=0)"));
  ok("new guard fully expanded in audit",audit.includes(guardExpanded)&&!auditAdd.includes("DoubleLowGuard"));
  ok("all24 audit arguments applied",audit.includes("exact "+qname+" "+names));
  ok("no proof holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source.replace(/\/-![\s\S]*?-\//g,"")));
  ok("source option resource limit retained",source.includes("set_option maxHeartbeats 4000000"));
  ok("balanced source",U.balanced(source));
  ok("balanced audit",U.balanced(audit));
  const newAssertions=[
    ["high coefficient upper17",["9","9","y","2+2*x+y","6+2*x+y","10+2*x+y","14+2*x+y","9"]],
  ];
  for(let x=0;x<=1;x++)for(let y=0;y<=1;y++) {
    const fs=[9,9,y,2+2*x+y,6+2*x+y,10+2*x+y,14+2*x+y,9];
    ok("retained eight-exit upper17 at bits "+x+y,fs.every(z=>z<=17));
    ok("retained high exit unique family at bits "+x+y,fs.every((z,i)=>z<14||i===6));
    ok("retained [10,12] selects sixth at bits "+x+y,fs.every((z,i)=>!(10<=z&&z<=12)||i===5));
    ok("tenth exit zero C/B back bits at "+x+y,fs[5]!==10||(x===0&&y===0));
  }
  const sourcePin=H.textPin(source),auditPin=H.textPin(audit);
  const metadata={schema:"p196-single-public-endpoint-v1",module:X.module,source_path:"ActualElevenOlderThirdMatchedFollowing.lean.txt",audit_path:"ImportedAudit.lean.txt",source:sourcePin,audit:auditPin,endpoints:[{name:X.endpoint,fully_qualified_name:qname,argument_count:24,argument_names:parent.names,statement:U.signature(source,X.endpoint).source_type}],status:X.status,imports,dependencies:Object.fromEntries(Object.entries(D).map(([k,d])=>[k,{...d.source_pin,...(d.packet?{packet:d.packet}:{}),...(d.reproduction?{reproduction:d.reproduction}:{}),...(d.peer?{peer:d.peer}:{}),...(d.status?{status:d.status}:{})}]))};
  const findings=[
    "The original24 caller list is byte-identical. The parent statement and entire expanded audit are recovered exactly by the recorded result inverses.",
    "The original eight canonical witnesses j/k/m/w/J/K/N/Q and matchedStop are returned, with no reselection.",
    "All extra conclusions remain inside the existing future-palindrome implication and original r6/D5/third-prefix/M11/group3/F6 guards.",
    "The unguarded rich eight-family exit disjunction is used. The unrelated selected13 exit refinement is retained but never applied.",
    "The SAME canonical adjacent M/K/J/C/B/F rows give all five column maps and all one-growth/four-nongrowth clocks.",
    "Actual numeric width bounds and the retained midpoint derive the time and column10 room requirements internally.",
    "Canonical reflected carry bits bound F at the matchedStop by17; the existing stop7/8 split gives F7≤17.",
    "Root's full joint8 residual statement is returned literally, including all six F9 exclusions and the complete F7=10/11 Q/S frame.",
    "The high-family14 point is instantiated with the SAME C/B maps and low8 carries, excluding (14,0),(16,0),(17,17),(17,18).",
    "At stop8 the unguarded exit table and actual interval10..12 select precisely the sixth family.",
    "Both M8=0 and M8=9 phase6 alternatives are retained before any later conditional conclusion.",
    "The complete existing26 following frame is returned for all F8=10/11/12 alternatives.",
    "Only at F8=10 are C/B back9 derived zero; the actual matched M9 relation follows from the complete26 frame.",
    "The exact29 contradiction excludes K9=4 using the additional SAME M→K column10 map and the actual F9≠1,3,4 facts.",
    "The full28 K9=5 conclusion is preserved, with B9 in2..8, F9 in6..18 and all next-column carry restrictions.",
    "The actual six F9 exclusions reduce the displayed remaining F9 set to6,7,8,9,11,14,15,16,17,18.",
    "F9=18 gives M9=5 and therefore M8=0; no unconditional deletion of the M8=9 phase occurs.",
    "The new DoubleLowGuard occurrence is definition-expanded in the audit, and all24 arguments are applied explicitly.",
    "Author DATA verifies construction, exact APIs and finite application arithmetic; it is not a Lean compilation or independent proof check.",
    "No old census, source producer, native execution, host operation, original acquisition, ref mutation or admission is performed."
  ];
  const provenance={schema:"p196-actual24-same-witness-additive-inverses-v1",parent_source:D.parent.source_pin,parent_audit:D.parent.audit_pin,source:sourcePin,audit:auditPin,source_type_delta:{old:srcType.old,new:srcType.new},audit_delta:{old:audAppend.old,new:audAppend.new,old_application:oldAuditEnd,new_application:newAuditEnd},canonical_helper:D.canonical_helper.source_pin,row_edges:X.row_edges,construction_history:X.construction_history,guard_expansion:{old:guard,new:guardExpanded},scope:X.scope};
  const report={schema:"p196-author-actual24-matched-following-check-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:sourcePin,audit:auditPin,checks_passed:checks.length,findings_count:findings.length,checks,findings,dependency_statuses:metadata.dependencies};
  return {source,audit,metadata:U.json(metadata),provenance:U.json(provenance),report:U.json(report)};
}
return buildActualMatchedFollowing(INPUT);
