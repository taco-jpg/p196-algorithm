function buildModularPhase(I){
const U=(function(){const sha256=function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }
return {declarations,pin,args};})();

function signature(source,name,example=false){
 const marker=example?"example":"theorem "+name,re=new RegExp("^"+marker+"\\b","m"),m=re.exec(source);if(!m)throw Error("Missing declaration "+marker);
 const start=m.index,after=start+m[0].length,stack=[],close={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
 for(let p=after;p<source.length;p++){const c=source[p];if(!stack.length&&source.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Header delimiter "+marker+" at "+p);}
 if(colon<0||end<0)throw Error("Incomplete header "+marker);
 return{header:source.slice(start,end),binders:source.slice(after,colon),type:source.slice(after,end).trim(),result:source.slice(colon+1,end).trim()};
}
function strip(x){x=x.trim();while(x.startsWith("(")){let d=0,end=-1;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;if(x[i]===")"&&--d===0){end=i;break;}}if(end!==x.length-1)break;x=x.slice(1,-1).trim();}return x;}
function split(x,op){x=strip(x);const stack=[],close={")":"(","]":"[","}":"{"};for(let p=0;p<x.length;p++){const c=x[p];if(!stack.length&&x.startsWith(op,p))return[x.slice(0,p).trim(),x.slice(p+op.length).trim()];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Expression delimiter");}throw Error("Missing top-level "+op);}
function project(x,path){for(const i of path)x=split(x,"∧")[i-1];return strip(x);}
function parseLiteral(s,name){let p=s.indexOf(":=",s.indexOf("def "+name));p=s.indexOf("[",p);function ws(){while(p<s.length&&/\s/.test(s[p]))p++;}function read(){ws();const c=s[p];if(c==="["||c==="("){const e=c==="["?"]":")";p++;const a=[];ws();while(s[p]!==e){a.push(read());ws();if(s[p]===",")p++;else if(s[p]!==e)throw Error("Literal separator");ws();}p++;return a;}const m=/^\d+/.exec(s.slice(p));if(!m)throw Error("Nonliteral table");p+=m[0].length;return +m[0];}return read();}
function subst(s,map){return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,k=>Object.prototype.hasOwnProperty.call(map,k)?map[k]:k);}

const X={signature,strip,split,project,parseLiteral,subst};

  const checks=[], findings=[];
  const json=x=>JSON.stringify(x,null,2)+"\n";
  const norm=x=>x.replace(/\s+/g,"");
  function check(name,pass,evidence=null){if(!pass)throw Error(name);checks.push({name,pass:true,evidence});}
  function equal(name,a,b){check(name,a===b,{actual:typeof a==="string"&&a.length>350?U.pin(a):a,expected:typeof b==="string"&&b.length>350?U.pin(b):b});}
  function same(name,a,b){equal(name,norm(a),norm(b));}
  function contains(name,s,t){check(name,s.includes(t),t.length<300?t:U.pin(t));}
  function one(s,a,b,name){check(name+" occurrence",s.split(a).length===2,U.pin(a));return s.replace(a,b);}
  function mul(a,b){return a.reduce((s,v,k)=>s+v*b[k],0);}
  function words(s){const out=[];let start=-1,st=[];const C={")":"(","]":"[","}":"{"};for(let p=0;p<=s.length;p++){let c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Argument delimiter");if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;}}if(st.length)throw Error("Argument unclosed");return out;}
  function ex(s){s=X.strip(s);if(!s.startsWith("∃ "))throw Error("Expected existential");let st=[],C={")":"(","]":"[","}":"{"};for(let p=2;p<s.length;p++){const c=s[p];if(!st.length&&c===",")return {binders:s.slice(2,p).trim(),body:s.slice(p+1).trim()};if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Existential delimiter");}throw Error("Existential end");}
  function chain(s){const out=[];for(;;){const term=X.strip(s);if(/^(?:∀|∃)\s/.test(term)){out.push(term);return out;}let p;try{p=X.split(term,"∧");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(term);return out;}let arrow=null;try{arrow=X.split(term,"→");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;}if(arrow&&arrow[0].length<p[0].length){out.push(term);return out;}out.push(X.strip(p[0]));s=p[1];}}
  function theoremBlock(src,name){const re=new RegExp("^(?:private )?theorem "+name+"\\b","m"),m=re.exec(src);if(!m)throw Error("Theorem "+name);const tail=src.slice(m.index),next=/\n(?:private theorem|theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
  function binders(header,name){const sig=header.slice(header.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const start=p,st=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Binder");}while(st.length&&p<sig.length);const inner=sig.slice(start+1,p-1),ix=inner.indexOf(":");for(const n of inner.slice(0,ix).trim().split(/\s+/))out.push({name:n,type:inner.slice(ix+1).trim()});}return out;}


  equal("input schema",I.schema,"p196-modular-phase-source-input-v1");
  equal("exact Foundation",U.pin(I.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  equal("exact saved finite report",U.pin(I.seed_report).git_blob,"0d4c8fc86294ccd7282f6dd7f4ec9fedd439d23c");
  const R=JSON.parse(I.seed_report);equal("one saved witness",R.witnesses.length,1);
  const w=R.witnesses[0];equal("thirteen saved integers",w.integers.length,13);equal("thirteen saved rows",w.rows.length,13);
  equal("exact starting seed",w.integers[0],I.exact_seed);equal("exact final current",w.integers[12],I.expected_current);
  const expected9=[7,5,1,2,4,8],expected99=[88,77,55,11,22,44];
  equal("six expected modulo9 phases",JSON.stringify(I.expected_nine),JSON.stringify(expected9));
  equal("six expected late modulo99 phases",JSON.stringify(I.expected_ninety_nine),JSON.stringify(expected99));
  const phaseTable=expected9.map((n,i)=>{
    equal("six-phase doubling "+i,(2*n)%9,expected9[(i+1)%6]);
    equal("late residue matches modulo9 "+i,expected99[i]%9,n);
    equal("late residue divisible by11 "+i,expected99[i]%11,0);
    equal("late residue doubles at either width "+i,(2*expected99[i])%99,(11*expected99[i])%99);
    equal("late residue next phase "+i,(2*expected99[i])%99,expected99[(i+1)%6]);
    return {time_mod6:i,mod9:n,mod11:0,mod99:expected99[i]};
  });
  const rows=w.rows.map((row,i)=>{
    equal("saved integer row binding "+i,row.integer,w.integers[i]);
    const n=BigInt(w.integers[i]),q=row.q;
    equal("saved folded width "+i,q.length,row.width);
    const mods={mod3:Number(n%3n),mod9:Number(n%9n),mod11:Number(n%11n),mod99:Number(n%99n)};
    equal("saved integer modulo9 phase "+i,mods.mod9,expected9[i%6]);
    equal("saved integer modulo11 "+i,mods.mod11,0);
    equal("saved integer modulo99 phase "+i,mods.mod99,expected99[i%6]);
    check("saved integer nonmultiple3 "+i,mods.mod3!==0);
    let folded=0n,pow=1n;for(const a of q){folded+=BigInt(a)*pow;pow*=10n;}
    const foldedMods={mod9:Number(folded%9n),mod11:Number(folded%11n),mod99:Number(folded%99n)};
    equal("saved folded modulo9 successor phase "+i,foldedMods.mod9,expected9[(i+1)%6]);
    equal("saved folded modulo11 "+i,foldedMods.mod11,0);
    equal("saved folded modulo99 successor phase "+i,foldedMods.mod99,expected99[(i+1)%6]);
    return {index:i,name:row.name,integer:String(n),width:row.width,...mods,folded_value:String(folded),folded_moduli:foldedMods};
  });
  const nums="(["+w.integers.join(",")+"] : List Nat)";
  const list=xs=>"["+xs.join(",")+"]";
  const certificate="theorem finite_history_modular_values :\n"+
    "    "+nums+".map (fun n => n % 3) = "+list(rows.map(x=>x.mod3))+" ∧\n"+
    "    "+nums+".map (fun n => n % 9) = "+list(rows.map(x=>x.mod9))+" ∧\n"+
    "    "+nums+".map (fun n => n % 11) = "+list(rows.map(x=>x.mod11))+" ∧\n"+
    "    "+nums+".map (fun n => n % 99) = "+list(rows.map(x=>x.mod99))+" := by\n  decide";
  const source=one(I.source_template,"__FIXED_MODULAR_CERTIFICATE__",certificate,"fixed modular certificate");
  const module="P196.Direct196Nongrowth.Actual196ModularPhase";
  const names=["actual196_residue_nine","late_actual196_residue_ninety_nine","actual_X_modular_transport","finite_seed_actual_time_phase","finite_history_modular_values"];
  const arities=[1,2,5,3,0];
  function header(n){const block=theoremBlock(source,n),i=block.indexOf(" := by");if(i<0)throw Error("Header "+n);return block.slice(0,i).trimEnd();}
  const endpoints=names.map((name,i)=>{
    const h=header(name),bs=binders(h,name);equal("endpoint arity "+name,bs.length,arities[i]);
    return {name:module+"."+name,arguments:bs.map(x=>x.name),argument_count:bs.length,complete_public_header:h};
  });
  let audit="import "+module+"\nopen DecimalDigits FoldedDecimal\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
  for(const e of endpoints){
    const name=e.name.slice(module.length+1);
    audit+=e.complete_public_header.replace("theorem "+name,"example").replace(/\bnineResidue\b/g,module+".nineResidue").replace(/\bninetyNineResidue\b/g,module+".ninetyNineResidue")+" := by\n  exact "+e.name+(e.arguments.length?" "+e.arguments.join(" "):"")+"\n\n#print axioms "+e.name+"\n\n";
  }
  const apiNames=["step_mod9","orbit_mod11_eq_zero_of_six_le","step_eq_word_value","step_mod99","step_mod_of_dvd99"];
  const apis=apiNames.map(name=>{
    const raw=theoremBlock(I.foundation,name);check("public reused Foundation "+name,raw.startsWith("theorem "+name));
    return {name,body:raw};
  });
  contains("reuse exact modular step",source,"rw [Lychrel196.step_mod9, Nat.mul_mod, ih]");
  contains("reuse uniform late11",source,"AstraModular.orbit_mod11_eq_zero_of_six_le 196 t (by decide) ht");
  contains("reuse actual folded-step representation",source,"have hStep := step_eq_word_value");
  contains("SAME canonical ancestor domain",source,"(hx : Canonical (Lychrel196.orbit 196 (t-12)) x T)");
  contains("late guard applies at ancestor",source,"(ht : 18≤t)");
  contains("twelve-step phase identity",source,"have hPhase : (t-12)%6=t%6 := by omega");
  contains("folded next-time phase identity",source,"have hFollowingPhase : (t-11)%6=(t+1)%6 := by omega");
  contains("seed is only a conditional orbit premise",source,"(hX : Lychrel196.orbit 196 (t-12) =\n      "+I.exact_seed+")");
  contains("six-step cycle ordinary proof",source,"all_goals simp [nineResidue,hNext,h]");
  contains("finite arithmetic ordinary kernel decide",source,"theorem finite_history_modular_values");
  check("no prohibited proof escape",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(source));
  equal("sole accepted Foundation import",source.split("\n").filter(s=>s.startsWith("import ")).join("\n"),"import P196.Foundations.LychrelDigitSums");
  equal("source contains five public endpoints",[...source.matchAll(/^theorem /gm)].length,5);
  const manifest={schema:"p196-modular-phase-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module,source:U.pin(source),audit:U.pin(audit),endpoints,foundation:U.pin(I.foundation),native_runs:0};
  const data={schema:"p196-fixed-thirteen-modular-data-v1",status:"FIXED_SAVED_ROWS_ONLY",seed_report:U.pin(I.seed_report),phase_table:phaseTable,rows,necessary_current_time_phase:0,
    required_current_time_lower_bound_for_late_mod99:18,interpretation:"If the exact supplied integer X is the actual196 ancestor at t-12, then t%6=0. Every saved integer and folded value has the corresponding necessary residue. This does not imply actual196 reachability.",
    no_graph_or_reverse_add_reexecution:true,native_runs:0};
  findings.push(
    "The complete Foundation supplies step_mod9 and the uniform late modulo11 theorem; no separately bound all-time actual196 six-phase API was held.",
    "The new modulo9 theorem iterates the accepted modular step. The six-phase calculation is elementary residue arithmetic, not a word or graph census.",
    "Combining that cycle with the accepted late modulo11 equality gives the unique late modulo99 cycle88,77,55,11,22,44.",
    "The canonical ancestor theorem uses SAME x/T at actual time t-12 and its exact numeric value equation; no witness is reselected.",
    "The folded value is tied to the next actual iterate through the accepted step_eq_word_value theorem.",
    "The t>=18 guard is exactly sufficient to apply the accepted t>=6 modulo11 theorem at t-12; no width or clock premise is added to this modular lemma.",
    "The seed has modulo3=1, modulo9=7, modulo11=0 and modulo99=88. It is not rejected by these original196 necessities.",
    "If this exact seed occurs at t-12, the modulo9 cycle forces the same current time t to be0 modulo6.",
    "The thirteen saved integers satisfy the corresponding modulo3/9/11/99 rows; the fixed literal Lean certificate proves only that modular arithmetic.",
    "Saved folded coefficient values also satisfy the successor residue phases in the DATA calculation. Full finite-history/canonical certification remains owned separately by Support.",
    "No new reverse-add orbit or graph search was run, and no certificate of the stored history was rerun.",
    "All new Lean sources are uncompiled. This packet asserts necessary arithmetic constraints and modular compatibility only, never actual196 reachability."
  );
  const report={schema:"p196-modular-phase-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",passed:checks.length,findings,checks,source:U.pin(source),audit:U.pin(audit),
    seed_report:U.pin(I.seed_report),input_scope:I.scope,phase_table:phaseTable,api_bodies:apis,full_endpoint_table:endpoints,
    no_independent_peer_claim:true,native_runs:0,host_runs:0,provider_original_acquisitions:0,ref_mutations:0};
  return {source,audit,endpoints:json(manifest),data:json(data),report:json(report)};

}
