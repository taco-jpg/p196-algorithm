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

  function block(src,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(src);if(!m)throw Error("Missing "+name);const tail=src.slice(m.index),next=/\n(?:private )?(?:theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
  function signature(src,name,example=false){
    const marker=example?"example":"theorem "+name,m=new RegExp("^"+marker+"\\b","m").exec(src);
    if(!m)throw Error("Missing "+marker);
    const start=m.index,after=start+m[0].length,stack=[],C={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
    for(let p=after;p<src.length;p++){
      const c=src[p];
      if(!stack.length&&/^:=\s*by\b/.test(src.slice(p))){end=p;break;}
      if(!stack.length&&colon<0&&c===":")colon=p;
      if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Header delimiter "+marker);
    }
    if(colon<0||end<0)throw Error("Incomplete "+marker);
    return{header:src.slice(start,end),binders:src.slice(after,colon),result:src.slice(colon+1,end).trim(),type:src.slice(after,end).trim()};
  }
  function binders(h,name){const sig=h.slice(h.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const st=p,stack=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Binder delimiter");}while(stack.length);const inner=sig.slice(st+1,p-1),at=inner.indexOf(":");for(const n of inner.slice(0,at).trim().split(/\s+/))out.push({name:n,type:inner.slice(at+1).trim()});}return out;}
  function chain(s){const out=[];for(;;){let p;try{p=X.split(s,"∧");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}out.push(X.strip(p[0]));s=p[1];}}
  function words(s){let start=-1,stack=[],out=[];const C={")":"(","]":"[","}":"{"};for(let p=0;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Call delimiter");if(/\s/.test(c)&&!stack.length&&start>=0){out.push(s.slice(start,p));start=-1;}}if(stack.length)throw Error("Unclosed call");return out;}

const H={signature,block,binders,chain,words};

function reviewSevenThirteenActualImpossible(raw){
 const input=JSON.parse(raw),f=input.files,checks=[],findings=[];
 const Q=s=>s.replace(/\s+/g,""),C=(id,ok,e)=>{if(!ok)throw Error(id+": "+JSON.stringify(e));checks.push({id,status:"PASS",...(e===undefined?{}:{evidence:e})});};
 const eq=(id,a,b)=>C(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b}),has=(id,s,t)=>C(id,Q(s).includes(Q(t)),{required:t});
 const pins={source:"f1d67e4feb3fad86c3319c3f15ee0c99f4bc186a",audit:"3e4af83308f2168bc5380d7c993af6df369db691",metadata:"f63bdfb48e834d365a3451a6329aa387d38309d5",actualSupplier:"a0702701832fe640cdee7cf03cb1429f87ed06cb",physicalSupplier:"e7ff55f3283b44420169b0b65a574f5e663fb715",actualPeer:"82ab762573b3b4114336a88f16baf590307a2f57",actualPeerRepro:"ccfcbcc584d8efaf4f4e71bdf98644d7c76591d7",physicalPeer:"cbd7b98c26cbe56bab232f4d851062a551769d0e",physicalPeerRepro:"388f8a243890afd87e2dec741f02ce7f1cbd50b1",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2"};
 eq("input.schema",input.schema,"p196-independent-seven-thirteen-actual-impossible-input-v1");eq("input.complete_files",Object.keys(f).sort(),Object.keys(pins).sort());
 for(const[k,id]of Object.entries(pins)){eq("pin."+k,U.pin(f[k].raw),f[k].pin);eq("authority."+k,f[k].pin.git_blob,id);}
 const s=f.source.raw,a=f.audit.raw,m=JSON.parse(f.metadata.raw),name="actual_seventh_exit_thirteen_impossible",sig=H.signature(s,name),bs=H.binders(sig.header,name),proof=H.block(s,name);
 const an="actual_seventh_thirteen_correlated_restriction",pn="seven_thirteen_future_guard_obstruction",as=H.signature(f.actualSupplier.raw,an),ps=H.signature(f.physicalSupplier.raw,pn),ab=H.binders(as.header,an);
 eq("public.full7",bs.length,7);eq("public.names",bs.map(x=>x.name),["t","W","f","ht","hf","hRoom","hPrefix"]);
 eq("public.parent_callers_minus_hPal",bs.map(x=>({name:x.name,type:Q(x.type)})),ab.slice(0,7).map(x=>({name:x.name,type:Q(x.type)})));
 eq("public.removed_parent_palindrome",ab[7].name,"hPal");eq("public.same_future_result",Q(sig.result),"¬"+Q(ab[7].type));
 eq("public.count",(s.match(/^theorem /gm)||[]).length,1);eq("private.count",(s.match(/^private /gm)||[]).length,0);
 eq("imports",s.match(/^import .+$/gm),["import P196.Direct196Nongrowth.GroupThreeSevenThirteenActual"]);
 has("transitive_current_physical_import",f.actualSupplier.raw,"import P196.Direct196Nongrowth.GroupThreeSevenThirteenFuture");
 has("source.scope",s,"open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
 has("source.actual_scope",s,"open Direct196Nongrowth");has("source.autoImplicit",s,"set_option autoImplicit false");
 has("source.async",s,"set_option Elab.async false");has("source.heartbeat",s,"set_option maxHeartbeats 4000000");
 C("source.no_bypass",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 eq("metadata.source",m.source,f.source.pin);eq("metadata.audit",m.audit,f.audit.pin);eq("metadata.header",m.endpoints[0].header,sig.header);eq("metadata.result",m.endpoints[0].return_type,sig.result);
 eq("metadata.dependency_physical",m.dependencies[0].git_blob,pins.physicalSupplier);eq("metadata.dependency_actual",m.dependencies[1].git_blob,pins.actualSupplier);
 for(const [key,checksN,findN]of [["actualPeer",1132,22],["physicalPeer",292,18]]){const r=JSON.parse(f[key].raw);eq("reuse."+key+".status",r.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("reuse."+key+".checks",r.checks_passed,checksN);eq("reuse."+key+".findings",r.findings_count,findN);}
 const at=as.result.slice(as.result.indexOf("(iterPairs q W 7).1")),pt=ps.result.slice(ps.result.indexOf("(iterPairs f L 7).1"));
 const actualGuard=X.project(at,[2,2,2,2,2,1]),physicalImp=X.project(pt,[2,2,2,2,2]);
 has("actual.same_row",as.result,"let q := columnSum f W");has("actual.same_iterate",as.result,"let s := (iterPairs q W 7).2");
 has("physical.same_iterate",ps.result,"let s := (iterPairs f L 7).2");has("physical.same_next",ps.result,"let t := nextColumns s (L+4)");
 const expectedGuard="∀ i, i<W+4 → _root_.Direct196Nongrowth.DoubleLowGuard (s i) (carry s i+carry s (W+4-1-i)) (carry (nextColumns s (W+4)) i+carry (nextColumns s (W+4)) (W+4-1-i))";
 eq("actual.guard_projection_complete",Q(actualGuard),Q(expectedGuard));
 const pair=X.split(physicalImp,"→");
 const normGuard=t=>Q(t.replaceAll("_root_.",""));
 for(const [idx,term]of [[6,pair[0]],[7,pair[1].replace(/^¬\s*/,"")]]){
  const physical=X.subst(term,{L:"W",t:"(nextColumns s (W+4))"});
  const actual="_root_.Direct196Nongrowth.DoubleLowGuard (s "+idx+") (carry s "+idx+"+carry s (W+4-1-"+idx+")) (carry (nextColumns s (W+4)) "+idx+"+carry (nextColumns s (W+4)) (W+4-1-"+idx+"))";
  eq("same_guard."+idx,normGuard(physical),normGuard(actual));C("guard_room."+idx,idx<9+4);
 }
 has("proof.assume_exact_future",proof,"intro hPal");
 has("proof.actual_full8_call",proof,"GroupThreeSevenThirteenActual.actual_seventh_thirteen_correlated_restriction t W f ht hf hRoom hPrefix hPal");
 has("proof.actual_admissibility",proof,"NormalizationBridge.canonical_admissible (orbit 196 (t - 3)) f W hf");
 has("proof.physical_full5_call",proof,"GroupThreeSevenThirteenFuture.seven_thirteen_future_guard_obstruction (columnSum f W) W hAdm hRoom hPrefix");
 has("proof.correct_actual_guard_projection",proof,"have hGuards := hActual.2.2.2.2.2.1");
 has("proof.correct_physical_implication_projection",proof,"exact hPhysical.2.2.2.2.2 (hGuards 6 (by omega)) (hGuards 7 (by omega))");
 const can=H.signature(f.foundation.raw,"canonical_admissible");eq("foundation.canonical_admissible_arity",H.binders(can.header,"canonical_admissible").length,4);
 const audit=H.signature(a,"",true),fq="P196.Direct196Nongrowth.GroupThreeSevenThirteenImpossible."+name;
 eq("audit.full_type",Q(audit.type),Q(sig.type));eq("audit.full7_binders",H.binders(audit.header,"example").map(x=>({name:x.name,type:Q(x.type)})),bs.map(x=>({name:x.name,type:Q(x.type)})));
 eq("audit.complete_application",H.words(a.slice(a.indexOf("  exact ")+8).split("\n")[0].trim()),[fq,...bs.map(x=>x.name)]);
 has("audit.axiom_query",a,"#print axioms "+fq);
 for(const k of ["native","host","provider_original","refs","author_builder","old_suite","census"])eq("operations."+k,input.scope[k],0);
 findings.push(
 {id:"domain",statement:"The seven original actual callers are exactly the full8 supplier's domain minus its future-palindrome hypothesis; no carry, tail, guard, or selected-frame premise is introduced."},
 {id:"result",statement:"The result excludes exactly the same future palindrome at t+7 under the first8 ending13 and width9 context."},
 {id:"dependencies",statement:"The current physical module is the additive e7ff successor; its old endpoint is unchanged, so the actual a070 supplier remains the same source/API."},
 {id:"same_rows",statement:"Both public calls refer to the same canonical folded F, width W, seventh iterate S, and its next row T."},
 {id:"projection",statement:"The actual projection .2.2.2.2.2.1 is the universal actual guard; the physical projection .2.2.2.2.2 is G6->notG7."},
 {id:"application",statement:"Actual guards6 and7 have exactly the same current and next mirrored carry sums as the physical implication, after transparent aliases."},
 {id:"room",statement:"Both guard indices are interior from W>=9 and the supplied S width W+4."},
 {id:"no_transport_duplication",statement:"The ten-line public proof reuses the actual guard transport and physical obstruction; it introduces no private copy or new arithmetic classification."},
 {id:"scope",statement:"The sole import exposes both public dependencies transitively. Namespace openings and canonical_admissible API are correct."},
 {id:"audit",statement:"The complete imported full7 example agrees with the public type and explicitly supplies all seven arguments."},
 {id:"reuse",statement:"The independently sealed1132/22 and292/18 reviews are reused without execution."},
 {id:"status",statement:"Source/API/composition-only review; no native elaboration, kernel, original intake, host, ref, activation, or admission claim."}
 );
 return JSON.stringify({schema:"p196-independent-seven-thirteen-actual-impossible-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,candidate:{source:f.source.pin,audit:f.audit.pin},checks,findings,complete_public_header:sig.header,complete_public_proof:proof,complete_literal_audit:a,complete_supplier_headers:{actual:as.header,physical:ps.header},exact_guard_projections:{actual:actualGuard,physical:physicalImp},reused_reviews:{actual:f.actualPeer.pin,physical:f.physicalPeer.pin,replayed:false},reviewer_history:input.reviewer_history,operations:input.scope},null,2)+"\n";
}
