function utf8(text) {
  const raw = unescape(encodeURIComponent(text));
  const bytes = new Uint8Array(raw.length);
  for (let i=0;i<raw.length;i++) bytes[i]=raw.charCodeAt(i);
  return bytes;
}
function sha1Bytes(bytes) {
  const length=bytes.length, size=Math.ceil((length+9)/64)*64, data=new Uint8Array(size);
  data.set(bytes);data[length]=128;
  const bits=BigInt(length)*8n;
  for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(i*8))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<size;off+=64){
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
    }
    h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlob(text){
  const bytes=utf8(text), prefix=utf8("blob "+bytes.length+"\0"), all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return sha1Bytes(all);
}
function sha256Text(text) {
 const bytes=utf8(text), K=[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
 ], state=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const pad=new Uint8Array(Math.ceil((bytes.length+9)/64)*64);
 pad.set(bytes); pad[bytes.length]=0x80;
 const hi=Math.floor(bytes.length/0x20000000),lo=(bytes.length*8)>>>0;
 for(let i=0;i<4;i++){pad[pad.length-8+i]=(hi>>>(24-8*i))&255;pad[pad.length-4+i]=(lo>>>(24-8*i))&255;}
 const w=new Uint32Array(64),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let base=0;base<pad.length;base+=64) {
  for(let i=0;i<16;i++)w[i]=((pad[base+4*i]<<24)|(pad[base+4*i+1]<<16)|(pad[base+4*i+2]<<8)|pad[base+4*i+3])>>>0;
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=state;
  for(let i=0;i<64;i++) {
   const t1=(h+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;
   const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
   h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
  }
  [a,b,c,d,e,f,g,h].forEach((x,i)=>state[i]=(state[i]+x)>>>0);
 }
 return state.map(x=>x.toString(16).padStart(8,"0")).join("");
}


function reviewSixteenFollowOn(input){
 const p=input.author_input,files=p.files,checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(name,ok,detail){if(!ok)throw Error(name);checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})});}
 const id=s=>({bytes:utf8(s).length,computed_git_blob:gitBlob(s),sha256:sha256Text(s)});
 const index=JSON.parse(input.index),api=JSON.parse(files["PublicAPI.json"]),journal=JSON.parse(p.inverse),closure=JSON.parse(files["SourceClosure.json"]);
 check("frozen author index",gitBlob(input.index)==="a6e0123967b52d14f7626850422aad6713939029");
 check("unchanged corrected parent independently reviewed",gitBlob(input.parent_peer_review)==="5a47a4ac5488ef60ff875af4cce461cd8fd42297"&&gitBlob(p.parent)==="643057d6a4f06490c09a3438864e093ece3d9320");
 check("exact selected full31 API and parent pins",same(api,index.api)&&api.generic.explicit_arguments===22&&api.actual.explicit_arguments===9&&index.parents.parent_peer==="62bb40d49760845805c1e58ee84c8d744da0874d");
 check("complete inverse exact identity",gitBlob(p.inverse)===index.full_inverse&&journal.files.length===7);
 for(const row of journal.files)check("complete creation and reverse "+row.path,row.operation==="CREATE_COMPLETE_FILE"&&row.before_absent===true&&row.before===""&&row.after===files[row.path]&&same(id(row.after),row.after_identity));
 for(const row of index.publication.files.filter(x=>x.filename in files))check("published file identity "+row.filename,same(id(files[row.filename]),{bytes:row.bytes,computed_git_blob:row.git_blob,sha256:row.sha256}));
 const g=files["ZeroGapSixteenDepartureNextTargetLow.lean.txt"],a=files["ZeroGapActualFiveTwoSevenNineSixteenNextLow.lean.txt"];
 function header(source,name){const start=source.indexOf("theorem "+name);if(start<0)throw Error("no header "+name);return source.slice(start,source.indexOf(":= by",start));}
 function args(h){return [...h.slice(0,h.indexOf(" :\n")).matchAll(/\(([A-Za-z_][A-Za-z0-9_]*(?:\s+[A-Za-z_][A-Za-z0-9_]*)*)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));}
 for(const [which,source,audit]of [["generic",g,files["ImportedGenericAudit.lean.txt"]],["actual",a,files["ImportedActualAudit.lean.txt"]]]){
  const e=api[which],name=e.theorem.split(".").at(-1),h=header(source,name),names=args(h);
  check(which+" literal complete public type",h===e.full_header&&source.split(h+":= by").length===2);
  check(which+" all explicit caller arguments",names.length===e.explicit_arguments);
  check(which+" exact full imported example",audit.split(h.replace("theorem "+name,"example")+":= by").length===2&&audit.includes("#print axioms "+e.theorem));
  check(which+" imported direct application passes every caller",audit.includes("exact "+e.theorem+"\n    "+names.join(" "))||audit.includes("exact "+e.theorem+" "+names.join(" ")));
  check(which+" no holes new axioms or computational shortcuts",!/\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(source)&&source.includes("set_option autoImplicit false"));
  check(which+" existing proof resources retained",source.includes("set_option maxRecDepth 100000")&&source.includes("set_option maxHeartbeats 4000000")&&source.includes("set_option Elab.async false"));
  check(which+" profile namespace supplied in audit",audit.includes("open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"));
 }
 const parentName="actual196_five_two_seven_nine_first_departure",oldHeader=header(p.parent,parentName),newHeader=api.actual.full_header;
 check("complete retained old65 facts",journal.old_parent_header===oldHeader&&newHeader.startsWith(oldHeader.replace(parentName,"actual196_five_two_seven_nine_sixteen_next_low").replace(/2\*i < V $/,"2*i < V ∧")));
 const oldArgs=args(oldHeader);
 check("actual caller unchanged without age or firstness premise",same(args(newHeader),oldArgs)&&same(oldArgs,["k","d","W","hd","hW","h0","h1","h2","h3"]));
 check("all76 old witness/fact components returned literally",journal.old_tuple.split(",").length===76&&a.includes("obtain ⟨"+journal.old_tuple+"⟩")&&a.includes("refine ⟨"+journal.old_tuple+", ?_⟩"));
 check("same canonical choices and three full joins retained",a.includes("k d W hd hW h0 h1 h2 h3")&&a.includes("V W i hvAdm hqAdm hpa hvG hqNG hpNG hVQ hvq hqp hpd")&&!a.includes("Classical.choose")&&!a.includes("exists_canonical"));
 check("clock proof retained before destructuring",a.indexOf("have hClockCopy := hclock")<a.indexOf("rcases hClockCopy")&&a.includes("hqp, hvq, hclock, hqHead"));
 check("room is derived from existing i+4 less than V",a.includes("i, hi5, hiV, hiNine, hState, hEarlier, hProfile, hiRoom, hiBeforeMiddle")&&a.includes("(by omega) hState hProfile hSixteen hNine")&&newHeader.includes("i+4 < V ∧ 2*i < V"));
 check("conditional only at retained16 target9 arm",newHeader.includes("(columnSum v V i = 16 → columnSum d W i = 9 →")&&a.includes("intro hSixteen hNine"));
 check("all target5 through i are derived from SAME prefix and di9",a.includes("by_cases hEq : j = i")&&a.includes("simpa only [hEq] using hNine")&&a.includes("(hEarlier j hj5 hjlt).2.2.2.1"));

 const parentGeneric=p.sources["P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"];
 check("profile and state are the reviewed unchanged parent",gitBlob(parentGeneric)==="0fe57aee29e7423938d8b60a2af8adb9fea6de10");
 check("alpha beta gamma remain actual reflected carries",parentGeneric.includes("let α := carry q (W-(i+1))")&&parentGeneric.includes("let β := carry p (W-(i+1))")&&parentGeneric.includes("let γ := carry v (V-(i+1))"));
 check("v16 gives pi13..14 with the retained exact profile equation",parentGeneric.includes("p i + 19 = 2*v i + α")&&g.includes("have hPRange : 13 ≤ p i ∧ p i ≤ 14 := by omega"));
 check("actual p low transition forces successor low1",g.includes("(folded_carry_transition p W i hiW hp.2.2.2.1).1")&&g.includes("rw [hPL] at hPLowCell")&&g.includes("have hPLowNext : carry p (i+1) = 1 := by omega"));
 check("actual di9 and bounded alpha beta force both1",parentGeneric.includes("d i + 10*(carry p (i+1)+1) = 2*p i + β")&&g.includes("have hAlpha : carry q (W-(i+1)) = 1 := by omega")&&g.includes("have hBeta : carry p (W-(i+1)) = 1 := by omega"));
 check("shifted growing delay has exactly6 or7 bound",g.includes("folded_delay_update v V i hiV hv.2.2.2.1")&&g.includes("rw [hVReflect, hSixteen] at hDelay")&&g.includes("extended v V (V-(i+1)) ≤ 7"));
 check("growing successor uses actual low1 and a decimal remainder",g.includes("folded_emission_overflow v V (i+1) hRoom hvG")&&g.includes("rw [hvq (i+1) hjW, hVLowNext] at hEmission")&&g.includes("Nat.mod_lt (v (i+1)+1)"));
 check("q next bounded16 without extra source numeral bound",g.includes("have hQNext : q (i+1) ≤ 16 := by omega")&&args(api.generic.full_header).length===22);
 check("q successor complete low and reflected recurrence both present",g.includes("rw [hQLowNext] at hQNextLow")&&g.includes("rw [hAlpha, hReflect] at hQNextHigh"));
 check("physical q reflected next bit is independently bounded",g.includes("carry_bounded q W hq.2.2.1\n    (W-((i+1)+1)) (Nat.sub_le W ((i+1)+1))"));
 check("q to p equation shares actual low0 high1 cuts",g.includes("next_column_no_overflow q W (i+1) hjW hq.2.2.2.1 hqNG")&&g.includes("rw [hqp (i+1) hjW, hQLowNext, hAlpha, hReflect] at hQP")&&g.includes("p (i+1) ≤ 13"));
 check("p next lower9 comes from actual high1 transition",g.includes("rw [hBeta, hReflect] at hPNextHigh")&&g.includes("have hPNextLower : 9 ≤ p (i+1) := by omega"));
 check("p successor low1 is derived rather than assumed",g.includes("rw [hPLowNext] at hPNextLow")&&g.includes("carry p ((i+1)+1) = 1 := by omega"));
 check("p to d final equation uses all actual normalized cuts",g.includes("rw [hpd (i+1) hjW, hPLowNext, hPNextLowOne, hBeta, hReflect] at hPD")&&g.includes("have hDNext : d (i+1) ≤ 8 := by omega"));
 check("no copied parent proof or new local state definitions",!/^def /m.test(g)&&!/^private theorem/m.test(g)&&!/^def /m.test(a)&&!/^private theorem/m.test(a));
 check("only literal17-node import closure",closure.nodes.length===17&&Object.keys(p.sources).length===17&&closure.no_native_claim===true);
 const seen=new Set(["Std"]);
 for(const r of closure.nodes){
  const s=p.sources[r.module],imports=[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
  check("exact dependency source "+r.module,gitBlob(s)===r.git_blob&&same(imports,r.imports)&&r.imports.every(m=>seen.has(m)));
  seen.add(r.module);
 }
 check("no native or occurrence claim",index.native===null&&index.scope.includes("No global exclusion")&&index.operations.scalar_census===0&&files["Notes.md"].includes("SOURCE_ONLY_NATIVE_PENDING"));
 check("author executable input and result are exact",gitBlob(input.author_verifier)===index.author.verifier&&gitBlob(JSON.stringify(p,null,2)+"\n")===index.author.input&&gitBlob(input.author_expected)===index.author.result);
 const ar=new Function(input.author_verifier+";return verifySixteenFollowOn;")()(p),arRaw=JSON.stringify(ar,null,2)+"\n";
 check("author92 byte-exact reproduction",ar.checks_passed===92&&arRaw===input.author_expected);
 return {schema:"p196-sixteen-follow-on-independent-peer-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",independent_checks:checks.length,checks,
  selected:{generic:gitBlob(g),actual:gitBlob(a),api:gitBlob(files["PublicAPI.json"]),generic_audit:gitBlob(files["ImportedGenericAudit.lean.txt"]),actual_audit:gitBlob(files["ImportedActualAudit.lean.txt"])},
  full_arguments:[22,9],old_facts:65,old_tuple_components:76,new_tuple_components:77,closure_nodes:17,
  arithmetic_certificate:{first:"p_i=13+alpha; d_i=9 and actual next p-low1 give2alpha+beta=3, hencealpha=beta=1",
   delay:"(16+gamma)%10=6+gamma<=7; the other growing digit<=9 yieldsq_next<=16",
   q_to_p:"high1 impliesq_next>=9; q_next9 forcesnext-reflected1 andp_next9, while10<=q_next<=16 givesp_next=2q_next+r-20<=13",
   p_to_d:"high1 forcesp_next>=9; low1 andp_next<=13 forceoutgoinglow1, so d_next=2p_next+1+s-20<=8",
   actual:"The old SAME earlier-prefix columns and d_i9 extend the target9 prefix throughi; d_(i+1)<=8 supplies its next and first target departure."},
  limitations:{lean_compiled:false,performance_claim:false,high_column_existence_claim:false,global_p196_claim:false,new_scalar_census:false},
  operations:{native:0,provider_or_archive:0,source_edits:0,ref_mutations:0}};
}
