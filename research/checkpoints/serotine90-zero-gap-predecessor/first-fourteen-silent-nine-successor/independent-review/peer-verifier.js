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


function reviewSilentFourteenGenericBoundary(I) {
 const checks=[];function check(name,ok){if(!ok)throw Error(name);checks.push({name,status:"PASS"});}
 const s=I.source,F=I.foundation,g=I.parent;
 const th=(name)=>{const i=s.indexOf("theorem "+name);return s.slice(i,s.indexOf(" := by",i));};
 const body=(name)=>{const i=s.indexOf("theorem "+name),end=s.indexOf("\ntheorem ",i+1);return s.slice(i,end<0?s.length:end);};
 const first=body("first_fourteen_silent_nine_successor"),mirror=body("mirror_nine_column_transfer");
 check("exact source identity10157",gitBlob(s)==="b07936a74528e567586536d967627390a55c33ea"&&utf8(s).length===10157&&sha256Text(s)==="cfff2691a1932abad77940e10712d77fb796f6b450b2a93ebb85d808b43bf477");
 check("exact parent and Foundation",gitBlob(g)==="0fe57aee29e7423938d8b60a2af8adb9fea6de10"&&gitBlob(F)==="8a865176625283648a8a20dd2411ed77670eb0a2");
 check("only inherited first-departure import",s.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture");
 check("all3 complete support definitions",["MirrorNineState","MirrorNineColumn","FourteenSilentNextProfile"].every(n=>s.includes("def "+n)));
 check("mirror state is physical swapped cuts",s.includes("v (i-1) = 9 ∧\n  carry v i = 1 ∧ carry v (V-i) = 0 ∧\n  carry q i = 0 ∧ carry q (W-i) = 1 ∧\n  carry p i = 0 ∧ carry p (W-i) = 1"));
 check("mirror column retains current and next full state",s.includes("v i = 9 ∧ q i = 9 ∧ p i = 9 ∧ d i = 9 ∧\n  MirrorNineState v q p V W i ∧\n  MirrorNineState v q p V W (i+1)"));
 check("gamma and delta are physical reflected carries",s.includes("let γ := carry v (V-(i+1))\n  let δ := carry v (V-(i+2))"));
 const h=th("first_fourteen_silent_nine_successor"),mh=th("mirror_nine_column_transfer");
 for(const header of [h,mh])check("exact SAME joins "+(header===h?"classifier":"mirror"),header.includes("(hvq : ∀ j, j < W → nextColumns v V j = q j)")&&header.includes("(hqp : ∀ j, j < W → nextColumns q W j = p j)")&&header.includes("(hpd : ∀ j, j < W → nextColumns p W j = d j)")&&header.includes("(hWidth : V+1 = W)"));
 check("classifier has real next-target9 as explicit premise",h.includes("(hRoom : i+1 < V)")&&h.includes("(hProfile : FirstDepartureProfile v q p d V W i)")&&h.includes("(hFourteen : v i = 14) (hNine : d i = 9)")&&h.includes("(hNextNine : d (i+1) = 9)"));
 check("mirror transfer has only current actual state and oldest9",mh.includes("(hiV : i < V) (hState : MirrorNineState v q p V W i)")&&mh.includes("(hNine : v i = 9)")&&!mh.includes("hNextNine"));
 check("source preserves exact G NG NG clocks",h.includes("(hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)"));
 check("parent profile copy exposes actual bounded alpha beta gamma",first.includes("have hCuts := hProfile")&&first.includes("hAlphaBound, hBetaBound, hGammaBound,\n    hVL, hQL, _, hPPrevious, hDPrevious, _"));
 check("current14/current9 normalized before deriving next cuts",first.includes("rw [hFourteen] at hPPrevious")&&first.includes("rw [hNine] at hDPrevious")&&first.includes("have hQHighZero : carry q (W-(i+1)) = 0")&&first.includes("have hPLowZero : carry p (i+1) = 0")&&first.includes("have hPHighOne : carry p (W-(i+1)) = 1"));
 check("exact14 delay is4 plus actual gamma",first.includes("extended v V (V-(i+1)) = 4 + carry v (V-(i+1))")&&first.includes("folded_delay_update v V i hiV hv.2.2.2.1")&&first.includes("rw [hFourteen, hVPreviousReflect] at h"));
 check("range of every next column is derived from supplied width room",first.includes("have hiV : i < V := by omega")&&first.includes("have hjW : i+1 < W := by omega")&&first.includes("hv.2.2.1 (i+1) hRoom")&&first.includes("hp.2.2.1 (i+1) hjW"));
 check("all reflected and low successor bounds are explicit",["hDeltaBound","hEtaBound","hThetaBound","hVLNextBound","hPLNextBound"].every(n=>first.includes("have "+n+" := carry_bounded")));
 check("next indices normalized exactly",first.includes("have hNextIndex : (i+1)+1 = i+2")&&first.includes("have hVReflect : V-1-(i+1) = V-(i+2)")&&first.includes("have hWReflect : W-1-(i+1) = W-(i+2)"));
 check("actual growing emission uses known low1 and delay",first.includes("rw [hvq (i+1) hjW, hVL, hDelay] at hEmission")&&first.includes("rw [hNextIndex, hVL] at hVLow"));
 check("actual q high0 bounds its next column below10",first.includes("rw [hWReflect, hQHighZero] at hQHigh")&&first.includes("have hQBound : q (i+1) ≤ 9")&&first.includes("have hQLNextZero : carry q (i+2) = 0"));
 check("q to p retains real reflected eta in p=2q+eta",first.includes("have hPValue : p (i+1) = 2*q (i+1) + carry q (W-(i+2))"));
 check("p to target uses supplied next9 and current low0/high1",first.includes("rw [hpd (i+1) hjW, hNextNine, hNextIndex, hPHighOne, hPLowZero, hWReflect] at hPD"));
 check("p14or9 and next reflected p1 are derived not supplied",first.includes("have hPHNextOne : carry p (W-(i+2)) = 1 := by omega")&&first.includes("have hPCases : p (i+1) = 9 ∨ p (i+1) = 14 := by omega"));
 check("transitional oldest9 has actual q4 rather than9",first.includes("have hQFour : q (i+1) = 4")&&first.includes("exact ⟨hVNine, hQFour, hPNine, hGammaZero,"));
 check("mirror entry begins only at i+2",first.includes("have hMirror : MirrorNineState v q p V W (i+2)")&&!first.includes("have hMirror : MirrorNineState v q p V W (i+1)"));
 check("oldest9 branch carries match all7 mirror state components",first.includes("⟨hPrevious, hVLNextOne, hDeltaZero, hQLNextZero,\n        hQHNextOne, hPLNextZero, hPHNextOne⟩"));
 check("oldest2 and11 branches leave delta unfixed",first.slice(first.indexOf("· have hQSeven")).includes("hPLNextOne⟩")&&!first.slice(first.indexOf("· have hQSeven")).includes("hDeltaZero")&&!first.slice(first.indexOf("· have hQSeven")).includes("hDeltaOne"));
 check("oldest2 branch gamma0 low successor0",first.includes("⟨hVTwo, hQSeven, hPFourteen, hGammaZero,\n        hVLNextZero, hQHNextZero, hPLNextOne⟩"));
 check("oldest11 branch gamma1 low successor1",first.includes("⟨hVEleven, hQSeven, hPFourteen, hGammaOne,\n        hVLNextOne, hQHNextZero, hPLNextOne⟩"));
 check("mirror positivity follows carry0 contradiction",mirror.includes("have hImpossible : carry v 0 = 1")&&mirror.includes("change (0 : Nat) = 1 at hImpossible"));
 check("mirror delayed9 comes from same previous9 and current high0",mirror.includes("folded_delay_update v V (i-1) hPreviousInRange hv.2.2.2.1")&&mirror.includes("rw [hPreviousNext, hPreviousReflect, hPrevious, hVH] at h"));
 check("mirror v transition fixes next low1/high0",mirror.includes("rw [hNine, hVL] at hVLow")&&mirror.includes("rw [hNine, hVH, hVR] at hVHigh")&&mirror.includes("have hVHNextZero : carry v (V-(i+1)) = 0"));
 check("mirror q transition fixes next low0/high1",mirror.includes("have hQLNextZero : carry q (i+1) = 0")&&mirror.includes("have hQHNextOne : carry q (W-(i+1)) = 1"));
 check("mirror p transition fixes next low0/high1",mirror.includes("have hPLNextZero : carry p (i+1) = 0")&&mirror.includes("have hPHNextOne : carry p (W-(i+1)) = 1"));
 check("mirror return retains full original state and all output9",mirror.includes("exact ⟨hNine, hQNine, hPNine, hDNine, hOriginal,\n    hNextPrevious, hVLNextOne, hVHNextZero,\n    hQLNextZero, hQHNextOne, hPLNextZero, hPHNextOne⟩"));
 check("no R129 or new orbit or admissible realizability dependency",!s.includes("R129")&&!s.includes("orbit ")&&!s.includes("canonical_exists")&&!s.includes("valid_word_realizable"));
 check("no unchecked mechanism",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 check("both public axiom prints preserved",s.includes("#print axioms first_fourteen_silent_nine_successor\n#print axioms mirror_nine_column_transfer"));
 return {status:"BOUNDED_GENERIC_SOURCE_PASS_COMPLETE_PACKET_PENDING",checks:checks.length,failed:0,items:checks,scope:{generic_arities:[22,20],actual_wrapper_unread:true},qualifications:["Exact cached generic source authenticated from direct colleague text.","No new scalar census, orbit scan or native execution.","Mathematical review retains delta free in both2/11 alternatives and distinguishes transitional q4 from the later all-nine mirror state.","Full actual source, API, audits, inverse and author347 evidence are still pending review."]};
}

function reviewSilentFourteenPacket(I){
 const checks=[];function check(n,b){if(!b)throw Error(n);checks.push({name:n,status:"PASS"});}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinmap={author_index:"3514e237d63bf6bae7d9cd2901f051c89f13c6f9",author_input:"7a7811e3372ce99a2fe7ddcf3e6fd14ce86871b3",author_verifier:"e5c9bc21e35e88ee8e6b8afd18ce5568be8c7666",author_checks:"8cab5b975a970a85d11318d29da31a9819a9ec03"};
 for(const[k,v]of Object.entries(pinmap))check("full saved "+k,gitBlob(I[k])===v);
 const A=JSON.parse(I.author_input),X=JSON.parse(I.author_index),fs=A.files;
 const gm="P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",am="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine",pm="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture";
 const g=fs["ZeroGapFirstFourteenSilentNineSuccessor.lean.txt"],a=fs["ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.lean.txt"],p=A.sources[pm],F=A.sources["P196.Foundations.LychrelDigitSums"];
 const P=JSON.parse(fs["PublicAPI.json"]),T=JSON.parse(fs["FullTypes.json"]),C=JSON.parse(fs["ImportClosure.json"]),N=JSON.parse(fs["NoveltyScope.json"]),ep=P.endpoints;
 const base=reviewSilentFourteenGenericBoundary({source:g,foundation:F,parent:A.sources["P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"]});checks.push(...base.items);
 function ident(t,r){return utf8(t).length===r.bytes&&gitBlob(t)===(r.computed_git_blob||r.git_blob)&&sha256Text(t)===r.sha256;}
 const imp=s=>[...s.matchAll(/^import ([^\r\n]+)$/gm)].map(x=>x[1]);
 function args(h){let depth=0,start=-1,out=[];for(let i=0;i<h.length;i++){const c=h[i];if(c==="("){if(depth===0)start=i+1;depth++;}else if(c===")"){if(--depth===0){const q=h.slice(start,i);out.push(...q.slice(0,q.indexOf(":")).trim().split(/\s+/));}}else if(c===":"&&depth===0)break;}return out;}
 function tuple(s,kind){const key=kind==="take"?"  obtain ⟨":"  exact ⟨",i=kind==="take"?s.indexOf(key):s.lastIndexOf(key);return s.slice(i+key.length,s.indexOf("⟩",i)).split(",").map(q=>q.trim());}
 function result(h){let d=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;else if(")]}".includes(h[i]))d--;else if(h[i]===":"&&d===0)return h.slice(i+1).trim();}throw Error("result");}
 const actualHeader=ep[2].full_header,parentHeader=A.parent_header,renamed=parentHeader.replace("theorem actual196_five_two_seven_nine_first_departure","theorem "+ep[2].theorem_name);
 check("selected exact actual source6960",gitBlob(a)==="32f999dd4fd116deecc83315763c5e621a2666ed"&&utf8(a).length===6960);
 check("only same generic and actual-parent direct imports",same(imp(a),[gm,pm]));
 check("actual nine typed caller variables exactly retained",same(args(actualHeader),["k","d","W","hd","hW","h0","h1","h2","h3"])&&same(args(parentHeader),args(actualHeader)));
 check("literal entire parent result and caller prefix",p.includes(parentHeader+" := by")&&actualHeader.startsWith(renamed+" ∧\n")&&actualHeader.slice(renamed.length)===A.appended_guard);
 check("same parent obtain tuple76 components",tuple(a,"take").length===76&&same(tuple(a,"take"),tuple(p,"return"))&&same(tuple(a,"take"),A.parent_terms));
 check("all76 components returned plus only conditional proof",same(tuple(a,"return"),[...tuple(p,"return"),"hNext"]));
 check("one parent invocation on unchanged supplied row",a.split(".actual196_five_two_seven_nine_first_departure\n").length===2&&a.includes("      k d W hd hW h0 h1 h2 h3\n"));
 check("copy actual clock before destructuring preserves original",a.includes("have hClockCopy := hclock\n  rcases hClockCopy with ⟨_, _, _, hvG, hqNG, _⟩")&&tuple(a,"return").includes("hclock"));
 const clock=A.sources["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"];
 check("clock tuple fourth and fifth fields are exact G NG",clock.includes("4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q ∧\n  carry v V = 1 ∧ carry q Q = 0 ∧"));
 check("same four rows and three joins passed in declared order",a.includes("(columnSum v V) (columnSum q W) (columnSum p W) (columnSum d W) V W i\n      hvAdm hqAdm hpa hvG hqNG hpNG hVQ hvq hqp hpd\n      (by omega) hProfile hFourteen hNine hNextNine"));
 check("actual room derived from retained i+4<V",actualHeader.includes("i+4 < V ∧ 2*i < V")&&a.includes("(by omega) hProfile hFourteen hNine hNextNine"));
 check("all three guards occur inside returned implication",A.appended_guard.includes("columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →")&&!actualHeader.slice(0,actualHeader.indexOf(" :\n")).includes("hNextNine"));
 check("actual source contains no new representative choice",!/\b(?:choose|canonical_exists|sorry|admit|unsafe|native_decide)\b/.test(a));
 check("retention metadata exact65to66 and76to77",same([P.retention.same_parent_facts,P.retention.actual_result_facts,P.retention.old_constructor_components,P.retention.new_constructor_components,P.retention.actual_new_caller_premises],[65,66,76,77,0]));
 check("complete scope2sources3endpoints51arguments",P.fresh_modules===2&&P.full_endpoints===3&&P.total_explicit_arguments===51&&same(ep.map(q=>q.arity),[22,20,9]));
 const audits=[fs["ImportedGenericAudit.lean.txt"],fs["ImportedActualAudit.lean.txt"]];
 for(let j=0;j<ep.length;j++){const e=ep[j],s=j<2?g:a,u=j<2?audits[0]:audits[1];
  check("endpoint"+j+" exact full typed arity",same(args(e.full_header),e.explicit_arguments)&&args(e.full_header).length===e.arity);
  check("endpoint"+j+" literal source and imported boundaries",s.split(e.full_header+" := by").length===2&&u.split(e.full_example_header+" := by").length===2);
  check("endpoint"+j+" complete example and result",e.full_example_header===e.full_header.replace("theorem "+e.theorem_name,"example")&&result(e.full_header)===e.full_result.trim());
  check("endpoint"+j+" fully qualified direct application",e.endpoint===e.module+"."+e.theorem_name&&u.includes("  exact "+e.endpoint+" "+e.explicit_arguments.join(" ")));
  check("endpoint"+j+" complete source/audit identities",ident(s,e.source)&&ident(u,e.audit));
  check("endpoint"+j+" exact type projection",Object.keys(T.endpoints[j]).every(k=>same(T.endpoints[j][k],e[k])));
  check("endpoint"+j+" source axiom print",s.includes("#print axioms "+e.theorem_name));
 }
 check("exact full example counts2and1",same(audits.map(u=>[...u.matchAll(/^example\b/gm)].length),[2,1]));
 check("audits import their exact reachable modules",same(imp(audits[0]),[gm])&&same(imp(audits[1]),[am]));
 check("both audits open all shared raw and new definitions",audits.every(u=>u.includes("open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture\n")&&u.includes("open "+gm+"\n")));
 check("Clock opened only in actual audit with real import path",!audits[0].includes("ZeroGapTwoElevenIncomingClock")&&audits[1].includes("open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock\n"));
 check("all three complete support definitions literal",same(Object.keys(P.full_support_definitions),["MirrorNineState","MirrorNineColumn","FourteenSilentNextProfile"])&&same(P.full_support_definitions,T.full_support_definitions));
 for(const[n,b]of Object.entries(P.full_support_definitions))check("literal definition "+n,g.includes(b)&&b.startsWith("def "+n));
 function apply(s,ss,back){const list=back?[...ss].reverse():ss;for(const q of list){const before=back?q.after_text:q.before_text,after=back?q.before_text:q.after_text;if(s.slice(q.offset,q.offset+before.length)!==before)throw Error(q.label);s=s.slice(0,q.offset)+after+s.slice(q.offset+before.length);}return s;}
 check("exact nine-file inverse and four header pairs",A.inverse.files.length===9&&A.inverse.header_correspondences.length===4&&Object.keys(fs).length===9);
 let stageCount=0;
 for(const q of A.inverse.files){check("full file "+q.name,ident(fs[q.name],A.file_identities[q.name])&&q.after===fs[q.name]&&q.before==="");check("full creation endpoints "+q.name,ident(q.before,q.before_identity)&&ident(q.after,q.after_identity));check("full forward inverse "+q.name,apply(q.before,q.stages,false)===q.after&&apply(q.after,q.stages,true)===q.before);stageCount+=q.stages.length;}
 for(const[q,r]of A.inverse.header_correspondences.entries()){check("complete header forward/inverse"+q,ident(r.before,r.before_identity)&&ident(r.after,r.after_identity)&&apply(r.before,r.stages,false)===r.after&&apply(r.after,r.stages,true)===r.before);stageCount+=r.stages.length;}
 check("exact whole inverse and14total stages",gitBlob(JSON.stringify(A.inverse,null,2)+"\n")==="4afb50c086380a1f9357bad4edb0a36ec73e2968"&&stageCount===14&&same(A.inverse.counts,{files:9,creation_stages:9,header_pairs:4,header_stages:5}));
 check("no hidden proof correction in creation journal",A.inverse.source_corrections.length===0&&A.inverse.native_execution===false);
 const order=[],seen=new Set(),active=new Set();function visit(m){if(m==="Std")return;if(active.has(m))throw Error("cycle");if(seen.has(m))return;const s=A.sources[m];if(typeof s!=="string")throw Error("missing module"+m);active.add(m);for(const k of imp(s))visit(k);active.delete(m);seen.add(m);order.push(m);}C.roots.forEach(visit);
 check("actual17-node source-derived topological closure",same(order,C.ordered)&&order.length===17&&C.rows.length===17&&C.missing.length===0);
 for(const r of C.rows)check("closure identity and imports "+r.module,ident(A.sources[r.module],r)&&same(imp(A.sources[r.module]),r.imports));
 check("new source copies equal canonical module records",A.sources[gm]===g&&A.sources[am]===a);
 check("accepted679 prerequisite and exact corrected predecessor retained",gitBlob(A.sources["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile"])==="679145c7099c9b240474804fc64104377522ada9"&&C.parent_index==="2da4a91b610b7a3969d069bd5c40a94d3a8ed3d2"&&C.parent_peer==="62bb40d49760845805c1e58ee84c8d744da0874d");
 check("R129 exact full contextual source only",gitBlob(A.r129_source)==="3671ef590a197ec91a4988b81296b898a36a8df1"&&!C.rows.some(r=>r.computed_git_blob===gitBlob(A.r129_source)));
 for(const h of N.existing_supplier.public_interfaces.headers)check("R129 exact public signature "+h.name,A.r129_source.includes(h.header+" := by"));
 check("R129 exact full support definition",A.r129_source.includes(N.existing_supplier.public_interfaces.profile));
 check("R129 extra third-NG row and low2/previous/terminal ports explicit",["hR0","hTTwo","hPrevious","hTerminal"].every(k=>N.existing_supplier.public_interfaces.headers[0].header.includes("("+k+" :")));
 check("novelty evidence bounded not universal",N.current_issue_comment_count===138&&A.issue_snapshot_evidence.comment_count===138&&A.issue_snapshot_evidence.comment_ids.length===138&&A.searches.length===2&&A.searches.every(s=>s.structuredContent.results.length===0));
 check("no first-exit or infinite/realizability/global claim",P.scope.new_mirror_exit_claim===false&&P.scope.infinite_mirror_corridor_claim===false&&P.scope.independent_realizability_claim===false&&P.scope.global_exclusion===false);
 const expectedRows=[
 {v:9,q:4,p:9,gamma:0,delta:0,eta:1,theta:1,v_low_next:1,q_low_next:0,p_low_next:0},
 {v:2,q:7,p:14,gamma:0,delta:0,eta:0,theta:1,v_low_next:0,q_low_next:0,p_low_next:1},
 {v:2,q:7,p:14,gamma:0,delta:1,eta:0,theta:1,v_low_next:0,q_low_next:0,p_low_next:1},
 {v:11,q:7,p:14,gamma:1,delta:0,eta:0,theta:1,v_low_next:1,q_low_next:0,p_low_next:1},
 {v:11,q:7,p:14,gamma:1,delta:1,eta:0,theta:1,v_low_next:1,q_low_next:0,p_low_next:1}
 ];
 check("only prescribed fixed assignments retained",same(A.fixed_rows,expectedRows));
 for(const[r,n]of expectedRows.map((r,i)=>[r,i]))check("fixed row exact existing equations "+n,r.q===(r.v+1)%10+4+r.gamma&&r.gamma===Math.floor((r.v+r.delta)/10)&&r.v_low_next===Math.floor((r.v+1)/10)&&Math.floor((r.q+r.eta)/10)===0&&r.p===2*r.q+r.eta&&Math.floor((r.p+r.theta)/10)===1&&r.p_low_next===Math.floor(r.p/10)&&9+10*(r.p_low_next+1)===2*r.p+r.theta);
 check("mirror fixed identity and transitions",same(A.mirror_fixed_row,{previous:9,v:9,q:9,p:9,d:9,v_low:1,v_high:0,q_low:0,q_high:1,p_low:0,p_high:1})&&((9+1)%10+9===9)&&Math.floor((9+1)/10)===1&&Math.floor(9/10)===0);
 const boundaries={p_from_next9:{low_next0:{twice_p_plus_theta:19,forced_p:9,forced_theta:1},low_next1:{twice_p_plus_theta:29,forced_p:14,forced_theta:1}},q_from_p:{p9:{twice_q_plus_eta:9,forced_q:4,forced_eta:1},p14:{twice_q_plus_eta:14,forced_q:7,forced_eta:0}},delay:"(14+gamma)%10=4+gamma for actual gamma<=1"};
 check("symbolic parity reductions at the two forced p values",2*boundaries.p_from_next9.low_next0.forced_p+boundaries.p_from_next9.low_next0.forced_theta===19&&2*boundaries.p_from_next9.low_next1.forced_p+boundaries.p_from_next9.low_next1.forced_theta===29&&2*4+1===9&&2*7===14);
 check("no native allocation or scalar search",P.native_executions===0&&P.scalar_searches===0&&P.provider_acquisitions===0&&P.ref_writes===0&&P.runtime_admission===null&&C.runtime_admission===null);
 const authored=new Function(I.author_verifier+";return verifySilentFourteenPacket;")()(A);
 check("author347 reproduced byte-for-byte",authored.passed===347&&JSON.stringify(authored,null,2)+"\n"===I.author_checks);
 return {schema:"p196-silent-fourteen-independent-review-v1",status:"SOURCE_ONLY_PASS_NO_CORRECTION",checks_passed:checks.length,checks_failed:0,items:checks,scope:{new_sources:2,full_endpoints:3,arities:[22,20,9],arguments:51,source_nodes:17,retained_facts:65,final_facts:66,retained_components:76,final_components:77},inverses:{whole_files:9,creation_stages:9,header_pairs:4,header_stages:5},author_checks_reproduced:347,analytic_reductions:boundaries,qualifications:["No Lean elaboration, native/provider/ref action or new scalar census occurred.","The five fixed rows check prescribed assignments only; mathematical exhaustiveness is assessed from the actual source equations and remains native pending.","Actual guards are result implications, not extra caller assumptions.","Transitional q_(i+1)=4 is retained; mirror state starts at i+2. Later delta stays physical and unfixed in the2/11 arms.","No first mirror exit, infinite corridor, occurrence or global exclusion is claimed."]};
}
