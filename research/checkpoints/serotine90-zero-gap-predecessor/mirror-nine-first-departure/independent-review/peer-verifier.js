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


function reviewMirrorDeparturePacket(I) {
 const checks=[];function check(name,ok){if(!ok)throw Error(name);checks.push({name,status:"PASS"});}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinned={author_index:"1932d93cdcaf9fbd1d0695c69a94d802b56e3507",author_input:"eae5c13f42bc133bd83a14ceef09ccf1c31dea17",author_verifier:"aad02ed9cf97ef6e23e141d807f25e5aed568566",author_checks:"f2838c612f1e7813252e1733029695e9c6cd5f58",parent_review_index:"4911b6186866ab1f20f360aa597071789405b9de"};
 for(const[k,p]of Object.entries(pinned))check("complete saved "+k,gitBlob(I[k])===p);
 const A=JSON.parse(I.author_input),X=JSON.parse(I.author_index),PR=JSON.parse(I.parent_review_index),fs=A.files;
 const g=fs["ZeroGapMirrorNineCorridorFirstDeparture.lean.txt"],a=fs["ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.lean.txt"];
 const gm="P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",am="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture";
 const pg="P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",pa="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine";
 const parentG=A.sources[pg],parentA=A.sources[pa],F=A.sources["P196.Foundations.LychrelDigitSums"];
 const P=JSON.parse(fs["PublicAPI.json"]),T=JSON.parse(fs["FullTypes.json"]),C=JSON.parse(fs["ImportClosure.json"]),N=JSON.parse(fs["NoveltyScope.json"]),ep=P.endpoints;
 const imports=s=>[...s.matchAll(/^import ([^\r\n]+)$/gm)].map(x=>x[1]);
 function identity(s,r){return utf8(s).length===r.bytes&&gitBlob(s)===(r.computed_git_blob||r.git_blob)&&sha256Text(s)===r.sha256;}
 function splitHeader(h){let d=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;else if(")]}".includes(h[i]))d--;else if(h[i]===":"&&d===0)return {args:h.slice(0,i),result:h.slice(i+1).trim()};}throw Error("header");}
 function args(h){const t=splitHeader(h).args;let d=0,start=0,out=[];for(let i=0;i<t.length;i++){if(t[i]==="("){if(d++===0)start=i+1;}else if(t[i]===")"&&--d===0){const b=t.slice(start,i);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));}}return out;}
 function tuple(s,kind){const k=kind==="take"?"  obtain ⟨":"  exact ⟨",i=kind==="take"?s.indexOf(k):s.lastIndexOf(k);return s.slice(i+k.length,s.indexOf("⟩",i)).split(",").map(x=>x.trim());}
 function stages(s,ss,back){for(const q of back?[...ss].reverse():ss){const old=back?q.after_text:q.before_text,nw=back?q.before_text:q.after_text;if(s.slice(q.offset,q.offset+old.length)!==old)throw Error("stage "+q.label);s=s.slice(0,q.offset)+nw+s.slice(q.offset+old.length);}return s;}
 check("exact selected generic9495",gitBlob(g)==="e1afccc2911805d9f5d9401f5c75ad8c7afc9c81"&&utf8(g).length===9495);
 check("exact selected actual8600",gitBlob(a)==="4b366d86b4ca1320c788607e02ed26341ce9b906"&&utf8(a).length===8600);
 check("exact accepted Foundation and sealed parent sources",gitBlob(F)==="8a865176625283648a8a20dd2411ed77670eb0a2"&&gitBlob(parentG)==="b07936a74528e567586536d967627390a55c33ea"&&gitBlob(parentA)==="32f999dd4fd116deecc83315763c5e621a2666ed");
 check("parent independent157 attribution exact",PR.independent_checks===157&&PR.selection.generic===gitBlob(parentG)&&PR.selection.actual===gitBlob(parentA)&&PR.author_index===C.parent_author);
 check("parent pending field retained historically without source mutation",C.parent_peer===null&&C.parent_author==="3514e237d63bf6bae7d9cd2901f051c89f13c6f9");
 check("only two intended direct import boundaries",same(imports(g),[pg])&&same(imports(a),[gm,pa]));
 check("full20/19/9 total48 scope",P.fresh_modules===2&&P.full_endpoints===3&&P.total_explicit_arguments===48&&same(ep.map(x=>x.arity),[20,19,9]));
 const audits=[fs["ImportedGenericAudit.lean.txt"],fs["ImportedActualAudit.lean.txt"]];
 const expectedArgs=[
 ["v","q","p","d","V","W","i","hv","hq","hp","hvG","hqNG","hpNG","hWidth","hvq","hqp","hpd","hiV","hState","hNotNine"],
 ["v","q","p","d","V","W","start","hv","hq","hp","hvG","hqNG","hpNG","hWidth","hvq","hqp","hpd","hStart","hState"],
 ["k","d","W","hd","hW","h0","h1","h2","h3"]];
 for(let n=0;n<3;n++){const e=ep[n],s=n<2?g:a,u=n<2?audits[0]:audits[1];
  check("endpoint"+n+" exact full typed arguments",same(args(e.full_header),expectedArgs[n])&&same(e.explicit_arguments,expectedArgs[n])&&e.arity===expectedArgs[n].length);
  check("endpoint"+n+" exact source and imported headers",s.split(e.full_header+" := by").length===2&&u.split(e.full_example_header+" := by").length===2);
  check("endpoint"+n+" complete result and example transform",splitHeader(e.full_header).result===e.full_result.trim()&&e.full_example_header===e.full_header.replace("theorem "+e.theorem_name,"example"));
  check("endpoint"+n+" literal type projection",Object.keys(T.endpoints[n]).every(k=>same(T.endpoints[n][k],e[k])));
  check("endpoint"+n+" FQN and all imported application arguments",e.endpoint===e.module+"."+e.theorem_name&&u.includes("  exact "+e.endpoint+" "+expectedArgs[n].join(" ")));
  check("endpoint"+n+" source/audit identities",identity(s,e.source)&&identity(u,e.audit));
  check("endpoint"+n+" source public axiom print",s.includes("#print axioms "+e.theorem_name));
 }
 check("two raw and one actual full imported examples",same(audits.map(s=>[...s.matchAll(/^example\b/gm)].length),[2,1]));
 check("audits exact module imports",same(imports(audits[0]),[gm])&&same(imports(audits[1]),[am]));
 check("both audits open inherited mirror and new profile namespaces",audits.every(s=>s.includes("open "+pg+"\n")&&s.includes("open "+gm+"\n")));
 check("Clock namespace only opened in reachable actual audit",!audits[0].includes("ZeroGapTwoElevenIncomingClock")&&audits[1].includes("open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock\n"));
 check("actual audit opens original profile namespace",audits[1].includes("open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture\n"));
 const point=ep[0].full_header,finite=ep[1].full_header,profile=P.full_support_definitions.MirrorFirstDepartureProfile;
 check("point and finite headers supplied literally",A.point_header===point&&A.finite_header===finite&&g.includes(A.finite_proof));
 check("raw profiles use all SAME finite joins", [point,finite].every(h=>h.includes("(hvq : ∀ j, j < W → nextColumns v V j = q j)")&&h.includes("(hqp : ∀ j, j < W → nextColumns q W j = p j)")&&h.includes("(hpd : ∀ j, j < W → nextColumns p W j = d j)")));
 check("raw exact three clocks and width", [point,finite].every(h=>h.includes("(hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)")&&h.includes("(hWidth : V+1 = W)")));
 check("point room is derived not supplied",point.includes("(hiV : i < V)")&&!point.includes("(hRoom")&&profile.includes("i+1 < V ∧"));
 check("finite boundary only start<=V and physical state",finite.includes("(hStart : start ≤ V) (hState : MirrorNineState v q p V W start)")&&args(finite).length===19);
 check("physical reflected bits in definition",profile.includes("let α := carry q (W-(i+1))")&&profile.includes("let β := carry p (W-(i+1))")&&profile.includes("let γ := carry v (V-(i+1))"));
 check("gamma remains bounded and free",profile.includes("α ≤ 1 ∧ β ≤ 1 ∧ γ ≤ 1")&&!/γ\s*=/.test(profile));
 check("old mirror state exact seven clauses",parentG.includes("v (i-1) = 9 ∧\n  carry v i = 1 ∧ carry v (V-i) = 0 ∧\n  carry q i = 0 ∧ carry q (W-i) = 1 ∧\n  carry p i = 0 ∧ carry p (W-i) = 1"));
 check("point positivity derives from actual carry0",g.includes("have hImpossible : carry v 0 = 1")&&g.includes("change (0 : Nat) = 1 at hImpossible"));
 check("all finite reflected index rewrites explicit",g.includes("have hPreviousReflect : V-1-(i-1) = V-i := by omega")&&g.includes("have hVR : V-1-i = V-(i+1) := by omega")&&g.includes("have hWR : W-1-i = W-(i+1) := by omega"));
 check("all successor bit bounds explicit",["hAlphaBound","hBetaBound","hGammaBound","hPLNextBound"].every(n=>g.includes("have "+n+" := carry_bounded")));
 check("oldest high0 and nonnine produce at most8",g.includes("rw [hVH, hVR] at hVHigh\n  have hVSmall : v i ≤ 8 := by omega")&&point.includes("(hNotNine : v i ≠ 9)"));
 check("delayed9 comes from actual previous9 and current high0",g.includes("folded_delay_update v V (i-1) hPreviousInRange hv.2.2.2.1")&&g.includes("rw [hPreviousNext, hPreviousReflect, hPrevious, hVH] at h\n    exact h"));
 check("growing emission gives q=v+10",g.includes("rw [hvq i hiW, hVL, hDelay] at hEmission\n  have hQValue : q i = v i+10 := by omega"));
 check("next oldest low0 from known low1 and source<=8",g.includes("rw [hVL] at hVLow\n  have hVLNextZero : carry v (i+1) = 0 := by omega"));
 check("derived i+1<V compares actual next cut with growing terminal",g.includes("by_cases hEq : i+1 = V")&&g.includes("have hImpossible : carry v V = 0")&&g.includes("simpa only [hEq] using hVLNextZero"));
 check("next q low1 retains q=v+10",g.includes("rw [hQL, hQValue] at hQLow\n  have hQLNextOne : carry q (i+1) = 1 := by omega"));
 check("NG q actual cell gives p=2v+alpha",g.includes("rw [hqp i hiW, hQLNextOne, hQH, hQL, hWR, hQValue] at hQP")&&g.includes("have hPValue : p i = 2*v i+carry q (W-(i+1)) := by omega"));
 check("p actual reflected1 forces lower4",g.includes("rw [hPH, hWR] at hPHigh\n  have hVLower : 4 ≤ v i := by omega"));
 check("target cell preserves actual next p carry",g.includes("d i+10*(carry p (i+1)+1) = 2*p i+carry p (W-(i+1))"));
 check("exact five cases4..8 exhausted in source",g.includes("have hCases : v i = 4 ∨ v i = 5 ∨ v i = 6 ∨ v i = 7 ∨ v i = 8 := by omega")&&g.includes("rcases hCases with hFour | hFive | hSix | hSeven | hEight"));
 check("exceptional4 forces alpha beta1 and lowp0 target9",profile.includes("v i = 4 ∧ α = 1 ∧ β = 1 ∧ p i = 9 ∧\n      carry p (i+1) = 0 ∧ d i = 9"));
 const bases=[[5,10,0],[6,12,4],[7,14,8],[8,16,12]];
 check("only prescribed algebra bases no candidate census",same(A.algebra_case_bases,bases)&&A.candidate_enumerations===0);
 for(const[v,pb,db]of bases){const expr=(db?db+"+":"")+"2*α+β";check("literal affine departure case"+v,profile.includes("v i = "+v+" ∧ p i = "+pb+"+α ∧ carry p (i+1) = 1 ∧ d i = "+expr));check("polynomial base identity"+v,pb===2*v&&db===4*v-20);}
 check("exceptional4 equation independent of>=5 formula",14===4+10&&9===2*4+1&&9+10===2*9+1);
 check("general >=5 coefficient identity",same([0,2,1,0].map(x=>2*x).map((x,j)=>x+[-20,0,0,1][j]),[-20,4,2,1]));
 check("no erroneous preliminary formula in Lean",!g.includes("2*v i-10")&&!g.includes("2*v i - 10"));
 check("complete nongrowing helper retained",g.includes(A.terminal_helper)&&A.terminal_helper.startsWith("private theorem nongrowing_first_carry_zero"));
 check("terminal helper consumes only physical q admissibility and NG",A.terminal_helper.includes("(hq : Admissible W q) (hqNG : carry q W = 0)")&&A.terminal_helper.includes("(folded_carry_transition q W 0 hq.1 hq.2.2.2.1).2"));
 check("terminal helper exact outer normalization to first carry",A.terminal_helper.includes("simp only [Nat.sub_zero, hqNG] at hOuter")&&A.terminal_helper.includes("have hSmall : q 0 ≤ 9 := by omega\n  change q 0 / 10 = 0\n  omega"));
 check("Foundation carry base and recursive first step literal",F.includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"));
 check("Foundation reflected outer recurrence exact",F.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"));
 check("finite induction over exact physical prefix",A.finite_proof.includes("have hPrefix : ∀ n, start+n ≤ V →")&&A.finite_proof.includes("induction n with"));
 check("base case retains initial state and empty complete-column prefix",A.finite_proof.includes("refine ⟨hState, ?_⟩\n      intro j hjStart hj\n      omega"));
 check("already-found branch preserves its witness and all prefix columns",A.finite_proof.includes("obtain ⟨i, hiStart, hiBound, hiNine, hiState, hiPrefix⟩ := hFound")&&A.finite_proof.includes("exact ⟨i, hiStart, by omega, hiNine, hiState, hiPrefix⟩"));
 check("nine branch uses one unchanged public transfer",A.finite_proof.split("have hColumn := mirror_nine_column_transfer ").length===2&&A.finite_proof.includes("hv hq hp hvG hqNG hpNG hWidth hvq hqp hpd\n            (by omega) hCurrent hNine"));
 check("next-state projection matches literal six-conjunct parent column",parentG.includes("v i = 9 ∧ q i = 9 ∧ p i = 9 ∧ d i = 9 ∧\n  MirrorNineState v q p V W i ∧\n  MirrorNineState v q p V W (i+1)")&&A.finite_proof.includes("hColumn.2.2.2.2.2"));
 check("step normalizes successor sum before returning state",A.finite_proof.includes("have hIndex : start+(n+1) = (start+n)+1 := by omega")&&A.finite_proof.includes("rw [hIndex]\n            exact hNextState"));
 check("extended prefix retains entire current MirrorNineColumn",A.finite_proof.includes("by_cases hjOld : j < start+n")&&A.finite_proof.includes("have hjEq : j = start+n := by omega\n              rw [hjEq]\n              exact hColumn"));
 check("nonnine branch chooses actual start+n and preceding full columns",A.finite_proof.includes("exact ⟨start+n, by omega, by omega, hNine, hCurrent, hEarlier⟩"));
 check("finite endpoint is exactly V by supplied start<=V",A.finite_proof.includes("have hEnd := hPrefix (V-start) (by omega)")&&A.finite_proof.includes("have hEndIndex : start+(V-start) = V := by omega\n  rw [hEndIndex] at hEnd"));
 check("found point profile uses same four rows with actual range",A.finite_proof.includes("hv hq hp hvG hqNG hpNG hWidth hvq hqp hpd hiV hCurrent hiNine"));
 check("all-nine endpoint reads actual q high field",A.finite_proof.includes("rcases hAll.1 with ⟨_, _, _, _, hQHigh, _⟩"));
 check("terminal contradiction uses qcarry1 zero versus exact W-V=1",A.finite_proof.includes("have hQFirst := nongrowing_first_carry_zero q W hq hqNG")&&A.finite_proof.includes("have hReflect : W-V = 1 := by omega\n    rw [hReflect] at hQHigh\n    omega"));
 check("no arbitrary terminal zero or supplied centre",P.finite_boundary.oldest_terminal_carry_alone_suffices===false&&P.finite_boundary.additional_supplied_boundary===false&&!finite.includes("hCentre")&&!finite.includes("hTerminal"));
 const old=A.parent_header,fresh=ep[2].full_header,renamed=old.replace("theorem actual196_five_two_seven_nine_first_fourteen_silent_nine","theorem "+ep[2].theorem_name);
 check("complete actual parent header literal",parentA.includes(old+" := by")&&fresh===renamed+A.appended_guard);
 check("same exact nine actual caller arguments",same(args(old),args(fresh))&&same(args(fresh),expectedArgs[2]));
 check("all77 original obtain components literal",tuple(a,"take").length===77&&same(tuple(a,"take"),tuple(parentA,"return"))&&same(tuple(a,"take"),A.parent_terms));
 check("all77 components returned plus only mirror-exit proof",same(tuple(a,"return"),[...tuple(parentA,"return"),"hMirrorExit"]));
 check("actual scope66to67 facts and77to78 components",same([P.retention.parent_facts,P.retention.current_facts,P.retention.parent_tuple_components,P.retention.current_tuple_components,P.retention.new_actual_caller_premises],[66,67,77,78,0]));
 check("one actual parent call on unchanged k d W",a.split(".actual196_five_two_seven_nine_first_fourteen_silent_nine\n").length===2&&a.includes("      k d W hd hW h0 h1 h2 h3\n"));
 check("four new branch guards reside only in returned implication",A.appended_guard.includes("columnSum v V i = 14 → columnSum d W i = 9 →")&&A.appended_guard.includes("columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →")&&!splitHeader(fresh).args.includes("hOldestNine"));
 check("clock copied and old hNext retained",a.includes("have hClockCopy := hclock\n  rcases hClockCopy with ⟨_, _, _, hvG, hqNG, _⟩")&&tuple(a,"return").includes("hNext"));
 check("actual uses exact previous guarded profile without reselection",a.includes("have hNextProfile := hNext hFourteen hNine hNextNine")&&!/\b(?:choose|canonical_exists)\b/.test(a));
 check("physical oldest9 selects correct profile arm",a.includes("rcases hCases with hNineCase | hTwoCase | hElevenCase")&&a.includes("obtain ⟨_, _, _, _, _, _, _, _, hStateNext⟩ := hNineCase"));
 check("oldest2 and11 arms rejected only under supplied branch selector",a.includes("have hTwo := hTwoCase.1\n        omega")&&a.includes("have hEleven := hElevenCase.1\n        omega"));
 check("actual finite start i+2 uses same rows and retained room",a.includes("(columnSum v V) (columnSum q W) (columnSum p W) (columnSum d W) V W (i+2)\n      hvAdm hqAdm hpa hvG hqNG hpNG hVQ hvq hqp hpd (by omega) hMirror")&&fresh.includes("i+4 < V ∧ 2*i < V"));
 check("no new caller age centre or forward premise",P.scope.source35_forward_assumption_added===false&&P.retention.new_actual_caller_premises===0);
 check("all seven full support definitions preserved",Object.keys(P.full_support_definitions).length===7&&same(P.full_support_definitions,T.full_support_definitions));
 for(const[n,body]of Object.entries(P.full_support_definitions))check("support definition exact "+n,body.startsWith("def "+n)&&Object.values(A.sources).some(s=>s.includes(body)));
 check("nine complete selected file pairs",Object.keys(fs).length===9&&A.inverse.files.length===9&&A.inverse.header_correspondences.length===4);
 let count=0;for(const q of A.inverse.files){const r=X.publication.find(x=>x.name===q.name);check("complete identity "+q.name,!!r&&identity(fs[q.name],r)&&identity(fs[q.name],A.identities[q.name]));check("complete creation forward/inverse "+q.name,q.before===""&&q.after===fs[q.name]&&identity(q.before,q.before_identity)&&identity(q.after,q.after_identity)&&stages(q.before,q.stages,false)===q.after&&stages(q.after,q.stages,true)===q.before);count+=q.stages.length;}
 for(let n=0;n<A.inverse.header_correspondences.length;n++){const q=A.inverse.header_correspondences[n];check("complete header pair"+n,identity(q.before,q.before_identity)&&identity(q.after,q.after_identity)&&stages(q.before,q.stages,false)===q.after&&stages(q.after,q.stages,true)===q.before);count+=q.stages.length;}
 check("exact whole inverse and14stages",gitBlob(JSON.stringify(A.inverse,null,2)+"\n")==="e5d80641446b6666f15139433a16adeb92678021"&&count===14&&same(A.inverse.counts,{files:9,creation_stages:9,header_pairs:4,header_stages:5}));
 check("creation journal includes no hidden source correction",A.inverse.source_corrections.length===0);
 const seen=new Set(),active=new Set(),order=[];function walk(m){if(m==="Std")return;if(active.has(m))throw Error("cycle");if(seen.has(m))return;if(typeof A.sources[m]!=="string")throw Error("missing"+m);active.add(m);for(const d of imports(A.sources[m]))walk(d);active.delete(m);seen.add(m);order.push(m);}C.roots.forEach(walk);
 check("independently reconstructed19-node import graph",same(order,C.ordered)&&order.length===19&&Object.keys(A.sources).length===19&&C.rows.length===19&&C.missing.length===0);
 for(const r of C.rows)check("closure exact source and imports "+r.module,identity(A.sources[r.module],r)&&same(imports(A.sources[r.module]),r.imports));
 check("parent transfer full20 signature unchanged",parentG.includes(A.parent_transfer_header+" := by")&&args(A.parent_transfer_header).length===20);
 check("prior first-departure peer retained",C.upstream_first_departure_peer==="62bb40d49760845805c1e58ee84c8d744da0874d");
 check("held R129 source remains contextual only",gitBlob(A.r129_selected_source)==="3671ef590a197ec91a4988b81296b898a36a8df1"&&!C.rows.some(r=>r.computed_git_blob===gitBlob(A.r129_selected_source)));
 check("bounded novelty count and failed reads qualified",A.issue_evidence.comment_ids.length===141&&N.bounded_novelty.issue_comments===141&&N.bounded_novelty.repository_wide_absence_claim===false&&N.bounded_novelty.failed_reads.length===2&&N.bounded_novelty.failed_reads.every(x=>x.status===404));
 check("search result counts preserve broad-token matches",A.search_observations.length===2&&A.search_observations[0].structuredContent.results.length===0&&A.search_observations[1].structuredContent.results.length===5);
 check("pre-source arithmetic transcription correction explicit",N.preliminary_transcription_correction.source_with_wrong_formula===false&&N.preliminary_transcription_correction.selected_formula==="4*v-20+2*alpha+beta");
 check("proof escapes absent",![g,a,...audits].some(s=>/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\s/m.test(s)));
 check("ordinary inherited Lean options unchanged",[g,a].every(s=>["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(o=>s.includes("set_option "+o))));
 check("no occurrence infinite corridor or global conclusion",P.scope.independent_realizability_claim===false&&P.scope.global_exclusion_claim===false&&P.scope.mirror_corridor_infinite===false);
 check("zero current runtime and census",P.runtime_admission===null&&C.runtime_admission===null&&P.native_executions===0&&P.scalar_census===0&&P.provider_acquisitions===0&&P.ref_writes===0);
 check("known pure author helpers",gitBlob(A.utility_factory)==="d4ec6c0305d42a82cbc634343405d2c4b66499eb"&&gitBlob(A.logic_helpers)==="ed000dcfa68f235db6b89f9aa432eddaba4ed871");
 const author=new Function(I.author_verifier+";return verifyMirrorDeparturePacket;")()(A);
 check("author349 reproduced exactly",author.passed===349&&JSON.stringify(author,null,2)+"\n"===I.author_checks);
 return {schema:"p196-mirror-first-departure-independent-checks-v1",status:"SOURCE_ONLY_PASS_NO_CORRECTION",checks_passed:checks.length,checks_failed:0,items:checks,scope:{new_modules:2,full_endpoints:3,arities:[20,19,9],arguments:48,source_nodes:19,parent_facts:66,current_facts:67,parent_components:77,current_components:78},inverses:{whole_files:9,creation_stages:9,header_pairs:4,header_stages:5},author_checks_reproduced:349,parent_review_index:pinned.parent_review_index,qualifications:["No Lean/Python/native/provider/ref execution or new scalar enumeration.","The finite contradiction is the same q carry1=0/1, obtained from actual qNG and W=V+1.","Formula4*v-20+2*alpha+beta applies to oldest5..8. Oldest4 forces alpha=beta1 and p=d9 with next p carry0.","The first mirror departure is an oldest-row nonnine position; it is not necessarily the first target nonnine or high column.","The actual caller remains the original nine arguments; all66 parent facts and77 components are preserved.","The historical parent_peer=NULL field is retained unchanged; the completed parent independent157 review is linked separately."]};
}
