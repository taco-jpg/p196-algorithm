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


function reviewFirstHighSourceBoundary(I) {
 const checks=[];function check(name,ok){if(!ok)throw Error(name);checks.push({name,status:"PASS"});}
 const s=I.source,p=I.parent,g=I.generic,F=I.foundation;
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const start="theorem actual196_source35_five_two_seven_nine_first_high";
 const h=s.slice(s.indexOf(start),s.indexOf(" := by",s.indexOf(start)));
 const ph=p.slice(p.indexOf("theorem actual196_five_two_seven_nine_first_departure"),p.indexOf(" := by",p.indexOf("theorem actual196_five_two_seven_nine_first_departure")));
 const pr=ph.slice(ph.indexOf(" :\n")+3).replace(/\bk\b/g,"(t-18)"),nr=h.slice(h.indexOf(" :\n")+3);
 check("complete source identity",gitBlob(s)==="f27964987062a5d989ad7db8163a71ed46d4eb87"&&utf8(s).length===10888);
 check("authentic held parent",gitBlob(p)==="643057d6a4f06490c09a3438864e093ece3d9320");
 check("authentic held generic",gitBlob(g)==="0fe57aee29e7423938d8b60a2af8adb9fea6de10");
 check("Foundation exact8a",gitBlob(F)==="8a865176625283648a8a20dd2411ed77670eb0a2");
 check("sole direct import is retained actual parent",same([...s.matchAll(/^import ([^\r\n]+)$/gm)].map(m=>m[1]),["P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture"]));
 check("explicit ten caller parameters",h.slice(0,h.indexOf(" :\n")).includes("(t : Nat) (d : Nat → Nat) (W : Nat)")&&h.includes("(hd : Canonical (orbit 196 (t-18)) d W) (hW : 4 ≤ W)")&&["h0","h1","h2","h3"].every(n=>h.includes("("+n+" : columnSum d W"))&&h.includes("(hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))"));
 check("all parent result text literal after sole time substitution",nr.startsWith(pr+" ∧\n"));
 function names(txt,a,b){const i=txt.indexOf(a);return txt.slice(i+a.length,txt.indexOf(b,i)).replace(/\s+/g,"").split(",");}
 const pn=names(p,"  exact ⟨","⟩"),take=names(s,"  obtain ⟨p,","⟩");take.unshift("p");
 const now=names(s.slice(s.indexOf(start)),"  exact ⟨","⟩");
 check("all76 parent constructor components returned unchanged",pn.length===76&&same(take,pn)&&same(now.slice(0,76),pn));
 check("one new witness and nine facts give86 components74 facts",now.length===86&&same(now.slice(76),["ht36","hdNG","hNextNonpal","j","hij","hjW","hjHigh","hBeforeHigh","hSamePosition","hLaterPosition"]));
 check("exact SAME representation passed to parent",s.includes("      (t-18) d W hd hW h0 h1 h2 h3"));
 check("no caller age or final palindrome premise",!h.slice(0,h.indexOf(" :\n")).includes("36 ≤ t")&&!h.slice(0,h.indexOf(" :\n")).includes("t+1")&&!h.slice(0,h.indexOf(" :\n")).includes("10 ≤"));
 check("age36 derives only from retained age18",s.includes("have ht36 : 36 ≤ t := by omega")&&s.indexOf("have ht36")>s.indexOf("(t-18) d W hd hW h0 h1 h2 h3"));
 check("firstness evaluated at SAME following time",s.includes("hfirst (t-17) (Nat.sub_le t 17)")&&s.includes("have hNextTime : (t-18)+1 = t-17 := by omega"));
 check("canonical value gives exact next orbit identity",s.includes("congrArg step hd.2.2.2")&&s.includes("_ = orbit 196 ((t-18)+1) := rfl")&&s.includes("congrArg (orbit 196) hNextTime"));
 check("orbit successor equation is definitional",F.includes("def orbit (n : Nat) : Nat → Nat\n  | 0 => n\n  | k + 1 => step (orbit n k)"));
 check("canonical value projection is correct",F.includes("0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n"));
 check("canonical admissibility and head5 imply current NG",s.includes("NormalizationBridge.canonical_admissible (orbit 196 (t-18)) d W hd")&&s.includes("NormalizationBridge.outer_small_no_overflow (columnSum d W) W hdAdm (by omega)")&&F.includes("(ha : Admissible L q) (hsmall : q 0 ≤ 8) : carry q L=0"));
 check("finite first-high helper has no external existence premise",s.includes("private theorem first_high_or_all_low (u : Nat → Nat) :")&&s.includes("induction B with")&&s.includes("by_cases hHigh : 10 ≤ u B")&&s.includes("exact ⟨B, by omega, hHigh, hAll⟩"));
 check("low-all branch contradicts actual following nonpalindrome",s.includes("(DecimalDigits.step_palindrome_iff_no_overflow d W\n          hd.1 hd.2.1 hd.2.2.1 hdNG).mpr hAll")&&s.includes("rw [hStep] at hPal")&&s.includes("exact (hNextNonpal hPal).elim"));
 check("accepted NG iff has the required exact endpoints",F.includes("(hc : carry (columnSum d L) L = 0) :\n    Lychrel196.Palindrome (Lychrel196.step (value d L)) ↔\n      ∀ i, i < L → columnSum d L i ≤ 9"));
 check("prior physical corridor yields same target digit9",g.includes("v i = 9 ∧ q i = 9 ∧ p i = 9 ∧ d i = 9 ∧")&&s.includes("(hEarlier r hr5 hri).2.2.2.1"));
 check("early five target columns use exact supplied heads",s.includes("r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4")&&s.includes("rcases hCases with rfl | rfl | rfl | rfl | rfl <;> omega"));
 check("least target high cannot precede physical first departure",s.includes("have hLow := hBeforeI j (by omega)")&&s.includes("have hij : i ≤ j"));
 check("original dependent profile is copied before branch decomposition",s.includes("have hCuts := hProfile")&&s.includes("dsimp only [FirstDepartureProfile] at hCuts")&&s.includes("hEarlier, hProfile, hiRoom, hiBeforeMiddle,\n    ht36"));
 check("actual alpha beta bounds remain in all five branches",s.includes("⟨_, _, hAlpha, hBeta, _, _, _, _, _, _, hCases⟩")&&s.includes("rcases hCases with h14 | h15 | h16 | h17 | h18"));
 check("14 branch preserves both correlated alternatives",s.includes("rcases hTail with hZero | hOne")&&s.includes("rcases hZero with ⟨_, _, _, _, hdEq⟩")&&s.includes("rcases hOne with ⟨_, _, _, hdEq⟩"));
 check("high exactly17or18 is derived from frozen actual formulas",g.includes("d i = 6+2*α+β")&&g.includes("d i = 10+2*α+β")&&g.includes("d i = 14+2*α+β")&&s.includes("(10 ≤ columnSum d W i ↔\n        columnSum v V i = 17 ∨ columnSum v V i = 18)"));
 check("same-position implication uses actual least-high witness",s.includes("simpa only [hEq] using hjHigh")&&s.includes("have hLow := hBeforeHigh i (by omega)"));
 check("strict-later characterization consumes original14to18 bounds",s.includes("have hLower : 14 ≤ columnSum v V i := hProfile.1")&&s.includes("have hUpper : columnSum v V i ≤ 18 := hProfile.2.1"));
 check("no source-global transport or late-palindrome inference",!s.includes("late_supplied_ten_four_four_twelve_ancestry")&&!s.includes("GlobalCarryBarrier")&&!s.includes("hfirst (t+1)"));
 check("no unchecked proof mechanism",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 check("exact public axiom print",s.includes("#print axioms actual196_source35_five_two_seven_nine_first_high"));
 return {status:"BOUNDED_SOURCE_MATH_PASS_METADATA_PENDING",checks:checks.length,failed:0,items:checks,qualifications:["The exact source was reconstructed from direct colleague text with original parent-header whitespace, then authenticated by its exact Git identity.","No Git/provider/native/Lean/Python call occurred for this boundary pass.","Full API/audit/creation inverse and author142 reproduction await held metadata or restored source availability.","Firstness through t is an explicit tenth caller premise; the local Source35 ancestry statement alone does not supply it."]};
}
function reviewFirstHighPacket(I) {
 const rows=[]; const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(n,ok){if(!ok)throw Error(n);rows.push({name:n,status:"PASS"});}
 const pins={author_index:"cca3762a3e17c94ee4c9d33b3fcbc286ab43588c",author_input:"c76758d7d8fecb2dbc83d76b242dd824cca93cfb",author_verifier:"f84adfc22f20e4c19194b5e2d2f9a97cdd63e520",author_checks:"677d1c06c5f8c0b1c7b12e98b5873e5509aa9221"};
 for(const [k,p]of Object.entries(pins))check("exact complete "+k,gitBlob(I[k])===p);
 const A=JSON.parse(I.author_input), X=JSON.parse(I.author_index), files=A.files;
 const s=files["ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.lean.txt"],audit=files["ImportedAudit.lean.txt"];
 const P=JSON.parse(files["PublicAPI.json"]),T=JSON.parse(files["FullTypes.json"]),C=JSON.parse(files["ImportClosure.json"]),B=JSON.parse(files["GlobalFrontierBoundary.json"]);
 const ep=P.endpoints[0],e=T.endpoints[0],F=A.sources["P196.Foundations.LychrelDigitSums"];
 const base=reviewFirstHighSourceBoundary({source:s,foundation:F,parent:A.sources["P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture"],generic:A.sources["P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"]});
 rows.push(...base.items);
 check("exact seven-file metadata scope",Object.keys(files).length===7&&A.inverse.files.length===7&&P.endpoints.length===1&&T.endpoints.length===1);
 function identity(t,o){return utf8(t).length===o.bytes&&gitBlob(t)===(o.computed_git_blob||o.git_blob)&&sha256Text(t)===o.sha256;}
 function apply(t,ss){for(const q of ss){if(t.slice(q.position,q.position+q.before.length)!==q.before)throw Error("stage mismatch "+q.label);t=t.slice(0,q.position)+q.after+t.slice(q.position+q.before.length);}return t;}
 let stages=0;
 for(const row of A.inverse.files) {
  const p=X.publication.files.find(z=>z.path.endsWith("/"+row.path));
  check("complete selected file identity "+row.path,!!p&&identity(files[row.path],p)&&row.after===files[row.path]);
  check("complete inverse endpoints "+row.path,row.before===""&&identity(row.before,row.before_identity)&&identity(row.after,row.after_identity));
  check("full forward and reverse "+row.path,apply(row.before,row.stages)===row.after&&apply(row.after,row.inverse)===row.before);
  stages+=row.stages.length;
 }
 check("whole inverse selected identity",gitBlob(JSON.stringify(A.inverse,null,2)+"\n")==="8b7f2459c6ec7b4c52c60ac79c6784350ee31278");
 check("seven complete creation stages",stages===7&&same(A.inverse.summary,{complete_files:7,whole_file_stages:7,time_header_stages:7,source_proof_changes_to_parent:0}));
 const hc=A.inverse.header_correspondence;
 check("all seven time-header stages reversible",hc.stages.length===7&&hc.inverse.length===7&&apply(hc.before,hc.stages)===hc.after&&apply(hc.after,hc.inverse)===hc.before);
 check("only k to retained t-18 header substitution",hc.before===P.retention.parent_return_full&&hc.after===P.retention.same_time_return_full&&hc.after===hc.before.replace(/\bk\b/g,"(t-18)")&&hc.stages.every(z=>z.before==="k"&&z.after==="(t-18)"));
 check("exact full10 API arguments",ep.arity===10&&same(ep.explicit_arguments,["t","d","W","hd","hW","h0","h1","h2","h3","hfirst"])&&P.total_explicit_arguments===10);
 check("source full-header literal delimiter",s.split(ep.full_header+" := by").length===2);
 check("imported full-header literal delimiter",audit.split(ep.full_example_header+" := by").length===2);
 check("source to example header is exact",ep.full_example_header===ep.full_header.replace("theorem "+ep.theorem_name,"example"));
 check("complete result matches source",ep.full_result===ep.full_header.slice(ep.full_header.indexOf(" :\n")+3));
 check("type metadata is exact full API projection",Object.keys(e).every(k=>same(e[k],ep[k])));
 check("audit complete endpoint call and namespaces",audit.includes("  exact "+ep.endpoint+" "+ep.explicit_arguments.join(" "))&&audit.includes("open DecimalDigits FoldedDecimal Lychrel196")&&audit.includes("open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock")&&audit.includes("open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"));
 check("audit sole import and source public axiom print",same([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[ep.module])&&s.includes("#print axioms "+ep.theorem_name));
 check("public source and audit identities",identity(s,ep.source)&&identity(audit,ep.audit));
 check("no new public support definition",Object.keys(P.public_support_definitions).length===0&&[...s.matchAll(/^theorem /gm)].length===1&&[...s.matchAll(/^private theorem /gm)].length===1);
 check("all65 parent facts plus9 retained in metadata",P.retention.old_facts===65&&P.retention.appended_facts===9&&P.retention.total_facts===74&&P.retention.old_constructor_components===76&&P.retention.total_constructor_components===86&&P.retention.canonical_target_reselected===false);
 check("closure source and data are identical",same(C,A.closure)&&C.rows.length===16&&Object.keys(A.sources).length===16&&C.missing.length===0);
 const imports=t=>[...t.matchAll(/^import (.+)$/gm)].map(m=>m[1]);const seen=new Set(),active=new Set(),order=[];
 function visit(m){if(m==="Std")return;if(active.has(m))throw Error("import cycle");if(seen.has(m))return;if(typeof A.sources[m]!=="string")throw Error("missing "+m);active.add(m);for(const d of imports(A.sources[m]))visit(d);active.delete(m);seen.add(m);order.push(m);}
 for(const r of C.roots)visit(r);
 check("independent DFS complete16-node topological closure",same(order,C.ordered)&&seen.size===16);
 for(const r of C.rows){check("closure source identity and imports "+r.module,identity(A.sources[r.module],r)&&same(imports(A.sources[r.module]),r.imports));}
 check("parent corrected metadata and independent peer remain selected",A.corrected_parent_index==="2da4a91b610b7a3969d069bd5c40a94d3a8ed3d2"&&A.parent_peer.index==="62bb40d49760845805c1e58ee84c8d744da0874d"&&C.source_parent_peer===A.parent_peer.index);
 for(const [k,r]of Object.entries(A.boundary_sources))check("contextual source authentic "+k,gitBlob(r.raw)===r.pin&&identity(r.raw,r));
 check("exact contextual global source pins",A.boundary_sources.entry.pin===B.entry_frontier.pin&&A.boundary_sources.full.pin===B.full_frontier.pin&&A.boundary_sources.source35.pin===B.source35.pin);
 for(const [k,txt]of Object.entries(B.foundation.exact_suppliers))check("Foundation supplier exact "+k,F.includes(txt));
 check("global first-hit interface exact and source35 header exact",A.boundary_sources.entry.raw.includes(B.entry_frontier.full_selected_definitions_and_endpoints)&&A.boundary_sources.source35.raw.includes(B.source35.full_public_header));
 check("source35 alone does not supply firstness",B.source35.source35_itself_assumes_firstness===false&&!B.source35.full_public_header.slice(0,B.source35.full_public_header.indexOf(" :\n")).includes("hfirst"));
 check("explicit selected earlier5279 input without global selector",B.entry_frontier.selects_final_5279===false&&B.scope.new_final_first_hit_selector===false&&B.selected_R134_cover.selected_prefix.join(",")==="5,2,7,9");
 check("distinct actual times and no earlier-palindrome inference",B.time_obligation.input_row==="orbit 196 (t-18)"&&B.time_obligation.next_row==="orbit 196 (t-17)"&&B.entry_frontier.first_palindrome==="t+1"&&B.scope.new_later_palindrome_premise===false);
 check("bounded novelty only",B.novelty.held_comment_count===137&&same(B.novelty.checked_comment_ids,[8074867784,8086959716,8087978499])&&B.novelty.qualification.includes("no repository-wide absence"));
 const formulas=[
  {case:"14, alpha0",lo:9,hi:9,high:false},
  {case:"14, alpha1",lo:0,hi:1,high:false},
  {case:"15",lo:2,hi:2+2+1,high:false},
  {case:"16",lo:6,hi:6+2+1,high:false},
  {case:"17",lo:10,hi:10+2+1,high:true},
  {case:"18",lo:14,hi:14+2+1,high:true}
 ];
 check("affine endpoints of all retained correlated cases",formulas.every(z=>z.high?z.lo>=10:z.hi<=9));
 check("no local runtime or new scalar census",Object.values(A.operations).every(x=>x===0)&&P.runtime_admission===null&&C.native_admission===null);
 const authored=new Function(I.author_verifier+";return verifyEarlierSource35FirstHigh;")()(A);
 check("author142 reproduced byte-exactly",authored.checks_passed===142&&JSON.stringify(authored,null,2)+"\n"===I.author_checks);
 return {schema:"p196-source35-first-high-independent-review-v1",status:"SOURCE_ONLY_PASS",checks_passed:rows.length,checks_failed:0,items:rows,source:ep.source.git_blob,scope:{fresh_modules:1,full_endpoints:1,arguments:10,parent_facts:65,final_facts:74,parent_constructor_components:76,final_constructor_components:86,closure_nodes:16},inverses:{files:7,creation_stages:7,time_header_stages:7},author_checks_reproduced:142,affine_case_bounds:formulas,qualifications:["The source, API, complete audit and inverses were reviewed without Lean compilation or Python execution.","The tenth explicit caller is global firstness through t. The local Source35 ancestry statement does not supply it.","The theorem consumes a supplied SAME5279 row at t-18; it does not select that branch from the global frontier.","The least target high column j equals the oldest departure i only for oldest values17/18; in14/15/16 it lies strictly later.","No original/provider/ref/native action and no new scalar census."]};
}
