function zeroBranchBlocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).trimEnd();
 return out;
}
function extractNative119(source,audit,namespace){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 const pubs=ds.filter(x=>!x[1]),examples=[...audit.matchAll(/^example\b/gm)];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},order={},counts={},calls={};
 function binders(type){
  let i=0,names=[];
  while(i<type.length){while(i<type.length&&/\s/.test(type[i]))i++;if(type[i]!=="(")break;const start=++i;let depth=1,colon=-1;
   while(i<type.length&&depth){if(type[i]==="(")depth++;if(type[i]===")")depth--;if(type[i]===":"&&depth===1&&colon<0)colon=i;i++;}
   if(depth||colon<0)throw Error("Unbalanced explicit binder");
   const ns=type.slice(start,colon).trim().split(/\s+/);if(ns.some(n=>!/^[A-Za-z_][A-Za-z0-9_]*$/.test(n)))throw Error("Unexpected explicit binder");names.push(...ns);
  }if(type[i]!==":")throw Error("Missing result separator");return names;
 }
 for(let i=0;i<pubs.length;i++){
  const d=pubs[i],n=namespace+"."+d[2],start=d.index+d[0].length,end=source.indexOf(":=",start);
  if(end<0||!examples[i])throw Error("Incomplete source/audit");
  const es=examples[i].index+examples[i][0].length,ee=audit.indexOf(":=",es);
  rawPublic[n]=source.slice(start,end);rawExpanded[n]=audit.slice(es,ee);fullPublic[n]=rawPublic[n].trim();fullExpanded[n]=rawExpanded[n].trim();
  order[n]=binders(rawPublic[n]);counts[n]=order[n].length;
  const next=i+1<examples.length?examples[i+1].index:audit.length;
  const body=audit.slice(ee,next).split(/^(?:#print|end\s)/m)[0].trim();
  const m=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]*?)\s*$/.exec(body);
  if(!m)throw Error("Missing exact imported caller");
  calls[n]={endpoint:m[1],args:m[2].trim().split(/\s+/)};
 }
 return {namespace,blocks:zeroBranchBlocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,
  full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,
  argument_order:order,explicit_argument_counts:counts,calls,private_names:ds.filter(x=>x[1]).map(x=>x[2])};
}



function checkTask48Review(texts, inputs, H) {
  const checks=[],ck=(name,pass)=>checks.push({name,pass:pass===true});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
  const refs=Object.fromEntries(inputs.references.map(r=>[r.id,r]));
  ck("exact complete reference set",eq(Object.keys(texts).sort(),Object.keys(refs).sort()));
  ck("eighteen complete ordinary references",inputs.reference_count===18 && inputs.references.length===18 && Object.keys(refs).length===18);
  for(const r of inputs.references){
    ck("whole immutable body "+r.id,typeof texts[r.id]==="string" && eq(H(texts[r.id]),pin(r)));
    ck("ordinary immutable locator "+r.id,/^[0-9a-f]{40}$/.test(r.commit) && !/(?:ORIGINAL.*(?:LOG|log)|\.olean$|\.tar(?:\.gz)?$|\.zip$)/.test(r.path));
  }
  ck("complete reference bytes",inputs.complete_reference_bytes===inputs.references.reduce((n,r)=>n+r.bytes,0));
  const ns="P196.Actual196NongrowthAdjacency.EighteenFiveSixNineIncoming";
  const name="actual196_eighteen_five_plus_nine_six_nine_incoming",ep=ns+"."+name;
  const core="756d2cb7faeb52863b362236ccfc6de82f43f507";
  const source=texts.source,audit=texts.audit,api=JSON.parse(texts.api),p=JSON.parse(texts.provenance);
  const E=extractNative119(source,audit,ns),B=E.blocks,D=zeroBranchBlocks(texts.donor);
  ck("exact reviewed source commit",inputs.reviewed_commit===core && refs.source.commit===core);
  ck("original audit same actual core",refs.audit.commit===core);
  ck("actual sealed author",inputs.author_final==="5fadff413a41426d873e9482914407c240645199");
  ck("source complete actual pin",H(source).bytes===11232 && H(source).git_blob==="150ecfc506d0d4186e8e8a525960bbf93e865f67");
  ck("audit complete actual pin",H(audit).bytes===1653 && H(audit).git_blob==="bfa9def9922d9998bf7ebc0bddc56b33aa5fa40e");
  ck("source original exact path",refs.source.path==="research/checkpoints/actual196-eighteen-five-six-nine-incoming/sources/EighteenFiveSixNineIncoming.lean.txt");
  ck("audit original exact path",refs.audit.path==="research/checkpoints/actual196-eighteen-five-six-nine-incoming/sources/ImportedAudit.lean.txt");
  const imports=["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"];
  ck("two exact source imports",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),imports));
  ck("metadata exact source imports",eq(api.imports,imports));
  ck("single current audit import",eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[ns]));
  ck("exact module namespace",source.includes("namespace "+ns+"\n") && source.endsWith("end "+ns+"\n"));
  for(const[id,s]of [["source",source],["audit",audit]]){
    ck(id+" explicit binders",s.includes("set_option autoImplicit false\n"));
    ck(id+" synchronous elaboration",s.includes("set_option Elab.async false\n"));
    ck(id+" unchanged recursion setting",s.includes("set_option maxRecDepth 100000\n"));
    ck(id+" unchanged heartbeat setting",s.includes("set_option maxHeartbeats 4000000\n"));
    ck(id+" no proof holes or added axioms",!/\b(?:sorry|admit|sorryAx)\b|^\s*(?:axiom|unsafe|opaque)\s/m.test(s));
    ck(id+" no known unavailable tactics",!/\b(?:by_contra|norm_num|native_decide)\b/.test(s));
  }
  ck("exact one public endpoint",eq(E.public_names,[ep]));
  ck("fifteen private declarations",E.private_names.length===15 && Object.keys(B).length===16);
  ck("one full imported example",E.example_count===1);
  ck("source one axiom print",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[name]));
  ck("audit one qualified axiom print",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[ep]));
  ck("author source print map",eq(api.source_axiom_commands,[ep]));
  ck("author audit print map",eq(api.audit_axiom_commands,[ep]));
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ck("complete actual "+key,eq(E[key],api[key]));
  ck("entire raw source/audit equality",E.raw_public_types[ep]===E.raw_expanded_types[ep]);
  ck("entire trimmed source/audit equality",E.full_public_types[ep]===E.full_expanded_types[ep]);
  ck("raw endpoint1119 bytes",H(E.raw_public_types[ep]).bytes===1119);
  ck("trimmed endpoint1113 bytes",H(E.full_public_types[ep]).bytes===1113);
  const args=["k","W","u","d","hcanon","hW","hu","h0","h1","h2","h3"];
  ck("eleven ordered public binders",eq(E.argument_order[ep],args));
  ck("eleven exact imported arguments",eq(E.calls[ep],{endpoint:ep,args}));
  ck("metadata ordered caller vector",eq(api.argument_order,E.argument_order));
  ck("metadata exact caller count",eq(api.explicit_argument_counts,{[ep]:11}));
  ck("metadata numeric imported count",api.explicit_imported_types===1 && typeof api.explicit_imported_types==="number");
  ck("metadata actual module",api.module===ns && eq(api.endpoints,[ep]));
  ck("metadata complete source pin",eq(api.source,H(source)));
  ck("metadata complete audit pin",eq(api.audit,H(audit)));
  ck("metadata native pending",api.status==="SOURCE_ONLY_UNCOMPILED" && api.native_acceptance===false);
  const helpers=["NgCell","ng_cell","GrowingHead","growing_head","same_canonical_columns","actual_predecessor","ng_zero_zero","canonical_clock_width_upper","actual_positive_clock"];
  ck("nine exact helper provenance names",eq(p.literal_helpers.map(r=>r.name),helpers));
  ck("full donor original locator",eq(p.literal_helper_donor,Object.fromEntries(["commit","path","bytes","sha256","git_blob"].map(k=>[k,refs.donor[k]]))));
  ck("author embedded donor copy literal",texts.donor_copy===texts.donor);
  for(const r of p.literal_helpers){
    ck("complete literal donor helper "+r.name,B[r.name]===D[r.name]);
    ck("helper exact documented pin "+r.name,eq(H(B[r.name]),pin(r)));
  }
  const fresh=["eighteen_forces_nongrowing","five_plus_nine_second_scalar","six_third_scalar","nine_fourth_scalar","current_width_at_least_eight","nongrowing_profile"];
  ck("six new private declarations",eq(p.new_private_theorems,fresh));
  ck("only intended new private and public declarations",eq(Object.keys(B).filter(n=>!helpers.includes(n)),[...fresh,name]));
  const donorReview=JSON.parse(texts.donor_review);
  ck("prior donor review exact source authority",donorReview.reviewed_commit===refs.donor.commit && donorReview.source.sha256===refs.donor.sha256);
  ck("prior donor review separately qualified",donorReview.status==="SOURCE_API_PASS_NATIVE_PENDING" && donorReview.native_acceptance===false && donorReview.checks_failed===0);
  const obligations={
    NgCell:["x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1","a = (x + lo) / 10 ∧ hi = (x + b) / 10","y + 10 * (a + hi) = 2 * x + lo + b"],
    ng_cell:["have hind : L-1-i = L-(i+1) := by omega","folded_carry_transition p L i hfit ha.2.2.2.1","next_column_no_overflow p L i hfit ha.2.2.2.1 hng","carry_bounded p L ha.2.2.1 (i+1) (by omega)","carry_bounded p L ha.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))"],
    GrowingHead:["y + 10*a = x+1 ∧ 1 = (x+b)/10"],
    growing_head:["(folded_carry_transition p L 0 ha.1 ha.2.2.2.1).2","next_column_overflow_outer p L ha.1 hg"],
    same_canonical_columns:["value_injective d e L hd.2.1 he.2.1","heq (L - 1 - i) hm"],
    actual_predecessor:["Canonical (orbit 196 (k-1)) a L","NormalizationBridge.canonical_admissible (orbit 196 k) a L hprev","representation_next (orbit 196 k) a (columnSum a L) L hprev","have hmax : nextWidth (columnSum a L) L ≤ L+1","exact (hcols i hi).symm.trans heq.symm"],
    canonical_clock_width_upper:["2*W ≤ k+7","DecimalWidthGrowth.numeric196_width_bounds k","DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d W hcanon"],
    actual_positive_clock:["(_hW : 5 ≤ W) : 0 < k","canonical_clock_width_upper k W d hc"],
    eighteen_forces_nongrowing:["by_cases hn : carry p L = 0","have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)","have hg : carry p L = 1 := by omega","have hh := growing_head p L 18 ha hg h0","have hl : carry p 1 = (p 0+0)/10 := rfl"],
    five_plus_nine_second_scalar:["(h : NgCell x 0 0 (5+9*u) a b)","x = 2+5*u ∧ a = 0 ∧ b = 1-u","ng_zero_zero x (5+9*u) a b h","have hu01 : u = 0 ∨ u = 1 := by omega","rcases hu01 with rfl | rfl"],
    six_third_scalar:["(h : NgCell x 0 (1-u) 6 a b)","x = 13-10*u ∧ a = 1-u ∧ b = 0","rcases h with ⟨hx,ha,hb,hl,hh,he⟩","rcases hu01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega"],
    nine_fourth_scalar:["(h : NgCell x (1-u) 0 9 a b)","a ≤ 1-u ∧ x = 4+5*a ∧ b = u","have hu01 : u = 0 ∨ u = 1 := by omega","have ha01 : a = 0 ∨ a = 1 := by omega","rcases hu01 with rfl | rfl <;> rcases ha01 with rfl | rfl"],
    current_width_at_least_eight:["have hW5 : W ≠ 5 := by","simp only [columnSum,reflected,Nat.reduceSub] at h1 h3","have hW6 : W ≠ 6 := by","simp only [columnSum,reflected,Nat.reduceSub] at h2 h3","have hW7 : W ≠ 7 := by","simp only [columnSum,reflected,Nat.reduceSub] at h3"],
    nongrowing_profile:["ng_cell p L 0 0 0 18","ng_cell p L 1 0 0 (5+9*u)","ng_cell p L 2 0 (1-u) 6","ng_cell p L 3 (1-u) 0 9","let v := carry p 4","have hv : v ≤ 1 := Nat.le_trans hs4.1 (Nat.sub_le 1 u)","have hvu : v ≤ 1-u := hs4.1","have hp3 : p 3 = 4+5*v := hs4.2.1","have hh4 : carry p (L-4) = u","have hboundary : L = 8 → u = 0 ∧ v = 0","have heq : v = u := by","simpa only [h8,Nat.reduceSub] using hh4","refine ⟨v,hv,hvu,?_,?_,?_,hboundary⟩","change [0,carry p 1,carry p 2,carry p 3,v] = [0,0,0,1-u,v]"],
    [name]:["current_width_at_least_eight W u d hW h1 h2 h3","actual_positive_clock k W d hcanon hW","actual_predecessor k W d hk hcanon hW","(hjoin 0 (by omega)).trans h0","(hjoin 1 (by omega)).trans h1","(hjoin 2 (by omega)).trans h2","(hjoin 3 (by omega)).trans h3","eighteen_forces_nongrowing (columnSum p L) L ha ho0","simpa only [nextWidth,if_pos hng] using hnext","subst L","nongrowing_profile (columnSum p W) W u ha (by omega) hu hng ho0 ho1 ho2 ho3","exact ⟨hW8,hk,by omega,p,v,hv,hvu,hcanP,ha,hng,hnext,hjoin,hrow,hlo,hhi,hboundary⟩"]
  };
  for(const[n,parts]of Object.entries(obligations))for(let i=0;i<parts.length;i++)ck("reviewed proof obligation "+n+" / "+(i+1),B[n].includes(parts[i]));
  const T=E.full_public_types[ep];
  const clauses={
    "canonical actual premise":"(hcanon : Canonical (orbit 196 k) d W)",
    "original bit parameter":"(hu : u ≤ 1)",
    "current width and decreasing clock":"8 ≤ W ∧ 0 < k ∧ (k-1) < k",
    "same existential predecessor":"Canonical (orbit 196 (k-1)) p W",
    "same predecessor admissibility":"Admissible W (columnSum p W)",
    "same predecessor nongrowth":"carry (columnSum p W) W = 0",
    "exact next width":"nextWidth (columnSum p W) W = W",
    "full all-column join":"(∀ i : Nat, i < W →\n          nextColumns (columnSum p W) W i = columnSum d W i)",
    "correlated existential bit":"v ≤ 1 ∧ v ≤ 1-u",
    "complete four columns":"[9,2+5*u,13-10*u,4+5*v]",
    "complete low vector":"[0,0,0,1-u,v]",
    "complete high vector":"[0,0,1-u,0,u]",
    "width-eight shared carry":"(W = 8 → u = 0 ∧ v = 0)"
  };
  for(const[n,s]of Object.entries(clauses))ck("full public contract "+n,T.includes(s));
  const foundational={
    Admissible:"0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)",
    Canonical:"0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n",
    nextWidth:"if carry q L = 0 then L else L + 1",
    folded_carry_transition:"carry q (i + 1) = (q i + carry q i) / 10 ∧\n    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10",
    next_column_no_overflow:"nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i)",
    carry_bounded:"∀ i, i ≤ L → carry q i ≤ 1",
    next_column_overflow_outer:"nextColumns q L 0 + 10 * carry q 1 = q 0 + 1",
    value_injective:"(heq : value a L = value b L) : ∀ i, i < L → a i = b i",
    canonical_exists:"∃ d L, Canonical n d L",
    orbit_positive:"0 < Lychrel196.orbit n k",
    canonical_admissible:"(hc : Canonical n d L) : Admissible L (columnSum d L)",
    representation_next:"∃ e, Canonical (Lychrel196.step n) e (nextWidth q L) ∧\n      ∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i",
    decimalLength_of_canonical:"(hc : Canonical n d L) : decimalLength n = L",
    numeric196_width_bounds:"∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7"
  };
  for(const[n,s]of Object.entries(foundational))ck("accepted dependency contract "+n,texts.foundation.includes(s));
  const union=JSON.parse(texts.provider_union),found=union.providers.find(r=>r.module===imports[0]),prefix=union.providers.find(r=>r.module===imports[1]);
  ck("complete Foundation accepted source pin",found.source.bytes===H(texts.foundation).bytes && found.source.sha256===H(texts.foundation).sha256 && found.source.git_blob===H(texts.foundation).git_blob);
  ck("complete Prefix accepted source pin",prefix.source.bytes===H(texts.prefix).bytes && prefix.source.sha256===H(texts.prefix).sha256);
  ck("Prefix import closure",eq([...texts.prefix.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[imports[0]]));
  ck("retained accepted dependency metadata",found.accepted_key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7" && prefix.accepted_key==="f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9");
  const status=JSON.parse(texts.source_status),author=JSON.parse(texts.author_checks),diag=JSON.parse(texts.scalar_diagnostics),receipt=JSON.parse(texts.author_receipt);
  ck("author58 separately attributed",author.checks_passed===58 && author.checks_failed===0);
  ck("current source only status",status.status==="SOURCE_ONLY_UNCOMPILED" && status.native_verification_pending===true && status.original196_status==="UNDECIDED");
  ck("diagnostics one prior execution",diag.execution_count===1 && diag.status==="COMPUTATIONAL_DIAGNOSTICS_NOT_LEAN_ACCEPTANCE");
  ck("prior2+2+3 rows preserved without reexecution",eq(diag.cells.map(c=>c.count),[2,2,3]) && diag.cells.every(c=>c.rows.length===c.count && c.counterexamples.length===0));
  ck("source provenance attribution",p.author==="Root95" && p.source_only===true && p.native_processes===0 && p.accepted_proof_replays===0);
  ck("source receipt actual core",receipt.source_commit===core && receipt.source_tree==="26dce3feec90ac3823f5280755db087bdf782bfa");
  ck("source receipt actual parent",receipt.source_parent==="d3e68e79a4cb6d8c05143f62db4d2abdb0f1d396");
  ck("author returned58 native-pending",receipt.returned_checks_passed===58 && receipt.returned_checks_failed===0 && receipt.native_acceptance===false && receipt.mathematical_census_replayed===false);
  ck("all eleven author-file readbacks present",receipt.whole_file_readbacks.length===11);
  for(const row of receipt.whole_file_readbacks){const r=inputs.references.find(x=>x.path==="research/checkpoints/actual196-eighteen-five-six-nine-incoming/"+row.name);ck("complete author publication pin "+row.name,!!r && row.whole===true && eq(pin(r),pin(row)));}
  for(const s of ['STANDARD = "p196-independent-source-api-review-v1"','require(values and all(value == expected_commit for value in values)','require(entry["path"] == target[role + "_origin_path"]','reviewed["status"] == "SOURCE_API_PASS_NATIVE_PENDING"','reviewed["full_expanded_audit_matches_public_type_byte_for_byte"] is True','type(reviewed["explicit_imported_types"]) is int'])ck("actual strict report adapter "+s,texts.adapter.includes(s));
  const failed=checks.filter(c=>!c.pass);
  return{schema:"p196-task48-independent-source-check-results-v1",reviewed_commit:core,checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,
    full_public_types:E.full_public_types,full_expanded_types:E.full_expanded_types,raw_public_types:E.raw_public_types,raw_expanded_types:E.raw_expanded_types,
    argument_order:E.argument_order,explicit_argument_counts:E.explicit_argument_counts,native_acceptance:false,arithmetic_suites_executed:0,author_checker_executed:false,
    review_method:"Direct symbolic mathematics and complete proof/API inspection. These executable checks authenticate the reviewed source, statement, provenance and obligations; they are not Lean acceptance."};
}
function checkTask48Report(report,result,inputs,texts,H){
  const checks=[],ck=(name,pass)=>checks.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const refs=Object.fromEntries(inputs.references.map(r=>[r.id,r])),eps=Object.keys(result.full_public_types);
  ck("standard schema",report.schema==="p196-independent-source-api-review-v1");
  ck("native-pending source status",report.status==="SOURCE_API_PASS_NATIVE_PENDING" && report.native_acceptance===false);
  ck("exact module",report.module==="P196.Actual196NongrowthAdjacency.EighteenFiveSixNineIncoming");
  ck("exact endpoint order",eq(report.endpoints,eps));
  ck("actual reviewed snapshot",report.reviewed_commit===inputs.reviewed_commit);
  ck("zero failures and blockers",report.checks_failed===0 && result.checks_failed===0 && eq(report.blockers,[]));
  ck("current independent count",report.checks_passed===result.checks_passed);
  ck("numeric imported count",Number.isInteger(report.explicit_imported_types) && report.explicit_imported_types===1);
  ck("numeric full counts",report.full_type_count===1 && report.full_endpoint_count===1);
  ck("trimmed endpoint maps",report.source_review_representation==="standard-endpoint-maps-trimmed");
  ck("full audit equality",report.full_expanded_audit_matches_public_type_byte_for_byte===true);
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("all declared "+key,eq(report[key],result[key]));
  for(const role of ["source","audit"]){const r=refs[role],e=report[role];
    for(const alias of [role+"_origin",role+"_origin_commit",role+"_snapshot"])if(alias in report)ck("exact commit-string alias "+alias,typeof report[alias]==="string" && report[alias]===r.commit);
    ck(role+" complete commit",e.commit===r.commit);ck(role+" complete path",e.path===r.path);
    ck(role+" complete byte count",e.bytes===r.bytes);ck(role+" complete SHA256",e.sha256===r.sha256);ck(role+" complete Git blob",e.git_blob===r.git_blob);
    ck(role+" literal body",eq(H(texts[role]),{bytes:e.bytes,sha256:e.sha256,git_blob:e.git_blob}));
  }
  ck("author checks separately attributed",report.attributed_author_checks===58 && report.author_checks_replayed===false);
  ck("no scalar diagnostic replay",report.scalar_diagnostics_replayed===false);
  ck("reviewer donor participation explicit",report.reviewer_participation.includes("Task46") && report.reviewer_participation.includes("did not author Task48"));
  ck("thirteen substantive findings",report.findings.length===13 && report.findings.every(f=>f.status==="PASS" && f.explanation.length>100));
  ck("zero original/native/ref operations",eq(report.operations,{native_processes:0,accepted_proof_replays:0,original_requests:0,archive_requests:0,opaque_body_reads:0,ref_mutations:0,workflow_mutations:0}));
  const failed=checks.filter(c=>!c.pass);return{schema:"p196-task48-independent-report-contract-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,native_acceptance:false};
}
if(typeof module!=="undefined")module.exports={checkTask48Review,checkTask48Report};
