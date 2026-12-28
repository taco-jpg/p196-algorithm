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


function checkTask46Review(texts, inputs, H) {
  const checks = [];
  const ck = (name, pass) => checks.push({name, pass: pass === true});
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const pin = r => ({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
  const refs = Object.fromEntries(inputs.references.map(r => [r.id,r]));
  ck("exact ordinary reference set", eq(Object.keys(texts).sort(), Object.keys(refs).sort()));
  ck("fifteen distinct complete references", inputs.reference_count === 15 && inputs.references.length === 15 && Object.keys(refs).length === 15);
  for (const r of inputs.references) {
    ck("complete body identity: "+r.id, typeof texts[r.id] === "string" && eq(H(texts[r.id]),pin(r)));
    ck("immutable ordinary locator: "+r.id, /^[0-9a-f]{40}$/.test(r.commit) && !/(?:ORIGINAL.*(?:LOG|log)|\.olean$|\.tar(?:\.gz)?$|\.zip$)/.test(r.path));
  }
  ck("complete reference byte total", inputs.complete_reference_bytes === inputs.references.reduce((n,r)=>n+r.bytes,0));
  const ns="P196.Actual196NongrowthAdjacency.FourSeventeenZeroFiveIncoming";
  const name="actual196_four_seventeen_zero_five_incoming", endpoint=ns+"."+name;
  const source=texts.source,audit=texts.audit,api=JSON.parse(texts.api),p=JSON.parse(texts.provenance);
  const E=extractNative119(source,audit,ns),D=zeroBranchBlocks(texts.donor),B=E.blocks;
  const sourceCommit="1b87c2835c4d1bd57554e52148f95df315c4db55";
  ck("exact reviewed source authority", inputs.reviewed_commit===sourceCommit && refs.source.commit===sourceCommit && refs.audit.commit===sourceCommit);
  ck("actual source bytes", H(source).bytes===12530 && H(source).git_blob==="028f9aea8ff67b592e0c6221d5add1a5af7e2f59");
  ck("actual original audit bytes", H(audit).bytes===1632 && H(audit).git_blob==="5050da83e3715f9521352c2c9335ce527046e160");
  ck("exact two source imports", eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
  ck("only current module imported by audit", eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[ns]));
  ck("exact namespace pair", source.includes("namespace "+ns+"\n") && source.endsWith("end "+ns+"\n"));
  for(const [id,t] of [["source",source],["audit",audit]]) {
    ck(id+" strict explicit arguments",t.includes("set_option autoImplicit false\n"));
    ck(id+" synchronous elaboration",t.includes("set_option Elab.async false\n"));
    ck(id+" no placeholders or new axioms",!/\b(?:sorry|admit|sorryAx)\b|^\s*(?:axiom|unsafe|opaque)\s/m.test(t));
    ck(id+" no known unavailable proof tactics",!/\b(?:by_contra|norm_num|native_decide)\b/.test(t));
  }
  ck("one public theorem",eq(E.public_names,[endpoint]));
  ck("sixteen private declarations",E.private_names.length===16 && Object.keys(B).length===17);
  ck("one expanded imported example",E.example_count===1);
  ck("exact source axiom print",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[name]));
  ck("exact audit axiom print",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[endpoint]));
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]) ck("complete "+key,eq(E[key],api[key]));
  ck("entire raw imported/public type byte equality",E.raw_public_types[endpoint]===E.raw_expanded_types[endpoint]);
  ck("entire trimmed imported/public type byte equality",E.full_public_types[endpoint]===E.full_expanded_types[endpoint]);
  ck("raw type is 1101 bytes",H(E.raw_public_types[endpoint]).bytes===1101);
  ck("trimmed type is 1095 bytes",H(E.full_public_types[endpoint]).bytes===1095);
  const args=["k","W","a","b","d","hcanon","hW","hab","hbb","h0","h1","h2","h3"];
  ck("all thirteen public binders",eq(E.argument_order[endpoint],args));
  ck("all thirteen imported caller arguments",eq(E.calls[endpoint],{endpoint,args}));
  ck("metadata exact caller order",eq(api.argument_order,E.argument_order));
  ck("metadata exact caller count",eq(api.explicit_argument_counts,{[endpoint]:13}));
  ck("metadata numeric endpoint and imported counts",api.full_type_count===1 && api.full_endpoint_count===1 && api.explicit_imported_types===1 && typeof api.explicit_imported_types==="number");
  ck("metadata complete source file pin",eq(pin(api.source),H(source)) && api.source.path==="sources/FourSeventeenZeroFiveIncoming.lean.txt");
  ck("metadata complete audit file pin",eq(pin(api.audit),H(audit)) && api.audit.path==="sources/ImportedAudit.lean.txt");
  ck("metadata no native promotion",api.native_acceptance===false && api.source_status==="SOURCE_ONLY_UNCOMPILED");
  const helpers=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","growing_head_small","ng_zero_zero","canonical_clock_width_upper","actual_positive_clock","four_seventeen_forces_nongrowing"];
  ck("exact twelve helper provenance names",eq(p.literal_private_helpers.map(x=>x.name),helpers));
  ck("full donor source authority",eq(p.donor_source,Object.fromEntries(["commit","path","bytes","sha256","git_blob"].map(k=>[k,refs.donor[k]]))));
  for(const r of p.literal_private_helpers){
    ck("literal complete donor helper: "+r.name,B[r.name]===D[r.name]);
    ck("documented helper pin including two trailing LF: "+r.name,eq(H(B[r.name]+"\n\n"),pin(r)));
  }
  ck("only intended five declarations beyond donor helpers",eq(Object.keys(B).filter(n=>!helpers.includes(n)),["four_seventeen_zero_five_third_scalar","four_seventeen_zero_five_fourth_scalar","incoming_four_seventeen_zero_five_profile","forced_source_width_seven",name]));
  const required={
    NgCell:["x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1","a = (x + lo) / 10 ∧ hi = (x + b) / 10","y + 10 * (a + hi) = 2 * x + lo + b"],
    ng_cell:["folded_carry_transition p L i hfit ha.2.2.2.1","next_column_no_overflow p L i hfit ha.2.2.2.1 hng","carry_bounded p L ha.2.2.1 (i+1) (by omega)","carry_bounded p L ha.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))"],
    growing_head:["next_column_overflow_outer p L ha.1 hg","(folded_carry_transition p L 0 ha.1 ha.2.2.2.1).2"],
    growing_emission:["folded_delay_update p L (i-1) hprev ha.2.2.2.1","folded_emission_overflow p L i hfit hg"],
    same_canonical_columns:["value_injective d e L hd.2.1 he.2.1","heq (L - 1 - i) hm"],
    actual_predecessor:["Canonical (orbit 196 (k-1)) a L","NormalizationBridge.canonical_admissible (orbit 196 k) a L hprev","representation_next (orbit 196 k) a (columnSum a L) L hprev","have hmax : nextWidth (columnSum a L) L ≤ L+1","exact (hcols i hi).symm.trans heq.symm"],
    canonical_clock_width_upper:["2*W ≤ k+7","DecimalWidthGrowth.numeric196_width_bounds k","DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d W hcanon"],
    actual_positive_clock:["(_hW : 5 ≤ W) : 0 < k","canonical_clock_width_upper k W d hc"],
    four_seventeen_forces_nongrowing:["by_cases hng : carry p L = 0","apply False.elim","change p 0 = 13 at hp0","have hright : (13+carry p (L-1))%10 ≤ 4 := by omega","rw [h1,hp0,hl1] at he1"],
    four_seventeen_zero_five_third_scalar:["(hn : NgCell x 0 1 (5*a) l h)","x = 10+2*a ∧ l = 1 ∧ h = a","have haCases : a = 0 ∨ a = 1 := by omega","have hlCases : l = 0 ∨ l = 1 := by omega","rcases haCases with rfl | rfl <;> rcases hlCases with rfl | rfl","all_goals refine ⟨?_,?_,?_⟩ <;> omega"],
    four_seventeen_zero_five_fourth_scalar:["(hn : NgCell x 1 a (3+10*(1-a)+5*b) l h)","x = 6+5*a+2*b ∧ l = a ∧ h = b","have haCases : a = 0 ∨ a = 1 := by omega","have hbCases : b = 0 ∨ b = 1 := by omega","have hlCases : l = 0 ∨ l = 1 := by omega","rcases hbCases with rfl | rfl <;> rcases hlCases with rfl | rfl","all_goals refine ⟨?_,?_,?_⟩ <;> omega"],
    incoming_four_seventeen_zero_five_profile:["ng_cell p L 0 0 0 4","ng_cell p L 1 0 0 17","ng_cell p L 2 0 1 (5*a)","ng_cell p L 3 1 a (3+10*(1-a)+5*b)","[p 0,p 1,p 2,p 3] = [2,8,10+2*a,6+5*a+2*b]","[carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,1,a]","[0,0,1,a,b] ∧ (L = 7 → a = 0 ∧ b = 1)","have hcentral := ha.2.2.2.2 3 (by omega) (by omega)","rw [hp3] at hcentral","have ha0 : a = 0 := by omega","have hind : L-4 = 3 := by omega","have hsame : carry p (L-4) = 1 := by simpa only [hind] using hl3","exact ⟨ha0,by omega⟩"],
    forced_source_width_seven:["by_cases hn : 7 ≤ L","have hcases : L = 4 ∨ L = 5 ∨ L = 6 := by omega","ha.2.2.2.1 0 (by omega)","ha.2.2.2.1 1 (by omega)","ha.2.2.2.1 2 (by omega)","have hcarryIndex : L-4 = 1 := by omega","rw [hcarryIndex,hl1] at hh4"],
    [name]:["actual_positive_clock k W d hcanon hW","actual_predecessor k W d hk hcanon hW","incoming_four_seventeen_zero_five_profile (columnSum p L) L a b haP hL hab hbb","((hjoin 0 (by omega)).trans h0)","((hjoin 1 (by omega)).trans h1)","((hjoin 2 (by omega)).trans h2)","((hjoin 3 (by omega)).trans h3)","have hLW : L = W := by simpa only [nextWidth,if_pos hng] using hnext","subst L","hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hl.2.1 hh.2.2.2.2","exact ⟨hW7,hk,by omega,p,hcanP,haP,hng,hnext,hjoin,hpre,hlow,hhigh,hboundary⟩"]
  };
  for(const [n,fragments] of Object.entries(required)) for(let i=0;i<fragments.length;i++)ck("complete proof obligation "+n+" / "+(i+1),B[n].includes(fragments[i]));
  const T=E.full_public_types[endpoint];
  for(const [label,fragment] of [
    ["canonical premise","(hcanon : Canonical (orbit 196 k) d W)"],
    ["same two original bit parameters","(hab : a ≤ 1) (hbb : b ≤ 1)"],
    ["width and strict actual clock","7 ≤ W ∧ 0 < k ∧ (k-1) < k"],
    ["one existential canonical predecessor","Canonical (orbit 196 (k-1)) p W"],
    ["same predecessor admissibility","Admissible W (columnSum p W)"],
    ["same predecessor nongrowth","carry (columnSum p W) W = 0"],
    ["exact next width","nextWidth (columnSum p W) W = W"],
    ["all-column join","(∀ i : Nat, i < W →\n          nextColumns (columnSum p W) W i = columnSum d W i)"],
    ["four correlated columns","[2,8,10+2*a,6+5*a+2*b]"],
    ["five exact low carries","[0,0,0,1,a]"],
    ["five exact high carries","[0,0,1,a,b]"],
    ["width-seven correlation","(W = 7 → a = 0 ∧ b = 1)"]])ck("full public contract "+label,T.includes(fragment));
  const F=texts.foundation;
  const foundationContracts={
    Admissible:"0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)",
    Canonical:"0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n",
    nextWidth:"if carry q L = 0 then L else L + 1",
    folded_carry_transition:"carry q (i + 1) = (q i + carry q i) / 10 ∧\n    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10",
    next_column_no_overflow:"nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i)",
    carry_bounded:"∀ i, i ≤ L → carry q i ≤ 1",
    next_column_overflow_outer:"nextColumns q L 0 + 10 * carry q 1 = q 0 + 1",
    folded_delay_update:"extended q L (L - (i + 1)) =\n      (q i + carry q (L - 1 - i)) % 10",
    folded_emission_overflow:"nextColumns q L i =\n      (q i + carry q i) % 10 + extended q L (L - i)",
    value_injective:"(heq : value a L = value b L) : ∀ i, i < L → a i = b i",
    canonical_exists:"∃ d L, Canonical n d L",
    orbit_positive:"0 < Lychrel196.orbit n k",
    canonical_admissible:"(hc : Canonical n d L) : Admissible L (columnSum d L)",
    representation_next:"∃ e, Canonical (Lychrel196.step n) e (nextWidth q L) ∧\n      ∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i",
    decimalLength_of_canonical:"(hc : Canonical n d L) : decimalLength n = L",
    numeric196_width_bounds:"∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7"
  };
  for(const [n,s]of Object.entries(foundationContracts))ck("accepted dependency contract "+n,F.includes(s));
  const union=JSON.parse(texts.provider_union),found=union.providers.find(r=>r.module==="P196.Foundations.LychrelDigitSums"),prefix=union.providers.find(r=>r.module==="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction");
  ck("Foundation complete source equals retained accepted provider",found.source.bytes===H(F).bytes && found.source.sha256===H(F).sha256 && found.source.git_blob===H(F).git_blob);
  ck("Prefix complete source equals retained accepted provider",prefix.source.bytes===H(texts.prefix).bytes && prefix.source.sha256===H(texts.prefix).sha256);
  ck("Prefix import closure unchanged",eq([...texts.prefix.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
  ck("accepted dependency keys retained as metadata only",found.accepted_key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7" && prefix.accepted_key==="f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9");
  const author=JSON.parse(texts.author_checks),status=JSON.parse(texts.source_status),evidence=JSON.parse(texts.scalar_evidence),receipt=JSON.parse(texts.author_receipt);
  ck("author forty checks separately attributed",author.checks_passed===40 && author.checks_failed===0 && author.arithmetic_suites_executed===0);
  ck("source status uncompiled",status.status==="SOURCE_ONLY_UNCOMPILED" && status.native_acceptance===false && status.original196_status==="UNDECIDED");
  ck("prior two-plus-four diagnostics read without execution",evidence.executions===1 && evidence.third.length===2 && evidence.fourth.length===4 && evidence.counterexamples===0 && evidence.native_acceptance===false);
  ck("author receipt binds actual source and tree",receipt.source_commit===sourceCommit && receipt.source_tree==="5448b4e9f98f51b8a565dd2a5b9fedaced647b2f");
  ck("author receipt returned count remains attributed",receipt.returned_checker.checks_passed===40 && receipt.returned_checker.checks_failed===0 && receipt.native_acceptance===false);
  for(const row of receipt.whole_file_readbacks) {
    const ref=inputs.references.find(r=>r.path==="research/checkpoints/actual196-four-seventeen-zero-five-incoming/"+row.name);
    ck("whole author publication identity "+row.name,!!ref && eq(pin(ref),pin(row)));
  }
  for(const clause of [
    'STANDARD = "p196-independent-source-api-review-v1"',
    'require(values and all(value == expected_commit for value in values)',
    'require(entry["path"] == target[role + "_origin_path"]',
    'reviewed["status"] == "SOURCE_API_PASS_NATIVE_PENDING"',
    'reviewed["full_expanded_audit_matches_public_type_byte_for_byte"] is True',
    'type(reviewed["explicit_imported_types"]) is int'
  ])ck("actual strict adapter clause "+clause,texts.adapter.includes(clause));
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-task46-independent-source-check-results-v1",reviewed_commit:sourceCommit,
    checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,
    full_public_types:E.full_public_types,full_expanded_types:E.full_expanded_types,
    raw_public_types:E.raw_public_types,raw_expanded_types:E.raw_expanded_types,
    argument_order:E.argument_order,explicit_argument_counts:E.explicit_argument_counts,
    native_acceptance:false,arithmetic_suites_executed:0,old_author_checker_executed:false,
    mathematical_review_method:"Direct symbolic reasoning and full proof/API inspection; static checks authenticate the reviewed evidence and obligations, not Lean acceptance."};
}
function checkTask46Report(report,result,inputs,texts,H) {
  const checks=[],ck=(name,pass)=>checks.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const refs=Object.fromEntries(inputs.references.map(r=>[r.id,r]));
  const endpoints=Object.keys(result.full_public_types);
  ck("standard schema",report.schema==="p196-independent-source-api-review-v1");
  ck("native-pending source status",report.status==="SOURCE_API_PASS_NATIVE_PENDING" && report.native_acceptance===false);
  ck("exact module",report.module==="P196.Actual196NongrowthAdjacency.FourSeventeenZeroFiveIncoming");
  ck("exact endpoint order",eq(report.endpoints,endpoints));
  ck("exact reviewed snapshot",report.reviewed_commit===inputs.reviewed_commit);
  ck("zero source failures and no blockers",report.checks_failed===0 && result.checks_failed===0 && eq(report.blockers,[]));
  ck("current independent check count",report.checks_passed===result.checks_passed);
  ck("numeric exact imported count",typeof report.explicit_imported_types==="number" && Number.isInteger(report.explicit_imported_types) && report.explicit_imported_types===1);
  ck("numeric full counts",report.full_type_count===1 && report.full_endpoint_count===1);
  ck("standard trimmed map representation",report.source_review_representation==="standard-endpoint-maps-trimmed");
  ck("entire audit equality flag",report.full_expanded_audit_matches_public_type_byte_for_byte===true);
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("complete declared "+key,eq(report[key],result[key]));
  for(const role of ["source","audit"]) {
    const expected=refs[role],entry=report[role];
    for(const alias of [role+"_origin",role+"_origin_commit",role+"_snapshot"]) if(alias in report)ck("exact string alias "+alias,typeof report[alias]==="string" && report[alias]===expected.commit);
    ck(role+" entry actual commit",entry.commit===expected.commit);
    ck(role+" entry complete path",entry.path===expected.path);
    ck(role+" entry bytes",entry.bytes===expected.bytes);
    ck(role+" entry SHA256",entry.sha256===expected.sha256);
    ck(role+" entry Git blob",entry.git_blob===expected.git_blob);
    ck(role+" original body remains exact",eq(H(texts[role]),{bytes:entry.bytes,sha256:entry.sha256,git_blob:entry.git_blob}));
  }
  ck("author evidence separate",report.attributed_author_checks===40 && report.author_checks_replayed===false);
  ck("no scalar diagnostic replay",report.scalar_diagnostics_replayed===false);
  ck("no native or original operation",eq(report.operations,{native_processes:0,accepted_proof_replays:0,original_requests:0,archive_requests:0,opaque_body_reads:0,ref_mutations:0,workflow_mutations:0}));
  ck("reviewer participation disclosure",typeof report.reviewer_participation==="string" && report.reviewer_participation.includes("separate"));
  ck("all substantive findings included",report.findings.length===13 && report.findings.every(f=>f.status==="PASS" && f.explanation.length>100));
  const failed=checks.filter(c=>!c.pass);
  return {schema:"p196-task46-independent-report-contract-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,native_acceptance:false};
}
if(typeof module!=="undefined")module.exports={checkTask46Review,checkTask46Report};
