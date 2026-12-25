function verify(f,pins,rc,H,U){
const c=[];const ok=(v,n)=>{if(!v)throw Error(n);c.push(n)};
ok(Object.keys(f).length===6&&pins.length===6,"six packet identities");
for(const p of pins)ok(H(f[p.path])===p.sha256&&U(f[p.path]).length===p.bytes,"raw "+p.path);
const s=f["ProfileRankExactness.lean.txt"],contract=JSON.parse(f["contract.json"]),req=JSON.parse(f["review_request.json"]);
ok(H(s)===contract.source_sha256&&H(s)===req.source_sha256&&U(s).length===3987,"exact source3987");
const rank=f["reference/ProfileRankSoundness.lean.txt"],depth=f["reference/ProfileReachDepth.lean.txt"];
ok(H(rank)===contract.dependency_evidence.rank.source_sha256,"Rank source pin");
ok(H(depth)===contract.dependency_evidence.depth.source_sha256,"repaired Depth source pin");
ok(H(rc)==="91f37554364dc0207065cc1c323a62a199db8295fe5211718248b19f06d4da01"&&U(rc).length===14410,"accepted Rc API source");
const names=["exact_has_bounded_rank","direct_rows_exact_iff_bounded_rank","quotient_rows_exact_iff_bounded_rank"];
ok(JSON.stringify([...s.matchAll(/^theorem (\w+)\b/gm)].map(m=>m[1]))===JSON.stringify(names),"three endpoint declarations");
ok(JSON.stringify([...s.matchAll(/^#print axioms (\w+)$/gm)].map(m=>m[1]))===JSON.stringify(names),"three planned audits");
ok(JSON.stringify(contract.endpoints)===JSON.stringify(names),"contract endpoint order");
ok(JSON.stringify(s.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRankSoundness","import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachDepth"]),"two exact imports");
ok(s.includes("namespace "+contract.namespace+"\n")&&s.trimEnd().endsWith("end "+contract.namespace),"namespace");
ok(!/^\s*(?:axiom|constant|opaque|unsafe|partial|elab|macro|initialize)\b/m.test(s)&&!/\b(?:sorry|admit|native_decide|run_tac|run_meta)\b/.test(s),"no unproved shortcut or new elaborator");
const exact=[
["true-cell bound","(∀ i a b, rc i a b → rank i a b < 45 * N * N) ∧\n    RankSoundness.RankedSupport M rc rank"],
["same minimum depth","refine ⟨(fun i a b => ReachDepth.depth M (i, (a, b))), ?_, ?_⟩"],
["bound membership","ReachDepth.depth_lt_product M (i, (a, b)) ((hexact i a b).1 hrc)"],
["seed branch","by_cases hseed : Seed M target a b\n    · exact Or.inl hseed"],
["selected predecessor","ReachDepth.depth_native_predecessor M target a b\n        ((hexact target a b).1 hrc) hseed"],
["same tuple","refine Or.inr ⟨hfixed, i, hi, letter, hl, out, hrow,\n        p, q, ?_, hin, hout⟩"],
["membership-only transport","exact ⟨(hexact (profileRep i) p q).2 hprevious.1, hprevious.2⟩"],
["same direct rows","(hrows : IncomingProfile.DirectRows M (fun i => rc (profileRep i)) last)"],
["direct converse","RankSoundness.ranked_direct_rows_exact M rc last rank hrows hsupport"],
["same quotient rows","(hrows : IncomingProfile.Quotient.Rows M profileRep rc group z y last)"],
["quotient converse","RankSoundness.ranked_quotient_rows_exact\n      M rc group z y last rank hrows hsupport"]];
for(const [name,text]of exact)ok(s.includes(text),name);
ok((s.match(/rintro ⟨rank, _, hsupport⟩/g)||[]).length===2,"bounded support destructured in both converses");
ok(rank.includes("def RankedSupport")&&rank.includes("(fun i p q => rc i p q ∧ rank i p q < rank target a b)"),"actual RankedSupport definition");
ok(rank.includes("theorem ranked_direct_rows_exact")&&rank.includes("theorem ranked_quotient_rows_exact"),"actual converse API declarations");
ok(depth.includes("(hr : ReachCell M c) : depth M c < 45 * N * N"),"actual finite bound API");
ok(depth.includes("theorem depth_native_predecessor")&&depth.includes("(fun i p p' => Reach M i p p' ∧"),"actual predecessor depth API");
ok(rc.includes("profileRep target = target ∧")&&rc.includes("∃ a b : Fin N, rc (profileRep i) a b ∧\n          M.step a letter = p ∧ M.step b out = p'"),"actual representative and two-transition tuple");
ok(rc.includes("target = profileRep 0 ∧ a = M.start ∧ b = M.start"),"actual seed");
ok(JSON.parse(f["reference/rank_compiled_only_root_review.json"]).status==="ACCEPTED_ORIGINAL_STRICT_COMPILE_BYTES_OFFICIAL_PENDING","Rank compiled-only status");
ok(contract.dependency_evidence.rank.official_pending===true&&contract.dependency_evidence.depth.official_pending===true,"official dependencies remain pending");
ok(contract.first_compile===null&&contract.official_replay===null&&req.dependency_actual_kernel_acceptance_required_before_new_compile===true,"execution remains unbound");
ok(contract.new_numeric_encoding===false&&contract.new_query===false,"no encoding or query");
return {schema:"p196-rank-exactness-source-checks-v1",status:"PASS_SOURCE_METADATA_CHECKS",checks:c.length,check_labels:c,source_files:6,additional_accepted_API_sources:1,endpoints:3,subject_calls:0,AST_calls:0,compiler_calls:0,checker_calls:0,proof_replays:0,restoration_calls:0,controls:0,native_queries:0,ref_changes:0};
}
