function checkNineFourteenZero(input,hash,parser) {
 const checks=[];
 function check(name,passed){checks.push({name,passed:!!passed});}
 function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function flat(s){return s.replace(/\s+/g,"");}
 function count(s,t){return s.split(t).length-1;}
 function pinned(s,p){const h=hash(s);return ["bytes","sha256","git_blob"].every(k=>h[k]===p[k]);}
 const source=input.source.content,audit=input.audit.content;
 const ds=parser.declarations(source),by=Object.fromEntries(ds.map(d=>[d.name,d]));
 const pub=ds.filter(d=>!d.private),ex=parser.auditExamples(audit);
 const old=parser.declarations(input.accepted_donor_source.content),donors=new Map(old.map(d=>[d.name,d]));
 const current=by[input.endpoint],t=current.raw_type,b=current.body;
 const commit=JSON.parse(input.candidate_commit_metadata.content);
 check("candidate-pair-identity",commit.sha===input.pair&&commit.tree.sha===input.tree&&commit.parents.length===1);
 check("complete-source-pin",pinned(source,input.source.pin)&&input.source.pin.git_blob===input.source.blob_origin);
 check("complete-audit-pin",pinned(audit,input.audit.pin)&&input.audit.pin.git_blob===input.audit.blob_origin);
 check("source-audit-same-origin",input.source.commit===input.pair&&input.audit.commit===input.pair);
 check("source-10319-exact",input.source.pin.bytes===10319&&input.source.pin.sha256==="89afac68475a580728069dbb5fe35bf25235f4c59c81fb3ec3cd47465a146bb8");
 check("source-git-exact",input.source.pin.git_blob==="6f2a4b7a8cfef101208afe13ebb1808aff71f851");
 check("audit-650-exact",input.audit.pin.bytes===650&&input.audit.pin.git_blob==="75e02b93ca99d776c49d2e353fd5203fa07c813d");
 check("foundation-only-import",same(source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 check("audit-exact-module-import",same(audit.match(/^import .+$/gm),["import "+input.module]));
 check("namespace-exact",source.includes("namespace "+input.module+"\n")&&source.endsWith("end "+input.module+"\n"));
 check("source-strict-options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
 check("audit-options",["set_option autoImplicit false","set_option Elab.async false"].every(x=>audit.includes(x)));
 check("no-unchecked-placeholder",!/\b(sorry|admit|native_decide|by_contra)\b/.test(source));
 check("no-new-axiom-or-opaque",!/^(axiom|opaque)\s/m.test(source));
 check("one-public-seventeen-private",pub.length===1&&ds.length===18&&ds.filter(d=>d.private).length===17);
 check("public-name",pub[0].name===input.endpoint);
 check("full-literal-audit",ex.length===1&&ex[0].raw_type===t&&t===input.expected_public_raw_type);
 check("raw208-trim202",hash(t).bytes===208&&hash(t.trim()).bytes===202);
 check("full-nine-callers",same(parser.explicitArguments(t),input.expected_argument_order)&&input.expected_argument_order.length===9);
 check("audit-direct-exact-application",audit.includes("exact "+input.module+"."+input.endpoint+"\n    "+input.expected_argument_order.join(" ")));
 check("source-audit-axiom-prints",source.includes("#print axioms "+input.endpoint+"\n")&&audit.includes("#print axioms "+input.module+"."+input.endpoint+"\n"));
 check("fourteen-distinct-donors",input.donor_names.length===14&&new Set(input.donor_names).size===14);
 for(const name of input.donor_names){
  const o=donors.get(name),c=by[name];
  check("literal-accepted-private-"+name,!!o&&o.private&&c.private&&o.whole===c.whole);
 }
 check("accepted-source-complete-pin",pinned(input.accepted_donor_source.content,input.accepted_donor_source.pin)&&input.accepted_donor_source.reported_git===input.accepted_donor_source.pin.git_blob);
 check("accepted-source-known-pin",input.accepted_donor_source.pin.bytes===17437&&input.accepted_donor_source.pin.git_blob==="30b64da8f1180753b607ff2920bc2bdbafcec73e");
 check("saved-intake-complete-pin",pinned(input.accepted_donor_intake.content,input.accepted_donor_intake.pin)&&input.accepted_donor_intake.reported_git===input.accepted_donor_intake.pin.git_blob);
 const intake=JSON.parse(input.accepted_donor_intake.content);
 check("saved-intake-pass291",intake.status==="PASS"&&intake.checks_passed===291&&intake.checks_failed===0);
 check("saved-intake-original-identity",intake.original.run_id===51924611049&&intake.original.job_id===160539612750&&intake.original.run_attempt===1&&intake.original.head_sha==="991709e8525c47c0ac4141e2e4f1ef6f323b51d9");
 check("saved-carrier-identity",intake.carrier_commit==="0e487f46347f9743d63b04dfa5568b0aeed3712f");
 const accepted=intake.accepted_modules.find(r=>r.module==="P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile");
 check("saved-accepted-exact-source",!!accepted&&pinned(input.accepted_donor_source.content,accepted.original_source));
 check("saved-original-three-stages",accepted.stage_receipts.length===3&&accepted.stage_receipts.every(r=>r.status==="PASS")&&same(accepted.stage_receipts.map(r=>r.name),["02-compile","02-replay","02-audit"]));
 check("saved-accepted-object-metadata-only",accepted.original_object.bytes===1487472&&accepted.original_object.git_blob==="e8739bbe87fa4d5b3d58c4157b6653e1f47877bc");
 const added=ds.filter(d=>d.private&&!input.donor_names.includes(d.name));
 check("only-three-new-private-proofs",same(added.map(d=>d.name),["ng_one_zero_zero_impossible","nongrowing_nine_fourteen_zero_impossible","growing_nine_fourteen_zero_impossible"]));
 const ng=by.nongrowing_nine_fourteen_zero_impossible,gg=by.growing_nine_fourteen_zero_impossible,scalar=by.ng_one_zero_zero_impossible;
 check("new-ng-scalar-exact-type",flat(scalar.raw_type)==="(xab:Nat)(h:NgCellx100ab):False");
 check("new-ng-scalar-exposes-six-conjuncts",scalar.body.includes("rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩")&&scalar.body.trim().endsWith("omega"));
 check("no-new-growing-scalar-proof",added.every(d=>!d.name.includes("scalar"))&&input.donor_names.includes("growing_fourteen_second")&&input.donor_names.includes("small_growing_output_impossible"));
 check("ng-wrapper-three-fit-columns",flat(ng.raw_type).includes("(hL:3≤L)")&&["(h0:nextColumnspL0=9)","(h1:nextColumnspL1=14)","(h2:nextColumnspL2=0)"].every(x=>flat(ng.raw_type).includes(x)));
 check("ng-wrapper-same-mode",flat(ng.raw_type).includes("(hng:carrypL=0)"));
 check("ng-first-two-accepted-cells",ng.body.includes("ng_0_0_9")&&ng.body.includes("ng_0_1_14"));
 check("ng-third-actual-carry-transport",ng.body.includes("(ng_cell p L 2 1 0 0 ha (by omega) hng hl2 hh2 h2)"));
 check("ng-exact-new-contradiction",ng.body.includes("exact ng_one_zero_zero_impossible"));
 check("growth-wrapper-three-fit-columns",flat(gg.raw_type).includes("(hL:3≤L)")&&flat(gg.raw_type).includes("(hg:carrypL=1)"));
 check("growth-head-exact-accepted-call",gg.body.includes("growing_head_nine")&&gg.body.includes("(growing_head p L 9 ha hg h0)"));
 check("growth-reflected-bits-bounded",gg.body.includes("have hb := carry_bounded p L ha.2.2.1 (L-1)")&&gg.body.includes("have hc := carry_bounded p L ha.2.2.1 (L-2)"));
 check("growth-second-actual-equation",gg.body.includes("(p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10")&&gg.body.includes("rw [h1, hp0, hl1] at he1"));
 check("growth-second-correlated-backward-quotient",gg.body.includes("(high_transition p L 1 ha (by omega)) he1.symm"));
 check("growth-low2-identity-typed",gg.body.includes("have hl2 : carry p 2 = carry p (L-1)"));
 check("growth-low2-direct-transition",gg.body.includes("(folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1")&&gg.body.includes("ht.trans (five_nine_low_carry (carry p (L-1)) 1 hb (by decide))"));
 check("growth-third-same-delayed-column",gg.body.includes("(p 2 + carry p 2)%10 + (p 1 + carry p (L-2))%10")&&gg.body.includes("rw [h2, hp1, hl2] at he2"));
 check("growth-direct-accepted-small-output",gg.body.includes("exact small_growing_output_impossible")&&gg.body.includes("(p 2) (carry p (L-1)) (carry p (L-2)) 0 hb hc (by decide) he2.symm"));
 const ft=flat(t);
 check("public-positive-time-width-four",ft.includes("(hk:0<k)")&&ft.includes("(hW:4≤W)"));
 check("public-actual-canonical-row",ft.includes("(hcanon:Canonical(orbit196k)dW)"));
 check("public-exact-nine-fourteen-zero",["(h0:columnSumdW0=9)","(h1:columnSumdW1=14)","(h2:columnSumdW2=0):False"].every(x=>ft.includes(x)));
 check("no-added-incoming-caller",input.expected_argument_order.length===9&&!/\b(?:hprev|hg|hng|hcols)\s*:/.test(t));
 check("width-four-symmetry-before-predecessor",b.includes("columnSum_symmetric d W 1")&&b.includes("have hi : W-1-1 = 2")&&b.indexOf("columnSum_symmetric")<b.indexOf("actual_predecessor k W d"));
 check("width-five-derived",b.includes("have hW5 : 5 ≤ W := by")&&b.includes("rw [hi,h1,h2] at hs"));
 check("one-same-actual-predecessor",count(b,"actual_predecessor k W d hk hcanon hW5")===1&&count(b,"canonical_exists")===0);
 check("full-join-used-for-all-target-columns",[0,1,2].every(i=>b.includes("(hcols "+i+" (by omega)).trans h"+i)));
 check("same-ng-mode",b.includes("by_cases hng : carry (columnSum r L) L = 0"));
 check("same-growth-mode-derived",b.includes("carry_bounded (columnSum r L) L ha.2.2.1 L (Nat.le_refl L)")&&b.includes("have hg : carry (columnSum r L) L = 1 := by omega"));
 check("both-modes-call-exact-same-row",b.includes("nongrowing_nine_fourteen_zero_impossible\n      (columnSum r L) L ha (by omega) hng ht0 ht1 ht2")&&b.includes("growing_nine_fourteen_zero_impossible\n      (columnSum r L) L ha (by omega) hg ht0 ht1 ht2"));
 check("new-wrapper-no-width-substitution",!/\bsubst\b/.test(b+ng.body+gg.body));
 check("public-donor-not-copied",old.filter(d=>!d.private).every(d=>!ds.some(c=>c.whole===d.whole)));
 let pathTree=input.tree,pathOkay=true;
 for(const part of input.source.path.split("/").slice(0,-1)){
  const doc=input.path_metadata.find(x=>x.tree===pathTree);if(!doc){pathOkay=false;break;}
  const j=JSON.parse(doc.content),e=j.tree.find(x=>x.path===part);
  if(j.sha!==pathTree||j.truncated||!e||e.type!=="tree"){pathOkay=false;break;}pathTree=e.sha;
 }
 const dir=input.path_metadata.find(x=>x.tree===pathTree);
 const leaves=dir?JSON.parse(dir.content).tree:[];
 check("actual-commit-tree-directory-chain",pathOkay&&!!dir);
 check("source-leaf-metadata",leaves.some(e=>e.path==="NineFourteenZeroObstruction.lean.txt"&&e.sha===input.source.pin.git_blob&&e.size===input.source.pin.bytes&&e.type==="blob"));
 check("audit-leaf-metadata",leaves.some(e=>e.path==="ImportedAudit.lean.txt"&&e.sha===input.audit.pin.git_blob&&e.size===input.audit.pin.bytes&&e.type==="blob"));
 check("independent-author-reviewer",input.review_independence.source_author!==input.review_independence.reviewer&&input.review_independence.candidate_source_edit_count===0);
 check("prior-participation-disclosed",input.review_independence.participation.includes("separate TenFourFive")&&input.review_independence.participation.includes("unchanged-tree"));
 check("no-new-census-original-native-or-ref",Object.values(input.prohibited_activity_counts).every(x=>x===0));
 const failures=checks.filter(x=>!x.passed);
 return {schema:"p196-independent-source-static-checks-v1",status:failures.length?"BLOCKED":"PASS",pair:input.pair,module:input.module,
  source_pin:hash(source),audit_pin:hash(audit),full_public_type:t,full_imported_type:ex[0].raw_type,
  explicit_arguments:parser.explicitArguments(t),checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,
  scalar_census_invocations:0,accepted_proof_executions:0,native_invocations:0,original_endpoint_requests:0,binary_reads:0,intake_or_validator_invocations:0,ref_mutations:0,
  qualification:"Independent source/API/reuse and same-history control checks; not a native compile, kernel replay, original acquisition, or production intake."};
}
