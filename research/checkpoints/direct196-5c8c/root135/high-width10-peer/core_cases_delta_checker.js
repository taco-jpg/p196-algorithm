function reviewCoreCasesDelta(D,pin) {
 const checks=[],ck=(name,ok)=>checks.push({name,passed:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const old=D.original,newSource=D.selected,op=JSON.parse(D.original_plan),np=JSON.parse(D.selected_plan),r=JSON.parse(D.repair_record),oi=D.original_inputs,ni=JSON.parse(D.selected_inputs);
 const before=[
 "  have zero : carry (columnSum r R) R=0 := by\n    by_contra nonzero\n    have bound := carry_bounded (columnSum r R) R ad.2.2.1 R (Nat.le_refl R)\n    have one : carry (columnSum r R) R=1 := by omega\n    have size : R+1=9 := by simpa [nextWidth,one] using next\n    have width : R=8 := by omega\n    subst R\n    exact exclude (columnSum r 8) ad one image",
 "  by_contra small\n  have width : n=9 := by omega\n  subst n\n  rcases sfacts with ⟨canS,_adS,_clockS,_nextS,_mapsS,_zeroS,headS,_restS⟩\n  exact actual_four_four_eight_seven_nine_impossible (t-2) s canS headS"];
 const after=[
 "  have zero : carry (columnSum r R) R=0 := by\n    by_cases nonzero : carry (columnSum r R) R=0\n    · exact nonzero\n    · have bound := carry_bounded (columnSum r R) R ad.2.2.1 R (Nat.le_refl R)\n      have one : carry (columnSum r R) R=1 := by omega\n      have size : R+1=9 := by simpa [nextWidth,one] using next\n      have width : R=8 := by omega\n      subst R\n      exact False.elim (exclude (columnSum r 8) ad one image)",
 "  by_cases wide : 10≤n\n  · exact wide\n  · have width : n=9 := by omega\n    subst n\n    rcases sfacts with ⟨canS,_adS,_clockS,_nextS,_mapsS,_zeroS,headS,_restS⟩\n    exact False.elim (actual_four_four_eight_seven_nine_impossible (t-2) s canS headS)"];
 ck("old exact cd93 source",pin(old).git_blob==="cd93d8f26d449350e31c45b90e27323bd2e1a08f");
 ck("selected exact ec14 source",pin(newSource).git_blob==="ec14d3cfcfb0ae6dfb9be8627bfb8d93a94e8807"&&pin(newSource).bytes===10261&&pin(newSource).sha256==="ad4c1ff1c7829070e38aabedf976044dbee35cc727aa81fd17f75e439a841735");
 ck("exact unchanged full3 audit",D.original_audit===D.selected_audit&&pin(D.selected_audit).git_blob==="57ae1a190234a855118c635a7ff7064542308255");
 ck("selected plan pin790c",pin(D.selected_plan).git_blob==="790c9e072076933bc00250e8ecf074dc3e527eee");
 ck("original plan pinef45",pin(D.original_plan).git_blob==="ef4538f77459894bb512ba178d6726b89f3d7e57");
 ck("independent hardcoded old two blocks",eq(r.old_blocks,before));
 ck("independent hardcoded new two blocks",eq(r.new_blocks,after));
 for(let i=0;i<2;i++){ck("old hunk unique"+i,old.split(before[i]).length===2);ck("new hunk unique"+i,newSource.split(after[i]).length===2);}
 let forward=old,inverse=newSource;for(let i=0;i<2;i++){forward=forward.replace(before[i],after[i]);inverse=inverse.replace(after[i],before[i]);}
 ck("full exact forward replacement",forward===newSource);ck("full exact inverse restores original",inverse===old);
 ck("only119 UTF8 bytes added",pin(newSource).bytes-pin(old).bytes===119);
 ck("no remaining unavailable tactic",!/\bby_contra\b/.test(newSource));
 const headers=s=>[...s.matchAll(/^theorem[\s\S]*?:=/gm)].map(m=>m[0]);
 ck("all3 complete public headers literal",headers(old).length===3&&eq(headers(old),headers(newSource)));
 const imports=s=>s.split("\n").filter(l=>/^import /.test(l)),opts=s=>s.split("\n").filter(l=>/^set_option /.test(l)),prints=s=>s.split("\n").filter(l=>/^#print axioms /.test(l));
 ck("all imports literal",eq(imports(old),imports(newSource)));ck("all options literal",eq(opts(old),opts(newSource)));ck("all axiom prints literal",eq(prints(old),prints(newSource)));
 ck("no added predicate or axiom",!/^def /m.test(newSource)&&!/\b(sorry|admit|unsafe|native_decide)\b/.test(newSource));
 ck("first two public proof bodies literal",old.slice(old.indexOf("theorem actual_two_two_four_three_nine_impossible"),old.indexOf("theorem actual_sixteen_seventeen_thirteen_nine_width_at_least_ten"))===newSource.slice(newSource.indexOf("theorem actual_two_two_four_three_nine_impossible"),newSource.indexOf("theorem actual_sixteen_seventeen_thirteen_nine_width_at_least_ten")));
 ck("all earlier scalar and inverse proofs literal",old.slice(0,old.indexOf(before[0]))===newSource.slice(0,newSource.indexOf(after[0]))&&old.slice(old.indexOf(before[0])+before[0].length,old.indexOf(before[1]))===newSource.slice(newSource.indexOf(after[0])+after[0].length,newSource.indexOf(after[1])));

 for(const k of Object.keys(op))if(k!=="target")ck("whole plan field literal "+k,eq(op[k],np[k]));
 for(const k of Object.keys(op.target))if(k!=="source")ck("whole target field literal "+k,eq(op.target[k],np.target[k]));
 ck("only additive source_revision field",eq(Object.keys(np).filter(k=>!(k in op)),["source_revision"]));
 ck("source_revision original pins",np.source_revision.old_plan===pin(D.original_plan).git_blob&&np.source_revision.old_source===pin(old).git_blob&&np.source_revision.status==="SOURCE_ONLY_UNCOMPILED");
 ck("target new source metadata exact",np.target.source.bytes===pin(newSource).bytes&&np.target.source.sha256===pin(newSource).sha256&&np.target.source.git_blob===pin(newSource).git_blob);
 ck("no changed source/audit semantics metadata",np.target.full_theorem_count===3&&np.target.predicate_count===0&&np.target.object===null);
 ck("accepted151 and pending1 retained",np.accepted_provider_count===151&&np.pending_provider_count===1&&np.p196_graph_nodes===153&&np.project_import_edges===236);
 for(const k of Object.keys(oi))if(k!=="source"&&k!=="plan_text")ck("complete author input literal "+k,eq(oi[k],ni[k]));
 ck("selected complete input source exact",ni.source===newSource);ck("selected complete input plan exact",ni.plan_text===D.selected_plan);
 ck("only additive input correction",eq(Object.keys(ni).filter(k=>!(k in oi)),["core_cases_correction"]));
 ck("record new source pin exact",r.new_source===pin(newSource).git_blob&&r.new_bytes===pin(newSource).bytes&&r.new_sha256===pin(newSource).sha256);
 ck("record old source and audit exact",r.old_source===pin(old).git_blob&&r.unchanged_audit===pin(D.selected_audit).git_blob);
 ck("positive carry-zero branch returns its equality",after[0].includes("by_cases nonzero : carry (columnSum r R) R=0\n    · exact nonzero"));
 ck("negative carry-zero branch uses same bit bound",after[0].includes("have bound := carry_bounded (columnSum r R) R ad.2.2.1 R (Nat.le_refl R)")&&after[0].includes("have one : carry (columnSum r R) R=1 := by omega"));
 ck("negative carry-zero contradiction SAME q and8",after[0].endsWith("exact False.elim (exclude (columnSum r 8) ad one image)"));
 ck("positive width branch returns exact guard",after[1].startsWith("  by_cases wide : 10≤n\n  · exact wide"));
 ck("negative width branch retains SAME s at t-2",after[1].endsWith("exact False.elim (actual_four_four_eight_seven_nine_impossible (t-2) s canS headS)"));
 ck("source peer finding is not native failure",D.original_review.failed===1&&D.original_review.findings.length===1&&D.original_review.findings[0].id==="TACTIC-1"&&D.original_review.native_actions===0);
 ck("core by_cases exact grammar authority",D.core_by_cases.sha==="6e0a21841901366e39d5d54ed3549b366e55295e"&&D.core_by_cases.content.includes('syntax "by_cases " (atomic(ident " : "))? term : tactic'));
 ck("all source-only actions remain zero",np.native_actions===0&&ni.native_actions===0&&np.target.object===null);
 return {schema:"p196.high-width10.independent-core-cases-delta.v1",status:checks.every(c=>c.passed)?"PASS_DELTA_NATIVE_PENDING":"REVIEW_FINDING",original_source:pin(old),selected_source:pin(newSource),audit:pin(D.selected_audit),selected_plan:pin(D.selected_plan),passed:checks.filter(c=>c.passed).length,failed:checks.filter(c=>!c.passed).length,checks,resolves:"TACTIC-1",native_actions:0,source_edits_by_reviewer:0,accepted_provider_replays:0};
}
