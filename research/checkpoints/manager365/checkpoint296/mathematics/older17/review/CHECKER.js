function run(x,H){
 const out=[];function c(name,pass){out.push({name,pass:!!pass});}
 const ids=x.expected_files;
 for(const [key,body] of Object.entries(x.files)){const got=H.ident(body);c("file:"+key,got.git_blob===ids[key].git_blob&&got.sha256===ids[key].sha256&&got.bytes===ids[key].bytes);}
 for(const r of x.api.public){const src=r.name.includes("TwoEntryActualSeventeenAncestry")?x.files.actual:x.files.core;c("public-declaration:"+r.name,src.includes(r.declaration));c("public-full-assertion:"+r.name,x.files.full_audit.includes(r.assertion));c("public-query:"+r.name,x.files.full_audit.includes("#print axioms "+r.name));if(r.args)c("ordered-public-arguments:"+r.name,r.assertion.includes(r.name+" "+r.args));}
 for(const r of x.api.imported){const src=x.owners[r.source.git_blob];c("owner:"+r.name,typeof src==="string"&&H.ident(src).git_blob===r.source.git_blob);c("owner-span:"+r.name,typeof src==="string"&&src.includes(r.declaration));c("import-full-assertion:"+r.name,x.files.import_audit.includes(r.assertion));c("import-query:"+r.name,x.files.full_audit.includes("#print axioms "+r.name));}
 for(const r of x.inverse.literal_private_copies){c("literal-private-copy:"+r.name,x.files.core.includes(r.body)&&x.parents.prefix.includes(r.body));}
 c("literal-growing-setup",x.files.core.includes(x.inverse.growing_setup_copy.body)&&x.parents.prefix.includes(x.inverse.growing_setup_copy.body));
 c("literal-membership-copy",x.files.actual.includes(x.inverse.membership_copy.body)&&x.parents.b9d.includes(x.inverse.membership_copy.body));
 for(const f of x.inverse.files){const key=Object.keys(x.files).find(k=>x.paths[k]===f.path);c("add-only-forward:"+f.path,f.before===""&&f.after===x.files[key]&&H.ident(f.after).git_blob===f.after_identity.git_blob);const restored=f.after.slice(0,0)+f.before;c("add-only-inverse:"+f.path,restored==="");}
 c("public-count",x.api.public.length===7&&x.api.public.reduce((a,r)=>a+r.arity,0)===57);
 c("import-count",x.api.imported.length===44&&x.api.imported.reduce((a,r)=>a+r.arity,0)===135);
 c("full-query-count",(x.files.full_audit.match(/^#print axioms /gm)||[]).length===51);
 c("full-body-count",x.api.imported.filter(r=>r.kind==="definition_or_structure_full_body").length+x.api.public.filter(r=>r.declaration.startsWith("def ")).length===28);
 c("raw-only-foundation",x.files.core.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
 c("actual-two-imports",x.files.actual.match(/^import .+$/gm).join("\n")==="import P196.Direct196Nongrowth.TwoEntrySeventeenBackwardCore\nimport P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry");
 for(const key of ["core","actual"]){c("no-admission-escape:"+key,!/\b(?:sorry|admit|axiom|unsafe)\b/.test(x.files[key].replace(/^#print axioms.*$/gm,"")));c("no-limit-override:"+key,!/set_option (?:maxHeartbeats|maxRecDepth|debug\.skipKernelTC)/.test(x.files[key]));c("explicit-source-only:"+key,x.files[key].includes("SOURCE_ONLY_UNCOMPILED"));}
 c("old-result-first-definition",x.files.actual.includes("Actual12117Ancestry tau H d ∧\n  columnSum d H 3 = 1"));
 c("old-result-first-proof",x.files.actual.includes("exact ⟨original, h3, h4,"));
 c("one-old-supplier",x.files.actual.split("(actual_12117_ancestry tau H d ht hcan hprefix)").length===2);
 c("two-genuine-older-suppliers",(x.files.actual.match(/ZeroGapASecondActual\.previous_columns/g)||[]).length===2);
 c("same-r-digit-map",x.files.actual.includes("M U r u hr hu stepR"));
 c("same-A-digit-map",x.files.actual.includes("L M a r ha hr stepA"));
 c("same-map-raw-call",x.files.actual.includes("hAR.width hRU.width hAR.columns hRU.columns hU u0 u1 u2 u3 u4"));
 c("internal-width",x.files.actual.includes("numeric196_width_bounds (tau - 2)")&&x.files.actual.includes("canonical_unique he hu"));
 c("true-clock-r",x.files.actual.includes("tau - 2 - 1 = tau - 3"));
 c("true-clock-A",x.files.actual.includes("tau - 3 - 1 = tau - 4"));
 c("older-membership-valid-clock",x.files.actual.includes("actual_prefix_mem (tau - 4) L a (by omega) ha")&&x.files.actual.includes("(ht : 105 ≤ tau)"));
 c("actual-r-and-A-membership",x.files.actual.includes("r, M, hr, stepR, hRU, rmem")&&x.files.actual.includes("a, L, ha, stepA, hAR, amem"));
 c("r-third-disjunction-retained",x.files.core.includes("have r2cases : r 2 = 4 ∨ r 2 = 9")&&x.files.core.includes("r2cases low3 back2 (by omega)"));
 c("r-growth-rejected-by-30",x.files.core.includes("growing_three_zero_impossible M r u hr"));
 c("A-nongrowth-rejected-by-positive-head",x.files.core.includes("nongrowing_head_one_impossible L a ha hz"));
 c("five-A-branches-visible",x.files.core.includes("a 3 = 2")&&x.files.core.includes("a 3 = 11")&&x.files.core.includes("a 2 = 9")&&x.files.core.includes("a 4 = 0")&&x.files.core.includes("a 4 = 9"));
 c("b5-not-free-selected-bit",x.files.core.includes("carry a (L - 5) = 1")&&x.files.core.includes("actual_back L a 4 ha"));
 c("lookup-exact-two",x.lookup.result.length===2&&JSON.stringify(x.lookup.result.map(r=>r.word))==="[[10,18,0],[10,18,9]]");
 c("lookup-both-Some0",x.lookup.result.every(r=>r.result.some===0));
 c("lookup-code-identity",H.ident(x.lookup_code).git_blob===x.lookup.code_identity.git_blob);
 c("lookup-original-tree",x.lookup.tree_owner==="46db660016cf59b08212b170d08a1fcf6f1dd273");
 c("new-native-count-zero",x.history.native===0&&x.history.host===0&&x.history.provider===0);
 return{schema:"P196_SEVENTEEN_EXECUTED_TEXT_API_CHECKS_V1",checks:out,passed:out.filter(v=>v.pass).length,total:out.length,failed:out.filter(v=>!v.pass),classification:"SOURCE_API_ONLY_UNCOMPILED; static/DATA checks do not execute Lean"};
}
return run;