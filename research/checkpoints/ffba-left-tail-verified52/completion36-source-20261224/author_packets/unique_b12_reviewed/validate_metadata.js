function validateUnique(input,H){
 const rows=[];const c=(name,pass)=>rows.push({name,pass:!!pass});
 const p=input.author_files,s=p["RootEightPhaseTenTwelveOneUniqueFront.lean"],m=JSON.parse(p["manifest.json"]),I=H.inspectLeanSource(s);
 for(const r of m.files){c("sha:"+r.path,H.sha256(p[r.path])===r.sha256);c("bytes:"+r.path,H.utf8(p[r.path]).length===(r.bytes===undefined?r.utf8_bytes:r.bytes));}
 c("exact_author_inventory",Object.keys(p).length===m.files.length+1);
 c("current_source_pin",H.sha256(s)==="2bd23c8f9827939b3ab683389190312fbd80fcd818f7f2cc3d78ab610dc1194e");
 c("current_source_size",H.utf8(s).length===6567);
 c("exact_three_imports",JSON.stringify(I.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveOneElevenTwelveExclusion","P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveOneElevenNineExclusion","P196.UniformCapLeftTailDynamics.RootEightNeutralSixteenEarlierExclusion"]));
 c("two_complete_headers",Object.keys(I.declarations).length===2);c("two_audits",I.audits.length===2);
 for(const r of JSON.parse(p["all_headers.json"])){const d=Object.values(I.declarations).find(x=>x.header.startsWith("theorem "+r.name+"\n"));c("header:"+r.name,d&&d.header+" by"===r.text);}
 c("literal_prior_full_header",input.projection.literal_prior_header);
 c("original64_obtain",input.projection.obtain.length===64&&JSON.stringify(input.projection.obtain)===JSON.stringify(input.projection.prior));
 c("original64_constructor_prefix",input.projection.output_prefix_exact&&input.projection.output.length===66);
 c("only_two_new_constructor_fields",JSON.stringify(input.projection.output.slice(64))===JSON.stringify(["hpair.1","hpair.2"]));
 c("corollary_same64_prefix",JSON.stringify(input.projection.corollary.slice(0,64))===JSON.stringify(input.projection.prior));
 c("corollary_exact66",input.projection.corollary.length===66&&JSON.stringify(input.projection.corollary.slice(64))===JSON.stringify(["hu","hv"]));
 c("one_original_supplier",(s.match(/:=\n    returning_phase10_twelve_one_phase7_four_fronts/g)||[]).length===1);
 c("original_four_rows_retained",s.includes("have hrows := hfour")&&s.includes("hl1,hjoint,hfour,hpair.1,hpair.2"));
 c("same_arguments_eleven_nine",s.includes("Q h R z hz hrow10 V B htrace hactual11 hactual9"));
 c("same_arguments_neutral",s.includes("Q h R z hz hrow10 V B htrace hactual16"));
 c("same_arguments_eleven_twelve",s.includes("Q h R z hz hrow10 V B htrace hactual11 hactual12"));
 c("all_three_prior_endpoints",s.includes("returning_phase10_twelve_one_eleven_nine_rejected")&&s.includes("returning_phase10_twelve_one_neutral_rejected")&&s.includes("returning_phase10_twelve_one_eleven_twelve_rejected"));
 c("physical_head_transport",s.includes("simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using And.intro hu hv"));
 c("namespace_accounting",s.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
 c("no_new_arithmetic_search",!/\bomega\b|\bdecide\b|\bnative_decide\b|\binterval_cases\b/.test(s));
 c("no_admitted_proof",!/\b(sorry|admit|unsafe)\b/.test(s));
 const adopted=[["eleven_nine","50d21d2cfc63608501f98a62c6d8a8ba8bb40b6a812f8e77bc394955537b493f","dependencies/RootEightPhaseTenTwelveOneElevenNineExclusion.lean.txt","dae0f10dacdccf2e43b2aebe41029a19428e0dd0c6c3129d8fa81db588c2d067"],["neutral","11074d5c7641b0dce4ff45c9fee115dd23f7d255fa0cd2207079f0de6cd82260","dependencies/RootEightNeutralSixteenEarlierExclusion.lean.txt","5d888365118c030ddbe0e6ca056624d9c3e6429d338dcc7e8dedddb583c2d564"],["eleven_twelve","9b89ad9ad45641b5be92435244e0da19a92e6a37457792534d5e67871f4e8862","dependencies/RootEightPhaseTenTwelveOneElevenTwelveExclusion.lean","5ba90f77046c620623f42959fea22feebdc39327c4d66bc109dba770a4a4fa95"]];
 for(const [name,pin,path,src] of adopted){c("adopted_review_pin:"+name,H.sha256(input.reviews[name])===pin);c("dependency_source_pin:"+name,H.sha256(p[path])===src);const r=JSON.parse(input.reviews[name]);c("review_candidate:"+name,(r.source_sha256||(r.candidate||{}).source_sha256)===src);}
 const core=JSON.parse(input.core_text);c("actual501_core",H.sha256(input.core_text)==="794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77"&&core.pairs.length===501);
 for(const name of ["RootEightPhaseTenTwelveOneUniqueFront","RootEightPhaseTenTwelveOneElevenTwelveExclusion","RootEightPhaseTenTwelveOneElevenNineExclusion","RootEightNeutralSixteenEarlierExclusion"]){c("own_or_dependency_pending:"+name,!core.pairs.some(x=>x.module.endsWith("."+name)));}
 return {schema:"p196-b12-unique-front-independent-cap-data/v1",engine:"V8 text/hash/interface metadata only",checks:rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),proof_execution:false};
}
