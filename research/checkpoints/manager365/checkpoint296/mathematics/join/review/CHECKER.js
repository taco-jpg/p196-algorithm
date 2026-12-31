function run(x,H){
 const out=[];function c(name,ok){out.push({name,pass:!!ok});}
 for(const m of x.cover.members)c("original-cover-member:"+m.path,JSON.stringify(H.ident(m.body))===JSON.stringify(m.identity));
 c("reviewed-raw-cover-pin",x.rawPeer.candidate.git_blob==="23d997d38d3bbdcb28fd9db4d5b79ac1c4091673"&&x.rawPeer.verdict==="PASS_SOURCE_API_ONLY_UNCOMPILED");
 for(const r of x.corrections){
  const s=r.span;
  c("original-identity:"+r.key,H.ident(r.original_body).git_blob===r.before.git_blob);
  c("successor-identity:"+r.key,H.ident(r.body).git_blob===r.after.git_blob);
  c("literal-forward:"+r.key,r.original_body.slice(0,s.offset)+s.after+r.original_body.slice(s.offset+s.before.length)===r.body);
  c("literal-inverse:"+r.key,r.body.slice(0,s.offset)+s.before+r.body.slice(s.offset+s.after.length)===r.original_body);
  c("only22bytes:"+r.key,r.after.bytes-r.before.bytes===22&&s.after===s.before+" SevenColumnProjection");
  c("queries-literal:"+r.key,JSON.stringify(r.body.match(/^#print axioms .+$/gm))===JSON.stringify(r.original_body.match(/^#print axioms .+$/gm)));
  c("imports-literal:"+r.key,JSON.stringify(r.body.match(/^import .+$/gm))===JSON.stringify(r.original_body.match(/^import .+$/gm)));
  c("options-literal:"+r.key,JSON.stringify(r.body.match(/^set_option .+$/gm))===JSON.stringify(r.original_body.match(/^set_option .+$/gm)));
 }
 c("cover-single-old-destructure",(x.fixedCover.match(/rcases old with/g)||[]).length===1);
 c("cover-retains-old-fourth-start",x.fixedCover.includes("refine ⟨old, fourth, start, ?_⟩"));
 c("cover-same-canonical-width",x.fixedCover.includes("canonical_unique he hw")&&x.fixedCover.includes("numeric196_width_bounds (t - 5)"));
 c("cover-no-new-predecessor",!x.fixedCover.includes("previous_columns"));
 c("cover-third-field",x.fixedCover.includes(":= fourth.2.1"));
 c("cover-start-field",x.fixedCover.includes("have g3 : g 3 = 9 := start.1"));
 c("cover-raw-full13-call",x.fixedCover.includes("same_third_cover W P (columnSum w W) (columnSum d P) p g\n    coupled width4 q0 q1 q2 oldThird g3"));
 c("cover-returns-all-existing-fields",x.fixedCover.includes("exact ⟨w, W, hw, stepw, map, surviving, membership, digits, coupled, covered⟩"));
 c("wordPrefix-defining-namespace",x.wordPrefixOwner.includes("namespace SevenColumnProjection")&&x.wordPrefixOwner.includes("def wordPrefix (q : Nat → Nat) (k : Nat)"));
 c("old-source-defect-visible",!x.originalCover.includes("open SevenColumnProjection")&&!x.originalCover.includes("FoldedDecimal SevenColumnProjection")&&x.originalCover.includes("(wordPrefix (columnSum w W) 3)"));
 c("new-source-scope-explicit",x.fixedCover.includes("open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection"));
 for(const row of x.api.imported){
  c("import-owner:"+row.name,typeof x.owners[row.source.git_blob]==="string"&&H.ident(x.owners[row.source.git_blob]).git_blob===row.source.git_blob);
  c("import-declaration:"+row.name,x.owners[row.source.git_blob].includes(row.declaration));
  c("full-import-assertion:"+row.name,x.importAudit.includes(row.assertion));
  c("full-import-query:"+row.name,x.fullAudit.includes("#print axioms "+row.name));
 }
 for(const row of x.api.public){
  c("public-declaration:"+row.name,x.source.includes(row.declaration));
  c("public-full-assertion:"+row.name,x.publicAudit.includes(row.assertion));
  c("public-query:"+row.name,x.fullAudit.includes("#print axioms "+row.name));
  if(row.args)c("public-full-application:"+row.name,row.assertion.includes(row.name+" "+row.args));
 }
 for(const f of x.inverse.files){
  const got=H.ident(f.after);c("new-file-identity:"+f.path,got.git_blob===f.after_identity.git_blob);
  c("new-file-forward:"+f.path,f.before===""&&x.files[f.path]===f.after);
  c("new-file-inverse:"+f.path,f.after.slice(0,0)+f.before==="");
 }
 c("joint-public-count",x.api.public.length===3&&x.api.public.reduce((a,r)=>a+r.arity,0)===20);
 c("joint-import-count",x.api.imported.length===20&&x.api.imported.reduce((a,r)=>a+r.arity,0)===109);
 c("joint-full-query-count",(x.fullAudit.match(/^#print axioms /gm)||[]).length===23);
 c("joint-full-body-count",x.api.imported.filter(r=>r.kind==="definition_or_structure_full_body").length+1===16);
 c("whole-contraction-result-literal",x.source.includes("("+x.inverse.old_contraction_result+")"));
 c("whole-cover-result-literal",x.source.includes("("+x.inverse.old_cover_result+")"));
 c("one-contraction-call",(x.source.match(/\bretain_existing_one_next\b/g)||[]).length===1);
 c("one-physical-cover-call",(x.source.match(/\bsame_third_cover\b/g)||[]).length===1);
 c("one-history-call",(x.source.match(/\bactual_12117117_ancestry\b/g)||[]).length===1);
 c("no-second-existential-cover-call",!x.source.includes("retain_same_actual_third_cover t"));
 c("same-history-witness",x.source.includes("actual_12117117_ancestry (t - 5) W w (by omega) hw hPrefix hq (oneNext hq).1"));
 c("coupled-start-from-same-old",x.source.includes("nine_coupled_at P (columnSum d P) p g 3\n    old.2.1 (by omega) start"));
 c("internal-P-width",x.source.includes("have hP : 5 ≤ P := fourth.2.2.1"));
 c("internal-W-width",x.source.includes("have width : P = W + 1 := coupled.1"));
 c("retained-correlated-next-record",x.source.includes("digits, coupled, oneNext, ?_⟩"));
 for(const n of [1,10,6,15,18])c("explicit-q3-branch:"+n,x.source.includes("columnSum w W 3 = "+n+" ∧"));
 c("old-result-projection-same-w",x.source.includes("⟨old, w, W, hw, stepw, map, surviving, membership, digits, coupled, oneNext⟩")&&x.source.includes("⟨old, fourth, start, w, W, hw, stepw, map, surviving, membership, digits,"));
 c("no-independent-width-clock-caller",x.api.public[1].header.includes("(ht : 110 ≤ t)")&&!x.api.public[1].header.includes("(hW :")&&!x.api.public[1].header.includes("(hP :"));
 c("no-new-impossibility",!x.source.includes(": False")&&!x.source.includes("theorem impossible"));
 c("no-source-escape",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(x.source.replace(/^#print axioms.*$/gm,"")));
 c("no-limit-override",!/set_option (?:maxHeartbeats|maxRecDepth|debug\.skipKernelTC)/.test(x.source));
 c("source-status",x.source.includes("SOURCE_ONLY_UNCOMPILED"));
 c("original7-header-literal",x.original7.includes(x.api.original7.header)&&x.api.original7.arguments===7);
 c("frozen-native-unmodified",x.dependencies.native===0&&x.dependencies.frozen_native_payload_changes===0&&x.dependencies.lookup===0&&x.dependencies.enumeration===0);
 return{schema:"P196_ACTUAL_THIRD_JOIN_EXECUTED_CHECKS_V1",checks:out,passed:out.filter(r=>r.pass).length,total:out.length,failed:out.filter(r=>!r.pass),qualification:"Executed text/identity/API comparisons only. Namespace source review is not an observed compiler failure or native acceptance."};
}
return run;