function checkSixSourceSelection(I,H) {
 const checks=[],c=(name,ok)=>checks.push({name,passed:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const targets=JSON.parse(I.targets).targets,types=JSON.parse(I.full_types),allow=JSON.parse(I.allowlist),prefix="research/checkpoints/actual196-six-source-union94-native-preparation/";
 const modules=["P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile","P196.Actual196NongrowthAdjacency.TenEightThirteenIncomingProfile","P196.Actual196NongrowthAdjacency.EighteenEighteenFourWidthFiveObstruction","P196.Actual196NongrowthAdjacency.OneNineTwelveThreePredecessorProfile","P196.Actual196NongrowthAdjacency.FourteenThreeEighteenIncomingObstruction","P196.Actual196NongrowthAdjacency.TenSeventeenFourDiagonalIncomingProfile"];
 c("six fixed remaining targets",eq(targets.map(x=>x.module),modules));
 c("six full endpoint inventory",types.full_type_count===6&&Object.keys(types.raw_public_types).length===6&&targets.every(x=>x.endpoints.length===1&&x.explicit_imported_types===1));
 c("two exact per-target review schemas",eq(allow.allowed,["p196-independent-source-api-review-v1","p196-r126-ten-seventeen-four-measured-source-review-v1"])&&Object.keys(allow.per_module).length===6);
 for(const t of targets){
  const s=I.files[t.source_path.slice(prefix.length)],a=I.files[t.audit_path.slice(prefix.length)],rb=I.files[t.original_source_review.local_file],r=JSON.parse(rb),e=t.endpoints[0],short=e.split(".").pop();
  c("whole source pin "+t.module,H(s).bytes===t.source_bytes&&H(s).sha256===t.source_sha256&&H(s).git_blob===t.source_git_blob);
  c("whole audit pin "+t.module,H(a).bytes===t.audit_bytes&&H(a).sha256===t.audit_sha256&&H(a).git_blob===t.audit_git_blob);
  c("whole genuine report pin "+t.module,H(rb).bytes===t.original_source_review.bytes&&H(rb).sha256===t.original_source_review.sha256&&H(rb).git_blob===t.original_source_review.git_blob);
  c("exact source and audit authority "+t.module,r.source.commit===t.source_origin_commit&&r.source.path===t.source_origin_path&&r.source.sha256===t.source_sha256&&r.source.git_blob===t.source_git_blob&&r.audit.commit===t.audit_origin_commit&&r.audit.path===t.audit_origin_path&&r.audit.sha256===t.audit_sha256&&r.audit.git_blob===t.audit_git_blob);
  c("current genuine status and per-module schema "+t.module,r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.schema===allow.per_module[t.module]&&r.schema===t.source_review_schema&&r.checks_failed===0&&r.module===t.module&&eq(r.endpoints,t.endpoints));
  const start=s.indexOf("theorem "+short)+"theorem ".length+short.length,raw=s.slice(start,s.indexOf(":=",start)),ai=a.indexOf("example")+"example".length,araw=a.slice(ai,a.indexOf(":=",ai));
  c("whole raw source/audit type "+t.module,s.split("theorem "+short).length===2&&a.split("\nexample").length===2&&raw===types.raw_public_types[e]&&araw===raw&&r.raw_public_types[e]===raw&&r.raw_expanded_types[e]===raw);
  c("whole trimmed public type "+t.module,types.full_public_types[e]===raw.trim()&&types.full_expanded_types[e]===araw.trim()&&r.full_public_types[e]===raw.trim()&&r.full_expanded_types[e]===araw.trim());
  const imports=s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),auditImports=a.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
  c("direct imports exact "+t.module,eq(imports,t.imports)&&eq(imports,r.direct_imports)&&eq(auditImports,[t.module]));
  c("source/audit preserve strict options "+t.module,[s,a].every(x=>x.includes("set_option autoImplicit false")&&!/^set_option (autoImplicit|Elab\\.async) true\\b/m.test(x)&&!/^set_option warningAsError false\\b/m.test(x)));
  const prints=x=>[...x.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(y=>y[1]);
  c("selected source/audit axiom commands "+t.module,eq(prints(s),t.source_axiom_commands)&&eq(prints(a),t.audit_axiom_commands)&&prints(s).length===1&&prints(a).length===1);
  c("complete six or seven caller boundary "+t.module,r.explicit_argument_counts[e]===r.argument_order[e].length&&[6,7].includes(r.explicit_argument_counts[e]));
 }
 return {checks,checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,qualification:"Source/API selection binding only. Prior genuine mathematical reviews are consumed unchanged; no proof or native evaluation."};
}
