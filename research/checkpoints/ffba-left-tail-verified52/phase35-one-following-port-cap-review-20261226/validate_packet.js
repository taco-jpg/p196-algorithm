function validateJ1FollowingPacket(H,p,b,m,c,cmp,semantic){
 const checks=semantic.checks.slice();function ck(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name)}
 ck("actual immutable commit/tree/soleparent",c.sha===b.commit&&c.tree.sha===b.tree&&c.parents.length===1&&c.parents[0].sha===b.sole_parent);
 ck("actual first-parent comparison",cmp.base_commit.sha===b.sole_parent&&cmp.merge_base_commit.sha===b.sole_parent);
 ck("59 exact current paths",Object.keys(p).length===59&&b.files.length===59&&cmp.files.length===59);
 ck("complete777075 bytes",Object.values(p).reduce((a,s)=>a+H.utf8(s).length,0)===777075);
 for(const f of b.files){ck(f.path+" current full bytes",H.sha256(p[f.path])===f.sha256&&H.utf8(p[f.path]).length===f.bytes);const q=cmp.files.find(q=>q.filename===b.prefix+"/"+f.path);ck(f.path+" actual added-only blob",q&&q.sha===f.git_blob&&q.status==="added")}
 for(const f of m.files)ck(f.path+" manifest",b.files.some(q=>q.path===f.path&&q.git_blob===f.git_blob&&q.sha256===f.sha256&&q.bytes===f.bytes));
 ck("manifest58 plus self",m.files.length===58&&m.total_file_count===59);
 const src=p["RootEightPhaseThirtyFiveOneFollowingPort.lean"],i=H.inspectLeanSource(src),own=JSON.parse(p["complete_headers.json"]),dep=JSON.parse(p["dependency_bindings.json"]),api=JSON.parse(p["api_contracts.json"]),core=JSON.parse(p["evidence/accepted548/core548.json"]);
 ck("all own audit names",JSON.stringify(i.audits)===JSON.stringify(m.endpoints.map(e=>e.name)));
 for(const[n,t]of Object.entries(own.declarations))ck(n+" full recorded header",i.declarations[n]?.header===t);
 ck("historical548 full core",core.accepted_count===548&&H.sha256(p[dep.historical_core.path])===dep.historical_core.sha256);
 for(const t of dep.historical_exact_tuples){const a=core.pairs.find(a=>a.module===t.module);ck(t.module+" exact accepted tuple",a&&a.source_sha256===t.source_sha256&&a.object_sha256===t.object_sha256&&JSON.stringify(a.imports)===JSON.stringify(t.imports));ck(t.module+" complete source/imports",H.sha256(p[t.path])===t.source_sha256&&JSON.stringify(H.inspectLeanSource(p[t.path]).imports)===JSON.stringify(t.imports))}
 for(const x of dep.current_originals){const r=JSON.parse(p[x.receipt_path]),o=JSON.parse(p[x.result_path]);ck(x.tag+" complete receipt/result",H.sha256(p[x.receipt_path])===x.receipt_sha256&&H.sha256(p[x.result_path])===x.result_sha256);ck(x.tag+" original source/object",r.source_sha256===x.source_sha256&&r.olean_sha256===x.object_sha256&&o.source_sha256===x.source_sha256&&o.object_sha256===x.object_sha256);ck(x.tag+" retained complete source",H.sha256(p[x.source_path])===x.source_sha256);ck(x.tag+" original two successful steps",r.passed===true&&r.source_unchanged===true&&r.steps.length===2&&r.steps.every(s=>s.exit_code===0));ck(x.tag+" exact actual context",o.accepted_context.count===x.original_context_count&&o.accepted_context.accepted_core_sha256===x.original_context_core_sha256);ck(x.tag+" exact audit names",JSON.stringify(Object.keys(r.axioms).sort())===JSON.stringify(x.audits.slice().sort()));ck(x.tag+" allowed in-module audits",r.axiom_audit_passed===true&&Object.values(r.axioms).flat().every(a=>["propext","Quot.sound","Classical.choice"].includes(a)))}
 for(const a of api.headers){ck(a.name+" exact header digest",H.sha256(a.header)===a.header_sha256);ck(a.name+" complete source header",H.inspectLeanSource(p[a.path]).declarations[a.name]?.header===a.header)}
 for(const a of api.aliases){ck(a.name+" exact macro",p[a.path].includes(a.text)&&H.sha256(a.text)===a.sha256);ck(a.name+" full private target",!!H.inspectLeanSource(p[a.target_path]).declarations[a.target])}
 for(const a of api.definitions)ck(a.name+" complete definition",p[a.path].includes(a.text)&&H.sha256(a.text)===a.sha256);
 const hist=JSON.parse(p["history/preflight63d_binding.json"]),hm=JSON.parse(p[hist.original_manifest_path]);
 for(const f of hm.files){const path=hist.changed_preimages[f.path]||f.path;ck("preserved63d/"+f.path,H.sha256(p[path])===f.sha256&&H.utf8(p[path]).length===f.bytes)}
 ck("exact48-file preflight history",hm.total_file_count===48&&hm.files.length===47&&H.sha256(p[hist.original_manifest_path])===hist.original_manifest_sha256);
 const adopted=JSON.parse(p["evidence/one_pullback/accepted579_review.json"]),ctx=JSON.parse(p["evidence/one_pullback/accepted_context.json"]);
 ck("original577 distinct from adoption579",adopted.accepted_count===579&&adopted.actual_execution_accepted_count===577&&ctx.count===577&&adopted.actual_execution_core_sha256===ctx.accepted_core_sha256);
 ck("exact prior full Cap peer",H.sha256(p["adopted_reviews/one_pullback_cap_review.json"])==="e3cb763fcb13fa316cd1fa91822cbc329af3a813db34b0483eb650267ee2990a");
 return{schema:"p196-independent-complete-source-review-validation/v1",status:"PASS",check_count:checks.length,checks,compiler_calls:0,checker_calls:0,object_reads:0,proof_replays:0,archive_reads:0,numerical_census_calls:0};
}