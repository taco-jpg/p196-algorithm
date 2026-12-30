function reviewDispatch(I,H){
 const D=JSON.parse(I.delta),checks=[],add=(name,ok)=>checks.push({name,passed:!!ok}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 add("original-auditor-pin",same(H.pin(I.original),D.before));add("selected-auditor-pin",same(H.pin(I.source),D.after));
 add("two-insertion-anchors",D.insertions.length===2);let forward=I.original;
 D.insertions.forEach((x,i)=>{add("unique-anchor-"+i,forward.split(x.anchor).length===2);forward=forward.replace(x.anchor,x.anchor+x.insert);});
 add("whole-forward",forward===I.source);let inverse=I.source;[...D.insertions].reverse().forEach((x,i)=>{add("unique-selected-insertion-"+i,inverse.split(x.anchor+x.insert).length===2);inverse=inverse.replace(x.anchor+x.insert,x.anchor);});add("whole-inverse",inverse===I.original);
 add("exact-four-lines",D.insertions.reduce((n,x)=>n+x.insert.split("\n").filter(Boolean).length,0)===4&&I.source.split("\n").length-I.original.split("\n").length===4);
 add("exact-353-byte-increase",H.pin(I.source).bytes-H.pin(I.original).bytes===353);
 const first=D.insertions[0].anchor,tail="                 or inspect_frozen_subtree_custody(name, value, rows, root=ROOT)";
 add("all-original-pre-dispatch-bytes",I.source.slice(0,I.source.indexOf(first))===I.original.slice(0,I.original.indexOf(first)));
 add("all-original-post-dispatch-bytes",I.source.slice(I.source.indexOf(tail))===I.original.slice(I.original.indexOf(tail)));
 const start="        extra = (inspect_root797_original254_admission(name, value, rows, root=ROOT)\n                 or inspect_root797_original254(name, value, rows, root=ROOT)\n";
 add("both-original254-precedence",I.source.includes(start)&&I.original.includes(start));
 const newChain=start+D.insertions[1].insert+tail;
 add("typed-handlers-before-remaining-chain",I.source.includes(newChain));
 add("existing-fallthrough-continuation",I.source.includes("        if extra is not None:\n            manifests.append(extra)\n            continue\n")&&I.original.includes("        if extra is not None:\n            manifests.append(extra)\n            continue\n"));
 const failures="    failures = sum(row[\"status\"] in {\"missing\", \"digest-mismatch\", \"size-mismatch\"} for row in rows)";
 add("whole-failure-count-and-cli-identical",I.source.slice(I.source.indexOf(failures))===I.original.slice(I.original.indexOf(failures)));
 add("recognized-failures-still-fatal",I.source.includes('failures += sum(row["status"] in {"needs-schema-review", "failed", "generated-not-rerun"} for row in manifests)'));
 const ep=JSON.parse(I.export_peer),rp=JSON.parse(I.runtime_peer);
 add("prior-export-peer-success",ep.status==="PASS_SOURCE_METADATA_PYTHON_NOT_RUN"&&ep.checks.failed===0&&ep.checks.passed===158);
 add("prior-runtime-peer-success",rp.status==="PASS_SOURCE_METADATA_ONLY"&&rp.checks.failed===0&&rp.checks.passed===81);
 add("exact-export-supplier-pin",H.pin(I.exports).git_blob==="a8bb4bfdb4afa51d3d9cbbf29c01c703a8874499"&&ep.files.some(x=>x.git_blob===H.pin(I.exports).git_blob));
 add("exact-runtime-supplier-pin",H.pin(I.runtime).git_blob==="2cf61e5bbb920dfc9523340083fa1c4955c52184"&&rp.selected_source===H.pin(I.runtime).git_blob);
 for(const [name,body]of[["public-export",I.exports],["runtime",I.runtime]]){add(name+"-keyword-interface",body.includes("def inspect(name, value, rows, *, root):"));add(name+"-not-circular",!/^from audit_checkpoints\b|^import audit_checkpoints\b/m.test(body));add(name+"-nonempty-failure-result",body.includes('"status": "needs-schema-review"')&&body.includes("return result"));}
 add("runtime-exact-name-none",I.runtime.includes("if name != NAME:\n        return None"));
 add("export-unrelated-family-none",I.exports.includes("if not recognized and not unknown_same_family:\n        return None"));
 add("export-unknown-same-family-rejects",I.exports.includes('name.rsplit("/", 1)[-1] == "PUBLIC_EXPORT_MANIFEST.json"')&&I.exports.includes('value.get("schema") == SCHEMA'));
 add("runtime-metadata-scope-retained",I.runtime.includes('"runtime_bytes_verified": False')&&I.runtime.includes('"runtime_acquired": False')&&I.runtime.includes('"compiler_acceptance_claimed": False'));
 add("six-plus-export-tests-not-executed",rp.qualification.python_tests==="NOT_RUN"&&ep.qualification.includes("NOT_RUN"));
 return {schema:"p196.typed-auditor-dispatch.distinct-checks.v1",status:checks.every(x=>x.passed)?"PASS_SOURCE_INTEGRATION_ONLY":"FAIL",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,python:"NOT_RUN",native_actions:0,ref_actions:0};
}
return reviewDispatch;
