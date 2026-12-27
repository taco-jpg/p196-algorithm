"use strict";
function verifyRefinedFinalBinding(files,H){
 const out=[],add=(id,pass)=>out.push({id,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b),parse=p=>JSON.parse(files[p]);
 const tree=parse("CANDIDATE_PACKET_TREE.json"),raw=parse("CANDIDATE_RAW_COMMIT.json"),top=parse("CANDIDATE_TOP_TREE.json"),research=parse("CANDIDATE_RESEARCH_TREE.json"),checkpoints=parse("CANDIDATE_CHECKPOINTS_TREE.json");
 const rows=tree.tree.filter(x=>x.type==="blob");
 add("current.raw_commit",raw.sha==="0a7fbb03d12a0de3b2aa21ae953acfefb518f766"&&raw.tree.sha==="3db9d61433bc156cfb06b6d52866f3bd83c36f4b"&&eq(raw.parents.map(x=>x.sha),["67c07bb0809c9522ff4802e5fe888cd63110924e"]));
 add("current.path_spine",top.sha===raw.tree.sha&&top.tree.find(x=>x.path==="research").sha===research.sha&&research.tree.find(x=>x.path==="checkpoints").sha===checkpoints.sha&&checkpoints.tree.find(x=>x.path==="f86-fourteen-three-nine-seven-middle-eleven-twelve-refined-source-20261225").sha===tree.sha);
 add("current.packet",tree.sha==="b74a0c86ecb385233e597d11beb0d33a1f59471f"&&tree.truncated===false&&rows.length===25);
 for(const r of rows){const text=files["candidate/"+r.path],fp=typeof text==="string"?H.fingerprint(text):{};add("current.whole."+r.path,fp.bytes===r.size&&fp.git_blob_sha1===r.sha&&r.mode==="100644");}
 const b=parse("candidate/SOURCE_BOUNDARY.json"),old=parse("prepared/current/SOURCE_BOUNDARY.json"),pr=parse("prepared/PREPARED_REVIEW.json"),core=parse("prepared/INDEPENDENT_DATA_CHECKS.json"),prov=parse("candidate/SOURCE_PROVENANCE.json"),rb=parse("AUTHOR_SOURCE_READBACK.json");
 add("current.source.exact_prepared",files["candidate/"+b.source_file]===files["prepared/current/Source.lean.txt"]);
 add("current.audit.exact_prepared",files["candidate/"+b.audit_file]===files["prepared/current/FullTypeAudit.lean.txt"]);
 for(const k of Object.keys(old).filter(x=>x!=="status"))add("old_boundary_preserved."+k,eq(old[k],b[k]));
 add("boundary.status_only_old_change",old.status==="EARLY_COMPLETE_LEAN_SOURCE_UNCOMPILED"&&b.status==="SOURCE_ONLY_UNCOMPILED_AUTHOR_PACKET_COMPLETE");
 add("prepared.report_exact",H.fingerprint(files["prepared/INDEPENDENT_DATA_CHECKS.json"]).sha256==="184bd4cd2c236c453db300b4317c608a229f6881430728f4de6b330188dccf41"&&core.check_count===1106&&core.failed.length===0&&core.records.every(x=>x.pass===true));
 add("prepared.core_bound",pr.source.sha256===b.source.sha256&&pr.audit.sha256===b.audit.sha256&&pr.static_verification.check_count===1106&&pr.static_verification.failed===0);
 add("prepared.types_preserved",pr.complete_source_type===b.complete_source_type&&pr.complete_literal_audit_type===b.complete_literal_audit_type&&pr.public_telescope===b.public_telescope);
 add("prior.parent.read_exact",files["candidate/reference/PARENT_SOURCE.lean.txt"]===files["prepared/prior/Forward.lean.txt"]&&files["candidate/reference/PARENT_AUDIT.lean.txt"]===files["prepared/prior/ForwardAudit.lean.txt"]);
 add("prior.parent.genuine_exact",files["candidate/reference/PARENT_GENUINE_REVIEW.json"]===files["prepared/prior/ForwardReview.json"]);
 add("prior.private_supplier_exact",files["candidate/reference/PRIVATE_PROVIDER.lean.txt"]===files["prepared/prior/Middle.lean.txt"]);
 add("copy_ledger.exact_prepared",files["candidate/PRIVATE_COPY_LEDGER.json"]===files["prepared/current/PRIVATE_COPY_LEDGER.json"]);
 add("scalar_report.exact_prepared",files["candidate/SCALAR_CURRENT_REPORT.json"]===files["prepared/current/SCALAR_CURRENT_REPORT.json"]);
 add("three_tactic_repairs.exact_prepared",files["candidate/history/STATIC_TACTIC_CORRECTION.json"]===files["prepared/history/STATIC_TACTIC_CORRECTION.json"]);
 add("author.source_provenance",prov.owner==="Root64 / bowen"&&prov.compiled===false&&prov.native_acceptance===false&&prov.Lean_execution===0&&prov.source.sha256===b.source.sha256&&prov.audit.sha256===b.audit.sha256);
 add("author.prepared_review_locator",prov.prepared_independent_source_review.commit==="9efc1e6f5a25fc9939b3b1d2a555aa07532437b5"&&prov.prepared_independent_source_review.readback==="b99979f4b4346656d2fdbdaaab5b2a6b5b791b77"&&prov.prepared_independent_source_review.source_and_audit_unchanged===true);
 const rec=parse("candidate/AUTHOR_DATA_INPUT_RECIPE.json"),expected=parse("candidate/AUTHOR_DATA_CHECKS.json"),actual=parse("REPRODUCED_AUTHOR_DATA_CHECKS.json");
 add("author.recipe.scope",rec.inputs.length===16&&rec.entrypoint==="verifyElevenTwelveRefinedPacket(files,H)"&&rec.checker==="AUTHOR_DATA_CHECKER.js"&&rec.helper==="DATA_HASH_HELPERS.js");
 for(const r of rec.inputs){const fp=H.fingerprint(files["candidate/"+r.path]);add("author.recipe."+r.key,["bytes","sha256","git_blob_sha1","mode"].every(k=>fp[k]===r[k]));}
 add("author.reproduction.exact",files["REPRODUCED_AUTHOR_DATA_CHECKS.json"]===files["candidate/AUTHOR_DATA_CHECKS.json"]&&actual.check_count===124&&actual.failed.length===0&&actual.checks.every(x=>x.pass===true));
 add("author.no_old_suite",actual.scalar_suites_rerun===0&&actual.historical_suites_rerun===0&&actual.Lean_execution===0&&actual.native_acceptance===false);
 const g=parse("candidate/EXACT_SOURCE_GRAPH_COMPOSITION.json"),base=parse("candidate/reference/PRIOR_SOURCE_GRAPH.json");const graph=JSON.parse(JSON.stringify(base.graph));const im=s=>[...s.matchAll(/^import\s+([^\n]+)$/mg)].flatMap(x=>x[1].trim().split(/\s+/));const inmap=Object.fromEntries(rec.inputs.map(x=>[x.key,x.path]));
 for(const a of g.additions){add("graph.current_import."+a.module,eq(im(files["candidate/"+inmap[a.input]]),a.imports)&&!Object.hasOwn(graph,a.module));graph[a.module]=a.imports;}
 add("graph.exact_composition",eq(graph,g.graph));
 const es=Object.values(graph).flat();add("graph.exact_counts",Object.keys(graph).length===66&&es.filter(x=>x.startsWith("P196.")).length===103&&es.filter(x=>!x.startsWith("P196.")).length===5);
 add("graph.historical_basis",g.basis.accepted_inputs===61&&g.basis.pending_suppliers===4&&g.basis.target_modules===1&&g.basis.accepted_admission==="bac3754f7a9b7f5798149bf840b13528006b34d8"&&g.native_acceptance===false);
 add("readback.exact_identity",H.fingerprint(files["AUTHOR_SOURCE_READBACK.json"]).sha256==="44a2db3eabc99c6f03baab829ccea43048f3e63fe05ebf263ba76c639cbfeac7");
 add("readback.current",rb.candidate.commit===raw.sha&&rb.candidate.tree===raw.tree.sha&&rb.candidate.parent===raw.parents[0].sha&&Object.keys(rb.candidate.blobs).length===25&&rows.every(r=>rb.candidate.blobs[r.path]===r.sha));
 add("rejected_draft_preserved",typeof files["candidate/history/REJECTED_AUTHOR_DRAFT.lean.txt"]==="string"&&typeof files["candidate/history/REJECTED_DRAFT_SCALAR_REPORT.json"]==="string");
 return {schema:1,status:out.every(x=>x.pass)?"PASS_FINAL_REFINED_PACKET_BINDING":"FAIL_FINAL_REFINED_PACKET_BINDING",check_count:out.length,failed:out.filter(x=>!x.pass),records:out,prepared_1106_reexecuted:false,current_author_124_reproduced:true,Lean:0,native:0};
}
