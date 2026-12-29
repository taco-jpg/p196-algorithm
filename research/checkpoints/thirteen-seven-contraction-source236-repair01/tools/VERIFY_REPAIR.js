
function verifySource236Repair01(files,H,U){
 const rows=[];const ck=(id,pass,evidence)=>rows.push({id,pass:!!pass,evidence});
 const before=files["history/ORIGINAL_SOURCE.lean"],after=files["draft/OneEightLow111ThirteenSevenContraction.lean"];
 const oldAudit=files["history/ORIGINAL_AUDIT.lean"],audit=files["draft/OneEightLow111ThirteenSevenContractionAudit.lean"];
 const delta=JSON.parse(files["PROOF_DELTA.json"]),failure=JSON.parse(files["ACTUAL_FAILURE_QUALIFICATION.json"]);
 const old=U.decls(before),now=U.decls(after),olds=new Map(old.map(x=>[x.name,x])),news=new Map(now.map(x=>[x.name,x]));
 const operations=delta.operations,changed=new Set(operations.map(x=>x.id));
 ck("baseline-source-pin",H.fingerprint(before).git_blob_sha1==="5de48c588e2330f21917ca02627d35c732dcf390");
 ck("repaired-source-pin",H.fingerprint(after).git_blob_sha1==="a9ac4fdf68b1ba98e1e8d82f3f6f8fbd52fd0300");
 ck("audit-pin",H.fingerprint(audit).git_blob_sha1==="813c6a50a9159fb84e5631ce18433019fdfb3aa6");
 ck("audit-byte-exact",audit===oldAudit);
 ck("delta-fingerprints",JSON.stringify(delta.baseline)===JSON.stringify(H.fingerprint(before))&&JSON.stringify(delta.current)===JSON.stringify(H.fingerprint(after))&&JSON.stringify(delta.unchanged_audit)===JSON.stringify(H.fingerprint(audit)));
 ck("two-operations",operations.length===2&&changed.size===2);
 ck("byte-increment-34",H.fingerprint(after).bytes-H.fingerprint(before).bytes===34);
 let forward=before,reverse=after;
 for(const op of operations){
  ck("unique-before:"+op.id,forward.split(op.before).length===2);
  forward=forward.replace(op.before,op.after);
  ck("unique-after:"+op.id,reverse.split(op.after).length===2);
  reverse=reverse.replace(op.after,op.before);
  ck("exact-tail-only:"+op.id,op.after===op.before.replace(/\n    omega$/,"\n    first | omega | decide"));
  ck("private-proof:"+op.id,olds.get(op.id)?.private===true&&news.get(op.id)?.private===true);
  ck("unchanged-prefix:"+op.id,op.before.slice(0,-"omega".length)===op.after.slice(0,-"first | omega | decide".length));
 }
 ck("whole-forward",forward===after);
 ck("whole-inverse",reverse===before);
 ck("all-declaration-order",JSON.stringify(old.map(x=>[x.kind,x.name,x.private]))===JSON.stringify(now.map(x=>[x.kind,x.name,x.private])));
 ck("declaration-count",old.length===24&&now.length===24);
 for(const x of old){
  const y=news.get(x.name);ck("exact-header:"+x.name,!!y&&x.header===y.header);
  if(!changed.has(x.name))ck("exact-whole-other-declaration:"+x.name,!!y&&x.block===y.block);
 }
 const pre=s=>s.slice(0,s.search(/^(?:private )?(?:theorem|def) /m));
 ck("imports-options-namespace",pre(before)===pre(after));
 const queries=s=>s.split("\n").filter(x=>/^\s*#(?:check|print axioms)\b/.test(x));
 ck("source-query-bytes",JSON.stringify(queries(before))===JSON.stringify(queries(after)));
 ck("source-query-count",queries(after).length===4);
 ck("full-audit-query-count",queries(audit).length===4);
 const publicNames=["same_matched_five_seven_high_r_one_contraction","same_small_low110_thirteen_seven_contraction"];
 for(const name of publicNames)ck("retained-public17:"+name,U.telescope(news.get(name).header).args.length===17&&olds.get(name).header===news.get(name).header);
 ck("no-new-proof-bypass",!/\b(sorry|admit|native_decide|axiom)\b/.test(operations.map(x=>x.after).join("\n")));
 ck("omega-remains-first",operations.every(x=>x.after.endsWith("first | omega | decide")));
 ck("accepted-pattern-exact-pin",H.fingerprint(files["reference/ADMITTED228_SOURCE.lean"]).git_blob_sha1==="1a17abdd414655d401c1c4517140ec49e3f2457f");
 ck("accepted-pattern-kernel-decide",files["reference/ADMITTED228_SOURCE.lean"].includes("subst t r q <;> decide")&&files["reference/ADMITTED228_SOURCE.lean"].includes("subst t r x y z <;> decide"));
 ck("prior-genuine-main-pin",H.fingerprint(files["reference/PRIOR_SOURCE_PEER.json"]).git_blob_sha1==="8e6c23a1b65420b63a455821995de4a097303fa4");
 ck("prior161-20-retained",JSON.parse(files["reference/PRIOR_SOURCE_PEER.json"]).current_comparisons===161&&JSON.parse(files["reference/PRIOR_SOURCE_PEER.json"]).proof_type_assessments===20);
 ck("actual-failure-identity",failure.run_id===52566220200&&failure.job_id===162646086520&&failure.actual_head==="ee97c7491c52c5e827a8f3850f8023f046caacfe"&&failure.source_returncode===1);
 ck("reported-error-sites",JSON.stringify(failure.known_reported_locations.map(x=>[x.line,x.column,x.declaration,x.message]))===JSON.stringify([[109,4,"seven_low011_high_r_one_scalar","No usable constraints found"],[135,4,"five_seven_low011_ranges","No usable constraints found"]]));
 ck("unseen-errors-open",failure.reported_excerpt_truncated===true&&failure.additional_errors_not_excluded===true);
 ck("no-invented-raw-or-cost",failure.raw_excerpt===null&&failure.raw_original_log===null&&failure.whole_native_receipt===null&&failure.whole_native_charge_seconds===null);
 ck("no-admission",failure.native_admission===false&&delta.status==="SOURCE_ONLY_UNCOMPILED");
 return {schema:"p196-source236-repair01-author-current-data-v1",current_comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,
 public_arities:[17,17],literal_arities_retained_by_exact_audit:[17,17],source_queries:queries(after),audit_queries:queries(audit),
 execution:{current_DATA_only:true,prior161:0,author217:0,scalar_enumeration:0,native:0,provider:0,environment:0,refs:0}};
}
