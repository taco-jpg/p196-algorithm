
function verify236PrivateBinderRepair(files,H,U){
 const rows=[],ck=(id,p,evidence)=>rows.push({id,pass:!!p,evidence});
 const before=files["history/FIRST_REPAIR_SOURCE.lean"],after=files["draft/OneEightLow111ThirteenSevenContraction.lean"],audit=files["draft/OneEightLow111ThirteenSevenContractionAudit.lean"];
 const delta=JSON.parse(files["PRIVATE_BINDER_DELTA.json"]),op=delta.operations[0];
 ck("first-repair-baseline",H.fingerprint(before).git_blob_sha1==="a9ac4fdf68b1ba98e1e8d82f3f6f8fbd52fd0300");
 ck("final-source-pin",H.fingerprint(after).git_blob_sha1==="d52c08bb4f8aa791551ca066ccca2d40afc4aefd");
 ck("full-audit-exact-pin",H.fingerprint(audit).git_blob_sha1==="813c6a50a9159fb84e5631ce18433019fdfb3aa6");
 ck("unique-selected-old-header",before.split(op.before).length===2);
 ck("unique-selected-new-header",after.split(op.after).length===2);
 ck("whole-forward",before.replace(op.before,op.after)===after);
 ck("whole-inverse",after.replace(op.after,op.before)===before);
 ck("exact-two-underscore-renames",op.after===op.before.replace("(aBit : a≤1)","(_aBit : a≤1)").replace("(bBit : b≤1)","(_bBit : b≤1)"));
 ck("plus2bytes",H.fingerprint(after).bytes-H.fingerprint(before).bytes===2);
 const old=U.decls(before),now=U.decls(after),bm=new Map(old.map(x=>[x.name,x])),nm=new Map(now.map(x=>[x.name,x])),name="thirteen_original_reflected_r_one";
 ck("same24declarations",old.length===24&&now.length===24&&JSON.stringify(old.map(x=>[x.name,x.kind,x.private]))===JSON.stringify(now.map(x=>[x.name,x.kind,x.private])));
 for(const x of old){
  const y=nm.get(x.name);ck("same-proof-body:"+x.name,x.body===y.body);
  if(x.name===name)ck("only-private-binder-spelling",y.private&&y.header===x.header.replace("(aBit : a≤1)","(_aBit : a≤1)").replace("(bBit : b≤1)","(_bBit : b≤1)"));
  else ck("exact-whole-other-declaration:"+x.name,x.block===y.block);
 }
 const b=U.telescope(bm.get(name).header),n=U.telescope(nm.get(name).header);
 ck("private-input-count-retained",b.args.length===n.args.length);
 for(let i=0;i<b.args.length;i++)ck("private-type-position:"+i,b.args[i].type===n.args[i].type);
 ck("private-result-exact",b.result===n.result);
 ck("both-first-tactic-repairs-preserved",nm.get("seven_low011_high_r_one_scalar").block===bm.get("seven_low011_high_r_one_scalar").block&&nm.get("five_seven_low011_ranges").block===bm.get("five_seven_low011_ranges").block);
 const commands=s=>s.split("\n").filter(x=>/^#(?:check|print axioms)\b/.test(x));
 ck("four-source-queries-exact",commands(after).length===4&&JSON.stringify(commands(before))===JSON.stringify(commands(after)));
 ck("four-full-audit-queries",commands(audit).length===4);
 for(const name of ["same_matched_five_seven_high_r_one_contraction","same_small_low110_thirteen_seven_contraction"])ck("public17-exact:"+name,bm.get(name).header===nm.get(name).header&&U.telescope(nm.get(name).header).args.length===17);
 ck("no-linter-setting-change",before.split("\n").filter(x=>x.startsWith("set_option")).join("\n")===after.split("\n").filter(x=>x.startsWith("set_option")).join("\n"));
 ck("no-new-proof-bypass",!/\b(sorry|admit|native_decide|axiom)\b/.test(op.after));
 const prior=JSON.parse(files["history/FIRST_REPAIR_ROOT_SOURCE_REVIEW.json"]);
 ck("Root68-9-retained",prior.comparisons===68&&prior.failed===0&&prior.assessments.length===9);
 const history=JSON.parse(files["PRESERVED_FAILURE_AND_LOCATION_CORRECTION.json"]),log=files["reference/ORIGINAL236_COMPILE.log"];
 ck("Root-location-correction-retained",history.corrected_site.includes("Private theorem")&&history.complete_log_body_held===true);
 ck("full-log-exact",H.fingerprint(log).git_blob_sha1==="4b76925766f83bec0cdbacb1a08e5277b1b149c4"&&H.fingerprint(log).bytes===21518);
 ck("full-log-both-unused-errors",log.includes(":199:5: error: unused variable \u0060aBit\u0060")&&log.includes(":199:18: error: unused variable \u0060bBit\u0060"));
 ck("opaque-complete-receipt",H.fingerprint(files["reference/ORIGINAL236_PUBLIC_RECEIPT.json"]).git_blob_sha1==="43b6d225fc731270f525ef5574f3747469a289a5");
 ck("actual-Root-failure-intake",H.fingerprint(files["reference/ROOT_FAILURE_INTAKE.json"]).git_blob_sha1==="7bb961b38abb073187b30b2a7ac487504ffc9131");
 return {schema:"p196-source236-final-private-binder-author-data-v1",current_comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,prior68_suite:0,prior84_suite:0,original161_suite:0,native:0,provider:0,environment_probe:0,ref_mutation:0};
}
