function checkSplit(I,H,U){
 const checks=[];
 function ck(name,ok){checks.push({name,status:ok?"PASS":"FAIL"});if(!ok)throw Error(name);}
 ck("selected source pin",H.textPin(I.source).git_blob===I.source_pin.git_blob);
 ck("audit unchanged",I.audit===I.originalAudit);
 ck("whole exact inverse",I.source.replace(I.ledger.new_fragment,I.ledger.old_fragment)===I.original);
 ck("one inserted fragment",I.source.split(I.ledger.new_fragment).length===2);
 const names=["checked_rows","predecessor_supported","parent_outer_allowed"];
 for(const n of names)ck("public type unchanged "+n,U.signature(I.source,n).source_type===U.signature(I.original,n).source_type);
 const rowNames=Array.from(I.source.matchAll(/^private theorem (native_row_\d+)/gm),m=>m[1]);
 ck("exact10 private rows",JSON.stringify(rowNames)===JSON.stringify(I.rows.map((_,i)=>"native_row_"+i)));
 const norm=s=>s.replace(/\s+/g,"");
 for(let i=0;i<I.rows.length;i++){
  const r=I.rows[i],sig=U.signature(I.source,"native_row_"+i);
  ck("row "+i+" complete exact equality",norm(sig.returnType)===norm("prefixPredecessors "+JSON.stringify(r.target)+" = "+JSON.stringify(r.predecessors)));
  const tail=I.source.slice(sig.end+2);
  ck("row "+i+" ordinary decide only",/^by\s+decide\s*(?=private theorem|theorem)/.test(tail.trimStart()));
 }
 ck("all exact equalities used in rw",I.source.includes("rw ["+rowNames.join(", ")+"]"));
 ck("no proof bypass",!/\b(sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(I.source));
 ck("old charge preserved",I.original_native_result.active_seconds===36.683395283995196);
 ck("exact residual retained",I.original_native_result.remaining_active_seconds===143.3166047160048);
 return {schema:"verification387-initial-six-row-split-source-check-report-v1",status:"PASS_EXACT_SOURCE_RESTRUCTURING_NATIVE_PENDING",checks,
 summary:{checks:checks.length,private_rows:10,public_types:3,table_edits:0,audit_edits:0,source_proof_regions_changed:1,comparison_invocations:1,native:0,inverse_execution:0}};
}