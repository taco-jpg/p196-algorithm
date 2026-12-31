function check430Final(I,pins) {
 const helper=JSON.parse(I.HELPERS),H=Function(helper.H)(),E=Function(helper.E+";return {apiDecl,binderArgs};")(),X=Function(helper.X+";return assertionBlocks;")();
 const manifest=JSON.parse(I.BASE_MANIFEST),baseKeys=JSON.parse(I.BASE_ROLES),baseI={},basePins={};
 for(const key of baseKeys){baseI[key]=I[key];basePins[key]=pins[key];}
 const base=Function(I.BASE_CHECKER+";return check430;")()(baseI,basePins);
 const rows=base.results.slice(),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const add=(id,pass,detail)=>rows.push({id,pass:!!pass,...(!pass?{detail}:{})});
 const exact=(id,a,b)=>add(id,eq(a,b),{actual:a,expected:b});
 const stable=x=>JSON.stringify(x,null,2)+"\n";
 for(const[key,id]of Object.entries(pins))exact("final.input."+key,H.ident(I[key]),id);
 exact("final.initial-report-byte-exact",stable(base),I.BASE_REPORT);
 exact("final.initial-checks",{checks:base.checks,passed:base.passed,failed:base.failed},{checks:3110,passed:3110,failed:0});
 const c=JSON.parse(I.AUTHOR_COMPLETE),receipt=JSON.parse(I.AUTHOR_RECEIPT),m=Object.fromEntries(c.members.map(x=>[x.key,x]));
 exact("final.author-member-count",c.members.length,18);
 for(const x of c.members){
   exact("final.author-member."+x.key,H.ident(x.body),x.identity);
   exact("final.author-standalone-input."+x.key,I["AM_"+x.key],x.body);
   const r=receipt.whole_readback.members.find(y=>y.path===x.path);
   add("final.author-receipt-member."+x.key,!!r&&eq(r.identity,x.identity)&&r.identity_matches&&r.stored_member_matches);
 }
 exact("final.receipt-complete",receipt.complete,H.ident(I.AUTHOR_COMPLETE));
 exact("final.receipt-decision",receipt.decision,m.DECISION.identity);
 const am=JSON.parse(m.INPUT_MANIFEST.body),ai={};
 for(const[key,id]of Object.entries(am.inputs)){ai[key]=I["AI_"+key];exact("final.author-reproduction-input."+key,H.ident(ai[key]),id);}
 const report=JSON.parse(I.AUTHOR_CURRENT_REPRODUCED);
 exact("final.author-report-byte-exact",stable(report),m.REPORT.body);
 exact("final.author-counts",{checks:report.checks,passed:report.passed,failed:report.failed},{checks:897,passed:897,failed:0});
 const old=JSON.parse(I.AUTHOR_ORIGINAL_REPRODUCED);
 exact("final.author-original-byte-exact",stable(old),m.REPORT_ORIGINAL.body);
 exact("final.author-original-counts",{checks:old.checks,passed:old.passed,failed:old.failed},{checks:896,passed:895,failed:1});
 const history=JSON.parse(m.HISTORY.body),span=history.span;
 exact("final.author-checker-forward",m.CHECKER_ORIGINAL.body.replace(span.before,span.after),m.CHECKER.body);
 exact("final.author-checker-inverse",m.CHECKER.body.replace(span.after,span.before),m.CHECKER_ORIGINAL.body);
 exact("final.author-candidate-unchanged",history.candidate_changed,false);
 exact("final.author-historical-finding",old.failures[0].id,"owner.Direct196Nongrowth.TwoEntryTenEightFirstExitCore.EightEntrySystem.complete-declaration");
 const inv=JSON.parse(m.INVERSE.body),supply=JSON.parse(m.SUPPLY.body),api=JSON.parse(I.API);
 exact("final.inverse-source-before",inv.source_creation.before,"ABSENT_NEW_MODULE");
 exact("final.inverse-source-body",inv.source_creation.body,I.SOURCE);
 exact("final.inverse-source-after",inv.source_creation.after,H.ident(I.SOURCE));
 exact("final.inverse-public-before",inv.public_creation.before,"ABSENT_NEW_PUBLIC_AUDIT");
 exact("final.inverse-public-body",inv.public_creation.body,I.PUBLIC);
 exact("final.inverse-public-after",inv.public_creation.after,H.ident(I.PUBLIC));
 exact("final.inverse-full-forward",inv.full_audit.prefix+I.CLUSTER_FULL+inv.full_audit.suffix,I.FULL);
 exact("final.inverse-full-reverse",I.FULL.slice(inv.full_audit.prefix.length,-inv.full_audit.suffix.length),I.CLUSTER_FULL);
 exact("final.inverse-full-before",inv.full_audit.before,H.ident(I.CLUSTER_FULL));
 exact("final.inverse-full-after",inv.full_audit.after,H.ident(I.FULL));
 exact("final.inverse-supplier-source",inv.supplier_completion.source,H.ident(I.PARENT_FULL));
 exact("final.inverse-supplier-added",inv.supplier_completion.queries_added,20);
 const jointBlocks=X(I.PARENT_FULL),jointQs=[...I.PARENT_FULL.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]);
 for(const x of inv.supplier_completion.missing){
  exact("final.supplier-block."+x.index,x.block,jointBlocks[x.index]);
  exact("final.supplier-query."+x.index,x.query,jointQs[x.index]);
  add("final.supplier-tail-member."+x.index,inv.supplier_completion.exact_tail.includes(x.block+"\n\n#print axioms "+x.query+"\n"));
 }
 add("final.supplier-tail-in-suffix",inv.full_audit.suffix.startsWith(inv.supplier_completion.exact_tail));
 const center=E.apiDecl(I.PARENT_SOURCE,"supplied_exit_center_bound",H.ident(I.PARENT_SOURCE).git_blob);
 exact("final.center-owner",inv.copied_center.owner,H.ident(I.PARENT_SOURCE));
 exact("final.center-full-declaration",inv.copied_center.declaration,center.declaration);
 exact("final.center-declaration-hash",inv.copied_center.identity,H.ident(center.declaration));
 add("final.center-source-member",I.SOURCE.includes(center.declaration));
 exact("final.h4-owner",inv.copied_h4_case.owner,H.ident(I.CLUSTER_SOURCE));
 add("final.h4-original-member",I.CLUSTER_SOURCE.includes(inv.copied_h4_case.original_span));
 exact("final.h4-four-space-map",inv.copied_h4_case.original_span.split("\n").map(x=>x.startsWith("    ")?x.slice(4):x).join("\n"),inv.copied_h4_case.selected_span);
 add("final.h4-selected-member",I.SOURCE.includes(inv.copied_h4_case.selected_span));
 const ct=E.apiDecl(I.PARENT_SOURCE,inv.original_count_contract.name,H.ident(I.PARENT_SOURCE).git_blob);
 exact("final.count-full-owner-body",inv.original_count_contract.body,ct.body);
 exact("final.count-alpha",inv.original_count_contract.body.replace(/^∃ count,\s*/,"").replace(/\bcount\b/g,"selected"),inv.original_count_contract.selected_body);
 add("final.count-alpha-body-in-source",I.SOURCE.includes(inv.original_count_contract.selected_body));
 const oldDecl=E.apiDecl(I.PARENT_SOURCE,inv.raw17_parent_result.name,H.ident(I.PARENT_SOURCE).git_blob),newDecl=E.apiDecl(I.SOURCE,"seventeen_cluster_attachment",H.ident(I.SOURCE).git_blob);
 exact("final.raw17-binders",inv.raw17_parent_result.binders,oldDecl.binders);
 exact("final.raw17-old-result",inv.raw17_parent_result.complete_result,oldDecl.type);
 exact("final.raw17-new-binders",newDecl.binders,oldDecl.binders);
 add("final.raw17-first-whole-parent",newDecl.type.startsWith("("+oldDecl.type+") ∧"));
 exact("final.supply-selected",supply.selected,api.selected);
 exact("final.supply-argument-count",supply.public_arguments.length,6);
 for(const x of supply.public_arguments){
  const d=E.apiDecl(I.SOURCE,x.name,H.ident(I.SOURCE).git_blob);
  for(const k of ["binders","type","args","arity"])exact("final.supply."+x.name+"."+k,x[k],d[k]);
 }
 for(const k of ["new_width_age_occurrence_hypotheses","new_selected_exit","new_ancestor","rerun_supplied_prefix_constructor"])exact("final.supply-zero."+k,supply[k],0);
 exact("final.supply-generic-arity",supply.generic.arguments,19);
 exact("final.supply-raw17-arity",supply.raw17.arguments,17);
 add("final.supply-count-once",supply.generic.count==="old.2 extracted once"&&(I.SOURCE.match(/rcases old\.2 with/g)||[]).length===1);
 add("final.supply-path-one",supply.generic.first_path_endpoint==="path 1 = i + selected"&&I.SOURCE.includes("path 1 = i + selected"));
 add("final.supply-original-fifteen-arm",supply.raw17.first_arm.includes("q7=15")&&supply.raw17.first_arm.includes("a7=9"));
 add("final.author-peer-remains-pending-at-seal",JSON.stringify(c.independent_peer).includes("PENDING")||JSON.stringify(c.independent_peer).includes("pending"));
 exact("final.no-source-repair",m.SOURCE.body,I.SOURCE);
 exact("final.no-public-repair",m.PUBLIC.body,I.PUBLIC);
 exact("final.no-full-repair",m.FULL.body,I.FULL);
 const fail=rows.filter(x=>!x.pass);
 return {schema:"P196.R430.FinalIndependentCheckReport.v1",status:fail.length?"CHANGES_REQUESTED_SOURCE_DATA":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",checks:rows.length,passed:rows.length-fail.length,failed:fail.length,failures:fail,results:rows,base_checks:3110,author_reproduction:{current:{checks:897,passed:897,failed:0,byte_exact:stable(report)===m.REPORT.body},original:{checks:896,passed:895,failed:1,byte_exact:stable(old)===m.REPORT_ORIGINAL.body}},execution:{javascript_data:1,lean_parser:0,elaboration:0,kernel:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
}
return check430Final;
