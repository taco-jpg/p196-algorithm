function closeCountOneAuthorCustody(I,M){
 const {H,P}=Function(I.TOOLS)(),checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const has=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const ck=(id,p)=>checks.push({id,pass:p===true});
 for(const [role,id]of Object.entries(M.inputs)){
  ck("input/"+role+"/present",has(I,role)&&typeof I[role]==="string");
  if(typeof I[role]==="string")ck("input/"+role+"/identity",eq(H.ident(I[role]),id));
 }
 const C=JSON.parse(I.AUTHOR_COMPLETE),R=JSON.parse(I.AUTHOR_RECEIPT),D=JSON.parse(I.AUTHOR_DECISION);
 const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),T=JSON.parse(I.ARGUMENT),K=JSON.parse(I.CONSTRUCTION);
 const AM=JSON.parse(I.AUTHOR_MANIFEST),AX=JSON.parse(I.AUTHOR_REPRODUCTION),AH=JSON.parse(I.AUTHOR_HISTORY);
 const RM=JSON.parse(I.REVIEW_MANIFEST),RR=JSON.parse(I.REVIEW_REPORT),RX=JSON.parse(I.REVIEW_REPRODUCTION),RT=JSON.parse(I.REVIEW_MATH),RC=JSON.parse(I.REVIEW_CONTRACTS);
 const PB=JSON.parse(I.C728_BINDING),PR=JSON.parse(I.PARENT_PEER_RECEIPT);
 ck("author/member-count",C.records.length===15&&R.member_count===15);
 ck("author/unique-paths",new Set(C.records.map(x=>x.path)).size===15);
 for(const r of C.records){
  ck("author/member/"+r.path,eq(H.ident(r.body),r.identity));
  const rr=R.members.find(x=>x.path===r.path);
  ck("author/receipt/"+r.path,!!rr&&eq(rr.identity,r.identity));
 }
 ck("author/receipt-complete",eq(R.complete,H.ident(I.AUTHOR_COMPLETE)));
 ck("author/receipt-decision",eq(R.decision,H.ident(I.AUTHOR_DECISION)));
 ck("author/embedded-decision",C.records.find(x=>x.path==="evidence/COUNT_ONE_AUTHOR_DECISION.json").body===I.AUTHOR_DECISION);
 ck("author/selected-decision",eq(C.selected,D.selected));
 ck("author/selected-receipt",eq(C.selected,R.selected));
 for(const [key,role]of Object.entries({source:"SOURCE",public:"PUBLIC",full:"FULL",api:"API",generator:"GENERATOR"})){
  ck("selected/"+key,eq(C.selected[key],H.ident(I[role])));
  ck("selected/prior/"+key,eq(RM.inputs[role],H.ident(I[role])));
 }
 const byPin=new Map(Object.values(I).filter(x=>typeof x==="string").map(x=>[H.ident(x).git_blob,x]));
 for(const [role,id]of Object.entries(RM.inputs)){
  const body=byPin.get(id.git_blob);
  ck("prior/input/"+role,typeof body==="string"&&eq(H.ident(body),id));
 }
 ck("prior/checker",eq(RM.checker,H.ident(I.REVIEW_CHECKER)));
 ck("prior/report",RR.total===4353&&RR.passed===4353&&RR.failures.length===0&&RR.checks.every(x=>x.pass===true));
 ck("prior/source",eq(RR.source,H.ident(I.SOURCE)));
 ck("prior/math-source",eq(RT.candidate,H.ident(I.SOURCE)));
 ck("prior/topics",RT.topic_count===42&&RT.topics.length===42);
 ck("prior/contracts",RC.own.length===11&&eq(RC.full_api_comparison,H.ident(I.REVIEW_REPORT)));
 ck("prior/reproduction",RX.whole_report_exact===true&&eq(RX.saved_report,H.ident(I.REVIEW_REPORT))&&eq(RX.reproduced_report,H.ident(I.REVIEW_REPORT)));
 for(const k of ["native","lean","host","provider","ref","enumeration"])ck("prior/execution/"+k,has(RR.execution,k)&&RR.execution[k]===0);
 ck("counts/public",eq(RR.counts.public,{assertions:3,arguments:39,terminal:2,recursive:0,constructor:0,complete_bodies:2}));
 ck("counts/full",eq(RR.counts.full,{assertions:609,arguments:6695,terminal:350,recursive:5,constructor:1,complete_bodies:356}));
 ck("counts/contracts",A.declarations.length===11&&A.used_contracts.length===193);
 ck("counts/owner-conventions",new Set(A.used_contracts.map(x=>x.owner)).size===53&&new Set([...A.declarations,...A.used_contracts].map(x=>x.owner)).size===54);
 const endpoint=A.declarations.find(x=>x.name==="seventeen_high_eighteen_kappa_zero_count_one");
 ck("supply/original17",S.original_inputs.arity===17&&eq(S.original_inputs.args,endpoint.args)&&S.original_inputs.header===endpoint.header);
 ck("supply/no-new-input",has(S,"new_caller_inputs")&&S.new_caller_inputs===0);
 ck("supply/guards",eq(S.existing_guards,["q(s+1)=9","carry u(s+1)=0","carry v(s+1)=1","v(s+1)=14","carry r(s+1)=0"]));
 for(const k of ["whole_parent_first","rows_unchanged","widths_unchanged","clock_unchanged","same_selected_walk","no_second_high_transport","room_derived"])ck("supply/retained/"+k,has(S.preservation,k)&&S.preservation[k]===true);
 for(const k of ["carry_selector_added","earlier_flat_premise_added"])ck("supply/no/"+k,has(S.preservation,k)&&S.preservation[k]===false);
 ck("supply/bindings",S.bindings.length===12&&S.bindings.every(x=>typeof x.need==="string"&&typeof x.actual==="string"&&typeof x.use==="string"));
 for(const d of S.private_suppliers){const actual=A.declarations.find(x=>x.name===d.name);ck("supply/private/"+d.name,!!actual&&actual.arity===d.arity&&actual.header===d.header);}
 ck("argument/source",T.status==="SOURCE_ONLY_UNCOMPILED"&&eq(T.source,H.ident(I.SOURCE)));
 ck("argument/topics",T.topics.length===18&&T.topics.every(x=>x.length===2));
 ck("argument/open-profiles",T.remaining[0]==="Both actual earlier profiles remain.");
 for(const k of ["native","new_admissions"])ck("argument/execution/"+k,has(T.execution,k)&&T.execution[k]===0);
 ck("construction/six-copies",K.literal_private_declarations.length===6&&eq(K.literal_private_declarations,A.copied_private));
 const clean=s=>s.slice(0,P.scanLean(s).trimEnd().length).trimEnd();
 for(const cp of K.literal_private_declarations){const own=A.declarations.find(x=>x.name===cp.name),donor=P.apiDecl(I["OWNER_"+cp.owner],cp.name,cp.owner);ck("construction/literal/"+cp.name,own.declaration===cp.declaration&&clean(donor.declaration)===cp.declaration);}
 ck("construction/parent",K.audit_parent.selected===H.ident(I.PARENT_FULL).git_blob&&K.audit_parent.parent_assertions_retained===606);
 ck("construction/no-edits",has(K,"source_changes_after_publication")&&K.source_changes_after_publication===0);
 ck("inverse/base",eq(V.before,H.ident("")));
 ck("inverse/source",eq(V.after,H.ident(I.SOURCE)));
 ck("inverse/add",V.forward.offset===0&&V.forward.delete===""&&V.forward.insert===I.SOURCE);
 ck("inverse/remove",V.inverse.offset===0&&V.inverse.delete===I.SOURCE&&V.inverse.insert==="");
 const applied="".slice(0,V.forward.offset)+V.forward.insert+"".slice(V.forward.offset+V.forward.delete.length);
 const reversed=applied.slice(0,V.inverse.offset)+V.inverse.insert+applied.slice(V.inverse.offset+V.inverse.delete.length);
 ck("inverse/forward",applied===I.SOURCE);ck("inverse/reverse",reversed==="");
 ck("inverse/no-tree",has(V,"verified_tree_mutations")&&V.verified_tree_mutations===0);
 ck("parent/full",H.ident(I.PARENT_FULL).git_blob==="fe7020833bc79faf44ad4901735b695bc61b720f");
 ck("parent/complete",PR.complete.git_blob==="2c9f824c72a70c2765abcc693af6f079ed99428e");
 ck("parent/binding-receipt",eq(PB.peer_receipt,H.ident(I.PARENT_PEER_RECEIPT)));
 ck("parent/binding-full",eq(PB.parent_full,H.ident(I.PARENT_FULL)));
 ck("parent/author-join",D.parent_peer.complete===PR.complete.git_blob&&D.parent_peer.receipt===H.ident(I.PARENT_PEER_RECEIPT).git_blob);
 ck("history/author-pending",D.independent_peer.status==="SUBSTANTIVE_SOURCE_REVIEW_REPORTED_CLOSED_FINAL_AUTHOR_CUSTODY_JOIN_PENDING");
 ck("history/prior-pending",RT.pending.length===2);
 const roles={};
 for(const [role,id]of Object.entries(AM.roles)){ck("author-input/"+role,typeof I[role]==="string"&&eq(H.ident(I[role]),id));roles[role]=I[role];}
 const reproduced=Function(I.AUTHOR_CHECKER+"\nreturn check;")()(roles,AM),repBody=JSON.stringify(reproduced,null,2)+"\n";
 ck("author-report/exact",repBody===I.AUTHOR_REPORT);
 ck("author-report/counts",reproduced.total===3606&&reproduced.passed===3606&&reproduced.failed===0);
 ck("author-report/inputs",Object.keys(AM.roles).length===66);
 ck("author-report/reproduction",eq(AX.report,H.ident(I.AUTHOR_REPORT))&&AX.report_byte_exact===true);
 ck("author-history/no-initial-report",AH.initial_source_report_produced===false);
 ck("author-history/no-candidate-change",AH.source_changes===0&&AH.audit_changes===0&&AH.api_changes===0);
 const old=I.AUTHOR_CHECKER.replace(AH.exact_after_span,()=>AH.exact_before_span);
 ck("author-history/inverse",eq(H.ident(old),AH.initial_checker_reconstructed_identity));
 ck("author-history/forward",old.replace(AH.exact_before_span,()=>AH.exact_after_span)===I.AUTHOR_CHECKER);
 ck("author-history/reset",has(AH,"runtime_interruption")&&AH.runtime_interruption.prior_report_byte_identity_claim===false&&AH.runtime_interruption.new_native===0);
 return {schema:"p196.count_one.independent_author_custody_checks.v1",status:"SOURCE_API_SCOPE_ONLY_UNCOMPILED",source:H.ident(I.SOURCE),author_complete:H.ident(I.AUTHOR_COMPLETE),total:checks.length,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),prior_independent:{total:4353,passed:4353,topics:42,report:H.ident(I.REVIEW_REPORT),repeated:false},author_reproduction:{total:reproduced.total,passed:reproduced.passed,byte_exact:repBody===I.AUTHOR_REPORT,report:H.ident(repBody)},checks,execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0}};
}
