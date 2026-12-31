return function(I,M){
"use strict";
const Z=JSON.parse(I.HELPERS),H=Function(Z.H)(),E=Function(Z.E+";return {apiDecl,binderArgs};")(),R=Function(Z.R+";return {maskLeanPreservingLength,topBoundary};")(),P=Function(I.PARSER)();
const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),checks=[],sourceByPin=new Map();
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim(),clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
function check(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});}
function same(id,a,b){check(id,eq(a,b),eq(a,b)?undefined:{actual:a,expected:b});}
for(const row of M.inputs){
 const b=I[row.role];check("input."+row.role+".string",typeof b==="string");if(typeof b!=="string")continue;
 const id=H.ident(b);sourceByPin.set(id.git_blob,b);
 for(const k of ["bytes","sha256","git_blob"])same("input."+row.role+"."+k,id[k],row.identity[k]);
}
const own=new Map(),used=new Map(),commentQName="Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts.EightAcceptedIncoming",suffix="\n\n/- Literal private cell utilities from the corrected first-exit source. -/";
for(const [group,decls]of [["own",A.declarations],["used",A.used_contracts]])for(const d of decls){
 const src=sourceByPin.get(d.owner);check("contract."+d.qualified+".owner_available",typeof src==="string");if(typeof src!=="string")continue;
 const x=E.apiDecl(src,d.name,d.owner);
 for(const key of ["body","declaration"])if(d.qualified===commentQName && x[key]!==d[key]){
  same("observer."+key+".exact_suffix",x[key],d[key]+suffix);x[key]=x[key].slice(0,-suffix.length);
 }
 for(const key of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset"])
  same(group+"."+d.qualified+"."+key,x[key],d[key]);
 (group==="own"?own:used).set(d.name,x);
}
same("own.exhaustive_names",[...I.SOURCE.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_][A-Za-z0-9_']*)/gm)].map(x=>x[1]),A.declarations.map(x=>x.name));
same("own.count",A.declarations.length,21);same("used.count",A.used_contracts.length,120);same("used.owners",new Set(A.used_contracts.map(x=>x.owner)).size,36);
same("imports.exact",I.SOURCE.match(/^import .+$/gm),A.direct_imports.map(x=>"import "+x.module));
for(const x of A.direct_imports)same("import."+x.module+".identity",H.ident(sourceByPin.get(x.source.git_blob)),x.source);
check("options.autoImplicit_false",I.SOURCE.includes("set_option autoImplicit false"));check("options.async_false",I.SOURCE.includes("set_option Elab.async false"));
check("source.no_sorry_admit_native_decide_axiom",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(R.maskLeanPreservingLength(I.SOURCE)));
check("source.no_by_contra",!/\bby_contra\b/.test(R.maskLeanPreservingLength(I.SOURCE)));
const pub=P.blocks(I.PUBLIC),full=P.blocks(I.FULL),parent=P.blocks(I.PARENT_FULL),bf=P.blocks(I.B_FULL);
const maps={PUBLIC:new Map(pub.map(x=>[x.query,x])),FULL:new Map(full.map(x=>[x.query,x])),PARENT_FULL:new Map(parent.map(x=>[x.query,x])),B_FULL:new Map(bf.map(x=>[x.query,x]))};
function inventory(bs){return[bs.length,bs.reduce((n,b)=>n+b.args.length,0),bs.filter(x=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(x.proof)).length];}
same("inventory.public",inventory(pub),[5,48,4]);same("inventory.full",inventory(full),[504,5216,291]);same("inventory.parent",inventory(parent),[492,5087,282]);same("inventory.B",inventory(bf),[334,2886,190]);
same("bodies.terminal",full.filter(x=>/^exact (?:Iff\.rfl|rfl)$/.test(x.proof.trim())).length,285);same("bodies.recursive",full.filter(x=>/^funext\b/.test(x.proof)).length,5);same("bodies.constructor",full.filter(x=>/^constructor\b/.test(x.proof)).length,1);
same("inventory.public.metadata",A.counts.public,inventory(pub));same("inventory.full.metadata",A.counts.full,inventory(full));
for(const [role,bs]of [["PUBLIC",pub],["FULL",full],["PARENT_FULL",parent],["B_FULL",bf]]){
 const printed=[...I[role].matchAll(/^#print axioms ([^\s]+)\s*$/gm)].map(x=>x[1]);
 same("axioms."+role+".order",printed,bs.map(x=>x.query));same("axioms."+role+".unique",new Set(printed).size,printed.length);
 for(const b of bs){same("audit."+role+"."+b.query+".args",E.binderArgs(b.binders),b.args);check("audit."+role+"."+b.query+".span",I[role].slice(b.offset,b.offset+b.block.length)===b.block);}
}
for(const b of parent)same("inherit.parent."+b.query,maps.FULL.get(b.query)?.block,b.block);
let common=0,added=0;for(const b of bf){
 same("inherit.B."+b.query,maps.FULL.get(b.query)?.block,b.block);
 if(maps.PARENT_FULL.has(b.query)){common++;same("shared."+b.query,maps.PARENT_FULL.get(b.query).block,b.block);}else added++;
}
same("merge.shared",common,327);same("merge.added",added,7);
function auditContract(d,b,role){
 check("audit_contract."+role+"."+d.qualified+".present",!!b);if(!b)return;
 same("audit_contract."+role+"."+d.qualified+".binders",norm(b.binders),norm(d.binders));same("audit_contract."+role+"."+d.qualified+".args",b.args,d.args);
 const app=d.qualified+" "+d.args.join(" "),typ=d.kind==="theorem"?d.type:app+(d.type.trim()==="Prop"?" ↔ (":" = (")+d.body+")";
 if(d.qualified===commentQName)check("audit_contract."+role+"."+d.qualified+".exact_comment_boundary",b.type.endsWith(suffix+")"));
 same("audit_contract."+role+"."+d.qualified+".complete_type",norm(d.qualified===commentQName?b.type.replace(suffix,""):b.type),norm(typ));
 const explicitAt=d.qualified==="Direct196Nongrowth.TwoEntryUniformNineBandCore.nine_band_step";
 same("audit_contract."+role+"."+d.qualified+".proof",clean(b.proof),d.kind==="theorem"?"exact "+(explicitAt?"@":"")+app:d.type.trim()==="Prop"?"exact Iff.rfl":"exact rfl");
 if(role!=="USED")check("audit_contract."+role+"."+d.qualified+".namespace",b.opens.includes(d.namespace));
}
for(const d of A.declarations.filter(x=>!x.header.startsWith("private "))){
 auditContract(d,maps.PUBLIC.get(d.qualified),"PUBLIC");auditContract(d,maps.FULL.get(d.qualified),"FULL");same("audit.own.literal."+d.name,maps.FULL.get(d.qualified)?.block,maps.PUBLIC.get(d.qualified)?.block);
}
for(const d of A.used_contracts)auditContract(d,maps.FULL.get(d.qualified),"USED");
const generated=Function(I.GENERATOR)()(I);
same("generator.public",generated.PUBLIC,I.PUBLIC);same("generator.full",generated.FULL,I.FULL);same("generator.merges",generated.merges,V.audit.merges);
same("inverse.audit.forward",V.audit.prefix+I.PARENT_FULL+V.audit.suffix,I.FULL);same("inverse.audit.reverse",I.FULL.slice(V.audit.prefix.length,I.FULL.length-V.audit.suffix.length),I.PARENT_FULL);
const pp=V.private_partial;
same("partial.preimage",pp.header.before+pp.common_declarations+pp.end,I.PARTIAL);same("partial.postimage",pp.header.after+pp.common_declarations+pp.append_before_end+pp.end,I.SOURCE);
same("partial.preimage_identity",H.ident(I.PARTIAL),pp.preimage);same("partial.postimage_identity",H.ident(I.SOURCE),pp.postimage);
same("copies.count",A.copied_private.length,11);same("copies.inverse",A.copied_private,V.copied_private);
for(const c of A.copied_private){
 const d=E.apiDecl(sourceByPin.get(c.owner.git_blob),c.name,c.owner.git_blob);
 same("copy."+c.name+".defining",clean(d.declaration),c.declaration);same("copy."+c.name+".selected",clean(own.get(c.name).declaration),c.declaration);
 same("copy."+c.name+".identity",H.ident(c.declaration),c.identity);same("copy."+c.name+".offset",I.SOURCE.slice(c.selected_offset_utf16,c.selected_offset_utf16+c.declaration.length),c.declaration);
}

const main=own.get("seventeen_high_eighteen_zero_incoming"),prior=used.get("seventeen_high_eighteen_zero_inlet"),actual=own.get("actual_zero_incoming");
same("endpoint.original17.binders",main.binders,prior.binders);same("endpoint.original17.args",main.args,prior.args);same("endpoint.original17.arity",main.arity,17);
same("endpoint.parent_first",norm(main.type),norm("("+prior.type+") ∧ SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b"));
same("endpoint.parent_once",(main.body.match(/\bseventeen_high_eighteen_zero_inlet\b/g)||[]).length,1);
function snippets(label,s,rows){for(const[id,text]of rows)check(label+"."+id,s.includes(text));}
snippets("endpoint",main.body,[
 ["retain","refine ⟨retained, ?_⟩"],["system","have system := old.1.1.1"],
 ["incoming","have incoming : EightAcceptedIncoming L a b := old.1.1.2.2.1"],
 ["same_exit_call","retained.2 k hk exited before i data"],
 ["same_count","supplied.2 count positive bounded walk eighteen"],
 ["same_step","have step := walk (count - 1) (by omega)"],
 ["step_index","i + 2 * (count - 1) = i + 2 * count - 2"],
 ["rewrite_same_exit","rw [stepIndex, sameExit] at step"],
 ["eight_derived","have eight : 8 ≤ i + 2 * count := by omega"]
]);
snippets("actual",actual.body,[
 ["room","have room := currentA.2.1"],["same_A","have earlierA := actual_a_window L W a r (s - 2)"],
 ["same_B_earlier","have earlierB := actual_b_inverse_window L a b (s - 2) incoming"],
 ["same_B_current","have currentB := actual_b_inverse_window L a b s incoming"],
 ["retain_full","refine ⟨zero, step, earlierA, earlierB, currentB, ?_⟩"],
 ["guard","intro regularNine uOutZero vOutOne nextVFourteen"],
 ["zero_supplier","zero.2 regularNine uOutZero vOutOne nextVFourteen"],
 ["A_profile_guard","intro sharedOne"]
]);
for(const marker of ["have earlierA","have earlierB","have currentB","have previousR","have currentR","have followingR","have earlierR"])
 check("room.before."+marker,actual.body.indexOf("have room")>=0&&actual.body.indexOf("have room")<actual.body.indexOf(marker));
for(const marker of ["s - 1 + 1 = s","s + 1 + 1 = s + 2","s - 2 + 1 = s - 1","s - 2 - 1 = s - 3","s - 2 + 2 = s","s - 1 - 1 = s - 2","s - 1 + 2 = s + 1"])
 check("index."+marker,actual.body.includes(marker));
const data=own.get("HighEighteenZeroIncomingAt"),Rports=own.get("EighteenZeroRPortsAt"),Aports=own.get("EighteenHighAProfileAt");
snippets("data",data.body,[
 ["parent","HighEighteenAncestralZeroInletAt L W P a r u v q h p g s ∧"],
 ["step","HighDirectFlatTwoStepData W P q h p g u v (s - 2) (s + 1)"],
 ["earlier_A","ActualAGrowingWindow L W a r (s - 2)"],
 ["same_B_pair","ActualBInverseWindow L a b (s - 2) ∧ ActualBInverseWindow L a b s"],
 ["guard_q","q (s + 1) = 9 →"],["guard_u","carry u (s + 1) = 0 →"],
 ["guard_v","carry v (s + 1) = 1 →"],["guard_nextv","v (s + 1) = 14 →"],
 ["actual_kappa","carry r (s + 1) = 1 → EighteenHighAProfileAt L a s"]
]);
same("ports.R.conjuncts",Rports.body.split("∧").length,13);same("ports.A.conjuncts",Aports.body.split("∧").length,13);
snippets("Rports",Rports.body,[
 ["k_bound","carry r (s + 1) ≤ 1"],["rpp","r (s - 2) = 8 + 10 * carry r (s + 1)"],
 ["rp","r (s - 1) + carry r (s + 1) = 8"],["rs","r s = 4 + 10 * carry r (s + 1)"],
 ["rn","r (s + 1) = 8"],["outer","carry r (W - s) = carry r (s + 1)"],
 ["complement","carry r (W - (s + 2)) + carry r (s + 1) = 1"]
]);
snippets("Aports",Aports.body,[
 ["left","a (s - 3) = 8 ∧ a (s - 2) = 9 ∧ a (s - 1) = 17"],
 ["current","a s = 6 + 9 * carry a (s + 1)"],
 ["following","a (s + 1) = 2 + 9 * carry a (s + 2)"],
 ["outer_current","carry a (L - s) = carry a (s + 1)"],
 ["outer_following","carry a (L - (s + 1)) = carry a (s + 2)"]
]);
snippets("B.exception",used.get("NongrowingBInverse").body,[
 ["target9","y = 9 ∧ x = 9"],["opposite","l + h = 1"],["lo_l","lo = l"],["bi_h","bi = h"],
 ["parity","bi = (y + l) % 2"],["regular","lo = h ∧ x + l = (y + l) / 2 + 10 * h"]
]);
same("supply.original17.binders",S.original17.binders,main.binders);same("supply.original17.args",S.original17.args,main.args);same("supply.parent",S.original17.parent,prior);
for(const d of S.predicates)same("supply.predicate."+d.name,d.declaration,A.declarations.find(x=>x.name===d.name).declaration);
const foundation=sourceByPin.get(A.primitive_carry.source.git_blob);
same("carry.declared_owner",A.primitive_carry.declared_namespace,"DecimalDigits");
same("carry.exact_span",foundation.slice(A.primitive_carry.offset_utf16,A.primitive_carry.end_utf16),A.primitive_carry.body);
same("carry.span_identity",H.ident(A.primitive_carry.body),A.primitive_carry.identity);check("carry.no_wrong_owner",!/\bFoldedDecimal\.carry\b/.test(I.FULL));
const author=JSON.parse(I.AUTHOR_COMPLETE),receipt=JSON.parse(I.AUTHOR_RECEIPT);
same("author.member_count",author.members.length,17);
for(const r of author.members){const id=H.ident(r.body);for(const k of ["bytes","sha256","git_blob"])same("author.member."+r.role+"."+k,id[k],r.identity[k]);}
same("author.receipt_complete",receipt.complete,H.ident(I.AUTHOR_COMPLETE));same("author.receipt_member_count",receipt.member_count,17);same("author.receipt_input_count",receipt.input_count,58);
const report=JSON.parse(I.AUTHOR_REPORT),repro=JSON.parse(I.INDEPENDENT_AUTHOR_REPRODUCTION);
same("author.report_total",report.total,3577);same("author.report_passed",report.passed,3577);same("author.report_failed",report.failed,[]);
same("reproduction.report_identity",repro.report,H.ident(I.AUTHOR_REPORT));same("reproduction.byte_exact",repro.byte_exact,true);same("reproduction.identical",repro.report,repro.reproduced);
same("reproduction.checker_identity",repro.checker,H.ident(I.AUTHOR_CHECKER));same("reproduction.input_manifest",repro.manifest,H.ident(I.AUTHOR_INPUT_MANIFEST));
for(const role of ["B_COMPLETE","B_PEER_COMPLETE","EC2_PEER_COMPLETE"]){
 const c=JSON.parse(I[role]);for(const r of c.records){const id=H.ident(r.body);for(const k of ["bytes","sha256","git_blob"])
 same("carrier."+role+"."+(r.role||r.path)+"."+k,id[k],r.identity[k]);}
}
const bcomp=JSON.parse(I.B_COMPLETE);
same("B.source.embedded",bcomp.records.find(x=>x.identity.git_blob===A.direct_imports[1].source.git_blob)?.body,sourceByPin.get(A.direct_imports[1].source.git_blob));
same("B.full.embedded",bcomp.records.find(x=>x.role==="FULL").body,I.B_FULL);same("B.api.embedded",bcomp.records.find(x=>x.role==="API").body,I.B_API);
const hist=JSON.parse(I.PEER_HISTORY);
same("history.original_total",hist.initial_comparisons.total,1899);same("history.original_passed",hist.initial_comparisons.passed,1897);same("history.original_failed_count",hist.initial_comparisons.failed.length,2);
same("history.no_candidate_edit",hist.comment_boundary.sourceChanged,false);same("history.exact_comment_suffix",hist.comment_boundary.exact_excluded_suffix,suffix);same("history.preliminary_literal",hist.preliminary.body,I.PRELIMINARY);
for(const role of ["API","SUPPLY","DEPENDENCIES","AUTHOR_DECISION"]){const o=JSON.parse(I[role]);for(const[k,v]of Object.entries(o.execution))same("execution."+role+"."+k,v,0);}
const symbol=JSON.parse(I.SYMBOLIC);
same("remaining.modes",symbol.r_modes.map(x=>x.status),["UNEXCLUDED","CONDITIONAL_A_PROFILE_NOT_EXCLUDED"]);same("remaining.no_free_bits",symbol.scope.new_caller_bits,false);same("remaining.no_enumeration",symbol.scope.enumeration,0);

const corr=JSON.parse(I.SCOPE_CORRECTION),decision=JSON.parse(I.AUTHOR_DECISION);
same("scope_correction.original_sentence",decision.remaining[3],corr.scope_edit.before);
same("scope_correction.inverse_replace",corr.scope_edit.inverse.replace,corr.scope_edit.after);
same("scope_correction.inverse_with",corr.scope_edit.inverse.with,corr.scope_edit.before);
same("scope_correction.original_decision",corr.preserved.decision,H.ident(I.AUTHOR_DECISION));
same("scope_correction.original_complete",corr.preserved.complete,H.ident(I.AUTHOR_COMPLETE));
same("scope_correction.original_receipt",corr.preserved.receipt,H.ident(I.AUTHOR_RECEIPT));
same("scope_correction.raw17_header",corr.literal_evidence.raw17_complete_header,main.header);
for(const [field,role]of [["unchanged_source","SOURCE"],["unchanged_public","PUBLIC"],["unchanged_full","FULL"],["unchanged_api","API"]])
 same("scope_correction."+field,corr.literal_evidence[field],H.ident(I[role]));
check("scope_correction.withdraws_unsupported_raw_return",corr.scope_edit.after.includes("This raw17 endpoint does not itself provide FirstGReturn/PostReturn"));
const first=E.apiDecl(sourceByPin.get("32e190756b755826b57422246af4c528bd66edca"),"EightFirstExitData","32e190756b755826b57422246af4c528bd66edca");
check("scope.first_exit_has_supplied_low",first.body.includes("GrowingCoupledLowExit"));
check("scope.first_exit_has_before",first.body.includes("GrowingCoupledNineAt"));
check("scope.first_exit_no_return_record",!/\b(?:FirstGReturn|PostReturn)\b/.test(first.body));
same("scope.retained_low_count_data",own.get("SeventeenHighEighteenZeroIncomingData").body,JSON.parse(I.CONTRACTS).own_public.find(x=>x.name==="SeventeenHighEighteenZeroIncomingData").body);
for(const [k,v]of Object.entries(corr.execution))same("scope_correction.execution."+k,v,0);

const ep=JSON.parse(I.EC2_PEER_COMPLETE),ed=JSON.parse(I.EC2_PEER_DECISION),er=JSON.parse(I.EC2_PEER_RECEIPT);
same("dependency.ec2.complete_source",ep.selected_source,A.direct_imports[0].source);
same("dependency.ec2.decision_source",ed.source,A.direct_imports[0].source);
same("dependency.ec2.decision_binding",ep.decision,H.ident(I.EC2_PEER_DECISION));
same("dependency.ec2.receipt_binding",er.complete,H.ident(I.EC2_PEER_COMPLETE));
const bp=JSON.parse(I.B_PEER_COMPLETE),bd=JSON.parse(I.B_PEER_DECISION),br=JSON.parse(I.B_PEER_RECEIPT),bj=JSON.parse(I.B_PEER_JOIN);
same("dependency.B.source",bp.selected.source,A.direct_imports[1].source);same("dependency.B.full",bp.selected.full,H.ident(I.B_FULL));same("dependency.B.api",bp.selected.api,H.ident(I.B_API));
same("dependency.B.decision_binding",bp.decision,H.ident(I.B_PEER_DECISION));same("dependency.B.decision_selected",bd.selected,bp.selected);
same("dependency.B.receipt_binding",br.complete,H.ident(I.B_PEER_COMPLETE));same("dependency.B.receipt_selected",br.selected,bp.selected);
same("dependency.B.join_source",bj.parent_source,A.direct_imports[1].source);
same("dependency.B.join_decision",bj.later_parent_peer.decision,H.ident(I.B_PEER_DECISION));same("dependency.B.join_complete",bj.later_parent_peer.complete,H.ident(I.B_PEER_COMPLETE));same("dependency.B.join_receipt",bj.later_parent_peer.receipt,H.ident(I.B_PEER_RECEIPT));
check("dependency.B.pending_history_preserved",bj.historical_qualification.includes("NOT_YET_BOUND_AT_CONSTRUCTION"));
const completed=JSON.parse(I.SCOPE_EVIDENCE);
same("scope_evidence.prior_addendum",completed.preserved_wording_addendum,H.ident(I.SCOPE_CORRECTION));same("scope_evidence.wording_unchanged",completed.wording_unchanged,corr.scope_edit);
same("scope_evidence.defining_owner",completed.literal_evidence.defining_source,H.ident(sourceByPin.get(first.owner)));
for(const key of ["header","binders","type","args","arity","body","declaration","owner","offset"])
 same("scope_evidence.FirstExit."+key,completed.literal_evidence.first_exit_declaration[key],first[key]);
same("scope_evidence.raw17_header",completed.literal_evidence.raw17_complete_header,main.header);
for(const [field,role]of [["source","SOURCE"],["public","PUBLIC"],["full","FULL"],["api","API"]])same("scope_evidence.selected."+field,completed.selected[field],H.ident(I[role]));
check("scope_evidence.omission_preserved",completed.observation.kind==="OMITTED_EVIDENCE_FIELD"&&completed.observation.result.includes("JSON omitted"));

const failed=checks.filter(x=>!x.pass);
return {schema:"P196.R440.INDEPENDENT_SOURCE_API_REPORT.v1",status:failed.length?"CHECK_FINDING":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED_AFTER_METADATA_SCOPE_CORRECTION",
 selected:A.selected,total:checks.length,passed:checks.length-failed.length,failed,checks,inputs:M.inputs.length,own_declarations:21,used_contracts:120,
 public_inventory:[5,48,4],full_inventory:[504,5216,291],body_count_qualification:{terminal_rfl:285,recursive:5,constructor:1,complete:291},
 author_reproduction:{total:3577,passed:3577,byte_exact:repro.byte_exact,report:repro.report},
 candidate_findings:{source_math:0,decision_scope:1,decision_scope_status:"CLOSED_BY_ADDITIVE_7498",source_audit_unchanged:true},
 execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};