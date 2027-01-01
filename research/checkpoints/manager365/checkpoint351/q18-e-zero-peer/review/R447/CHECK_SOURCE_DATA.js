return function(I,M){
"use strict";
const H=Function(I.HASH)(),Z=JSON.parse(I.HELPERS),E=Function(Z.E+";return {apiDecl,binderArgs};")(),R=Function(Z.R+";return {maskLeanPreservingLength};")(),P=Function(I.PARSER)();
const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),C=JSON.parse(I.SYMBOLIC),AC=JSON.parse(I.AUTHOR_COMPLETE),AR=JSON.parse(I.AUTHOR_RECEIPT),AP=JSON.parse(I.AUTHOR_REPORT),AH=JSON.parse(I.AUTHOR_HISTORY),FIX=JSON.parse(I.AUTHOR_CHECKER_CORRECTION),PD=JSON.parse(I.R446_PEER_DECISION),PC=JSON.parse(I.R446_PEER_COMPLETE),PR=JSON.parse(I.R446_PEER_RECEIPT);
const checks=[],same=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({id,pass,...(pass?{}:{actual:a,expected:b})});},ok=(id,pass)=>checks.push({id,pass:!!pass});
const clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd(),norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim();
function outer(s){s=norm(s);while(s.startsWith("(")&&s.endsWith(")")){let depth=0,whole=true;for(let n=0;n<s.length;n++){if(s[n]==="(")depth++;if(s[n]===")")depth--;if(depth===0&&n<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
const sourceByPin=new Map();
for(const row of M.inputs){const body=I[row.role];ok("input.present."+row.role,typeof body==="string");if(typeof body!=="string")continue;const id=H.ident(body);for(const k of ["bytes","sha256","git_blob"])same("input."+row.role+"."+k,id[k],row.identity[k]);sourceByPin.set(id.git_blob,body);}
const decls=[...A.declarations,...A.used_contracts];
same("contract.total",decls.length,156);same("contract.own",A.declarations.length,8);same("contract.used",A.used_contracts.length,148);
for(const d of decls){const body=sourceByPin.get(d.owner);ok("contract.owner."+d.qualified,typeof body==="string");if(typeof body!=="string")continue;const got=E.apiDecl(body,d.name,d.owner);got.body=clean(got.body);got.declaration=clean(got.declaration);for(const k of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset"])same("contract."+d.qualified+"."+k,got[k],d[k]);}
const publicDecls=A.declarations.filter(d=>!d.header.startsWith("private ")),pub=P.blocks(I.PUBLIC),full=P.blocks(I.FULL),prior=P.blocks(I.PARENT_FULL),byQuery=new Map(full.map(b=>[b.query,b]));
function count(bs){return {assertions:bs.length,arguments:bs.reduce((n,b)=>n+b.args.length,0),complete_bodies:bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length,terminal_rfl:bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl)$/.test(b.proof)).length};}
same("public.inventory",count(pub),{assertions:2,arguments:33,complete_bodies:1,terminal_rfl:1});same("full.inventory",count(full),{assertions:528,arguments:5529,complete_bodies:308,terminal_rfl:302});same("parent.inventory",count(prior),{assertions:526,arguments:5496,complete_bodies:307,terminal_rfl:301});same("full.query_unique",byQuery.size,528);
same("full.exact_query_lines",[...I.FULL.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),full.map(x=>x.query));same("public.exact_query_lines",[...I.PUBLIC.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),pub.map(x=>x.query));
for(let n=0;n<prior.length;n++)same("parent.literal_block."+n,full[n].block,prior[n].block);
function audit(d,b,tag){ok(tag+".present",!!b);if(!b)return;same(tag+".binders",norm(b.binders),norm(d.binders));same(tag+".args",b.args,d.args);
 if(d.kind==="theorem"){same(tag+".type",norm(b.type),norm(d.type));same(tag+".application",norm(b.proof),norm((d.qualified==="Direct196Nongrowth.TwoEntryUniformNineBandCore.nine_band_step"?"exact @":"exact ")+d.qualified+" "+d.args.join(" ")));}
 else{const op=d.type==="Prop"?"↔":"=",at=b.type.indexOf(op);ok(tag+".operator",at>=0);same(tag+".left",norm(b.type.slice(0,at)),norm(d.qualified+" "+d.args.join(" ")));same(tag+".body",outer(b.type.slice(at+op.length)),outer(d.body));same(tag+".proof",norm(b.proof),d.type==="Prop"?"exact Iff.rfl":"exact rfl");}
 ok(tag+".namespace",b.opens.includes(d.namespace));
}
for(const d of A.used_contracts)audit(d,byQuery.get(d.qualified),"used_audit."+d.qualified);
for(let n=0;n<publicDecls.length;n++){const d=publicDecls[n];audit(d,pub[n],"own_public."+d.name);audit(d,byQuery.get(d.qualified),"own_full."+d.name);same("own.tail."+d.name,full[prior.length+n].block,pub[n].block);}
const primitive=A.primitive_carry,foundation=sourceByPin.get(primitive.source.git_blob),carry=byQuery.get("DecimalDigits.carry");
same("primitive.identity",H.ident(foundation),primitive.source);same("primitive.literal_span",foundation.slice(primitive.offset_utf16,primitive.end_utf16),primitive.body);same("primitive.span_identity",H.ident(primitive.body),primitive.identity);same("primitive.audit",norm(carry.type),"DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");same("primitive.proof",norm(carry.proof),"funext n cases n <;> rfl");
const names=[...I.SOURCE.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_][A-Za-z0-9_']*)/gm)].map(m=>m[1]);same("source.declaration_inventory",names,A.declarations.map(d=>d.name));
same("source.import",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion"]);ok("source.direct_owner",I.PARENT_SOURCE.includes("namespace Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion"));same("source.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),["autoImplicit false","Elab.async false"]);ok("source.no_added_axiom",!/\b(?:sorry|admit|native_decide|by_contra)\b|\bNat\.find\b|^axiom\b/m.test(R.maskLeanPreservingLength(I.SOURCE)));ok("source.no_enumeration",!/\b(?:decide|interval_cases|fin_cases)\b/.test(R.maskLeanPreservingLength(I.SOURCE)));same("source.unchanged",H.ident(I.SOURCE),A.selected.source);
const selected=Object.fromEntries(A.declarations.map(d=>[d.name,d])),main=selected.seventeen_high_eighteen_outer_carry_zero,ownDef=selected.SeventeenHighEighteenOuterCarryZeroData,proof=selected.actual_entry_outer_one_one_exclusion,parent=A.original17_parent;
same("parent.direct_identity",H.ident(I.PARENT_SOURCE),A.direct_imports[0].source);same("parent.original17.binders",main.binders,parent.binders);same("parent.original17.args",main.args,parent.args);same("parent.original17.arity",main.arity,17);ok("parent.whole_result_first",main.type.trim().startsWith("("+parent.type.trim()+") ∧"));same("parent.call_once",(main.body.match(/\bseventeen_high_eighteen_outer_entry_exclusion\b/g)||[]).length,1);
for(const d of A.copied_private){same("copy."+d.name+".owner",H.ident(sourceByPin.get(d.owner.git_blob)),d.owner);same("copy."+d.name+".decl",clean(E.apiDecl(sourceByPin.get(d.owner.git_blob),d.name,d.owner.git_blob).declaration),d.declaration);same("copy."+d.name+".selected",selected[d.name].declaration,d.declaration);}
same("copy.count",A.copied_private.length,5);same("inverse.empty",V.source.preimage,H.ident(""));same("inverse.selected",V.source.postimage,H.ident(I.SOURCE));same("inverse.forward",V.source.forward,{offset_utf16:0,delete:"",text:I.SOURCE});same("inverse.reverse",V.source.reverse,{offset_utf16:0,text:I.SOURCE,replace_with:""});
const bc=V.shared_BC_block,donor=clean(E.apiDecl(I.PARENT_SOURCE,bc.owner_declaration,bc.owner.git_blob).declaration);
same("BC.owner",H.ident(I.PARENT_SOURCE),bc.owner);same("BC.donor_literal",donor.slice(donor.indexOf(bc.start_marker),donor.indexOf(bc.old_end_marker)),bc.body);same("BC.selected_literal",proof.declaration.slice(proof.declaration.indexOf(bc.start_marker),proof.declaration.indexOf(bc.new_end_marker)),bc.body);same("BC.identity",H.ident(bc.body),bc.identity);
same("audit.inverse.forward",V.audit.prefix+I.PARENT_FULL+V.audit.suffix,I.FULL);same("audit.inverse.reverse",I.FULL.slice(V.audit.prefix.length,I.FULL.length-V.audit.suffix.length),I.PARENT_FULL);
const gen=Function(I.GENERATOR)()({SOURCE:I.SOURCE,HELPERS:I.HELPERS,PARSER:I.PARSER,PARENT_FULL:I.PARENT_FULL});same("audit.generator.public",gen.PUBLIC,I.PUBLIC);same("audit.generator.full",gen.FULL,I.FULL);same("audit.generator.merges",gen.merges,[]);

function has(id,body,s){ok(id,norm(body).includes(norm(s)));}
const terminal=["q (s + 1) = 9","carry u (s + 1) = 0","carry v (s + 1) = 1","v (s + 1) = 14","carry r (s + 1) = 1"],outerGuards=["carry b s = 1","carry a (s + 1) = 1","carry b (s + 1) = 1","carry a (s + 2) = 0","carry c (s - 1) = 0"];
same("scope.terminal_guards",S.terminal_guards,terminal);same("scope.outer_first_five",S.outer_guards,outerGuards);same("scope.parameter",S.actual_parameter.term,"carry b (s - 3)");same("scope.parameter_not_coefficient",S.actual_parameter.not_a_coefficient,true);same("scope.coefficient",S.actual_parameter.coefficient_relation,"b (s - 3) + t = 4");same("scope.actual_terms",C.actual_terms.t,"carry b (s - 3)");
has("scope.complete_same_walk",ownDef.body,"HighDirectFlatWalk W P q h p g u v i (3 + k) count →");has("scope.same_count",ownDef.body,"count = 1 ∧");has("scope.same_exit",ownDef.body,"3 + k = i + 2 * count + 1 ∧");has("scope.full_entry",ownDef.body,"HighEighteenEntryPrecursorAt L W P a r u v q h p g");has("scope.Eordinary0",ownDef.body,"carry e (i + 2 * count) = 0 ∧");has("scope.Eprofile",ownDef.body,"e (i + 2 * count) = 4 + 10 * carry e (L - (i + 2 * count))");has("scope.Eout",ownDef.body,"carry e (i + 2 * count + 1) = carry e (L - (i + 2 * count))");has("scope.Einner",ownDef.body,"carry e (L - (i + 2 * count + 1)) = 0");
ok("scope.no_extra_E_guard",!norm(ownDef.body).includes("carry e (i + 2 * count) = 1 →"));
const steps=[
["same_entry","obtain ⟨one, sameEntry, forbidden⟩ := precursorSupply regularNine uOutZero vOutOne nextVFourteen kappa"],
["intrinsic8","have eight : 8 ≤ i + 2 * count := by omega"],
["same_outer","have outer := incoming.2.1"],
["same_joint","have joint := incoming.2.2 regularNine uOutZero vOutOne nextVFourteen kappa"],
["room","have room := lateWindow.2.1"],
["real_E_bits","have bits := carry_bounded e L ae.2.2.1"],
["Ezero_or_one","by_cases zero : carry e (i + 2 * count) = 0"],
["Eback_zero_or_one","by_cases backZero : carry e (L - (i + 2 * count)) = 0"],
["R446_antecedents","forbidden bHigh aFirst bFirst aLast cLow ordinaryOne backZero"],
["new_antecedents","(i + 2 * count) eight sameEntry outer joint bHigh aFirst bFirst aLast cLow ordinaryOne backOne"],
["sameC8","have cEight : c (i + 2 * count) = 8 := by omega"],
["actualE_final","actual_ng_cell L e (i + 2 * count) ae endE (by omega)"],
["final_tuple","exact ⟨ordinaryZero, value, outgoing, inner⟩"]];
for(const [id,s]of steps)has("main."+id,main.body,s);
same("main.new_private_once",(main.body.match(/\bactual_entry_outer_one_one_exclusion\b/g)||[]).length,1);ok("main.room_before_bound",main.body.indexOf("have room")<main.body.indexOf("have ordinaryBound"));ok("main.no_replacement_count",!/\b(?:Classical\.choose|Nat\.find|high_ten_to_existing_exit)\b/.test(main.body));
const physical=[
["same_EF","rcases outer with ⟨width, ae, endE, mapE, _e0, _e1, _e2, _e3, af, endF, mapF, _f0, _f1, _f2, _f3⟩"],
["both_B_nine_modes","rcases bNineModes with sameMode | nineMode"],
["actual_entry_B","b (s - 4) = 10 * carry b (s - 3)"],
["actual_parameter_bound","earlierBOutBound"],
["B_previous","b (s - 3) + carry b (s - 3) = 4"],
["B_middle","b (s - 2) = 4 + 5 * carry b (s - 3)"],
["C_middle","c (s - 2) = 2 + 2 * carry b (s - 3)"],
["C_prior","c (s - 3) = 2 + 9 * carry b (s - 3)"],
["C9","c (s - 1) = 9"],
["E14","e (s - 1) = 14"],
["Et","e (s - 2) = carry b (s - 3)"],
["E11_15","e (s - 3) = 11 + 4 * carry b (s - 3)"],
["F_left","actual_growing_cell J f (s - 3) af endF"],
["F_middle","actual_growing_cell J f (s - 2) af endF"],
["F_right","actual_growing_cell J f (s - 1) af endF"],
["ordinary_upper","f (s - 2) + carry f (s - 2) ≤ 10 * carry f (s - 1) + carry b (s - 3)"],
["reflected_lower","5 + 10 * carry f (J - (s - 2)) ≤ f (s - 2) + carry f (J - (s - 1))"],
["crossing","f (s - 2) = 9 ∧ carry f (s - 2) = 1 ∧ carry f (s - 1) = 1 ∧ carry f (J - (s - 2)) = 0 ∧ carry f (J - (s - 1)) = 0"],
["priorF","f (s - 3) = 10 + carry b (s - 3)"],
["prior_reflected","folded_carry_transition f J (s - 4) (by omega) af.2.2.2.1"],
["true_index","J - 1 - (s - 4) = J - (s - 3)"],
["final_recurrence","have actualEarlierBack := earlierF.2"]];
for(const [id,s]of physical)has("physical."+id,proof.body,s);
same("physical.ng_calls",(proof.body.match(/\bactual_ng_cell\b/g)||[]).length,6);same("physical.G_calls",(proof.body.match(/\bactual_growing_cell\b/g)||[]).length,3);same("physical.reflected_calls",(proof.body.match(/\bfolded_carry_transition\b/g)||[]).length,1);ok("physical.room_before_cells",proof.body.indexOf("have fullRoom")<proof.body.indexOf("have earlierB"));ok("physical.true_recurrence_before_final_omega",proof.body.lastIndexOf("have actualEarlierBack")<proof.body.lastIndexOf("omega"));
same("history.t_correction",JSON.parse(I.HANDOFF_CORRECTION).corrected_parameter.t,"carry b (s - 3)");same("history.source_always_correct",AH.handoff_parameter.source_was_already_correct,true);same("history.syntax_zero_checks",FIX.comparisons_executed,0);same("history.no_source_audit_edit",FIX.source_or_audit_changed,false);
let forward=FIX.original_checker_body,back=FIX.selected_checker_body;for(const span of FIX.spans){same("checker_inverse.unique_before."+span.before.slice(0,16),forward.split(span.before).length-1,1);forward=forward.replace(span.before,span.after);}for(const span of [...FIX.spans].reverse()){same("checker_inverse.unique_after."+span.after.slice(0,16),back.split(span.after).length-1,1);back=back.replace(span.after,span.before);}same("checker_inverse.forward",forward,I.AUTHOR_CHECKER);same("checker_inverse.reverse",back,FIX.original_checker_body);same("checker_inverse.old_id",H.ident(back),FIX.old_checker);same("checker_inverse.selected_id",H.ident(forward),FIX.selected_checker);
same("author.report.total",AP.total,3421);same("author.report.passed",AP.passed,3421);same("author.report.failed",AP.failed,[]);same("author.receipt.complete",AR.complete,H.ident(I.AUTHOR_COMPLETE));same("author.members",AC.members.length,18);for(const member of AC.members){for(const k of ["bytes","sha256","git_blob"])same("author.member."+member.role+"."+k,H.ident(member.body)[k],member.identity[k]);}
same("R446.later.decision",PD.status,"PASS_INDEPENDENT_SOURCE_API_SCOPE_ONLY_UNCOMPILED");same("R446.later.source",PD.source,H.ident(I.PARENT_SOURCE));same("R446.later.receipt",PR.complete,H.ident(I.R446_PEER_COMPLETE));same("R446.later.members",PC.members.length,10);for(const member of PC.members){for(const k of ["bytes","sha256","git_blob"])same("R446.member."+member.path+"."+k,H.ident(member.body)[k],member.identity[k]);}
same("R446.history_pending_preserved",A.direct_imports[0].peer_status,"INDEPENDENT_REVIEW_NOT_RECEIVED_AT_CONSTRUCTION");has("scope.no_raw17_return",S.raw17_scope,"FirstGReturn/PostReturn are not supplied");
for(const field of ["lean","native","host","provider","ref","enumeration"]){same("execution.api."+field,A.execution[field],0);same("execution.supply."+field,S.execution[field],0);}
const failed=checks.filter(c=>!c.pass);
return {schema:"P196.Agent295.R447.INDEPENDENT_SOURCE_DATA_REPORT.v1",status:failed.length?"INDEPENDENT_SOURCE_DATA_FINDINGS":"PASS_INDEPENDENT_SOURCE_DATA_ONLY_UNCOMPILED",source:H.ident(I.SOURCE),public_inventory:count(pub),full_inventory:count(full),contracts:156,total:checks.length,passed:checks.length-failed.length,failed,checks,execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};