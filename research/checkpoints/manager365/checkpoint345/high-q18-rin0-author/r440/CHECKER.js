return function(I,M){
"use strict";
const Z=JSON.parse(I.HELPERS),H=Function(Z.H)(),E=Function(Z.E+";return {apiDecl,binderArgs};")(),R=Function(Z.R+";return {maskLeanPreservingLength,topBoundary};")(),P=Function(I.PARSER)();
const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),G=JSON.parse(I.ARGUMENT),C=JSON.parse(I.SYMBOLIC),checks=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd(),norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim();
function check(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
function same(id,a,b){check(id,eq(a,b),eq(a,b)?undefined:{actual:a,expected:b});}
for(const row of M.inputs){const x=H.ident(I[row.role]);for(const key of ["bytes","sha256","git_blob"])same("input."+row.role+"."+key,x[key],row.identity[key]);}
const sourceBySHA=new Map(M.inputs.map(row=>[row.identity.git_blob,I[row.role]]));
const names=[...I.SOURCE.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_][A-Za-z0-9_']*)/gm)].map(m=>m[1]);
same("own.names",names,A.declarations.map(d=>d.name));
for(const d of [...A.declarations,...A.used_contracts]){
 const owner=sourceBySHA.get(d.owner);check("owner.exists."+d.qualified,typeof owner==="string");if(typeof owner!=="string")continue;
 const x=E.apiDecl(owner,d.name,d.owner);x.body=clean(x.body);x.declaration=clean(x.declaration);
 for(const key of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])same("declaration."+d.qualified+"."+key,x[key],d[key]);
}


const own=n=>A.declarations.find(d=>d.name===n),used=n=>A.used_contracts.find(d=>d.name===n);
const main=own("seventeen_high_eighteen_zero_incoming"),parent=A.original17_parent;
const publicDecls=A.declarations.filter(d=>!d.header.startsWith("private "));
const pub=P.blocks(I.PUBLIC),full=P.blocks(I.FULL),prior=P.blocks(I.PARENT_FULL),bfull=P.blocks(I.B_FULL);
const inv=bs=>[bs.length,bs.reduce((n,b)=>n+b.args.length,0),bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length];
same("inventory.public",inv(pub),[5,48,4]);same("inventory.full",inv(full),[504,5216,291]);
same("inventory.parent",inv(prior),[492,5087,282]);same("inventory.B",inv(bfull),[334,2886,190]);
same("inventory.public.metadata",A.counts.public,inv(pub));same("inventory.full.metadata",A.counts.full,inv(full));
same("inventory.parent.metadata",A.counts.parent,inv(prior));same("inventory.B.metadata",A.counts.b_full,inv(bfull));
same("api.used.count",A.used_contracts.length,120);same("api.own.count",A.declarations.length,21);
same("full.query.uniqueness",new Set(full.map(b=>b.query)).size,504);
for(let i=0;i<prior.length;i++){same("parent.query."+i,full[i].query,prior[i].query);same("parent.block."+i,full[i].block,prior[i].block);}
const priorMap=new Map(prior.map(b=>[b.query,b])),fullMap=new Map(full.map(b=>[b.query,b]));
const common=[],added=[];
for(const b of bfull){if(priorMap.has(b.query)){common.push(b.query);same("B.shared."+b.query,priorMap.get(b.query).block,b.block);}else{added.push(b);same("B.added."+b.query,fullMap.get(b.query)?.block,b.block);}}
same("B.shared.count",common.length,327);same("B.added.count",added.length,7);
same("B.shared.order",V.audit.merges[0].common,common);
same("B.added.order",V.audit.merges[0].added,added.map(b=>({query:b.query,block:b.block})));
for(let i=0;i<added.length;i++)same("B.added.position."+i,full[prior.length+i].block,added[i].block);
for(let i=0;i<pub.length;i++){const d=publicDecls[i],b=pub[i],tail=full[prior.length+added.length+i];
 same("public.query."+d.name,b.query,d.qualified);same("public.binders."+d.name,norm(b.binders),norm(d.binders));
 same("public.args."+d.name,b.args,d.args);same("full.own."+d.name,tail.block,b.block);
 if(d.kind==="theorem"){same("public.type."+d.name,norm(b.type),norm(d.type));same("public.application."+d.name,clean(b.proof),"exact "+d.qualified+" "+d.args.join(" "));}
 else{same("public.body."+d.name,norm(b.type),norm(d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")"));same("public.rfl."+d.name,clean(b.proof),"exact Iff.rfl");}
 check("public.namespace."+d.name,I.PUBLIC.includes("open "+d.namespace+"\n"));check("full.namespace."+d.name,I.FULL.includes("open "+d.namespace+"\n"));
}
const generated=Function(I.GENERATOR)()({SOURCE:I.SOURCE,HELPERS:I.HELPERS,PARSER:I.PARSER,PARENT_FULL:I.PARENT_FULL,B_FULL:I.B_FULL});
same("generator.public",generated.PUBLIC,I.PUBLIC);same("generator.full",generated.FULL,I.FULL);
same("generator.merges",generated.merges,V.audit.merges);
same("inverse.source.forward",V.source.forward.text,I.SOURCE);same("inverse.source.reverse",V.source.reverse.text,I.SOURCE);
same("inverse.source.empty",V.source.preimage,H.ident(""));same("inverse.source.selected",V.source.postimage,H.ident(I.SOURCE));
same("inverse.audit.forward",V.audit.prefix+I.PARENT_FULL+V.audit.suffix,I.FULL);
same("inverse.audit.reverse",I.FULL.slice(V.audit.prefix.length,I.FULL.length-V.audit.suffix.length),I.PARENT_FULL);
same("inverse.audit.generator",V.audit.generator,H.ident(I.GENERATOR));
same("inverse.audit.public",V.audit.public,H.ident(I.PUBLIC));same("inverse.audit.full",V.audit.full,H.ident(I.FULL));
same("inverse.audit.prefix",V.audit.prefix,generated.inverse.prefix);same("inverse.audit.suffix",V.audit.suffix,generated.inverse.suffix);
const pv=V.private_partial;
same("inverse.partial.preimage",pv.preimage,H.ident(I.PARTIAL));same("inverse.partial.postimage",pv.postimage,H.ident(I.SOURCE));
same("inverse.partial.reconstruct_before",pv.header.before+pv.common_declarations+pv.end,I.PARTIAL);
same("inverse.partial.reconstruct_after",pv.header.after+pv.common_declarations+pv.append_before_end+pv.end,I.SOURCE);
same("inverse.partial.original_declarations",[...I.PARTIAL.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_][A-Za-z0-9_']*)/gm)].map(m=>m[1]),names.slice(0,5));
same("copies.count",A.copied_private.length,11);same("copies.inverse",V.copied_private,A.copied_private);
for(const c of A.copied_private){const owner=sourceBySHA.get(c.owner.git_blob),d=E.apiDecl(owner,c.name,c.owner.git_blob);
 same("copy.owner_identity."+c.name,H.ident(owner),c.owner);
 same("copy.source_declaration."+c.name,clean(d.declaration),c.declaration);
 same("copy.selected_declaration."+c.name,own(c.name).declaration,c.declaration);
 same("copy.declaration_identity."+c.name,H.ident(c.declaration),c.identity);
 same("copy.selected_offset."+c.name,I.SOURCE.slice(c.selected_offset_utf16,c.selected_offset_utf16+c.declaration.length),c.declaration);
}
same("original17.binders",main.binders,parent.binders);same("original17.args",main.args,parent.args);same("original17.arity",main.arity,17);
check("original17.parent_first",main.type.trim().startsWith("("+parent.type.trim()+") ∧"));
same("original17.parent.complete",parent,used("seventeen_high_eighteen_zero_inlet"));
same("original17.parent.source",parent.owner,"ec2dcf342deb2dd8449f34ce168c3943efacd166");
same("original17.parent.calls",(main.body.match(/seventeen_high_eighteen_zero_inlet\b/g)||[]).length,1);
same("source.imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),A.direct_imports.map(d=>d.module));
same("source.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
check("source.no_unproved_primitives",!/\b(sorry|admit|native_decide|by_contra)\b|\bNat\.find\b|^axiom\b/m.test(R.maskLeanPreservingLength(I.SOURCE)));
check("source.no_port_enumeration",!/\b(decide|interval_cases|fin_cases)\b/.test(R.maskLeanPreservingLength(I.SOURCE)));
const primitive=A.primitive_carry,primitiveOwner=sourceBySHA.get(primitive.source.git_blob);
same("primitive.carry.owner",H.ident(primitiveOwner),primitive.source);
same("primitive.carry.span",primitiveOwner.slice(primitive.offset_utf16,primitive.end_utf16),primitive.body);
same("primitive.carry.identity",H.ident(primitive.body),primitive.identity);


const at=own("HighEighteenZeroIncomingAt"),data=own("SeventeenHighEighteenZeroIncomingData"),actual=own("actual_zero_incoming"),uv=own("high_regular_three_u"),joint=own("zero_inlet_joint_r_cells"),earlier=own("preceding_high_r_cell"),profile=own("growing_eighteen_seven_fourteen_eight_profile");
function contains(label,body,rows){for(const[id,s]of rows)check(label+"."+id,body.includes(s));}
contains("wrapper",main.body,[
 ["parent_first","refine ⟨retained, ?_⟩"],["same_system","have system := old.1.1.1"],
 ["same_B","have incoming : EightAcceptedIncoming L a b := old.1.1.2.2.1"],
 ["same_k","retained.2 k hk exited before i data"],
 ["same_count","supplied.2 count positive bounded walk eighteen"],
 ["selected_step","have step := walk (count - 1) (by omega)"],
 ["step_index","i + 2 * (count - 1) = i + 2 * count - 2"],
 ["exit_rewrite","rw [stepIndex, sameExit] at step"],
 ["derived_eight","have eight : 8 ≤ i + 2 * count := by omega"],
 ["same_output","exact ⟨sameExit, actual_zero_incoming"]
]);
check("wrapper.eight_before_actual",main.body.indexOf("have eight")<main.body.indexOf("exact ⟨sameExit, actual_zero_incoming"));
check("wrapper.no_new_transport",!/high_direct_flat_to_existing_exit|seventeen_cluster_attachment|retain_same_actual/.test(main.body));
contains("predicate",data.body,[
 ["whole_high_first","HighDirectFlatExitData W P q h p g u v i (3 + k) ∧"],
 ["original_low","GrowingCoupledLowExit W P q h p g (3 + k)"],
 ["before","(∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n))"],
 ["same_count","HighDirectFlatWalk W P q h p g u v i (3 + k) count"],
 ["eighteen","q (i + 2 * count) = 18 →"],
 ["same_exit","3 + k = i + 2 * count + 1"]
]);
same("at.complete_body",norm(at.body),norm("HighEighteenAncestralZeroInletAt L W P a r u v q h p g s ∧ HighDirectFlatTwoStepData W P q h p g u v (s - 2) (s + 1) ∧ ActualAGrowingWindow L W a r (s - 2) ∧ ActualBInverseWindow L a b (s - 2) ∧ ActualBInverseWindow L a b s ∧ (q (s + 1) = 9 → carry u (s + 1) = 0 → carry v (s + 1) = 1 → v (s + 1) = 14 → EighteenZeroRPortsAt W r s ∧ (carry r (s + 1) = 1 → EighteenHighAProfileAt L a s))"));
contains("actual",actual.body,[
 ["zero_retained","have cut := zero.1"],["previous_A","have previousA := cut.2.1"],
 ["current_A","have currentA := cut.2.2.1"],["current_room","have room := currentA.2.1"],
 ["earlier_A","have earlierA := actual_a_window L W a r (s - 2)"],
 ["earlier_B","have earlierB := actual_b_inverse_window L a b (s - 2) incoming"],
 ["current_B","have currentB := actual_b_inverse_window L a b s incoming (by omega) room"],
 ["all_records_first","refine ⟨zero, step, earlierA, earlierB, currentB, ?_⟩"],
 ["guards","intro regularNine uOutZero vOutOne nextVFourteen"],
 ["zero_consumed","zero.2 regularNine uOutZero vOutOne nextVFourteen"],
 ["selected_high_phase","have high := step.1"],
 ["same_true_UV","rw [precedingNext, previousUIn, previousVIn] at uSum"],
 ["earlierU","have earlierU : u (s - 2) = 16 := by omega"],
 ["R_previous","actual_ng_cell W r (s - 1) ar endR"],
 ["R_current","actual_ng_cell W r s ar endR"],
 ["R_following","actual_ng_cell W r (s + 1) ar endR"],
 ["R_earlier","actual_ng_cell W r (s - 2) ar endR"],
 ["actual_k_bound","have kBound : carry r (s + 1) ≤ 1 := currentR.2.2.2.1"],
 ["same_reflected_current","have outer : carry r (W - s) = carry r (s + 1) := sameCurrent.symm"],
 ["joint_cells","previousR currentR followingR"],
 ["earlier_shared","preceding_high_r_cell (r (s - 2)) (carry r (s - 2))"],
 ["one_only","intro sharedOne"],
 ["all_three_windows","firstWindow secondWindow thirdWindow"]
]);
for(const marker of ["have earlierA","have earlierB","have currentB","have previousR","have currentR","have followingR","have earlierR"])check("room.before."+marker,actual.body.indexOf("have room")<actual.body.indexOf(marker));
for(const s of ["s - 1 + 1 = s","s + 1 + 1 = s + 2","s - 2 + 1 = s - 1","s - 2 - 1 = s - 3","s - 2 + 2 = s","s - 1 - 1 = s - 2","s - 1 + 2 = s + 1"])check("actual.index."+s,actual.body.includes(s));
contains("actual.window_rewrites",actual.body,[
 ["first","rw [earlierPrevious, precedingNext, earlierTwo, rpp, rp] at firstWindow"],
 ["second","rw [middlePrevious, adjacent, middleTwo, rp, rs] at secondWindow"],
 ["third","rw [rs, rn] at thirdWindow"]
]);
contains("UV",uv.body,[
 ["full_d040","have highUV := data.2.2.2.2.1"],
 ["current_u8","have uCurrent : u s = 8 := by omega"],
 ["previous_actual_U","have uPreviousBack : carry u (W - s) = 0 := by omega"],
 ["previous_actual_V","have vPreviousBack : carry v (W - s) = 1 := by omega"],
 ["previous_middle","rcases data.2.1 with"],
 ["following_actual_cell","have followingU := data.2.2.2.1.2.2.1.1"],
 ["following_rewrite","rw [nextVFourteen, uOutZero, uInner, twice] at followingU"],
 ["exception_kept","rcases modes with exceptional | regular"],
 ["same_result","exact ⟨previousPorts.1, previousPorts.2.1, previousPorts.2.2, uCurrent, nextU⟩"]
]);
contains("R.scalar",joint.binders,[
 ["previous","Cell rp 16 d previousBack 0 k"],
 ["current","Cell rs 8 0 k k inner"],
 ["following","Cell rn 17 k inner nextOut nextInner"]
]);
same("R.scalar.result",norm(joint.type),norm("inner = 0 ∧ rp + k = 8 ∧ rs = 4 + 10 * k ∧ rn = 8 ∧ d = k ∧ previousBack = 0 ∧ nextOut = 0 ∧ nextInner + k = 1"));
same("R.earlier.result",norm(earlier.type),norm("t = 0 ∧ back = k ∧ rpp = 8 + 10 * k"));
check("R.earlier.cell",earlier.binders.includes("Cell rpp 16 t back k 0"));
contains("A.window_hypotheses",profile.binders,[
 ["first","GrowingAWindow v w x c0 c1 b0 c2 b1 b2 c3 b3 18 7"],
 ["second","GrowingAWindow w x y c1 c2 b1 c3 b2 b3 c4 b4 7 14"],
 ["third","GrowingAWindow x y z c2 c3 b2 c4 b3 b4 c5 b5 14 8"]
]);
same("A.scalar.result",norm(profile.type),norm("v = 8 ∧ w = 9 ∧ x = 17 ∧ y = 6 + 9 * c4 ∧ z = 2 + 9 * c5 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 1 ∧ b0 = 0 ∧ b1 = 1 ∧ b2 = 1 ∧ b3 = c4 ∧ b4 = c5"));
contains("A.scalar_proof",profile.body,[
 ["remainder","have middleRemainder : w + c1 = 10 * c2 + 9"],
 ["eight","(w = 8 ∧ c1 = 1 ∧ c2 = 0)"],
 ["nine","(w = 9 ∧ c1 = 0 ∧ c2 = 0)"],
 ["eighteen","(w = 18 ∧ c1 = 1 ∧ c2 = 1)"],
 ["case_guard","rcases wModes with eight | nine | eighteen"],
 ["y_profile","have yProfile : y = 6 + 9 * c4 ∧ b3 = c4 := by omega"],
 ["z_profile","have zProfile : z = 2 + 9 * c5 ∧ b4 = c5 := by omega"]
]);
same("supply.binders",S.original17.binders,main.binders);same("supply.args",S.original17.args,main.args);same("supply.parent",S.original17.parent,parent);
same("supply.predicates.count",S.predicates.length,4);
for(const row of S.predicates)same("supply.predicate."+row.name,row.declaration,own(row.name).declaration);
for(const [id,decl,name]of [
 ["system",S.original_suppliers.system,"EightEntrySystem"],
 ["carry_owner",S.original_suppliers.carry_owner,"EightSeventeenCarryData"],
 ["older_owner",S.original_suppliers.older_owner,"EightSeventeenOlderData"],
 ["B_incoming",S.original_suppliers.b_incoming,"EightAcceptedIncoming"],
 ["walk",S.selected_high_step.walk,"HighDirectFlatWalk"],
 ["step",S.selected_high_step.step,"HighDirectFlatTwoStepData"],
 ["phase",S.selected_high_step.phase,"HighDirectFlatUVTenAt"],
 ["zero",S.zero_inlet.parent,"HighEighteenAncestralZeroInletAt"],
 ["q18",S.uv_binding.retained_q18,"HighEighteenDepartureExitData"],
 ["middle",S.uv_binding.middle,"HighDirectFlatUVMiddleAt"],
 ["B_window",S.b_consumers.definition,"ActualBInverseWindow"],
 ["B_inverse",S.b_consumers.inverse,"NongrowingBInverse"]
])same("supply.full_contract."+id,decl,used(name).declaration);
same("supply.R_full",S.r_binding.full_ports,own("EighteenZeroRPortsAt").declaration);
same("supply.A_full",S.a_binding.scalar_declaration,profile.declaration);
same("supply.B_copy",S.b_consumers.copied_supplier,A.copied_private.find(c=>c.name==="actual_b_inverse_window"));
same("supply.same_system_projection",S.original_suppliers.system_projection,"old.1.1.1");
same("supply.same_B_projection",S.original_suppliers.incoming_projection,"old.1.1.2.2.1");
same("supply.no_new_transport",S.selected_high_step.new_transport_calls,0);same("supply.no_new_B_inlet",S.b_consumers.new_caller_inlet,false);
same("supply.no_new_B_witness",S.b_consumers.same_b,true);


const D=JSON.parse(I.DEPENDENCIES),BAPI=JSON.parse(I.B_API),BCOMP=JSON.parse(I.B_COMPLETE),BJ=JSON.parse(I.B_PEER_JOIN),EC=JSON.parse(I.EC2_PEER_COMPLETE),ED=JSON.parse(I.EC2_PEER_DECISION),ER=JSON.parse(I.EC2_PEER_RECEIPT);
same("parent.API_selected",JSON.parse(I.PARENT_API).selected.source,A.direct_imports[0].source);
same("B.source.selected",D.B.source,A.direct_imports[1].source);
same("B.full.selected",D.B.full_audit,H.ident(I.B_FULL));same("B.API.selected",D.B.api,H.ident(I.B_API));
same("B.peer.reported_join",D.B.later_peer,BJ.later_parent_peer);
same("B.peer.exact_join_identity",D.B.later_peer_join,H.ident(I.B_PEER_JOIN));
same("B.author.exact_carrier",D.B.author_complete,H.ident(I.B_COMPLETE));
same("B.author.member_count",BCOMP.records.length,16);
for(const m of BCOMP.records)same("B.author.member."+m.role,H.ident(m.body),m.identity);
same("B.full.embedded",BCOMP.records.find(m=>m.role==="FULL").body,I.B_FULL);
same("B.API.embedded",BCOMP.records.find(m=>m.role==="API").body,I.B_API);
same("B.public.count",BAPI.public.length,7);
for(const b of BAPI.public){const d=used(b.name);check("B.API.contract."+b.name,!!d);if(d)for(const key of ["header","binders","type","args","body","declaration"])same("B.API."+b.name+"."+key,d[key],b[key]);}
same("ec2.source",EC.selected_source,A.direct_imports[0].source);
same("ec2.decision.source",ED.source,A.direct_imports[0].source);
same("ec2.peer.complete.identity",D.ec2.peer_complete,H.ident(I.EC2_PEER_COMPLETE));
same("ec2.peer.decision.identity",D.ec2.peer_decision,H.ident(I.EC2_PEER_DECISION));
same("ec2.peer.receipt.identity",D.ec2.peer_receipt,H.ident(I.EC2_PEER_RECEIPT));
same("ec2.peer.receipt.complete",ER.complete,H.ident(I.EC2_PEER_COMPLETE));
same("ec2.peer.member_count",EC.records.length,7);
for(const m of EC.records)same("ec2.peer.member."+m.path,H.ident(m.body),m.identity);
same("ec2.peer.no_native",ER.native,0);
same("api.ec2.peer",A.direct_imports[0].peer_complete,D.ec2.peer_complete);
same("api.B.peer_join",A.direct_imports[1].later_peer_join,D.B.later_peer_join);
function polynomial(x){
 if(typeof x==="number")return {constant:x};if(typeof x==="string")return {[x]:1};
 const [op,...args]=x;
 if(op==="mul"){const[factor,child]=args;if(typeof factor!=="number")throw Error("nonlinear");return Object.fromEntries(Object.entries(polynomial(child)).map(([k,v])=>[k,factor*v]));}
 if(op!=="add"&&op!=="sub")throw Error("operation");const out={};args.forEach((child,index)=>{const sign=op==="sub"&&index>0?-1:1;for(const[k,v]of Object.entries(polynomial(child)))out[k]=(out[k]||0)+sign*v;});return out;
}
const normalize=p=>Object.fromEntries(Object.entries(p).filter(([k,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));
same("symbolic.relations.count",C.relations.length,9);
for(const row of C.relations)same("symbolic."+row.name,normalize(polynomial(row.left)),normalize(polynomial(row.right)));
same("symbolic.actual_R",C.r_binding,S.r_binding);same("symbolic.actual_A",C.a_binding,S.a_binding);
same("symbolic.no_bit_enumeration",C.scope.enumeration,0);same("symbolic.no_new_bits",C.scope.new_caller_bits,false);
same("argument.topics",G.topics.length,36);
same("remaining.R_modes",C.r_modes.map(x=>x.status),["UNEXCLUDED","CONDITIONAL_A_PROFILE_NOT_EXCLUDED"]);
for(const obj of [A,S,D])for(const[k,v]of Object.entries(obj.execution))same("execution."+obj.schema+"."+k,v,0);
return {schema:"P196.R440.AUTHOR_SOURCE_DATA_REPORT.v1",source:A.selected.source,public_inventory:[5,48,4],full_inventory:[504,5216,291],total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks,mathematical_topics:G.topics.length,status:checks.every(c=>c.pass)?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHECK_FINDING",execution:A.execution};
};