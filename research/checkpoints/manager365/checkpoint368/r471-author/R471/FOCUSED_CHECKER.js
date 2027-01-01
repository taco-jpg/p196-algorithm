"use strict";
return function check(I){
 const req=k=>{if(typeof I[k]!=="string")throw Error("Missing exact input "+k);return I[k];},obj=k=>JSON.parse(req(k));
 const helpers=obj("HELPERS"),H=Function(helpers.H)(),E=Function(helpers.E+";return {apiDecl};")(),R=Function(helpers.R+";return {maskLeanPreservingLength};")(),P=Function(req("PARSER"))();
 const clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
 const checks=[],same=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push(pass?{id,pass}:{id,pass,actual:a,expected:b});},yes=(id,x)=>same(id,Boolean(x),true);
 const one=(xs,p,label)=>{const ds=xs.filter(p);if(ds.length!==1)throw Error("Expected one "+label+" got"+ds.length);return ds[0];};
 const api=obj("API"),parent=obj("PARENT_API"),source=req("SOURCE"),sup=obj("SUPPLY"),manifest=obj("INPUTS"),own=api.declarations,used=api.used_contracts,ownN=n=>one(own,d=>d.name===n,"own "+n),usedN=n=>one(used,d=>d.name===n,"used "+n);
 for(const x of manifest.inputs){const actual=H.ident(req(x.role));for(const f of["bytes","sha256","git_blob"])same("identity."+x.role+"."+f,actual[f],x.identity[f]);}
 same("counts.contracts",[own.length,used.length,own.length+used.length],[9,383,392]);
 same("parent.contracts.literal",used,[...parent.used_contracts,...parent.declarations]);
 same("api.source",api.source,H.ident(source));same("api.public",api.public,H.ident(req("PUBLIC")));same("api.full",api.full,H.ident(req("FULL")));
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner"];
 for(const d of own){const parsed=E.apiDecl(source,d.name,api.source.git_blob,d.kind);parsed.body=clean(parsed.body);parsed.declaration=clean(parsed.declaration);for(const f of[...fields,"offset","opens"])same("own."+d.name+"."+f,d[f],parsed[f]);}
 for(const c of sup.direct_contracts){
  const exact=usedN(c.name);same("used.named."+c.name,c,exact);
  const role=one(manifest.direct_owner_roles,r=>H.ident(req(r)).git_blob===c.owner,"owner "+c.name);
  const parsed=E.apiDecl(req(role),c.name,c.owner,c.kind);parsed.body=clean(parsed.body);parsed.declaration=clean(parsed.declaration);
  for(const f of fields)same("direct."+c.name+"."+f,c[f],parsed[f]);
 }
 same("direct.count",sup.direct_contracts.length,31);same("direct.owner_count",manifest.direct_owner_roles.length,26);
 for(const d of api.copied_private){const parsed=E.apiDecl(req("PARENT_SOURCE"),d.name,H.ident(req("PARENT_SOURCE")).git_blob);same("donor."+d.name+".whole",ownN(d.name).declaration,clean(parsed.declaration));same("donor."+d.name+".metadata",d.donor_declaration,clean(parsed.declaration));}
 same("donor.count",api.copied_private.length,5);
 const pb=P.blocks(req("PUBLIC")),fb=P.blocks(req("FULL")),prior=P.blocks(req("PARENT_FULL"));
 const tr=fb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl").length,rec=fb.filter(b=>b.proof.startsWith("funext ")).length,con=fb.filter(b=>b.proof.startsWith("constructor")).length;
 same("audit.public",[pb.length,pb.reduce((s,b)=>s+b.args.length,0),pb.filter(b=>b.proof==="exact Iff.rfl").length],[4,72,2]);
 same("audit.full",[fb.length,fb.reduce((s,b)=>s+b.args.length,0),tr+rec+con],[635,7301,364]);
 same("audit.partition",[tr,rec,con],[358,5,1]);same("audit.parent.count",prior.length,631);
 same("audit.parent.all_blocks",fb.slice(0,prior.length).map(b=>b.block),prior.map(b=>b.block));
 same("audit.unique",new Set(fb.map(b=>b.query)).size,635);
 const pubOwn=own.filter(d=>!d.header.startsWith("private "));
 for(let n=0;n<pubOwn.length;n++){const d=pubOwn[n],b=pb[n];same("public."+n+".query",b.query,d.qualified);same("public."+n+".binders",b.binders,d.binders);same("public."+n+".args",b.args,d.args);same("audit.append."+n,fb[631+n].block,b.block);yes("public."+n+".namespace",b.opens.includes(d.namespace));}
 const gen=Function(req("GENERATOR"))()(I);same("generator.public",gen.public,req("PUBLIC"));same("generator.full",gen.full,req("FULL"));
 const inv=obj("INVERSE");same("inverse.source",inv.source.operations[0].text,source);same("inverse.public",inv.public_audit.operations[0].text,req("PUBLIC"));
 same("inverse.source.empty",source.replace(inv.source.inverse[0].text,""),"");same("inverse.public.empty",req("PUBLIC").replace(inv.public_audit.inverse[0].text,""),"");
 let forward=req("PARENT_FULL");for(const op of inv.full_audit.operations){if(op.op==="replace_prefix"){yes("inverse.forward.prefix",forward.startsWith(op.before));forward=op.after+forward.slice(op.before.length);}else if(op.op==="append_exact")forward+=op.text;else throw Error("Unknown full operation");}same("inverse.forward.full",forward,req("FULL"));
 let backward=req("FULL");for(const op of inv.full_audit.inverse){if(op.op==="remove_suffix_exact"){yes("inverse.backward.suffix",backward.endsWith(op.text));backward=backward.slice(0,-op.text.length);}else if(op.op==="replace_prefix"){yes("inverse.backward.prefix",backward.startsWith(op.before));backward=op.after+backward.slice(op.before.length);}else throw Error("Unknown inverse");}same("inverse.backward.full",backward,req("PARENT_FULL"));
 const construction=inv.prepublication_constructor_history;
 same("construction.computed_identity",H.ident(construction.before_body),construction.before_identity);
 same("construction.status",construction.before_status,"COMPUTED_ONLY_NOT_PUBLISHED");
 let fromDraft=construction.before_body;for(const s of construction.spans){same("construction.span."+s.branch,fromDraft.slice(s.offset,s.offset+s.before.length),s.before);fromDraft=fromDraft.slice(0,s.offset)+s.after+fromDraft.slice(s.offset+s.before.length);}same("construction.forward",fromDraft,source);
 let toDraft=source;for(const s of [...construction.spans].reverse()){same("construction.reverse_span."+s.branch,toDraft.slice(s.offset,s.offset+s.after.length),s.after);toDraft=toDraft.slice(0,s.offset)+s.before+toDraft.slice(s.offset+s.after.length);}same("construction.reverse",toDraft,construction.before_body);
 for(const d of own){const draft=E.apiDecl(construction.before_body,d.name,construction.before_identity.git_blob,d.kind);same("construction.header."+d.name,draft.header,d.header);if(d.kind==="def")same("construction.def."+d.name,clean(draft.body),d.body);}
 const pred=ownN("EighteenPriorEightOneTauZeroAt"),local=ownN("actual_prior_eight_one_tau_zero"),data=ownN("SeventeenHighEighteenPriorEightOneTauZeroData"),endpoint=ownN("seventeen_high_eighteen_prior_eight_one_tau_zero"),parentEnd=usedN("seventeen_high_eighteen_prior_eight_one_tau_ten");
 same("Original17.binders",endpoint.binders,parentEnd.binders);same("Original17.args",endpoint.args,parentEnd.args);same("Original17.arity",endpoint.arity,17);
 yes("Original17.parent_first",endpoint.type.startsWith("("+parentEnd.type+") ∧"));
 same("Original17.data",data.body,usedN("SeventeenHighEighteenPriorEightOneTauTenData").body.replaceAll("EighteenPriorEightOneTauTenAt","EighteenPriorEightOneTauZeroAt"));
 same("supply.original17.binders",sup.original17.binders,endpoint.binders);same("supply.original17.selected_type",sup.original17.selected_type,endpoint.type);
 same("supply.pointwise.header",sup.pointwise.header,local.header);same("supply.pointwise.arity",local.arity,20);same("supply.no_extra_premise",sup.pointwise.additional_caller_premise,false);
 same("supply.predicate",sup.predicate.whole_body,pred.body);same("supply.predicate.assembled",sup.predicate.outer_fields.join(" ∧\n  "),pred.body);
 yes("supply.proof_fields",local.body.endsWith("exact ⟨"+sup.predicate.proof_fields.join(", ")+"⟩"));
 same("supply.quantified",sup.quantified_endpoint.whole_body,data.body);
 for(const fragment of["intro k hk exited before i data","supplied.2 count positive bounded walk eighteen","intro regularNine uOutZero vOutOne nextVFourteen kappa","intro bHigh aFirst bFirst aLast cLow","intro eightValue","intro qTen hNine","i (i + 2 * count) (3 + k) sameCuts"])yes("endpoint."+fragment,endpoint.body.includes(fragment));
 const order=(id,a,b)=>yes("order."+id,local.body.indexOf(a)>=0&&local.body.indexOf(a)<local.body.indexOf(b));
 order("room_before_A","have room : s + 1 < L","have currentA := actual_growing_cell");
 order("room_before_E","have room : s + 1 < L","have priorE := actual_ng_cell");
 order("room_before_oldest_A","have room : s + 1 < L","have earlierACuts :=");
 order("ECB_before_Aupper","have priorB := actual_ng_cell","have aUpper :");
 order("profile_before_Rupper","have actualProfile :","have rUpper :");
 order("prior_reflection_before_Rlower","have earlierABack := earlierACuts.2","have rLower :");
 const fragments=[
 ["parent_preserved","have saved := old"],["retained_R470","rcases old with ⟨bandData, _tenTauZero, tauOneQOneFromParent⟩"],
 ["Q1_guard","have excluded : carry b (s - 8) = 1 → q (s - 8) = 1 → False := by"],["actual_Q1","rcases earlierOne qOneHere with"],
 ["actual_R7","have rSeven : r (s - 8) = 7 := by omega"],["actual_U15","have uFifteen : u (s - 8) = 15 := by omega"],["actual_V10","have vTen : v (s - 8) = 10 := by omega"],
 ["A_conditional_cut","aPreviousLowZero lambdaZero"],["A_two","have aTwo : a (s - 8) = 2 := by omega"],
 ["A_y_cell","actual_growing_cell L a (s - 8) aa endA"],["A_x_quotient","folded_carry_transition a L (s - 9) (by omega) aa.2.2.2.1"],
 ["A_domain","have aValues : a (s - 9) = 5 ∨ a (s - 9) = 14 := by omega"],
 ["E_cell","actual_ng_cell L e (s - 9) ae endE (by omega)"],["E_outlets","eOldestLowOne, eOldestBackZero] at priorE"],
 ["C_cell","actual_ng_cell L c (s - 9) ac endC (by omega)"],["C_outlets","cOldestLowOne, cOldestBackOne] at priorC"],
 ["B_cell","actual_ng_cell L b (s - 9) ab endB (by omega)"],["B_outlets","tauOne, bOldestBackZero] at priorB"],
 ["A_upper","have aUpper : a (s - 9) ≤ 13 := by omega"],["A5","have aFive : a (s - 9) = 5 := by omega"],
 ["B12","have bTwelve : b (s - 9) = 12 := by omega"],["C15","have cFifteen : c (s - 9) = 15 := by omega"],["E17","have eSeventeen : e (s - 9) = 17 := by omega"],
 ["B_ordinary1","have bLowOne : carry b (s - 9) = 1 := by omega"],["B_reflected1","have bBackOne : carry b (L - (s - 9)) = 1 := by omega"],
 ["C_ordinary1","have cLowOne : carry c (s - 9) = 1 := by omega"],["C_reflected1","have cBackOne : carry c (L - (s - 9)) = 1 := by omega"],
 ["E_ordinary1","have eLowOne : carry e (s - 9) = 1 := by omega"],["E_reflected1","have eBackOne : carry e (L - (s - 9)) = 1 := by omega"],
 ["parent_core","have sameQOne := oneCore qOneHere"],["core_H4_cases","⟨_h, _p, _hi, _hr, _pi, _pr, values⟩"],["core_flat_cases","⟨_h, _p, _hi, _hr, _pi, _pr, _flat, values⟩"],
 ["Q_current_reflection","rw [precedingNext, qRefCurrent, qBackAtCurrent, qOneHere] at priorQCuts"],
 ["R_actual_cell","rw [mapR (s - 9) (by omega), precedingNext, rLowZero, rBackHere] at precedingR"],
 ["U_actual_cell","rw [mapU (s - 9) (by omega), precedingNext, uLowHere, uBackHere] at precedingU"],
 ["V_actual_cell","rw [mapV (s - 9) (by omega), precedingNext, vLowHere, vBackOne] at precedingV"],
 ["R_upper4","have rUpper : r (s - 9) ≤ 4 := by"],
 ["A_earlier_reflection","folded_carry_transition a L (s - 10) (by omega) aa.2.2.2.1"],
 ["A_reflection_join","rw [earlierNext, aRefPrevious, aBackAtPrevious] at earlierACuts"],
 ["A_x_cell","actual_growing_cell L a (s - 9) aa endA"],["A_shift","rw [mapA (s - 9) (by omega), precedingNext, precedingPrevious,"],
 ["A_shared_outlets","aFive, aLowAtCurrent, aBackAtPrevious] at precedingA"],["R_lower5","have rLower : 5 ≤ r (s - 9) := by omega"],
 ["final_parent_join","excluded tauOne (tauOneQOneFromParent tauOne)"]
 ];
 for(const[id,fragment]of fragments)yes("actual."+id,local.body.includes(fragment));
 for(const index of["L - 1 - (s - 9) = L - (s - 8)","L - 1 - (s - 10) = L - (s - 9)","W - 1 - (s - 9) = W - (s - 8)"])yes("actual.reflected."+index,local.body.includes(index));
 const spanStart=local.body.indexOf("    have actualProfile :"),spanEnd=local.body.indexOf("    have rUpper :",spanStart);
 same("profile.complete_source_span",sup.RUV_profiles.complete_source_span,local.body.slice(spanStart,spanEnd));
 const expectedProfiles=[
 {Q:3,R:2,U:5,V:11,Rcuts:[1,0],Ucuts:[0,0],Vcuts:[0,1]},
 {Q:8,R:3,U:6,V:13,Rcuts:[0,0],Ucuts:[0,0],Vcuts:[1,1]},
 {Q:12,R:3,U:7,V:15,Rcuts:[1,0],Ucuts:[0,0],Vcuts:[1,1]},
 {Q:17,R:4,U:8,V:18,Rcuts:[0,0],Ucuts:[1,0],Vcuts:[0,1]}];
 same("profile.correlations",sup.RUV_profiles.profiles,expectedProfiles);
 for(const row of expectedProfiles)for(const[name,value]of Object.entries({q:row.Q,r:row.R,u:row.U,v:row.V}))yes("profile."+row.Q+"."+name,sup.RUV_profiles.complete_source_span.includes(name+" (s - 9) = "+value));
 same("scope.original17",api.scope.original17_binders_literal,true);same("scope.new_premise",api.scope.new_original17_caller_premise,false);same("scope.new_transport",api.scope.new_transport,false);
 const masked=R.maskLeanPreservingLength(source);
 yes("source.no_escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b|Nat\.find/.test(masked));
 yes("source.no_new_transport",!/\b(?:one_ten_to_existing_exit|high_direct_flat_to_existing_exit|reversed_h_to_existing_exit|earlier_q_one_from_before_flat)\b/.test(local.body));
 yes("source.no_Q10_supplier_call",!local.body.includes("earlierTen "));
 yes("source.no_B_predecessor_positivity",!local.body.includes("have aPositive"));
 const history=obj("HISTORY"),headers=[];
 for(const role of["SOURCE","PUBLIC","FULL"]){const text=req(role),lines=R.maskLeanPreservingLength(text).split("\n"),imports=[],late=[];let first=null;
  for(let n=0;n<lines.length;n++){const line=lines[n].trim();if(!line)continue;if(/^import\b/.test(line)){imports.push(n+1);if(first!==null)late.push(n+1);}else if(first===null)first=n+1;}
  const h={role,identity:H.ident(text),imports:imports.length,last_import_line:imports.at(-1),first_non_import_command_line:first,single_leading_header:imports.length>0&&!late.length,late_imports:late};headers.push(h);yes("header."+role,h.single_leading_header);yes("options."+role+".autoImplicit",text.includes("set_option autoImplicit false"));yes("options."+role+".async",text.includes("set_option Elab.async false"));}
 same("header.saved",headers,history.audit_header_checks);
 const deps=obj("DEPENDENCIES"),pc=obj("PARENT_COMPLETE"),pr=obj("PARENT_RECEIPT");
 same("parent.complete.identity",deps.parent.complete,H.ident(req("PARENT_COMPLETE")));same("parent.receipt.join",pr.complete,deps.parent.complete);
 for(let n=0;n<pc.members.length;n++){const m=pc.members[n];same("parent.member."+n,H.ident(m.body),m.identity);same("parent.member.metadata."+n,deps.parent.members[n].identity,m.identity);}
 const peer=obj("R467_PEER_COMPLETE"),receipt=obj("R467_PEER_RECEIPT"),decision=obj("R467_PEER_DECISION");
 same("R467.complete",deps.later_R467_peer.complete,H.ident(req("R467_PEER_COMPLETE")));same("R467.decision",deps.later_R467_peer.decision,H.ident(req("R467_PEER_DECISION")));same("R467.receipt",deps.later_R467_peer.receipt,H.ident(req("R467_PEER_RECEIPT")));
 same("R467.receipt.join",receipt.complete,deps.later_R467_peer.complete);
 for(let n=0;n<peer.members.length;n++){const m=peer.members[n];same("R467.member."+n,H.ident(m.body),m.identity);same("R467.member.metadata."+n,deps.later_R467_peer.members[n].identity,m.identity);}
 const argument=obj("ARGUMENT");same("argument.source",argument.source,api.source);same("argument.supply",argument.supply,H.ident(req("SUPPLY")));same("argument.profile_table",argument.profile_table,expectedProfiles);same("topics",argument.topics.length,32);
 for(const[k,v]of Object.entries(api.execution))same("execution."+k,v,0);
 const failures=checks.filter(x=>!x.pass);
 return{schema:"R471_FOCUSED_SOURCE_REPORT_V1",status:failures.length?"FAILED_SOURCE_DATA_COMPARISONS":"PASS_FOCUSED_SOURCE_DATA_ONLY_UNCOMPILED",selection:{source:api.source,public:api.public,full:api.full},counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,own_contracts:9,imported_contracts:383,total_contracts:392,focused_direct_contracts:31,direct_owners:26,inputs:manifest.inputs.length,topics:32,public:[4,72,2],full:[635,7301,364]},checks,failures,topics:argument.topics,scope:api.scope,qualification:"Inherited ancestry is retained by exact whole-contract and whole-audit equality. The focused source inspection covers the nine new declarations and31 directly used defining interfaces; no prior mathematical review or Lean execution is repeated.",execution:api.execution};
};