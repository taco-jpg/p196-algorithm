"use strict";
return function check(I) {
 const req=k=>{if(typeof I[k]!=="string")throw Error("Missing literal input "+k);return I[k];},obj=k=>JSON.parse(req(k));
 const helper=obj("HELPERS"),H=Function(helper.H)(),E=Function(helper.E+";return {apiDecl};")(),R=Function(helper.R+";return {maskLeanPreservingLength};")(),P=Function(req("PARSER"))();
 const identities=new Map(),ident=s=>{if(!identities.has(s))identities.set(s,H.ident(s));return identities.get(s);};
 const clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
 const checks=[],same=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push(pass?{id,pass}:{id,pass,actual:a,expected:b});},yes=(id,x)=>same(id,Boolean(x),true);
 const one=(xs,p,label)=>{const ds=xs.filter(p);if(ds.length!==1)throw Error("Exact lookup "+label+" got "+ds.length);return ds[0];};
 const api=obj("API"),parent=obj("PARENT_API"),source=req("SOURCE"),sup=obj("SUPPLY"),manifest=obj("INPUTS"),own=api.declarations,used=api.used_contracts;
 const ownN=n=>one(own,d=>d.name===n,"own "+n),usedN=n=>one(used,d=>d.name===n,"used "+n);
 for(const m of manifest.inputs){const actual=ident(req(m.role));for(const f of["bytes","sha256","git_blob"])same("identity."+m.role+"."+f,actual[f],m.identity[f]);}
 same("counts.contracts",[own.length,used.length,own.length+used.length],[9,392,401]);
 same("parent.contracts.literal",used,[...parent.used_contracts,...parent.declarations]);
 same("api.source",api.source,ident(source));same("api.public",api.public,ident(req("PUBLIC")));same("api.full",api.full,ident(req("FULL")));
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner"];
 for(const d of own){const p=E.apiDecl(source,d.name,api.source.git_blob,d.kind);p.body=clean(p.body);p.declaration=clean(p.declaration);for(const f of[...fields,"offset","opens"])same("own."+d.name+"."+f,d[f],p[f]);}
 const ownerByHash=new Map(manifest.direct_owner_roles.map(role=>[ident(req(role)).git_blob,role]));
 for(const c of sup.direct_contracts){same("direct.named."+c.name,c,usedN(c.name));const role=ownerByHash.get(c.owner);if(!role)throw Error("Missing owner "+c.owner);const p=E.apiDecl(req(role),c.name,c.owner,c.kind);p.body=clean(p.body);p.declaration=clean(p.declaration);for(const f of fields)same("direct."+c.name+"."+f,c[f],p[f]);}
 same("direct.count",sup.direct_contracts.length,32);same("direct.owners",manifest.direct_owner_roles.length,27);
 for(const d of api.copied_private){const p=E.apiDecl(req("PARENT_SOURCE"),d.name,ident(req("PARENT_SOURCE")).git_blob);same("private."+d.name,ownN(d.name).declaration,clean(p.declaration));same("private.metadata."+d.name,d.donor_declaration,clean(p.declaration));}same("private.count",api.copied_private.length,5);
 const pb=P.blocks(req("PUBLIC")),fb=P.blocks(req("FULL")),prior=P.blocks(req("PARENT_FULL"));
 const tr=fb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl").length,rec=fb.filter(b=>b.proof.startsWith("funext ")).length,con=fb.filter(b=>b.proof.startsWith("constructor")).length;
 same("public.inventory",[pb.length,pb.reduce((n,b)=>n+b.args.length,0),pb.filter(b=>b.proof==="exact Iff.rfl").length],[4,72,2]);
 same("full.inventory",[fb.length,fb.reduce((n,b)=>n+b.args.length,0),tr+rec+con],[639,7373,366]);same("full.body_partition",[tr,rec,con],[360,5,1]);
 same("parent.audit.count",prior.length,635);same("parent.audit.literal",fb.slice(0,635).map(b=>b.block),prior.map(b=>b.block));same("full.query_unique",new Set(fb.map(b=>b.query)).size,639);
 const publicOwn=own.filter(d=>!d.header.startsWith("private "));
 for(let n=0;n<publicOwn.length;n++){const d=publicOwn[n],b=pb[n];same("public."+n+".query",b.query,d.qualified);same("public."+n+".binders",b.binders,d.binders);same("public."+n+".args",b.args,d.args);same("append."+n,fb[635+n].block,b.block);yes("public."+n+".namespace",b.opens.includes(d.namespace));}
 const generated=Function(req("GENERATOR"))()(I);same("generator.public",generated.public,req("PUBLIC"));same("generator.full",generated.full,req("FULL"));
 const inv=obj("INVERSE");same("inverse.source",inv.source.operations[0].text,source);same("inverse.public",inv.public_audit.operations[0].text,req("PUBLIC"));same("inverse.source.empty",source.replace(inv.source.inverse[0].text,""),"");same("inverse.public.empty",req("PUBLIC").replace(inv.public_audit.inverse[0].text,""),"");
 let forward=req("PARENT_FULL");for(const op of inv.full_audit.operations){if(op.op==="replace_prefix"){yes("inverse.forward.prefix",forward.startsWith(op.before));forward=op.after+forward.slice(op.before.length);}else if(op.op==="append_exact")forward+=op.text;else throw Error("Unknown forward op");}same("inverse.forward.full",forward,req("FULL"));
 let backward=req("FULL");for(const op of inv.full_audit.inverse){if(op.op==="remove_suffix_exact"){yes("inverse.backward.suffix",backward.endsWith(op.text));backward=backward.slice(0,-op.text.length);}else if(op.op==="replace_prefix"){yes("inverse.backward.prefix",backward.startsWith(op.before));backward=op.after+backward.slice(op.before.length);}else throw Error("Unknown inverse op");}same("inverse.backward.full",backward,req("PARENT_FULL"));
 const endpoint=ownN("seventeen_high_eighteen_prior_eight_one_tau_zero_q_one"),parentEndpoint=usedN("seventeen_high_eighteen_prior_eight_one_tau_zero"),local=ownN("actual_prior_eight_one_tau_zero_q_one"),predicate=ownN("EighteenPriorEightOneTauZeroQOneAt"),data=ownN("SeventeenHighEighteenPriorEightOneTauZeroQOneData");
 same("original17.binders",endpoint.binders,parentEndpoint.binders);same("original17.arity",endpoint.arity,17);
 same("original17.whole_parent_first",endpoint.type,"("+parentEndpoint.type+") ∧\n    SeventeenHighEighteenPriorEightOneTauZeroQOneData L W P J a r u v q h p g b c e f");
 same("original17.one_parent_call",(endpoint.body.match(/\bseventeen_high_eighteen_prior_eight_one_tau_zero\b/g)||[]).length,1);
 same("original17.one_local_call",(endpoint.body.match(/\bactual_prior_eight_one_tau_zero_q_one\b/g)||[]).length,1);
 same("supply.original17.binders",sup.original17.binders,endpoint.binders);same("supply.original17.type",sup.original17.complete_type,endpoint.type);same("supply.original17.body",sup.original17.complete_body,endpoint.body);
 same("supply.local.type",sup.pointwise.complete_type,local.type);same("supply.local.binders",sup.pointwise.binders,local.binders);same("supply.predicate",sup.predicate,predicate.body);same("supply.data",sup.quantified_endpoint,data.body);
 const priorData=usedN("SeventeenHighEighteenPriorEightOneTauZeroData");same("scope.quantified_guard_literal",data.body,priorData.body.replaceAll("EighteenPriorEightOneTauZeroAt","EighteenPriorEightOneTauZeroQOneAt"));
 yes("predicate.parent_first",predicate.body.startsWith("EighteenPriorEightOneTauZeroAt L W P J a r u v q h p g b c e f i s j ∧\n  (q (s - 8) = 1 →"));
 same("fields.count",sup.guarded_result_fields.length,29);
 for(const f of sup.guarded_result_fields){yes("field.expression."+f.proof,predicate.body.includes(f.expression));yes("field.proof."+f.proof,local.body.includes(f.proof));yes("field.scope."+f.proof,f.scope.includes("consequences of q(s-8)=1"));}
 const fragmentChecks=[
 ["tau_supplier","rcases old with ⟨tauData, tauZero⟩"],
 ["before_supplier","middleData, originalBefore, _previousBand"],
 ["Q1_supplier","rcases earlierOne qOneHere with"],
 ["R4","have rFour : r (s - 8) = 4 := by omega"],
 ["U10","have uTen : u (s - 8) = 10 := by omega"],
 ["V0","have vZero : v (s - 8) = 0 := by omega"],
 ["R_current_ordinary","have rLowOne : carry r (s - 8) = 1 := by omega"],
 ["V_current_reflected","have vBackZero : carry v (W - (s - 8)) = 0 := by omega"],
 ["A_next_ordinary","aPreviousLowZero lambdaZero"],
 ["A3","have aThree : a (s - 9) = 3 := by omega"],
 ["B1","have bOne : b (s - 9) = 1 := by omega"],
 ["C10","have cTen : c (s - 9) = 10 := by omega"],
 ["E15","have eFifteen : e (s - 9) = 15 := by omega"],
 ["old_Q1_core","have sameQOne := oneCore qOneHere"],
 ["core_retained","have savedQOne := sameQOne"],
 ["prior_R_genuine_outlet","precedingNext, rLowOne, rBackHere"],
 ["prior_V_genuine_outlet","precedingNext, vLowHere, vBackZero"],
 ["B_older_cell","actual_ng_cell L b (s - 10) ab endB"],
 ["B_shared_outlets","earlierNext, bLowOne, bBackZero"],
 ["A_older_upper","have aOlderUpper : a (s - 10) ≤ 17 := by omega"],
 ["A_older_nine","have aOlderNine : a (s - 10) = 9 := by omega"],
 ["R_upper13","have rUpper : r (s - 9) ≤ 13 := by omega"],
 ["A_same_bit","have sameABit : carry a (s - 10) = carry a (s - 9) := by omega"],
 ["Q17_exclusion","have notSeventeen : q (s - 9) ≠ 17 := by"],
 ["F_true_cell","actual_growing_cell J f (s - 9) af endF"],
 ["F5","have fOlderFive : f (s - 10) = 5 := by omega"],
 ["boundary","have fourteen : 14 ≤ s := by"],
 ["F3","simpa only [priorThree] using fThree"],
 ["older_F_cell","actual_growing_cell J f (s - 10) af endF"],
 ["older_F_map","rw [mapF (s - 10) (by omega), earlierNext, olderPrevious,"],
 ["oldest_F_quotients","folded_carry_transition f J (s - 11)"],
 ["E_lower5","have eOlderLower : 5 ≤ e (s - 10) := by omega"],
 ["E9","have eOlderNine : e (s - 10) = 9 := by omega"],
 ["C9","have cOlderNine : c (s - 10) = 9 := by omega"],
 ["B9","have bOlderNine : b (s - 10) = 9 := by omega"]];
 for(const[id,fragment]of fragmentChecks)yes("actual."+id,local.body.includes(fragment));
 for(const reflection of sup.room.reflections)yes("actual.reflection."+reflection,local.body.includes(reflection));
 yes("room.before_first_A",local.body.indexOf("have room : s + 1 < L")<local.body.indexOf("have currentA := actual_growing_cell"));
 yes("room.before_F",local.body.indexOf("have room : s + 1 < L")<local.body.indexOf("have precedingF :="));
 yes("boundary.after_F5",local.body.indexOf("have fourteen")>local.body.indexOf("have fOlderFive"));
 yes("F_quotient.before_lower",local.body.indexOf("have oldestFCuts")<local.body.indexOf("have eOlderLower"));
 const initial=[{q:3,r:12,u:5,v:11,rl:1,rb:1,ul:0,ub:0,vl:1,vb:1},{q:8,r:13,u:6,v:14,rl:0,rb:1,ul:1,ub:0,vl:0,vb:1},{q:12,r:13,u:7,v:16,rl:1,rb:1,ul:1,ub:0,vl:0,vb:1},{q:17,r:14,u:8,v:18,rl:0,rb:1,ul:1,ub:0,vl:1,vb:1}];
 const selected=initial.slice(0,3).map((p,n)=>({...p,az:n===0?0:1,ax:n===0?0:1}));
 same("profiles.initial",sup.RUV_profiles.initial,initial);same("profiles.selected",sup.RUV_profiles.selected,selected);
 const rs=local.body.indexOf("  have actualProfile :"),re=local.body.indexOf("  have rRange :",rs),ss=local.body.indexOf("  have refinedModes :"),se=local.body.lastIndexOf("  exact ⟨");
 same("profiles.initial.full_span",sup.RUV_profiles.complete_initial_source_span,local.body.slice(rs,re));same("profiles.selected.full_span",sup.RUV_profiles.complete_selected_source_span,local.body.slice(ss,se));
 for(const p of selected)for(const[row,value]of Object.entries({q:p.q,r:p.r,u:p.u,v:p.v}))yes("selected_profile."+p.q+"."+row,sup.RUV_profiles.complete_selected_source_span.includes(row+" (s - 9) = "+value));
 const consumers=obj("CONSUMERS");
 same("consumer.count",consumers.contracts.length,5);
 for(const c of consumers.contracts){same("consumer.owner."+c.contract.name,ident(req(c.role)),c.identity);const p=E.apiDecl(req(c.role),c.contract.name,c.identity.git_blob,c.contract.kind);p.body=clean(p.body);p.declaration=clean(p.declaration);for(const f of fields)same("consumer."+c.contract.name+"."+f,c.contract[f],p[f]);}
 same("consumer.missing_flat",consumers.predecessor_Q8.missing_literal_field,"FlatNineAt P h p g (s - 9)");
 yes("consumer.no_occurrence",consumers.scope.includes("No new classifier, transport invocation"));
 const masked=R.maskLeanPreservingLength(source);
 yes("no_escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b|Nat\.find/.test(masked));
 yes("no_new_traversal",!/\b(?:one_ten_to_existing_exit|high_direct_flat_to_existing_exit|reversed_h_to_existing_exit|earlier_q_one_from_before_flat)\b/.test(local.body));
 yes("no_tau1_transfer",!local.body.includes("intro tauOne")&&!local.body.includes("have rSeven"));
 const history=obj("HISTORY"),headers=[];
 for(const role of["SOURCE","PUBLIC","FULL"]){const text=req(role),lines=R.maskLeanPreservingLength(text).split("\n"),imports=[],late=[];let first=null;for(let n=0;n<lines.length;n++){const line=lines[n].trim();if(!line)continue;if(/^import\b/.test(line)){imports.push(n+1);if(first!==null)late.push(n+1);}else if(first===null)first=n+1;}const h={role,identity:ident(text),imports:imports.length,last_import_line:imports.at(-1),first_non_import_command_line:first,single_leading_header:imports.length>0&&!late.length,late_imports:late};headers.push(h);yes("header."+role,h.single_leading_header);yes("options."+role+".autoImplicit",text.includes("set_option autoImplicit false"));yes("options."+role+".async",text.includes("set_option Elab.async false"));}
 same("header.saved",headers,history.audit_header_checks);
 const deps=obj("DEPENDENCIES"),pc=obj("PARENT_COMPLETE"),pr=obj("PARENT_RECEIPT");
 same("parent.complete",deps.parent.complete,ident(req("PARENT_COMPLETE")));same("parent.receipt",pr.complete,deps.parent.complete);
 for(let n=0;n<pc.members.length;n++){const m=pc.members[n];same("parent.member."+n,ident(m.body),m.identity);same("parent.member.metadata."+n,deps.parent.members[n].identity,m.identity);}
 const peer=obj("R468_PEER_COMPLETE"),peerReceipt=obj("R468_PEER_RECEIPT");
 same("R468.complete",deps.later_R468_peer.complete,ident(req("R468_PEER_COMPLETE")));same("R468.decision",deps.later_R468_peer.decision,ident(req("R468_PEER_DECISION")));same("R468.receipt",deps.later_R468_peer.receipt,ident(req("R468_PEER_RECEIPT")));same("R468.receipt.join",peerReceipt.complete,deps.later_R468_peer.complete);
 for(let n=0;n<peer.members.length;n++){const m=peer.members[n];same("R468.member."+n,ident(m.body),m.identity);same("R468.member.metadata."+n,deps.later_R468_peer.members[n].identity,m.identity);}
 const recovery=obj("RECOVERY");same("recovery.source",recovery.selected.source,api.source);same("recovery.full",recovery.selected.full,api.full);for(const r of recovery.readbacks)same("recovery.exact_readback."+r.role,r.response.structuredContent.error_code,"NOT_FOUND");
 const argument=obj("ARGUMENT");same("argument.source",argument.source,api.source);same("argument.supply",argument.supply,ident(req("SUPPLY")));same("argument.profiles",argument.surviving_profiles,selected);same("topics",argument.topics.length,34);
 for(const[k,v]of Object.entries(api.execution))same("execution."+k,v,0);
 const failures=checks.filter(c=>!c.pass);
 return{schema:"R472_FOCUSED_SOURCE_REPORT_V1",status:failures.length?"FAILED_SOURCE_DATA_COMPARISONS":"PASS_FOCUSED_SOURCE_DATA_ONLY_UNCOMPILED",selection:{source:api.source,public:api.public,full:api.full},counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,own_contracts:9,imported_contracts:392,total_contracts:401,focused_direct_contracts:32,direct_owners:27,additional_consumer_contracts:5,additional_consumer_owners:3,inputs:manifest.inputs.length,topics:34,public:[4,72,2],full:[639,7373,366]},checks,failures,topics:argument.topics,scope:api.scope,qualification:"Focused new-source and exact direct-interface inspection. Whole inherited API/audit equality is preserved without repeating ancestral proofs. Deterministic exact-body identity caching computes each distinct hash once; no supplied identity is trusted in place of hashing.",execution:api.execution};
};