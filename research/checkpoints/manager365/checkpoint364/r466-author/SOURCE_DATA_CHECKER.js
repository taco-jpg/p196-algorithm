"use strict";
return function check(I){
 const req=k=>{if(typeof I[k]!=="string")throw Error("Missing exact input "+k);return I[k];};
 const obj=k=>JSON.parse(req(k)),helpers=obj("HELPERS"),H=Function(helpers.H)();
 const E=Function(helpers.E+";return {apiDecl,binderArgs};")(),R=Function(helpers.R+";return {maskLeanPreservingLength};")(),P=Function(req("PARSER"))();
 const clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
 const checks=[],same=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push(pass?{id,pass}:{id,pass,actual:a,expected:b});};
 const yes=(id,x)=>same(id,Boolean(x),true);
 const must=(xs,p,label)=>{const ds=xs.filter(p);if(ds.length!==1)throw Error("Expected one "+label+"; got "+ds.length);return ds[0];};
 const api=obj("API"),pa=obj("PARENT_API"),source=req("SOURCE"),own=api.declarations,used=api.used_contracts,manifest=obj("INPUTS");
 const ownN=n=>must(own,d=>d.name===n,"own "+n),usedN=n=>must(used,d=>d.name===n,"used "+n);
 for(const x of manifest.inputs){const a=H.ident(req(x.role));for(const f of ["bytes","sha256","git_blob"])same("identity."+x.role+"."+f,a[f],x.identity[f]);}
 same("counts.own",own.length,9);same("counts.used",used.length,337);same("counts.total",own.length+used.length,346);
 same("counts.unique",new Set([...own,...used].map(d=>d.owner+":"+d.qualified)).size,346);
 same("source.identity",api.source,H.ident(source));same("public.identity",api.public,H.ident(req("PUBLIC")));same("full.identity",api.full,H.ident(req("FULL")));
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner"];
 const ownFields=[...fields,"offset","opens"],oldContracts=[...pa.used_contracts,...pa.declarations];
 same("parent.contract_count",oldContracts.length,337);
 for(let n=0;n<oldContracts.length;n++)for(const f of fields)same("parent.contract."+n+"."+f,used[n][f],oldContracts[n][f]);
 for(const d of own){const a=E.apiDecl(source,d.name,H.ident(source).git_blob,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of ownFields)same("own."+d.name+"."+f,d[f],a[f]);}
 let ownerCount=0;
 for(const role of manifest.direct_owner_roles){
  const body=req(role),sha=H.ident(body).git_blob,ds=used.filter(d=>d.owner===sha);yes("owner.used."+role,ds.length>0);
  for(const d of ds){ownerCount++;const a=E.apiDecl(body,d.name,sha,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of fields)same("owner."+role+"."+d.name+"."+f,d[f],a[f]);}
 }
 same("owners.files",manifest.direct_owner_roles.length,34);same("owners.contracts",ownerCount,199);
 const donor=req("PARENT_SOURCE");
 for(const c of api.copied_private){const a=E.apiDecl(donor,c.name,H.ident(donor).git_blob);same("donor."+c.name+".whole",ownN(c.name).declaration,clean(a.declaration));same("donor."+c.name+".record",c.donor_declaration,clean(a.declaration));}
 same("donor.count",api.copied_private.length,5);
 const pb=P.blocks(req("PUBLIC")),fb=P.blocks(req("FULL")),old=P.blocks(req("PARENT_FULL"));
 const tr=fb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl").length,rec=fb.filter(b=>b.proof.startsWith("funext ")).length,con=fb.filter(b=>b.proof.startsWith("constructor")).length;
 same("public.inventory",[pb.length,pb.reduce((n,b)=>n+b.args.length,0),pb.filter(b=>b.proof==="exact Iff.rfl").length],[4,72,2]);
 same("full.inventory",[fb.length,fb.reduce((n,b)=>n+b.args.length,0),tr+rec+con],[615,6940,354]);same("full.body_partition",[tr,rec,con],[348,5,1]);
 same("full.parent_count",old.length,611);same("full.unique",new Set(fb.map(b=>b.query)).size,615);
 for(let n=0;n<old.length;n++){same("parent.audit."+n+".query",fb[n].query,old[n].query);same("parent.audit."+n+".whole",fb[n].block,old[n].block);}
 const publicOwn=own.filter(d=>!d.header.startsWith("private "));
 same("public.source_count",publicOwn.length,4);
 for(let n=0;n<publicOwn.length;n++){const d=publicOwn[n],b=pb[n];same("public."+n+".query",b.query,d.qualified);same("public."+n+".binders",b.binders,d.binders);same("public."+n+".args",b.args,d.args);same("full.addition."+n,fb[611+n].block,b.block);yes("public."+n+".namespace",b.opens.includes(d.namespace));}
 const gen=Function(req("GENERATOR"))()(I);same("generator.public",gen.public,req("PUBLIC"));same("generator.full",gen.full,req("FULL"));
 const inv=obj("INVERSE");
 same("inverse.source",inv.source.operations[0].text,source);same("inverse.source.empty",source.replace(inv.source.inverse[0].text,""),"");
 same("inverse.public",inv.public_audit.operations[0].text,req("PUBLIC"));same("inverse.public.empty",req("PUBLIC").replace(inv.public_audit.inverse[0].text,""),"");
 let forward=req("PARENT_FULL");for(const op of inv.full_audit.operations){if(op.op==="replace_prefix"){yes("inverse.forward.prefix",forward.startsWith(op.before));forward=op.after+forward.slice(op.before.length);}else if(op.op==="append_exact")forward+=op.text;else throw Error("Unknown forward op");}same("inverse.forward.full",forward,req("FULL"));
 let backward=req("FULL");for(const op of inv.full_audit.inverse){if(op.op==="remove_suffix_exact"){yes("inverse.backward.suffix",backward.endsWith(op.text));backward=backward.slice(0,-op.text.length);}else if(op.op==="replace_prefix"){yes("inverse.backward.prefix",backward.startsWith(op.before));backward=op.after+backward.slice(op.before.length);}else throw Error("Unknown inverse op");}same("inverse.backward.full",backward,req("PARENT_FULL"));

 const point=ownN("EighteenPriorEightOneRhoOneAt"),local=ownN("actual_prior_eight_one_rho_one"),data=ownN("SeventeenHighEighteenPriorEightOneRhoOneData"),end=ownN("seventeen_high_eighteen_prior_eight_one_rho_one");
 const pp=usedN("EighteenPriorEightOneZeroLambdaAt"),pd=usedN("SeventeenHighEighteenPriorEightOneZeroLambdaData"),pe=usedN("seventeen_high_eighteen_prior_eight_one_zero_lambda");
 const expectedPoint="EighteenPriorEightOneZeroLambdaAt L W P J a r u v q h p g b c e f i s j ∧\n  carry c (L - (s - 7)) = 1";
 same("point.whole_body",point.body,expectedPoint);
 same("local.arity",local.arity,20);same("data.arity",data.arity,16);same("endpoint.arity",end.arity,17);
 same("endpoint.original17.binders",end.binders,pe.binders);same("endpoint.original17.args",end.args,pe.args);
 same("endpoint.whole_parent_first",end.type,"("+pe.type+") ∧\n    SeventeenHighEighteenPriorEightOneRhoOneData L W P J a r u v q h p g b c e f");
 same("data.exact_guarded_copy",data.body,pd.body.replaceAll("EighteenPriorEightOneZeroLambdaAt","EighteenPriorEightOneRhoOneAt"));
 const expectedBody=pe.body.replace("have retained := seventeen_high_eighteen_prior_eight_one_tight_cut","have retained := seventeen_high_eighteen_prior_eight_one_zero_lambda").replace("exact actual_prior_eight_one_zero_lambda","exact actual_prior_eight_one_rho_one");
 same("endpoint.exact_composition_body",end.body,expectedBody);
 same("endpoint.single_parent_call",(end.body.match(/have retained := seventeen_high_eighteen_prior_eight_one_zero_lambda/g)||[]).length,1);
 same("endpoint.single_local_call",(end.body.match(/exact actual_prior_eight_one_rho_one/g)||[]).length,1);
 yes("local.old_only",local.binders.includes("(old : EighteenPriorEightOneZeroLambdaAt L W P J a r u v q h p g b c e f i s j)"));
 for(const text of [
 "have saved := old","rcases old with ⟨tightData, lambdaZero, betaOne⟩",
 "have residual := tightData.1","have eta := zeroBits.1","have shared := eta.1",
 "have flat := shared.1","have transported := flat.1","have qTen : q (s - 6) = 10 := transported.2.1",
 "have earlier := transported.1","have outer := earlier.1","have entry := outer.2.1",
 "have system := precursor.1","have earlyB := joint.1.1.2.1","have earlyC := joint.1.2.1",
 "rcases earlyB.2.2.1 with ⟨ab, endB, mapB, _bHead⟩","rcases earlyC.2.2.1 with ⟨ac, endC, mapC, _cHead⟩",
 "carry r (s - 6) = 1 ∧ carry r (W - (s - 6)) = 1 ∧\n      carry u (s - 6) = 0",
 "exact ⟨rLow, rBack, uLow⟩","have room : s + 1 < L := by omega",
 "have nextPrevious : s - 7 + 1 = s - 6 := by omega",
 "have previousPrevious : (s - 7) - 1 = s - 8 := by omega",
 "have nextOldest : s - 8 + 1 = s - 7 := by omega",
 "have previousOldest : (s - 8) - 1 = s - 9 := by omega",
 "have priorFRef : J - 1 - (s - 9) = J - (s - 8) := by omega",
 "have priorARef : L - 1 - (s - 8) = L - (s - 7) := by omega",
 "by_cases one : carry c (L - (s - 7)) = 1",
 "have rhoZero : carry c (L - (s - 7)) = 0 := by omega",
 "have aPreviousNine : a (s - 7) = 9 := by omega",
 "have aPreviousBackZero : carry a (L - (s - 7)) = 0 := by omega",
 "aPreviousLowZero lambdaZero","have bPreviousLowZero : carry b (s - 7) = 0 := by omega",
 "have cPreviousLowOne : carry c (s - 7) = 1 := by omega",
 "have ePreviousLowOne : carry e (s - 7) = 1 := by omega",
 "have fOldestTwo : f (s - 8) = 2 + 9 * carry f (s - 7) := by omega",
 "folded_carry_transition f J (s - 9) (by omega) af.2.2.2.1",
 "rw [priorFRef, fOldestBack] at precedingFCuts","have priorFBack := precedingFCuts.2",
 "have priorFCap := af.2.2.1 (s - 9) (by omega)",
 "have eOldestUpper : e (s - 8) ≤ 12 := by omega",
 "have cOldestLower : 9 ≤ c (s - 8) := by omega",
 "have eOldestNine : e (s - 8) = 9 := by omega",
 "have eOldestLowOne : carry e (s - 8) = 1 := by omega",
 "have eOldestBackZero : carry e (L - (s - 8)) = 0 := by omega",
 "have cOldestNine : c (s - 8) = 9 := by omega",
 "have cOldestLowOne : carry c (s - 8) = 1 := by omega",
 "have cOldestBackZero : carry c (L - (s - 8)) = 0 := by omega",
 "have bOldestNine : b (s - 8) = 9 := by omega",
 "have bOldestLowZero : carry b (s - 8) = 0 := by omega",
 "have bOldestBackOne : carry b (L - (s - 8)) = 1 := by omega",
 "have aOldestNine : a (s - 8) = 9 := by omega",
 "folded_carry_transition a L (s - 8) (by omega) aa.2.2.2.1",
 "rw [nextOldest, priorARef, aPreviousBackZero] at oldestACuts",
 "have aOldestBackZero : carry a (L - (s - 8)) = 0 := by omega",
 "have rPreviousEighteen : r (s - 7) = 18 := by omega",
 "have uPreviousLower : 17 ≤ u (s - 7) := by omega",
 "folded_carry_transition u W (s - 7) (by omega) au.2.2.2.1",
 "rw [nextPrevious, uDeepLow] at actualUCuts","have actualUOrdinary := actualUCuts.1",
 "exact ⟨saved, rhoOne⟩"
 ])yes("local.exact."+text,local.body.includes(text));
 for(const mark of [
 "have oldestF :=","have precedingFCuts :=","have priorFCap :=",
 "have oldestE :=","have oldestC :=","have oldestB :=","have oldestACuts :=",
 "have priorA :=","have priorR :=","have actualUCuts :="
 ])yes("room.before."+mark,local.body.indexOf("have room : s + 1 < L")>=0&&local.body.indexOf("have room : s + 1 < L")<local.body.indexOf(mark));
 const physicalCalls=[
 ["actual_growing_cell J f (s - 8)",1],["actual_ng_cell L e (s - 8)",1],
 ["actual_ng_cell L c (s - 8)",1],["actual_ng_cell L b (s - 8)",1],
 ["actual_growing_cell L a (s - 7)",1],["actual_ng_cell W r (s - 7)",1],
 ["folded_carry_transition f J (s - 9)",1],["folded_carry_transition a L (s - 8)",1],
 ["folded_carry_transition u W (s - 7)",1]
 ];
 for(const [t,n]of physicalCalls)same("physical.calls."+t,local.body.split(t).length-1,n);
 const sourceMask=R.maskLeanPreservingLength(source);
 for(const token of ["sorry","admit","native_decide","unsafe","axiom","by_contra","Nat.find","Classical.choose"])yes("forbidden."+token,!new RegExp("\\b"+token.replaceAll(".","\\.")+"\\b").test(sourceMask));
 same("import.exact",source.split("\n")[0],"import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda");
 yes("source.autoImplicit",source.includes("set_option autoImplicit false"));
 yes("source.async",source.includes("set_option Elab.async false"));
 for(const r of ["PUBLIC","FULL"]){yes(r+".autoImplicit",req(r).includes("set_option autoImplicit false"));yes(r+".async",req(r).includes("set_option Elab.async false"));}
 const sup=obj("SUPPLY"),scope=api.scope,execution=api.execution;
 same("supply.source",sup.source,api.source);
 same("supply.original17.binders",sup.original17.binders,end.binders);same("supply.original17.args",sup.original17.args,end.args);
 same("supply.original17.parent",sup.original17.whole_parent_type,pe.type);same("supply.original17.selected",sup.original17.selected_type,end.type);
 same("supply.point",sup.predicate.whole_body,point.body);same("supply.quantified",sup.quantified_endpoint.whole_body,data.body);
 same("supply.point_fields",sup.predicate.outer_fields,["EighteenPriorEightOneZeroLambdaAt L W P J a r u v q h p g b c e f i s j","carry c (L - (s - 7)) = 1"]);
 same("supply.owner_count",sup.owner_contracts.length,36);
 for(const c of sup.owner_contracts){const d=must(used,x=>x.name===c.name&&x.owner===c.owner,"supply "+c.name);for(const f of ["name","qualified","owner","header","body"])same("supply.owner."+c.name+"."+f,c[f],d[f]);}
 same("supply.rejected",sup.rejected_mode,{lambda:0,beta:1,rho:0,A:9,B:9,C:9,E:4,index:"s-7"});
 same("supply.survivor",sup.remaining_modes,[{lambda:0,beta:1,rho:1,A:9,B:9,C:14,E:7}]);
 same("supply.deep",sup.deep_actual_ports,{R:[1,1],U_ordinary:0,index:"s-6"});
 same("scope.parent",scope.whole_R465_first,true);
 same("scope.original17",scope.original17_binders_literal,true);same("scope.rows",scope.original_rows_count_exit_guards_unchanged,true);
 for(const key of ["new_caller_premise","new_transport"])same("scope."+key,scope[key],false);
 for(const key of ["no_recurrence_claim","no_R9_interface_cast","no_new_original_history_witness","no_global_orbit_claim"])same("scope."+key,scope[key],true);
 same("scope.relation",scope.new_relation,"rho=1, with inherited lambda=0 and beta=1");
 same("scope.rho",scope.actual_rho,"carry c (L - (s - 7))");
 same("supply.scope",sup.scope,scope);same("supply.execution",sup.execution,execution);
 const consumer=obj("CONSUMERS");
 same("consumer.source",consumer.source,api.source);same("consumer.remaining",consumer.actual_remaining,sup.remaining_modes);
 same("consumer.no_traversal",consumer.no_fresh_traversal,true);same("consumer.no_global",consumer.no_global_cycle_or_descent_claim,true);
 same("consumer.delta_retained",consumer.unmodified_alternatives[2],"Both inherited delta values until a genuine actual map narrows them");
 const sym=obj("SYMBOLIC"),sum=terms=>{const r={};for(const t of terms)for(const[k,v]of Object.entries(t))r[k]=(r[k]||0)+v;return Object.fromEntries(Object.entries(r).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));};
 same("symbolic.source",sym.source,api.source);same("symbolic.count",sym.equations.length,6);
 for(const e of sym.equations){same("symbolic."+e.name+".computed",sum(e.inputs),e.expected);same("symbolic."+e.name+".saved",e.actual,e.expected);same("symbolic."+e.name+".pass",e.pass,true);}
 const equations=Object.fromEntries(sym.equations.map(x=>[x.name,x]));
 same("symbolic.F.exact",equations.F_GROWTH_SHARED_DELTA.expected,sum([{E_y:1,betaF_x:10,F_x:-1,alphaF_y:-1,const:-2}]));
 same("symbolic.A.exact",equations.A_GROWTH_R18.expected,sum([{R_z:1,const:-18}]));
 same("symbolic.R.exact",equations.R_CELL_U_LOWER.expected,sum([{U_z:1,alphaR_z:-1,const:-17}]));
 const deps=obj("DEPENDENCIES"),pc=obj("PARENT_COMPLETE"),pr=obj("PARENT_RECEIPT");
 same("dependency.parent.source",deps.parent.source,H.ident(req("PARENT_SOURCE")));same("dependency.parent.api",deps.parent.api,H.ident(req("PARENT_API")));
 same("dependency.parent.complete",deps.parent.complete,H.ident(req("PARENT_COMPLETE")));same("dependency.parent.receipt",deps.parent.receipt,H.ident(req("PARENT_RECEIPT")));
 same("dependency.parent.pending",deps.parent.independent_peer,"R465_QUEUED_AT_CONSTRUCTION");same("dependency.parent.receipt_join",pr.complete,deps.parent.complete);
 same("dependency.parent.members",deps.parent.members.length,pc.members.length);
 for(let n=0;n<pc.members.length;n++){const m=pc.members[n];same("dependency.parent.member."+n,H.ident(m.body),m.identity);same("dependency.parent.join."+n,deps.parent.members[n].identity,m.identity);}
 const cp=obj("R464_PEER_COMPLETE"),dr=obj("R464_PEER_RECEIPT"),dd=obj("R464_PEER_DECISION"),dp=deps.closed_R464_peer;
 same("dependency.R464.complete",dp.complete,H.ident(req("R464_PEER_COMPLETE")));same("dependency.R464.decision",dp.decision,H.ident(req("R464_PEER_DECISION")));same("dependency.R464.receipt",dp.receipt,H.ident(req("R464_PEER_RECEIPT")));
 same("dependency.R464.selected",dd.selected.source,H.ident(req("R464_SOURCE")));same("dependency.R464.receipt_complete",dr.complete,dp.complete);same("dependency.R464.receipt_decision",dr.decision,dp.decision);same("dependency.R464.member_count",dp.members.length,cp.members.length);
 for(let n=0;n<cp.members.length;n++){const m=cp.members[n];same("dependency.R464.member."+n,H.ident(m.body),m.identity);same("dependency.R464.join."+n,dp.members[n].identity,m.identity);same("dependency.R464.role."+n,dp.members[n].role,m.role);}
 for(const d of deps.source_owner_readback)same("dependency.owner."+d.role,d.identity,H.ident(req(d.role)));
 const history=obj("HISTORY");same("history.source",history.source,api.source);same("history.status",history.status,"SOURCE_UNCHANGED_NO_CANDIDATE_CORRECTION");
 const argument=obj("ARGUMENT");same("argument.source",argument.source,api.source);same("argument.symbolic",argument.symbolic_certificate,H.ident(req("SYMBOLIC")));
 const topics=argument.topics;same("topics.count",topics.length,36);
 for(const [k,v]of Object.entries(execution))same("execution."+k,v,0);
 const failures=checks.filter(c=>!c.pass);
 return{schema:"R466_REPRODUCIBLE_SOURCE_REPORT_V1",status:failures.length?"FAILED_SOURCE_DATA_COMPARISONS":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",selection:{source:api.source,public:api.public,full:api.full},counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,own_contracts:9,public_contracts:4,private_contracts:5,imported_contracts:337,total_contracts:346,direct_owner_contracts:ownerCount,direct_owners:manifest.direct_owner_roles.length,inputs:manifest.inputs.length,topics:topics.length,public:[4,72,2],full:[615,6940,354]},topics,checks,failures,execution:{javascript_source_data_check:true,lean:0,native:0,host:0,provider:0,ref:0,enumeration:0},scope};
};