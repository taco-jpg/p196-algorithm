function reviewHighOneReentry(I,pins){
 const {H,P}=Function(I.ROOT_HELPER)(),api=JSON.parse(I.API),inv=JSON.parse(I.INVERSE),checks=[],contracts=[];
 const eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b)});
 const ck=(id,a)=>checks.push({id,pass:!!a});
 const clean=s=>s.slice(0,P.scanLean(s).trimEnd().length).trimEnd();
 const norm=s=>P.scanLean(s).replace(/exact @/g,"exact ").replace(/\s+/g," ").trim();
 const count=s=>{const bs=P.assertionBlocks(s);return [bs.length,bs.reduce((n,b)=>{const h=P.scanLean(b).split(":=")[0].replace(/^example\s*/,"");return n+P.binderArgs(h.slice(0,P.topColon(h))).length},0),bs.filter(b=>{const s=P.scanLean(b),p=s.slice(s.indexOf(":=")+2);return /\brfl\b/.test(p)||/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(p)}).length]};
 const sourceByPin=new Map();
 for(const [role,pin]of Object.entries(pins)){eq("input."+role,H.ident(I[role]),pin);sourceByPin.set(pin.git_blob,I[role]);}
 const ownNames=[...P.scanLean(I.SOURCE).matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_][A-Za-z0-9_']*)/gm)].map(x=>x[1]);
 eq("own.declaration.names",ownNames,api.declarations.map(d=>d.name));
 for(const [group,ds]of [["own",api.declarations],["used",api.used_contracts]])for(const d of ds){
   const src=sourceByPin.get(d.owner);ck(group+"."+d.name+".owner",typeof src==="string");if(typeof src!=="string")continue;
   const x=P.apiDecl(src,d.name,d.owner,d.kind);x.body=clean(x.body);x.declaration=clean(x.declaration);
   contracts.push({group,...x,owner_identity:H.ident(src)});
   for(const field of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"])eq(group+"."+d.name+"."+field,x[field],d[field]);
 }
 const pubds=api.declarations.filter(d=>!d.header.startsWith("private "));
 eq("own.count",api.declarations.length,17);eq("own.public",pubds.length,5);eq("own.private",api.declarations.length-pubds.length,12);eq("used.count",api.used_contracts.length,51);
 for(const d of api.copied_private){
   const old=P.apiDecl(sourceByPin.get(d.owner.git_blob),d.name,d.owner.git_blob),own=P.apiDecl(I.SOURCE,d.name,api.selected.source.git_blob);
   eq("copy."+d.name+".own",clean(own.declaration),d.declaration);eq("copy."+d.name+".donor",clean(old.declaration),d.declaration);eq("copy."+d.name+".identity",H.ident(d.declaration),d.identity);
 }
 eq("copies.count",api.copied_private.length,11);
 const pub=P.assertionBlocks(I.PUBLIC),full=P.assertionBlocks(I.FULL),parent=P.assertionBlocks(I.PARENT_FULL),second=P.assertionBlocks(I.VARIABLE_FULL);
 eq("audit.public.inventory",count(I.PUBLIC),[5,83,2]);eq("audit.full.inventory",count(I.FULL),[382,3602,214]);eq("audit.parent.inventory",count(I.PARENT_FULL),[373,3451,210]);eq("audit.second.inventory",count(I.VARIABLE_FULL),[324,2817,181]);
 parent.forEach((b,i)=>eq("audit.parent.literal."+i,full[i],b));
 const parentSet=new Set(parent),missing=second.filter(x=>!parentSet.has(x)),common=second.filter(x=>parentSet.has(x));
 eq("audit.union.common",common.length,320);eq("audit.union.missing",missing.length,4);
 missing.forEach((b,i)=>eq("audit.union.append."+i,full[parent.length+i],b));
 pubds.forEach((d,i)=>{eq("audit.public.statement."+d.name,norm(pub[i]),norm(P.publicExample(d)));eq("audit.own.append."+d.name,full[parent.length+missing.length+i],pub[i]);eq("audit.own.axiom-query."+d.name,(I.PUBLIC.match(new RegExp("^#print axioms "+d.qualified.replace(/\./g,"\\.")+"$","gm"))||[]).length,1);});
 const fullQueries=[...I.FULL.matchAll(/^#print axioms ([A-Za-z0-9_.']+)$/gm)].map(x=>x[1]);
 eq("audit.axiom.queries",fullQueries.length,382);eq("audit.axiom.unique",new Set(fullQueries).size,382);
 for(const d of api.used_contracts){const ix=fullQueries.indexOf(d.qualified);ck("audit.used.present."+d.name,ix>=0);if(ix>=0)eq("audit.used.complete."+d.name,norm(full[ix]),norm(P.publicExample(d)));}
 const generated=Function(I.GENERATOR)()(I);eq("generator.public",generated.PUBLIC,I.PUBLIC);eq("generator.full",generated.FULL,I.FULL);
 eq("inverse.source.create",inv.source.postimage.content,I.SOURCE);eq("inverse.source.empty",inv.source.preimage.content,"");
 eq("inverse.audit.forward",inv.audit.inverse.prefix+I.PARENT_FULL+inv.audit.inverse.suffix,I.FULL);eq("inverse.audit.reverse",I.FULL.slice(inv.audit.inverse.prefix.length,I.FULL.length-inv.audit.inverse.suffix.length),I.PARENT_FULL);
 const c=api.primitive_carry;eq("primitive.owner",H.ident(I.FOUNDATION),c.source);eq("primitive.offset",I.FOUNDATION.slice(c.offset_utf16,c.end_utf16),c.declaration);eq("primitive.identity",H.ident(c.declaration),c.identity);ck("primitive.correct.namespace",I.FOUNDATION.slice(0,c.offset_utf16).lastIndexOf("namespace DecimalDigits")>I.FOUNDATION.slice(0,c.offset_utf16).lastIndexOf("end DecimalDigits"));
 const decl=n=>P.apiDecl(I.SOURCE,n,api.selected.source.git_blob),hist=decl("one_history_next"),data=decl("HighOneNextData"),restriction=decl("HighOneReentryRestriction"),refine=decl("refine_high_one_with_reentry");
 ck("history.first.retained",data.body.startsWith("HighOneHistoryData W P q h p g u v s j ∧"));
 ck("history.middle.actual.a0",norm(data.body).includes("OneTenMiddleAt W P q h p g u v (s + 1) 0 (carry u (s + 1)) (carry v (s + 1))"));
 ck("history.room.derived.before.helper",hist.body.indexOf("have nextRoom : s + 2 < W")<hist.body.indexOf("have bridge := one_return_from_middle"));
 ck("history.middle.from.retained.compatibility",hist.body.includes("rcases returned.1.2.2 with direct | rest"));
 ck("history.wrong.phases.rejected",hist.body.includes("have vOne := tenMiddle.1")&&hist.body.includes("highMiddle.2.2.2.2.2.1"));
 ck("history.actual.u.reflected",hist.body.includes("simpa only [uReflected, Nat.sub_self] using state"));
 eq("history.middle.helper.once",(hist.body.match(/\bone_return_from_middle\b/g)||[]).length,1);
 ck("history.exit.same",hist.body.includes("have exited := returned.2.1"));ck("history.before.same",hist.body.includes("have before := returned.2.2.1"));
 ck("history.terminal.full",data.body.includes("s + 2 = j ∧ GrowingCoupledLowExit W P q h p g (s + 2)"));
 ck("history.continued.full",data.body.includes("s + 2 < j ∧ GrowingCoupledNineAt W P q h p g (s + 2)"));
 ck("history.conditional.next10",data.body.includes("(q (s + 2) = 10 →"));ck("history.next10.not.assumed",!hist.binders.includes("nextTen")&&!hist.binders.includes("q (s + 2) = 10"));
 ck("history.original.return.retained",data.body.includes("OneTenReturnAt W P q h p g u v (s + 2) 0"));
 ck("history.actual.phase.a1",norm(data.body).includes("OneTenPhaseAt W P q h p g u v (s + 2) 1 (carry u (W - (s + 2))) (carry v (W - (s + 2)))"));
 ck("history.phase.from.return.arms",hist.body.includes("rcases originalReturn with ⟨_eight, state⟩ | ⟨_seventeen, state⟩"));
 ck("history.phase.actual.cuts",hist.body.includes("have outerU := state.2.2.2.2.2.2.2.1")&&hist.body.includes("have outerV := state.2.2.2.2.2.2.2.2.1"));
 ck("history.strict.from.actual9.low",hist.body.includes("have gNine : g (s + 2) = 9")&&hist.body.includes("have exitSmall : g j ≤ 4"));
 ck("history.beforeNext.original",hist.body.includes("exact before t (by omega) upper"));
 eq("history.variable.transport.once",(hist.body.match(/\bone_ten_to_existing_exit\b/g)||[]).length,1);
 ck("history.complete.transport.outputs",hist.body.includes("exact ⟨strict, originalReturn, phase, transported.1, transported.2⟩"));
 ck("restriction.same.count",/^∀ highCount, 0 < highCount → i \+ 2 \* highCount ≤ j →/.test(restriction.body));
 ck("restriction.complete.walk",restriction.body.includes("HighDirectFlatWalk W P q h p g u v i j highCount"));
 ck("restriction.Q1.guard",restriction.body.includes("q (i + 2 * highCount) = 1 →"));
 ck("refinement.same.supplier",refine.body.includes("data.2 highCount positive bounded walk one"));
 ck("refinement.whole.input.retained",refine.body.includes("refine ⟨data, ?_⟩"));
 for(const [n,pn]of [["high_ten_with_one_reentry","high_ten_with_one_return"],["direct_flat_high_with_one_reentry","direct_flat_high_with_one_return"]]){
   const d=decl(n),old=P.apiDecl(I.Q1_PARENT,pn,H.ident(I.Q1_PARENT).git_blob);
   eq("adapter."+n+".literal.binders",d.binders,old.binders);eq("adapter."+n+".arity",d.arity,22);
   ck("adapter."+n+".whole.parent.first",norm(d.type).startsWith("("+norm(old.type)+") ∧"));
   eq("adapter."+n+".parent.once",(d.body.match(new RegExp("\\b"+pn+"\\b","g"))||[]).length,1);
 }
 const sourceCode=P.scanLean(I.SOURCE);
 ck("source.no.unproved.or.native",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|run_tac|run_cmd)\b/.test(sourceCode));
 eq("source.imports",[...sourceCode.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighOneReturn","P196.Direct196Nongrowth.TwoEntryTenOneVariableTransport"]);
 const report={schema:"P196.MANAGER365.Q1_REENTRY_INDEPENDENT_SOURCE_REPORT.v1",status:"SOURCE_API_SCOPE_PASS_ONLY_UNCOMPILED",source:H.ident(I.SOURCE),public_inventory:count(I.PUBLIC),full_inventory:count(I.FULL),contract_count:contracts.length,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
 return {report,contracts:{schema:"P196.MANAGER365.Q1_REENTRY_FULL_CONTRACTS.v1",source:H.ident(I.SOURCE),contracts}};
}