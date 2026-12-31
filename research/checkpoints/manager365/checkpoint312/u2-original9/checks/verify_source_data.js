function verify(I,H,A,B){
 const checks=[];const c=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 for(const[k,x]of Object.entries(I.objects))c("identity:"+k,JSON.stringify(H.ident(x.body))===JSON.stringify(x.identity));
 const source=I.objects.actual.body,parent=I.objects.parentActual.body;
 for(const d of I.API.public){
  const owner=d.owner.git_blob===I.objects.actual.identity.git_blob?I.objects.actual:I.objects.core;
  const actual=A.apiDecl(owner.body,d.name,owner.identity);
  c("full public declaration:"+d.name,actual.declaration===d.declaration);
  c("full ordered arguments:"+d.name,JSON.stringify(actual.args)===JSON.stringify(d.args));
  const norm=x=>x.replace(/\s+/g," ").trim();
  c("complete public assertion:"+d.name,B(I.objects.publicAudit.body).filter(b=>norm(b)===norm(A.publicExample(d))).length===1);
  c("public axiom query:"+d.name,I.objects.publicAudit.body.split("#print axioms "+d.qualified).length===2);
 }
 const imported=I.API.additional_imported[0];
 c("SameNongrowingFourStep owner",A.apiDecl(I.objects.sameStepOwner.body,imported.name).declaration===imported.declaration);
 c("SameNongrowingFourStep full body audit",I.objects.additionalAudit.body.includes(A.publicExample(imported)));
 c("SameNongrowingFourStep clock",imported.body.includes("Canonical (orbit 196 (t-1)) e K"));
 c("SameNongrowingFourStep complete map",imported.body.includes("(∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i)"));
 c("SameNongrowingFourStep same width",imported.body.includes("K = L"));
 const at=A.apiDecl(source,"TenTwoAcceptedPortsAt"),history=A.apiDecl(source,"ActualTenTwoAcceptedPortsHistory");
 const oldAt=A.apiDecl(parent,"TenAcceptedPrefixAt"),oldHistory=A.apiDecl(parent,"ActualTenAcceptedPrefixHistory");
 c("whole old At body retained",at.body.includes(oldAt.body));
 c("whole old Actual body retained",history.body.includes(oldHistory.body));
 c("old At result first",at.body.startsWith("TenAcceptedPrefixAt t W P w d p g ∧"));
 c("old Actual result first",history.body.startsWith("ActualTenAcceptedPrefixHistory t P d p g ∧"));
 c("same-a conditional tail",at.body.endsWith("(columnSum w W 4 = 17 → columnSum u U 5 = 2 →\n            wordPrefix (columnSum a L) 6 = [10,18,9,12,1,9] ∧\n            ActualAcceptedSixHistory (t - 9) L a)"));
 c("same-w actual conditional tail",history.body.endsWith("(columnSum w W 3 = 10 → TenTwoAcceptedPortsAt t W P w d p g)"));
 const enrich=A.apiDecl(source,"enrich_same_two_accepted_ports"),supply=A.apiDecl(source,"retain_same_two_accepted_ports");
 const oldSupply=A.apiDecl(parent,"retain_same_accepted_prefix");
 c("original nine binders literal",supply.binders===oldSupply.binders);
 c("original nine argument order",JSON.stringify(supply.args)===JSON.stringify(oldSupply.args)&&supply.arity===9);
 c("no extra original guard",!supply.binders.includes("q17")&&!supply.binders.includes("u2")&&!supply.binders.includes("aWide"));
 c("exact one parent invocation",source.split("have parent := retain_same_accepted_prefix t P d p g ht old fourth start").length===2);
 function tuple(d,marker){const n=d.indexOf(marker);if(n<0)throw Error(marker);const l=d.indexOf("⟨",n),r=d.indexOf("⟩",l);return d.slice(l+1,r).split(",").map(x=>x.trim());}
 const oldFields=tuple(enrich.declaration,"rcases history with"),newFields=tuple(enrich.declaration,"  exact ⟨retained,");
 c("every SAME ancestry field restored",JSON.stringify(newFields)===JSON.stringify(["retained",...oldFields,"two"]),{old:oldFields.length,new:newFields.length});
 const callerFields=tuple(supply.declaration,"rcases selected with"),callerReturn=tuple(supply.declaration,"  exact ⟨parent,");
 c("every SAME original caller field restored",JSON.stringify(callerReturn)===JSON.stringify(["parent",...callerFields,"enrich"]),{old:callerFields.length,new:callerReturn.length});
 c("same a canonical field used",enrich.declaration.includes("a, L, ha, stepA, widthA, mapA, ports")&&enrich.declaration.includes("actual_accepted_six_history (t - 9) L a (by omega) ha six"));
 c("actual provider invoked exactly once",source.split("actual_accepted_six_history (t - 9)").length===2);
 c("no new canonical witness or predecessor selection",!source.includes("canonical_unique")&&!source.includes("previous_columns")&&!source.includes("Classical.choose")&&!source.includes("Nat.find"));
 c("q carry supplied by old disjunction",enrich.declaration.includes("rcases next with eight | seventeen")&&enrich.declaration.includes("exact seventeen.2.1"));
 c("r5 supplied by SAME small arm",enrich.declaration.includes("rcases (small q17).1 with one | two")&&enrich.declaration.includes("exact two.2.1"));
 c("a tail supplied by SAME GrowingTenJoin",enrich.declaration.includes("rcases joined.2.2.2.2.2.2 with zero | one")&&enrich.declaration.includes("rcases one.2.2.2 with low | high"));
 c("r5=10 alternative rejected",enrich.declaration.includes("have rTen := high.2.2.2\n          omega"));
 c("accepted a0..3 supply retained",at.body.includes("8 ≤ L ∧ wordPrefix (columnSum a L) 4 = [10,18,9,12]"));
 c("six-row construction exact",enrich.declaration.includes("rw [a0, a1, a2, a3, aTail.1, aTail.2]"));
 c("four correctly arityed list observations",(enrich.declaration.match(/s\.getD [0-3] 0\) aFixed/g)||[]).length===4&&!enrich.declaration.includes("s.getD 1 0 0"));
 c("width>=7 derived internally",enrich.declaration.includes("boundary, aWide, aFixed")&&enrich.declaration.includes("(t - 9) L a (by omega) ha six"));
 c("same old center and return context retained",at.body.includes("TenBoundaryPhaseAt t W P w d p g")&&at.body.includes("TenBoundaryData L W P (columnSum a L) (columnSum r M)"));
 c("q4=8 branch retained",at.body.includes("(columnSum w W 4 = 8 ∧"));
 c("u5=1 branch retained",at.body.includes("(columnSum u U 5 = 1 ∧ columnSum r M 5 = 10"));
 c("all other q3 branches retained",["= 1 ∧ columnSum d P 3 = 9","= 6 ∧ columnSum d P 3 = 14","= 15 ∧ columnSum d P 3 = 14","= 18 ∧ columnSum d P 3 = 17"].every(x=>history.body.includes(x)));
 c("no branch contradiction conclusion",!at.body.endsWith("False")&&!history.body.endsWith("False"));
 for(const rec of I.inverse.parent_constructions){
  c("parent reconstruction prefix:"+rec.name,rec.selected.body.startsWith(rec.prefix));
  c("parent reconstruction suffix:"+rec.name,rec.selected.body.endsWith(rec.suffix));
  c("exact inverse old body:"+rec.name,rec.selected.body.slice(rec.prefix.length,-rec.suffix.length)===rec.old.body&&rec.recovered_parent_body===rec.old.body);
 }
 for(const rec of I.inverse.additions)c("exact creation inverse:"+rec.path,rec.previous===null&&JSON.stringify(H.ident(rec.body))===JSON.stringify(rec.selected));
 c("original parent source unchanged",JSON.stringify(I.inverse.existing_sources_unchanged[0])===JSON.stringify(I.objects.parentActual.identity));
 c("reviewed core source unchanged",JSON.stringify(I.inverse.existing_sources_unchanged[1])===JSON.stringify(I.objects.core.identity));
 c("core audit unchanged",I.objects.coreAudit.identity.git_blob==="df4c30780bb131f435e582481a1a5526dc8eb677");
 c("public audit assembly exact",A.combine([I.objects.coreAudit.body,I.objects.actualAudit.body])===I.objects.publicAudit.body);
 c("full audit assembly exact",A.combine([I.objects.parentFull.body,I.objects.publicAudit.body,I.objects.additionalAudit.body])===I.objects.fullAudit.body);
 c("191 complete full assertions",B(I.objects.fullAudit.body).length===191);
 c("191 full axiom requests",(I.objects.fullAudit.body.match(/^#print axioms\b/gm)||[]).length===191);
 let argCount=0;
 for(const b of B(I.objects.fullAudit.body)){
  const p=A.topAssign(b),header=b.slice(0,p).replace(/^example\b/,"").trim(),q=A.topColon(header);
  argCount+=A.binderArgs(header.slice(0,q).trim()).length;
 }
 c("1409 complete ordered audit arguments",argCount===1409);
 c("public eight and57",I.API.public.length===8&&I.API.public.reduce((n,d)=>n+d.arity,0)===57);
 c("four public full-body assertions",I.API.public.filter(d=>d.kind==="def").length===4);
 c("two exact direct imports",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.Direct196Nongrowth.TwoEntryTenSeventeenTwoAcceptedAncestorPorts","P196.Direct196Nongrowth.TwoEntryActualTenAcceptedPrefix"]));
 c("autoImplicit remains false",source.includes("set_option autoImplicit false"));
 c("async remains false",source.includes("set_option Elab.async false"));
 c("no new resource override",!source.includes("set_option max"));
 c("no unproved escape",!/\b(?:sorry|admit|axiom|native_decide|implemented_by)\b/.test(A.scanLean(source)));
 c("source delimiters balanced",A.balanced(source));
 c("full audit delimiters balanced",A.balanced(I.objects.fullAudit.body));
 c("source-only status",I.API.status==="SOURCE_ONLY_UNCOMPILED");
 return{schema:"p196.agent392.u2-original-nine.checks.v1",status:checks.every(x=>x.pass)?"PASS_DATA_SOURCE_ONLY":"FAIL_DATA",passed:checks.filter(x=>x.pass).length,total:checks.length,checks};
}
