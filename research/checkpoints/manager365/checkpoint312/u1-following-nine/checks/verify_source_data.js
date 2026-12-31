function verify(I,H,A){
 const checks=[];const c=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 for(const[k,o]of Object.entries(I.objects))c("identity:"+k,JSON.stringify(H.ident(o.body))===JSON.stringify(o.identity));
 for(const d of I.API.public){
  const source=d.owner.git_blob===I.objects.raw.identity.git_blob?I.objects.raw:I.objects.actual;
  const literal=A.apiDecl(source.body,d.name,source.identity);
  c("full declaration:"+d.name,literal.declaration===d.declaration);
  c("full imported example:"+d.name,I.objects.publicAudit.body.includes(A.publicExample(d)));
  c("full axiom query:"+d.name,I.objects.fullAudit.body.includes("#print axioms "+d.qualified));
  c("ordered complete binders:"+d.name,JSON.stringify(literal.args)===JSON.stringify(d.args));
 }
 for(const x of I.API.private_copies){c("literal private donor:"+x.selected.name,x.selected.declaration===x.donor.declaration);c("source contains private copy:"+x.selected.name,I.objects.raw.body.includes(x.donor.declaration));}
 const imported=I.API.additional_imported[0];
 c("guarded_r_column exact owner",A.apiDecl(I.objects.firstReturn.body,imported.name,imported.owner).declaration===imported.declaration);
 c("guarded_r_column full application",I.objects.additionalAudit.body.includes(A.publicExample(imported)));
 const parentAt=A.apiDecl(I.objects.parentActual.body,"TenAcceptedPrefixAt"),parentHistory=A.apiDecl(I.objects.parentActual.body,"ActualTenAcceptedPrefixHistory");
 const at=A.apiDecl(I.objects.actual.body,"TenOneExitAt"),history=A.apiDecl(I.objects.actual.body,"ActualTenOneExitHistory");
 c("whole old At body",at.body.includes(parentAt.body));
 c("whole old Actual body",history.body.includes(parentHistory.body));
 c("old At first",at.body.startsWith("TenAcceptedPrefixAt t W P w d p g ∧"));
 c("old Actual first",history.body.startsWith("ActualTenAcceptedPrefixHistory t P d p g ∧"));
 c("old actual a prefix retained",at.body.includes("8 ≤ L ∧ wordPrefix (columnSum a L) 4 = [10,18,9,12]"));
 c("u1 guard inside same u",at.body.endsWith("∧ (columnSum w W 4 = 17 → columnSum u U 5 = 1 →\n            OneExitReturnData W P (columnSum w W) (columnSum d P) p g)"));
 c("original nine unchanged",A.apiDecl(I.objects.actual.body,"retain_same_one_exit").binders===A.apiDecl(I.objects.parentActual.body,"retain_same_accepted_prefix").binders);
 c("one parent call",I.objects.actual.body.split("have parent := retain_same_accepted_prefix").length===2);
 function pattern(decl,start){const p=decl.indexOf(start);if(p<0)throw Error(start);const l=decl.indexOf("⟨",p),r=decl.indexOf("⟩",l);return decl.slice(l+1,r).split(",").map(s=>s.trim());}
 const enrich=A.apiDecl(I.objects.actual.body,"enrich_same_one_exit").declaration;
 const args=pattern(enrich,"rcases history with");
 const ret=pattern(enrich,"  exact ⟨retained,");
 c("SAME enrichment field join",JSON.stringify(ret)===JSON.stringify(["retained",...args,"one"]),{old_fields:args.length,new_fields:ret.length});
 const supply=A.apiDecl(I.objects.actual.body,"retain_same_one_exit").declaration;
 const args2=pattern(supply,"rcases selected with");
 const ret2=pattern(supply,"  exact ⟨parent,");
 c("SAME original caller field join",JSON.stringify(ret2)===JSON.stringify(["parent",...args2,"enrich"]),{old_fields:args2.length,new_fields:ret2.length});
 c("room internal from same widths",enrich.includes("have sameMU : M = U := ports.1")&&enrich.includes("have sameLM : L + 1 = M := ports.2.2.2.1")&&enrich.includes("have room : 6 < W := by omega"));
 c("same retained small and continued",enrich.includes("(small q17).2 (continued q17) u1"));
 const raw=I.objects.raw.body,actual=I.objects.actual.body;
 for(const fragment of[
 "carry h (P - (j + 1)) = 0","carry p (P - (j + 1)) = 0",
 "carry g j = 0 ∧ carry g (j + 1) = 0",
 "carry g (P - j) = carry g (P - (j + 1))",
 "q i + q j = 9","q i + q j = 18",
 "nextColumns g P j = g i + 9 + carry g (P - j)",
 "carry (nextColumns g P) j = 1 ∧ GuardedRColumn P g j",
 "∀ returnIndex, FirstGReturn P g i returnIndex → i + 2 ≤ returnIndex"
 ])c("true-port conclusion:"+fragment,raw.includes(fragment));
 c("no claimed old phase",!A.apiDecl(raw,"LowExitFollowingNine").body.includes("NineBandAt"));
 c("explicit let delimiter",A.apiDecl(raw,"LowExitFollowingNine").body.startsWith("let j := i + 1;"));
 c("same supplied exit",actual.includes("have supplied := continued.2 k returnIndex hk exitAt before first"));
 c("same supplied first return",actual.includes("have atFive := supplied.1 u1 qcases"));
 c("same supplied post return",actual.includes("simpa only [atFive.1] using supplied.2.2"));
 c("no new return choice",!actual.includes("Classical.choose")&&!actual.includes("Nat.find"));
 c("public count",I.API.public.length===9&&I.API.public.reduce((n,d)=>n+d.arity,0)===74);
 c("full query count",[...I.objects.fullAudit.body.matchAll(/^#print axioms\b/gm)].length===192);
 c("full example count",[...I.objects.fullAudit.body.matchAll(/^example\b/gm)].length===192);
 c("full hoisted exact audit",A.combine([I.objects.parentFull.body,I.objects.publicAudit.body,I.objects.additionalAudit.body])===I.objects.fullAudit.body);
 c("no admissions or unproved escape",!A.scanLean(raw+"\n"+actual).match(/\b(?:sorry|admit|axiom|native_decide)\b/));
 c("no new original clock",I.API.original_nine===A.apiDecl(actual,"retain_same_one_exit").binders);
 c("source-only",I.API.status==="SOURCE_ONLY_UNCOMPILED");
 return {schema:"p196.same-ten-one-exit.checks.v1",status:checks.every(x=>x.pass)?"PASS_DATA_SOURCE_ONLY":"FAIL_DATA",passed:checks.filter(x=>x.pass).length,total:checks.length,checks};
}