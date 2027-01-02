function verifyWorking(sources,audits,A,H,diagnostic) {
const checks=[];const check=(name,passed)=>checks.push({name,passed:!!passed});
for(let k=0;k<sources.length;k++){
const source=sources[k],audit=audits[k],decl=A.declarations(source);
check("source"+k+":noholes",!/\b(sorry|admit|axiom|native_decide)\b/.test(A.mask(source)));
check("source"+k+":noautomaticimplicit",source.includes("set_option autoImplicit false"));
check("source"+k+":sequentialelaboration",source.includes("set_option Elab.async false"));
for(const d of decl.filter(x=>!x.private)){
check(d.name+":fulltype",audit.includes("example"+d.raw_type+" :="));
check(d.name+":fullapplication",audit.includes(d.owner+" "+A.binders(d.raw_type).arguments.join(" ")));
check(d.name+":axiomquery",source.includes("#print axioms "+d.owner)&&audit.includes("#print axioms "+d.owner));
}
}
const guard=A.declarations(sources[0])[0],generic=A.declarations(sources[1]).find(d=>!d.private),helper=A.declarations(sources[1]).find(d=>d.private);
check("guardninecallers",A.binders(guard.raw_type).arguments.length===9);
check("genericfourteencallers",A.binders(generic.raw_type).arguments.length===14);
check("helpertwentyfivecallers",A.binders(helper.raw_type).arguments.length===25);
check("helperfulltype",audits[1].includes("example"+helper.raw_type+" :="));
check("helperfullapplication",audits[1].includes("auditSeventeenFiveOwn[sixth_join] "+A.binders(helper.raw_type).arguments.join(" ")));
check("sameoriginalreturn",generic.raw_type.includes("(rows : ReturnRows K W L S P R Q B)")&&generic.raw_type.includes("(event : ReturnInteriorAt K W S P R Q 2)"));
check("conditionalupperboundretained",generic.raw_type.includes("(small : S 5≤9)"));
check("originalguardkept",sources[1].includes("(guards 3 (by omega))"));
check("actualcutarguments",sources[1].includes("exact sixth_join (S 5) (carry S (K-5)) (carry S (K-6))"));
check("neutralcarryfifthretained",sources[0].includes("have nextReflectedFive")&&sources[0].includes("have reflectedFive"));
check("localenumerationcount",diagnostic.tested===160&&diagnostic.witnesses.length===8);
check("localenumerationvalues",diagnostic.witnesses.every(x=>(x.s===0||x.s===2)&&x.b===9&&x.ph6===1));
check("bothlocalsurvivors",diagnostic.witnesses.some(x=>x.s===0)&&diagnostic.witnesses.some(x=>x.s===2));
return{schema:"p196-root95-seventeen-five-working-static-v1",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,pins:sources.map((s,i)=>({source:H(s),audit:H(audits[i])})),native:"NOT_RUN",qualification:"Source and exact-type checks only. The finite local projection is necessary-equation evidence, not a full ReturnRows witness, kernel proof or exclusion of the actual196 frontier."};
}
