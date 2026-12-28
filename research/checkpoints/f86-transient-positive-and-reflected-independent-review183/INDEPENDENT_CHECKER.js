function verifyTransientDeltas(input,parse,H,F){
 const p=input.positive,r=input.reflected,t=input.templates,checks=[],details=[];
 const check=(name,pass)=>checks.push({name,pass:!!pass});
 for(const [name,v]of Object.entries(input.templateBindings))check("Definition body bound "+name,v.found);
 for(const [name,pin]of Object.entries(input.zeroPins)){const s=p["reference/Parent/"+name.split("/").at(-1)];check("Genuine zero-peer source "+name,F.fingerprint(s).git_blob_sha1===pin.git_blob_sha1);}
 for(const [name,v]of Object.entries(p).filter(([n])=>/^draft\/.*\.lean$/.test(n))){const ref=r["reference/Parent/"+name.split("/").at(-1)];check("Reflected parent exact "+name,ref===v);}
 const groups=[
 {b:p,ns:"HeadTenTransientPositiveReturn",src:"draft/HeadTenTransientPositiveReturn.lean",audit:"draft/HeadTenTransientPositiveReturnAudit.lean",arities:[10,10,11,31]},
 {b:p,ns:"SeventeenOneU26OneTransientPositiveReturn",src:"draft/SeventeenOneU26OneTransientPositiveReturn.lean",audit:"draft/SeventeenOneU26OneTransientPositiveReturnAudit.lean",arities:[50]},
 {b:r,ns:"HeadTenTransientReflectedCarries",src:"draft/HeadTenTransientReflectedCarries.lean",audit:"draft/HeadTenTransientReflectedCarriesAudit.lean",arities:[13,13,12,13,31]},
 {b:r,ns:"SeventeenOneU26OneTransientReflectedCarries",src:"draft/SeventeenOneU26OneTransientReflectedCarries.lean",audit:"draft/SeventeenOneU26OneTransientReflectedCarriesAudit.lean",arities:[50]}
 ];
 for(const g of groups){
 const source=g.b[g.src],audit=g.b[g.audit],names=[...source.matchAll(/^theorem\s+(\S+)/gm)].map(x=>x[1]);
 check(g.ns+" declared public arities",JSON.stringify(names.map(n=>parse(source,n).arity))===JSON.stringify(g.arities));
 check(g.ns+" no placeholder or axiom declaration",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(source));
 check(g.ns+" strict elaboration options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
 for(let j=0;j<names.length;j++){
 const n=names[j],s=parse(source,n),a=parse(audit,"literal_"+n);
 check(n+" literal arity",a.arity===s.arity);
 check(n+" complete expanded literal telescope",H.canon(H.expand(s.telescope,t))===H.canon(a.telescope));
 check(n+" ordered direct application",H.canon(a.body)===H.canon("by exact P196.Research."+g.ns+"."+n+" "+s.binders.join(" ")));
 check(n+" source axiom query",audit.includes("#print axioms P196.Research."+g.ns+"."+n));
 check(n+" literal axiom query",audit.includes("#print axioms P196.Research."+g.ns+"Literal.literal_"+n));
 if(j<names.length-1)check(n+" complete expanded conclusion",H.canon(H.expand(s.conclusion,t))===H.canon(a.conclusion));
 details.push({module:g.ns,declaration:n,arity:s.arity,source_telescope:F.fingerprint(s.telescope),source_conclusion:F.fingerprint(s.conclusion),literal_telescope:F.fingerprint(a.telescope),literal_conclusion:F.fingerprint(a.conclusion),proof:F.fingerprint(s.body)});
 }
 }

 const pairs=[
 [p,"draft/HeadTenTransientPositiveReturn","same_complete_phase_b_zero_one_positive_return","reference/Parent/OneEightLow111LowerReturn","same_complete_phase_b_low111_zero_lower_return"],
 [p,"draft/SeventeenOneU26OneTransientPositiveReturn","same_u26_one_phase_b_zero_one_positive_return","reference/Parent/SeventeenOneU26OneLow111LowerReturn","same_u26_one_phase_b_low111_zero_lower_return"],
 [r,"draft/HeadTenTransientReflectedCarries","same_complete_phase_b_transient_reflected_carries","reference/Parent/HeadTenTransientPositiveReturn","same_complete_phase_b_zero_one_positive_return"],
 [r,"draft/SeventeenOneU26OneTransientReflectedCarries","same_u26_one_phase_b_transient_reflected_carries","reference/Parent/SeventeenOneU26OneTransientPositiveReturn","same_u26_one_phase_b_zero_one_positive_return"]
 ];
 const joins=[];
 for(const [b,newFile,newName,oldFile,oldName]of pairs){
 const s=H.wrappers(b[newFile+".lean"],newName,b[oldFile+".lean"],oldName,check,newName+" source");
 const a=H.wrappers(b[newFile+"Audit.lean"],"literal_"+newName,b[oldFile+"Audit.lean"],"literal_"+oldName,check,newName+" literal");
 check(newName+" complete appended property expanded",H.canon(H.expand(s.property,t))===H.canon(a.property));
 check(newName+" retained leading/later counts",s.arity===50?s.leading===12&&s.later===5:s.leading===0&&s.later===0);
 check(newName+" SAME j proof projection",s.source.body.includes("obtain ⟨j,witness⟩ := previous.2"));
 check(newName+" SAME exit proof projection",s.source.body.includes("obtain ⟨exit,exitData⟩ := witness.2 phaseB firstFourteen secondFourteen"));
 joins.push({declaration:newName,arity:s.arity,leading:s.leading,later:s.later,new_property:F.fingerprint(s.property),expanded_property:F.fingerprint(a.property)});
 }
 return{schema:1,status:checks.every(x=>x.pass)?"PASS_CURRENT_INDEPENDENT_STATIC_REVIEW":"CURRENT_REVIEW_CHECK_FAILURE",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,details,joins,author_suite_runs:0,old_suite_runs:0,native_runs:0};
}
