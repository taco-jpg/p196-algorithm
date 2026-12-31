function review(I,H){const out=[];const ck=(name,pass)=>out.push({name,pass:!!pass});const t=I.plan.targets[0],c=t.contracts[0],old=I.parent.targets[0].contracts[0];
ck("one public theorem",(I.source.match(/^theorem /gm)||[]).length===1);
ck("one private scalar theorem",(I.source.match(/^private theorem /gm)||[]).length===1);
ck("no proof escapes",!/\b(sorry|admit|axiom|native_decide)\b/.test(I.source));
for(const[role,raw,pin]of [["source",I.source,t.source],["full",I.full,t.audit],["imported",I.imported,t.imported_audit]])ck(role+" identity",JSON.stringify(H.pin(raw))===JSON.stringify(pin));
ck("complete source type",I.source.includes("theorem two_growth_earlier_cut\n    "+c.header+" := by"));
ck("complete full type/application",I.full.includes("example "+c.header+" :=\n  "+c.name+" "+c.arguments));
const p=old.header.indexOf(" :\n    r (i+1)=9");
ck("all old premises literal",c.header.startsWith(old.header.slice(0,p)));
ck("entire old result retained",c.header.includes("("+old.header.slice(p+3).trim()+") ∧"));
ck("same31 arguments",c.arguments===old.arguments);
ck("old theorem called once",(I.source.match(/have original := two_growth_four_nines /g)||[]).length===1);
ck("old conclusion retained",I.source.includes("have keepOriginal := original")&&I.source.includes("exact ⟨keepOriginal,jSeventeen,jNine"));
for(const field of ["j (i+1)=17","j (i+2)=9","h (i+2)=7","g (i+2)=16","carry j (i+2)=1","carry j (L-(i+2))=0","carry j (L-(i+3))=0","carry h (L+1-(i+3))=1"])ck("exact new field "+field,c.header.includes(field));
ck("same J remains growing",c.header.includes("growingJ : carry j L=1"));
ck("own H width retained",c.header.includes("carry h (L+1-(i+2))=0"));
ck("no false same-width J/H cut",!c.header.includes("OneZeroCut L (i+2) j h"));
ck("original pair used twice",(I.source.match(/:= growing_paired_nine_advance/g)||[]).length===2);
ck("second pair same G",I.source.includes("growing_paired_nine_advance (L+1) (i+2) g r p d"));
ck("second alternatives retained",I.source.includes("rcases second with ⟨_,_,_,_,gAfter,_⟩"));
ck("private hCase",I.source.includes("have hCase : z=7 ∧ h=1 ∧ w=16 := by omega"));
ck("exact J reflected recurrence",I.source.includes("(reverseJ : j2=(c+j3)/10)"));
ck("exact H reflected recurrence",I.source.includes("(reverseH : (z+h)/10=0)"));
ck("bounded J coefficient retained",I.source.includes("(bc : c≤18)"));
ck("J emission bound same row",I.source.includes("jReverseTwo emittedJ hReverseTwo.symm emittedH gAfter"));
ck("accepted growing owner",I.source.includes("let supplier := `P196.Direct196Overflow.EighthBoundaryLift"));
ck("same J low recurrence",I.source.includes("have jLowTwo := (folded_carry_transition j L (i+1)"));
ck("ordinary cut conclusion tied",I.source.includes("have low : carry j (i+2)=1 := by omega"));
ck("events1/0/2/1",JSON.stringify(I.plan.ordered_native_events)==="[1,0,2,1]");
ck("actual query counts",(I.source.match(/^#print axioms /gm)||[]).length===1&&(I.full.match(/^#print axioms /gm)||[]).length===1&&(I.imported.match(/^#(?:check|print axioms) /gm)||[]).length===2);
for(const[n,row]of Object.entries(I.plan.providers))ck("literal provider "+n,JSON.stringify(row)===JSON.stringify(I.parent.providers[n]));
for(const[n,row]of Object.entries(I.plan.pending_providers)){const oldRow=I.parent.pending_providers[n]||I.parent.targets.find(x=>x.module===n);ck("exact pending source "+n,oldRow&&JSON.stringify(row.source)===JSON.stringify(oldRow.source));}
const seen=new Set(I.plan.standard_roots);let edges=0;for(const n of I.plan.topological_order){ck("topological "+n,I.plan.graph[n].every(x=>seen.has(x)));edges+=I.plan.graph[n].filter(x=>x.startsWith("P196.")).length;seen.add(n);}
ck("8nodes8edges",I.plan.topological_order.length===8&&I.plan.node_count===8&&edges===8&&I.plan.project_import_edges===8);
ck("four accepted three pending",I.plan.provider_count===4&&Object.keys(I.plan.providers).length===4&&I.plan.pending_provider_count===3&&Object.keys(I.plan.pending_providers).length===3);
ck("literal source imports",JSON.stringify([...I.source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(t.imports));
ck("source only",I.plan.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);
return {schema:"P196_EARLIER_CUT_AUTHOR_RESULT_V1",status:out.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",checks:out.length,failed:out.filter(x=>!x.pass),comparisons:out,native_calls:0,scalar_enumerations:0,inverse_calls:0};}
