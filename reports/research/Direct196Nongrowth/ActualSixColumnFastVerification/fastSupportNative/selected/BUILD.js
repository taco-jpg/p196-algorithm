return function build(I,H,U){
 const checks=[];function ok(c,n){if(!c)throw Error(n);checks.push(n);}
 const old=I.previousSource,a=old.indexOf("theorem checked_coverage :"),b=old.indexOf("theorem predecessor_supported ");
 ok(a>=0&&b>a,"unique coverage region");
 const region=old.slice(a,b),h=region.indexOf(":= by\n");ok(h>=0,"coverage proof anchor");
 const ds=old.indexOf("def frontierRows"),da=old.indexOf("[\n",ds),db=old.indexOf("\n]",da);
 const rows=old.slice(da+2,db).split("\n").filter(x=>x.trim()).map(line=>{const s=line.trim().replace(/,$/,"");ok(s.startsWith("(")&&s.endsWith(")"),"literal row syntax");return JSON.parse("["+s.slice(1,-1)+"]");});
 ok(rows.length===10,"ten exact retained rows");
 const pp=x=>JSON.stringify(x).replace(/,/g,", ");
 const term=(p,qs)=>"(fastPrefixPredecessors "+pp(p)+").all (fun q => decide (q ∈ "+pp(qs)+"))";
 const names=rows.map((_,i)=>"kernel_coverage_row_"+i);
 const helpers=rows.map(([p,qs],i)=>"private theorem "+names[i]+" :\n    "+term(p,qs)+" = true := by\n  decide +kernel\n\n#check "+names[i]+"\n\n").join("");
 let conjunction="true";for(let i=rows.length-1;i>=0;i--)conjunction="("+term(...rows[i])+" && "+conjunction+")";
 const newRegion=helpers+region.slice(0,h+6)+"  change "+conjunction+" = true\n  rw ["+names.join(", ")+"]\n  all_goals decide +kernel\n\n#check checked_coverage\n\n";
 let source=old.slice(0,a)+newRegion+old.slice(b);
 const c=source.indexOf("private theorem checked_parent_outer :"),d=source.indexOf("theorem parent_outer_allowed ",c),oldHead=source.slice(c,d);
 ok(oldHead.split("\n  decide\n").length===2,"one parent-head proof tactic");
 const newHead=oldHead.replace("\n  decide\n","\n  decide +kernel\n");source=source.slice(0,c)+newHead+source.slice(d);
 for(const name of ["checked_coverage","predecessor_supported","parent_outer_allowed"])ok(U.signature(old,name).source_type===U.signature(source,name).source_type,"literal public type "+name);
 ok(source.slice(source.indexOf("def frontierRows"),source.indexOf("private theorem kernel_coverage_row_0"))===old.slice(ds,a),"whole data definitions literal");
 const inverse=source.replace(newHead,oldHead).replace(newRegion,region);ok(inverse===old,"whole exact inverse");
 ok(!/\b(sorry|admit|native_decide|axiom)\b/.test(source),"no added trusted proof primitive");
 const ledger={schema:"verification387-fast-initial-six-kernel-row-exact-repair-v1",previous:H.textPin(old),selected:H.textPin(source),unchangedAudit:H.textPin(I.audit),edits:[{before:region,after:newRegion},{before:oldHead,after:newHead}],exactInverse:true,rowsRecomputed:0,privateCoverageFacts:10,diagnosticCommands:11,publicTypesLiteral:true,providerImportLiteral:true,ordinaryKernelReductionOnly:true,priorNativeFailure:I.failedResultPin,authority:I.authority};
 return{source,audit:I.audit,ledger,report:{schema:"verification387-fast-initial-six-kernel-row-structural-check-v1",status:"PASS",checks:checks.length,observations:checks,native:0,oldInverseProducerCalls:0,providerNativeCalls:0}};
};