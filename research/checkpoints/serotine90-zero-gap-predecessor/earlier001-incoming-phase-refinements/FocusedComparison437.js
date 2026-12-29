"use strict";
function focusEarlier001IncomingPhases437(I,Correction) {
 const B=r=>I.pool[I.roles[r]].body;
 const J=r=>JSON.parse(B(r));
 const norm=s=>s.replace(/\s+/g," ").trim();
 const S=B("core_source"),A=B("core_audit"),T=B("actual_source"),TA=B("actual_audit");
 const C=J("construction").core,AC=J("construction").actual;
 const checks=[];
 const obs=(id,f,detail)=>{try{const ok=!!f();checks.push({id,status:ok?"PASS":"FAIL",detail});}catch(e){checks.push({id,status:"ERROR",error:String(e),detail});}};
  function binders(header){
    const name=/^theorem\s+\S+/.exec(header);if(!name)throw Error("missing theorem name");
    let i=name[0].length, names=[];
    while(i<header.length){
      while(/\s/.test(header[i]||"")&&i<header.length)i++;
      if(i>=header.length||header[i]===":")break;
      if(header[i]!=="(")throw Error("unexpected binder at "+i);
      const start=++i;let depth=1;
      while(i<header.length&&depth){if(header[i]==="(")depth++;if(header[i]===")")depth--;if(depth)i++;}
      if(depth)throw Error("unclosed binder");
      const group=header.slice(start,i),colon=group.indexOf(":");if(colon<0)throw Error("binder without type");
      names.push(...group.slice(0,colon).trim().split(/\s+/));i++;
    }
    return names;
  }

 obs("six-core-full-types-and-audits",()=>C.declarations.every(d=>{
   const [name,header,proof,args,arity]=d,names=binders(header),ex=header.replace("theorem "+name,"example");
   return proof.startsWith(" := by\n")&&names.length===arity&&names.join(" ")===args&&
     norm(S).includes(norm(header+proof))&&
     norm(A).includes(norm(ex+" := by\n exact P196.Direct196Nongrowth.Earlier001IncomingPhases."+name+" "+args))&&
     A.includes("#print axioms P196.Direct196Nongrowth.Earlier001IncomingPhases."+name);
 }),"Failed core group only; respect the existing proof separator and verify all six full imported audits.");
 obs("actual-full16-type-and-audit",()=>{
   const header=AC.header+" :\n"+AC.result,name="actual196001_nine_nine_incoming_phases";
   return AC.proof.startsWith(" := by\n")&&binders(header).join(" ")===AC.public_args&&binders(header).length===16&&
     norm(T).includes(norm(header+AC.proof))&&
     norm(TA).includes(norm(header.replace("theorem "+name,"example")+" := by\n exact P196.Direct196Nongrowth.Earlier001ActualIncomingPhases."+name+" "+AC.public_args))&&
     TA.includes("#print axioms P196.Direct196Nongrowth.Earlier001ActualIncomingPhases."+name);
 },"Failed actual group only; full16 statement, whole conclusion and all operands.");
 obs("exact-two-span-observer-repair",()=>{
   const stages=Correction.stages,bodies=Correction.complete_checker_bodies;
   return stages.length===2&&bodies.length===3&&Correction.source_changes===0&&Correction.audit_changes===0&&
     stages.every((e,i)=>{const x=bodies[i].body,y=bodies[i+1].body;return x.slice(e.offset,e.offset+e.before.length)===e.before&&x.slice(0,e.offset)+e.after+x.slice(e.offset+e.before.length)===y&&y.slice(0,e.offset)+e.before+y.slice(e.offset+e.after.length)===x;});
 },"Both old/intermediate/new complete checker bodies and forward/reverse edits are retained. Corrected whole checker stays uninvoked.");
 return {schema:"p196.earlier001.incoming-phase.focused-checks.v1",status:checks.every(x=>x.status==="PASS")?"PASS":"FAIL",counts:{total:checks.length,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status!=="PASS").length},checks,whole_comparison_invocations:1,focused_invocations:1,prior_passed_groups_replayed:0,selected_source_changes:0,native:0,qualification:"Resolves only the two failed observer groups plus their exact repair; not a first-PASS whole comparison."};
}
