function reviewGeometryRepair(P) {
 const checks=[], ck=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
 const d=P.delta.stages[0],names=["sn","rn","qn","an","bn","pn"];
 ck("one source stage",P.delta.stages.length===1);
 ck("forward anchor unique",P.old.split(d.before).length===2);
 ck("inverse anchor unique",P.new.split(d.after).length===2);
 ck("complete forward equality",P.old.replace(d.before,d.after)===P.new);
 ck("complete inverse equality",P.new.replace(d.after,d.before)===P.old);
 ck("only six let names added",d.after.replace("z, sn, rn, qn, an, bn, pn,","z,")===d.before);
 ck("24 ASCII bytes added",P.new.length-P.old.length===24);
 ck("three complete types unchanged",P.api.endpoints.every(e=>P.old.includes(e.full_type+" := by")&&P.new.includes(e.full_type+" := by")));
 ck("full27/5/11 counts",JSON.stringify(P.api.endpoints.map(e=>e.explicit_arguments))==="[27,5,11]");
 ck("all full audit statements unchanged",P.api.endpoints.every(e=>P.audit.includes(e.full_type.replace("theorem "+e.name,"example")+" := by")));
 const lines=(s,re)=>s.split("\n").filter(x=>re.test(x)).join("\n");
 ck("imports unchanged",lines(P.old,/^import /)===lines(P.new,/^import /));
 ck("namespace and options unchanged",lines(P.old,/^(namespace|end |set_option)/)===lines(P.new,/^(namespace|end |set_option)/));
 ck("axiom audit commands unchanged",lines(P.old,/^#print axioms/ )===lines(P.new,/^#print axioms/));
 ck("all state definitions unchanged",P.old.split("private theorem carry_frame")[0]===P.new.split("private theorem carry_frame")[0]);
 ck("centre proofs and later source unchanged",P.old.slice(P.old.indexOf("/-- The odd growing source"))===P.new.slice(P.new.indexOf("/-- The odd growing source")));
 ck("ordinary proof only",!/\b(sorry|admit|axiom|elab|unsafe|native_decide)\b/.test(P.new));
 const text=P.diagnostic.build_phase.diagnostic_tail;
 ck("exact original run",P.diagnostic.run_id==="51875879691"&&P.diagnostic.source_commit==="078ac61aa70fd0436d6a5a442301d5fb4e6ffde0");
 ck("same reported goal",text.includes("ZeroGapNineFifteenSixRowGrowthGeometry.lean:199:2: unsolved goals")&&text.includes("case right"));
 ck("failed original remains failed",P.diagnostic.build_phase.returncode===1);
 const defs={};for(const n of names){const m=text.match(new RegExp("^"+n+" : Nat := (.+)$","m"));if(!m)throw Error(n);defs[n]=m[1];}
 ck("all six names are existing local lets",names.every(n=>P.old.includes("  let "+n+" :=")),defs);
 const start=text.indexOf("⊢ {"),goal=text.slice(start,text.indexOf("\ninfo:",start)),split=goal.indexOf("} =");
 const fields=s=>Object.fromEntries([...s.matchAll(/(\w+) := ([^,}]+)/g)].map(m=>[m[1],m[2].trim()]));
 const left=fields(goal.slice(0,split+1)),right=fields(goal.slice(split+3));
 ck("eighteen original fields",Object.keys(left).length===18&&Object.keys(right).length===18);
 const rows=Object.keys(left).map(k=>({field:k,left:left[k],right:right[k],expanded:defs[right[k]]??right[k]}));
 ck("all fields identical after exact let expansion",rows.every(x=>x.left.replace(/\s/g,"")===x.expanded.replace(/\s/g,"")),rows);
 ck("only six high fields change",rows.filter(x=>x.right!==x.expanded).length===6&&rows.filter(x=>x.right!==x.expanded).every(x=>x.field.endsWith("High")));
 return {status:"SOURCE_REVIEW_PASS_NATIVE_PENDING",pass_count:checks.length,checks,all_pass:checks.every(x=>x.pass),native:false,census:false};
}
