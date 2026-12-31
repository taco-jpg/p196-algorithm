function checkF90Independent(H,S,P,B,M){
 const checks=[],add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(name,a,b)=>add(name,JSON.stringify(a)===JSON.stringify(b),JSON.stringify(a)===JSON.stringify(b)?undefined:{actual:a,expected:b});
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const norm=s=>P.mask(clean(s)).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
 const api=JSON.parse(B.API),iv=JSON.parse(B.INVERSE),packet=JSON.parse(B.COMPLETE),receipt=JSON.parse(B.RECEIPT);
 const old=S.scan(B.BEFORE),now=S.scan(B.AFTER);
 for(const[k,v]of Object.entries(M.inputs))eq("whole input identity "+k,H.ident(B[k]),v.identity);
 eq("complete/receipt join",H.ident(B.COMPLETE),receipt.complete);
 eq("complete nine records",packet.records.length,9);
 for(const r of packet.records){
  eq("whole record identity "+r.path,H.ident(r.body),r.identity);
  const key=Object.keys(M.inputs).find(k=>M.inputs[k].identity.git_blob===r.identity.git_blob);
  add("record has exact independent input "+r.path,!!key);
  if(key)eq("record literal input "+r.path,r.body,B[key]);
 }
 eq("original identity",H.ident(B.BEFORE),iv.before);
 eq("selected identity",H.ident(B.AFTER),iv.after);
 eq("sole inverse span",iv.spans,[{before:"  by_contra small\n",after:"  apply Classical.byContradiction\n  intro small\n"}]);
 const span=iv.spans[0];
 eq("unique old span count",B.BEFORE.split(span.before).length-1,1);
 eq("unique new span count",B.AFTER.split(span.after).length-1,1);
 eq("exact forward replacement",B.BEFORE.replace(span.before,span.after),B.AFTER);
 eq("exact reverse replacement",B.AFTER.replace(span.after,span.before),B.BEFORE);
 eq("original/selected declaration names",old.map(d=>d.qualified),now.map(d=>d.qualified));
 eq("declaration and definition counts",[now.length,now.filter(d=>d.kind==="def").length],[21,5]);
 const changed=[];
 for(let i=0;i<old.length;i++){
  const a=old[i],b=now[i],d=api.declarations[i];
  for(const k of ["name","qualified","namespace","kind","private","header","binders","type","args","arity"])eq("unchanged "+a.name+" / "+k,a[k],b[k]);
  eq("selected complete API header "+a.name,b.header,d.header);
  eq("selected complete API type "+a.name,b.type,d.type);
  eq("selected complete API body "+a.name,clean(b.body),clean(d.body));
  eq("selected complete API declaration "+a.name,clean(b.declaration),clean(d.declaration));
  eq("selected complete API arguments "+a.name,b.args,d.args);
  if(a.kind==="def")eq("definition body unchanged "+a.name,clean(a.body),clean(b.body));
  else if(clean(a.body)!==clean(b.body))changed.push(a.name);
  else eq("unchanged theorem proof "+a.name,clean(a.body),clean(b.body));
 }
 eq("one changed proof",changed,["accepted_eighth_endpoint_room"]);
 eq("untouched theorem proofs",now.filter(d=>d.kind!=="def"&&d.name!=="accepted_eighth_endpoint_room").length,15);
 const goal=now.find(d=>d.name==="accepted_eighth_endpoint_room"),oldGoal=old.find(d=>d.name===goal.name);
 eq("positive goal literal",goal.type,"9 < L");
 eq("same six local inputs",goal.args,["L","b","room","admissible","head","notFive"]);
 eq("changed proof exact replacement",clean(oldGoal.body).replace(span.before,span.after),clean(goal.body));
 eq("goal metadata full old declaration",clean(oldGoal.declaration),clean(api.changed_goal.before.declaration));
 eq("goal metadata full selected declaration",clean(goal.declaration),clean(api.changed_goal.after.declaration));
 add("negated hypothesis name retained",goal.body.startsWith("by\n  apply Classical.byContradiction\n  intro small\n"));
 add("original room still present",goal.binders.includes("(room : 8 < L)"));
 add("original same-word symmetry step",goal.body.includes("admissible.2.2.2.1 8 room"));
 add("original index normalization",goal.body.includes("have index : L - 1 - 8 = 0 := by omega"));
 add("original same-word contradiction",goal.body.endsWith("rw [index, head] at mirror\n  exact notFive mirror"));
 const directivePatterns=[/^import .+$/gm,/^open .+$/gm,/^set_option .+$/gm,/^(?:namespace|end) .+$/gm,/^#print axioms .+$/gm];
 for(const re of directivePatterns)eq("complete directive inventory "+re,B.BEFORE.match(re),B.AFTER.match(re));
 eq("original by_contra count",(P.mask(B.BEFORE).match(/\bby_contra\b/g)||[]).length,1);
 eq("selected by_contra count",(P.mask(B.AFTER).match(/\bby_contra\b/g)||[]).length,0);
 for(const tok of ["sorry","admit","native_decide","axiom","unsafe"])add("absent new trust token "+tok,!(new RegExp("\\b"+tok+"\\b")).test(P.mask(B.AFTER)));
 add("exact available core theorem",B.CORE.includes("theorem byContradiction {p : Prop} (h : ¬p → False) : p :="));
 add("existing Foundation core use",B.FOUNDATION.includes("apply Classical.byContradiction"));
 add("existing Foundation imports Std",/^import Std\s*$/m.test(B.FOUNDATION));
 const own=now.filter(d=>!d.private);
 eq("public counts",[own.length,own.reduce((n,d)=>n+d.arity,0),own.filter(d=>d.kind==="def").length],[5,35,4]);
 for(let i=0;i<own.length;i++){
  const d=own[i],a=api.public_contracts[i];
  const blocks=P.blocks(a.complete_example+"\n\n"+a.axiom_request+"\n");
  eq("one exact public assertion "+d.name,blocks.length,1);
  const b=blocks[0];
  eq("qualified public axiom query "+d.name,b.query,d.qualified);
  eq("public ordered binders "+d.name,norm(b.binders),norm(d.binders));
  eq("public ordered arguments "+d.name,b.args,d.args);
  const expected=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+clean(d.body)+")":d.type;
  eq("complete public contract "+d.name,norm(b.type),norm(expected));
  eq("complete public body/proof assertion "+d.name,norm(b.proof),norm(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
 }
 const ac=JSON.parse(B.AUTHOR_CHECKS);
 eq("author actual report counts",[ac.comparisons,ac.passed,ac.failed.length],[274,274,0]);
 return{schema:"p196.295.f90-independent-checks.v1",status:"SOURCE_DATA_ONLY_UNCOMPILED",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}