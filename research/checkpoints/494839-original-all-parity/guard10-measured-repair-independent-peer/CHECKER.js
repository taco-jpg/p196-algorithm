function checkAllParityRepair(q,H){
 const rows=[];const ck=(name,ok,detail)=>rows.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const iv=JSON.parse(q.inverse.raw),api=JSON.parse(q.base_api.raw);
 for(const [n,w] of Object.entries(q))ck("pin."+n,H.equal(H.textPin(w.raw),w.pin));
 const old=iv.original.source_text,cur=iv.replacement.source_text,b=iv.region.before,a=iv.region.after;
 const pin=(x)=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 ck("original.whole_identity",H.equal(H.textPin(old),pin(iv.original)));
 ck("replacement.whole_identity",H.equal(H.textPin(cur),pin(iv.replacement)));
 ck("replacement.actual_source",cur===q.current.raw);
 ck("original.base_api_source",old===api.subject.source_text);
 ck("before.region_unique",old.split(b).length===2);
 ck("after.region_unique",cur.split(a).length===2);
 ck("forward.whole",old.replace(b,a)===cur);
 ck("reverse.whole",cur.replace(a,b)===old);
 ck("fresh_source_identity",iv.original.git_blob!==iv.replacement.git_blob);
 ck("failed_source_is_original",iv.original.git_blob==="f32dadaaa9b63f9090a7bcf48881f3d9d0f19e2f");
 ck("original.run",iv.original_execution.run===52968982137);
 ck("original.job",iv.original_execution.job===164000047962);
 ck("original.rejected",iv.original_execution.status==="REJECTED");
 ck("original.stdout",H.equal(iv.original_execution.stdout,q.stdout.pin));
 ck("original.measured_count",iv.original_execution.failure_count===5);
 ck("diagnostic.errors",(q.stdout.raw.match(/error: omega could not prove the goal/g)||[]).length===5);
 ck("diagnostic.line57",(q.stdout.raw.match(/\.lean:57:40: error:/g)||[]).length===2);
 ck("diagnostic.line60",(q.stdout.raw.match(/\.lean:60:40: error:/g)||[]).length===3);
 ck("diagnostic.no_usable",(q.stdout.raw.match(/No usable constraints found/g)||[]).length===5);
 ck("original.not_adoptable",iv.original_execution.no_adoptable_object===true);
 ck("current.uncompiled",iv.status==="SOURCE_ONLY_UNCOMPILED");
 ck("imports.literal",H.equal(old.match(/^import .*$/gm),cur.match(/^import .*$/gm)));
 ck("options.literal",H.equal(old.match(/^set_option .*$/gm),cur.match(/^set_option .*$/gm)));
 const oldHeads=[...old.matchAll(/^(def|theorem) ([A-Za-z_][A-Za-z0-9_']*)/gm)];
 const newHeads=[...cur.matchAll(/^(def|theorem) ([A-Za-z_][A-Za-z0-9_']*)/gm)];
 ck("declaration.count_old",oldHeads.length===11);ck("declaration.count_new",newHeads.length===11);
 ck("declaration.names",H.equal(oldHeads.map(x=>[x[1],x[2]]),newHeads.map(x=>[x[1],x[2]])));
 const contracts=[];
 for(let i=0;i<oldHeads.length;i++){
   const o=oldHeads[i],n=newHeads[i],oe=old.indexOf(":=",o.index),ne=cur.indexOf(":=",n.index);
   const oh=old.slice(o.index,oe).trimEnd(),nh=cur.slice(n.index,ne).trimEnd();
   ck("header."+o[2],oh===nh);ck("header.api."+o[2],oh===api.own_declarations[i].full_header);
   const d=api.own_declarations[i].full_declaration;
   ck("declaration.original_api."+o[2],old.includes(d));
   const expected=o[2]==="even_lower_caps_iff_five"?d.replace(b,a):d;
   ck("declaration.current."+o[2],cur.includes(expected));
   contracts.push({name:o[2],kind:o[1],full_header:nh,original_declaration:d,current_declaration:expected});
 }
 const audits=cur.match(/^#print axioms .*$/gm)||[];
 ck("audits.literal",H.equal(audits,old.match(/^#print axioms .*$/gm)));
 ck("audits.count",audits.length===9);
 for(let i=0;i<audits.length;i++)ck("audit.api."+i,audits[i]===api.ordered_audits[i].command);
 ck("driver.source",H.equal(q.driver.pin,iv.unchanged.driver));
 ck("driver.literal_base",q.driver.raw===api.public_type_audit.source_text);
 ck("driver.count",api.public_type_audit.public_type_count===11);
 ck("driver.example_count",(q.driver.raw.match(/^example\b/gm)||[]).length===11);
 ck("driver.audit_count",(q.driver.raw.match(/^#print axioms /gm)||[]).length===9);
 ck("unsafe_source_tokens",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|#eval|#reduce/.test(cur));
 ck("prior_case_split_literal",cur.includes("have hb78 : b = 7 ∨ b = 8 := by omega"));
 ck("bounds_literal",cur.includes("(ha : 1 ≤ a) (hb : b ≤ 8) (hc : 10 ≤ c)"));
 ck("predicate_literal",cur.includes(api.own_declarations.find(x=>x.name==="EvenGrowingCaps").full_declaration));
 const cases=[
 {a:1,b:7,c:12,target:3,term:"Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc12⟩))"},
 {a:2,b:7,c:10,target:1,term:"Or.inl ⟨rfl, rfl, hc10⟩"},
 {a:1,b:8,c:14,target:5,term:"Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hc14⟩)))"},
 {a:2,b:8,c:12,target:4,term:"Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc12⟩)))"},
 {a:3,b:8,c:10,target:2,term:"Or.inr (Or.inl ⟨rfl, rfl, hc10⟩)"}
 ];
 const disjuncts=[[2,7,10],[3,8,10],[1,7,12],[2,8,12],[1,8,14]];
 let previous=-1;
 for(const [i,x] of cases.entries()){
   const pos=a.indexOf("exact "+x.term);
   ck("branch.source_order."+i,pos>previous);previous=pos;
   ck("branch.disjunct."+i,H.equal([x.a,x.b,x.c],disjuncts[x.target-1]));
   ck("branch.existing_equation."+i,x.c+2*x.a===2*x.b);
   ck("branch.existing_modulo."+i,x.b%3!==0);
   ck("branch.existing_bounds."+i,x.a>=1&&x.b<=8&&x.c>=10);
 }
 return {schema:"P196_ALLPARITY_REPAIR_INDEPENDENT_CHECKS_V1",count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,checks:rows,contracts,branch_map:cases,no_native_execution:true};
}
