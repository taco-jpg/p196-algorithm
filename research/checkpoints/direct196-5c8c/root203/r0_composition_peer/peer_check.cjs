"use strict";
module.exports=function verify(I){
 const H=new Function(I.utilities.hash.body)(),D=new Function("return "+I.utilities.declaration.body)(),checks=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\s+/g,""),rows=x=>Array.isArray(x)?Object.fromEntries(x.map(r=>[r.module,r])):x;
 const check=(name,pass)=>checks.push({name,pass:!!pass});
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),queries=s=>[...s.matchAll(/^#print axioms\s+([^\n]+)$/gm)].map(m=>m[1].trim());
 function pin(name,x){check(name+" exact bytes/SHA/Git",same(H.pin(x.body),x.pin));}
 function header(s,n){const d=D(s,n);return d.slice(0,d.indexOf(":=")).replace(/^(?:(?:private|protected|noncomputable)\s+)?(?:def|theorem|abbrev)\s+\S+/,"").trim();}
 function body(s,n){const d=D(s,n);return d.slice(d.indexOf(":=")+2).trim();}
 for(const[m,v]of Object.entries(I.selected))for(const[k,x]of Object.entries(v))pin(m+" "+k,x);
 for(const[k,x]of Object.entries(I.parents))pin("parent "+k,x);for(const[k,x]of Object.entries(I.evidence))pin("evidence "+k,x);for(const[k,x]of Object.entries(I.utilities))pin("utility "+k,x);
 const core=I.selected.core.source.body,thin=I.selected.thin.source.body,oldCore=I.parents.historySource.body,oldThin=I.parents.thinSource.body;
 check("new sources remain uncompiled and have no escape", [core,thin].every(s=>s.includes("SOURCE_ONLY_UNCOMPILED")&&!/\b(?:sorry|admit|native_decide|run_meta|unsafe)\b|^\s*axiom\s/m.test(s)));
 check("core only imports two reviewed parents",same(imports(core),["Lean","P196.Direct196Overflow.BFixedZeroAncestorExclusion","P196.Direct196Overflow.BTwelveSixFixedZeroEarlier"]));
 check("thin only imports reviewed history and new exclusion",same(imports(thin),["Lean","P196.Direct196Overflow.BThreeNineTwelveTenNineElevenFixedZeroHistory","P196.Direct196Overflow.BTwelveSixFixedZeroExclusion"]));
 const expected=[];for(const x of ["U","V","W"]){expected.push(x.toLowerCase(),"_can"+x,"_ad"+x,"_next"+x,"_maps"+x,"_zero"+x,"_head"+x);for(let i=1;i<=6;i++)expected.push("_low"+x+i);for(let i=1;i<=6;i++)expected.push("_far"+x+i);}expected.push("growing");
 const hist=core.match(/obtain ⟨([\s\S]*?)⟩ := history/)[1].split(",").map(x=>x.trim());
 check("core all58 original history bindings retained",same(hist,expected));
 check("three NG clocks and rows match final predicate",compact(body(oldCore,"FixedZeroSixHistoryAt")).includes(compact("OneTenFifteenFiveSeventeenSeventeenEarlierAt (t-3) n w")));
 const grow=core.match(/obtain ⟨([^⟩]*)⟩ := growing/)[1].split(",").map(x=>x.trim());
 check("same growing predecessor extracts exact11 bindings",same(grow,["e","K","canE","_roomK","_width","_ad","_next","_maps","_one","headE","_ports"]));
 const gbody=body(oldCore,"OneTenFifteenFiveSeventeenSeventeenEarlierAt");
 check("growing witness supplies exact own-clock head",compact(gbody).startsWith(compact("∃ e K, Canonical (orbit 196 (t-1)) e K"))&&compact(gbody).includes(compact("wordPrefix (columnSum e K) 6=[10,18,15,9,7,9]")));
 check("same e/K/clock is passed to actual ancestor exclusion",compact(core).includes(compact("actual_ten_eighteen_fifteen_nine_seven_nine_impossible ((t-3)-1) K e canE headE")));
 check("no new public history premise",compact(header(core,"fixed_zero_six_history_impossible"))===compact("(t n : Nat) (d : Nat → Nat) (history : FixedZeroSixHistoryAt t n d) : False"));
 check("own room6 actual caller unchanged",compact(header(core,"actual_twelve_six_six_thirteen_five_six_impossible"))===compact("(t n : Nat) (d : Nat → Nat) (room : 6≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 6=[12,6,6,13,5,6]) : False"));
 check("actual wrapper consumes exactly same old caller",compact(core).includes(compact("fixed_zero_six_history_impossible t n d (actual_fixed_zero_six_history t n d room can head)")));
 const oldName="ThreeNineTwelveTenNineElevenFixedZeroHistoryAt",newName="ThreeNineTwelveTenNineElevenThirdOneAt";
 check("entire predicate inverse removes only final r1",body(thin,newName)===body(oldThin,oldName)+" ∧ r=1");
 const take=thin.match(/obtain ⟨([\s\S]*?)⟩ :=\s*actual_three/)[1].split(",").map(x=>x.trim()),give=thin.match(/exact ⟨([\s\S]*?)⟩\s*\n\nend/)[1].split(",").map(x=>x.trim());
 check("39 original bindings returned with rone only",take.length===39&&same(give,[...take,"rone"]));
 check("same original history called once", (thin.match(/:=\s*actual_three_nine_twelve_ten_nine_eleven_fixed_zero_history/g)||[]).length===1&&compact(thin).includes(compact("actual_three_nine_twelve_ten_nine_eleven_fixed_zero_history t n d room can head")));
 check("r0 eliminated on same actual predecessor",compact(thin).includes(compact("fixed_zero_six_history_impossible (t-1) K e (earlier zero)")));
 check("r1 conclusion uses original bit bound",take.includes("rbit")&&compact(thin).includes(compact("have rone : r=1 := by by_cases zero : r=0 · exact False.elim (fixed_zero_six_history_impossible (t-1) K e (earlier zero)) · omega")));
 const oldH=header(oldThin,"actual_three_nine_twelve_ten_nine_eleven_fixed_zero_history"),newH=header(thin,"actual_three_nine_twelve_ten_nine_eleven_third_one");
 check("thin public caller changes conclusion name only",newH===oldH.replace(oldName,newName));

 const plans={core:JSON.parse(I.selected.core.plan.body),thin:JSON.parse(I.selected.thin.plan.body)},actualParent=JSON.parse(I.parents.actualPlan.body),historyParent=JSON.parse(I.parents.historyPlan.body),thinParent=JSON.parse(I.parents.thinPlan.body);
 const union=(a,b)=>({...a,...b});
 for(const[name,parentA,parentB,N,E,P,R]of [["core",actualParent,historyParent,134,209,126,134],["thin",thinParent,plans.core,147,233,130,147]]){
  const p=plans[name],s=I.selected[name],target=Object.values(rows(p.targets))[0],expectedProviders=union(parentA.providers,parentB.providers);
  check(name+" provider key union",same(Object.keys(p.providers).sort(),Object.keys(expectedProviders).sort())&&Object.keys(p.providers).length===P);
  for(const[m,row]of Object.entries(expectedProviders))check(name+" literal original "+m,same(p.providers[m],row)&&(!(m in parentA.providers)||!(m in parentB.providers)||same(parentA.providers[m],parentB.providers[m])));
  const expectedPending=union(union(parentA.pending_providers,parentB.pending_providers),union(rows(parentA.targets),rows(parentB.targets)));
  check(name+" exact pending key union",same(Object.keys(p.pending_providers).sort(),Object.keys(expectedPending).sort()));
  for(const[m,row]of Object.entries(expectedPending))check(name+" literal pending "+m,same(p.pending_providers[m],row));
  check(name+" exact target pins",same(target.source,s.source.pin)&&same(target.audit,s.full.pin)&&same(target.imported_audit,s.imported.pin));
  check(name+" exact source and graph imports",same(target.imports,imports(s.source.body))&&same(p.graph[target.module],target.imports));
  check(name+" complete query contract",same(target.source_stage_query_contract,[2,0,2,2])&&["source","full","imported"].every(k=>same(queries(s[k].body),target.query_names)));
  check(name+" exact audit imports",same(imports(s.full.body),[target.module])&&same(imports(s.imported.body),[target.module]));
  for(const c of target.contracts){
   const simple=c.name.split(".").at(-1);
   check(name+" literal public header "+simple,compact(header(s.source.body,simple))===compact(c.header));
   if(c.kind==="definition"){
    check(name+" complete expanded predicate "+simple,body(s.source.body,simple)===c.body&&compact(s.full.body).includes(compact(c.name+" "+c.arguments+" = ("+c.body+") := rfl")));
   }else check(name+" full theorem audit "+simple,compact(s.full.body).includes(compact("example "+c.header+" :="))&&compact(s.full.body).includes(compact(c.name+" "+c.arguments)));
  }
  const all={...p.providers,...p.pending_providers,...rows(p.targets)},edges=Object.values(p.graph).reduce((a,im)=>a+im.filter(x=>x.startsWith("P196.")).length,0);
  check(name+" exact node/edge counts",Object.keys(all).length===N&&Object.keys(p.graph).length===N&&p.node_count===N&&p.project_import_edges===E&&edges===E);
  check(name+" row graph import identities",Object.entries(all).every(([m,r])=>same(p.graph[m],r.imports)));
  const order=p.topological_order,pos=new Map(order.map((m,i)=>[m,i]));
  check(name+" acyclic complete order",order.length===N&&pos.size===N&&Object.keys(all).every(m=>pos.has(m))&&Object.entries(p.graph).every(([m,im])=>im.filter(x=>x.startsWith("P196.")).every(x=>x in all&&pos.get(x)<pos.get(m))));
  const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const x of p.graph[m]||[])if(x.startsWith("P196."))visit(x);}visit(target.module);
  check(name+" exact reachable closure",reached.size===R&&p.reachable_node_count===R);
  check(name+" pending and targets remain source only",[...Object.values(p.pending_providers),...Object.values(rows(p.targets))].every(r=>r.object===null&&r.status==="SOURCE_ONLY_UNCOMPILED"));
 }
 check("closed parent source peers bound",I.evidence.historyPeerMap.pin.git_blob==="9868c7831903e9a9a2f0e2b34a642883fc5efc69"&&I.evidence.ancestorPeerMap.pin.git_blob==="59d1fc3488a5db20702b624892981b9581d5e9ea");
 return{schema:"p196-fixed-zero-final-compositions-independent-result-v1",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,status:checks.every(c=>c.pass)?"PASS_SOURCE_API_DELTA_CHECKS":"CHECK_FAILURE",operations:{native:0,provider_replay:0,kernel_certificate_replay:0,graph_regeneration:0,object_acquisition:0,ref_actions:0}};
};
