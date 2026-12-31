"use strict";
return function review(I) {
 const H=new Function(I.hash_helper)(),P=new Function(I.source_parser)(),checks=[];
 const eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b),expected:b,actual:a});
 const yes=(id,v)=>checks.push({id,pass:!!v});
 const has=(id,s,v)=>yes(id,P.norm(s).includes(P.norm(v)));
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 function args(sig){let d=0,start=0,out=[];for(let i=0;i<sig.length;i++){if(sig[i]==="("){if(!d)start=i+1;d++}else if(sig[i]===")"){d--;if(!d){const g=sig.slice(start,i),k=g.indexOf(":");if(k>=0)out.push(...g.slice(0,k).trim().split(/\s+/));}}else if(sig[i]===":"&&!d)break;}return out;}
 for(const[k,p]of Object.entries(I.pins))eq("identity."+k,H.pin(I[k]),p);
 const sourcePins={physical:"017fe2ad1aaea96ae0670d34070e7051a14d5dde",scalarThree:"f472b6381e59fcb1397f577c56660884b8a8b6a0",scalarFour:"35ab02b75ea18b46ba0f939174518c887eaa3151",physicalFull:"a3a243e267ec9d70b0914eb799e6b01a61ef004f",physicalImported:"15cf5c7557f2aae4233efa699d7922f4551c911c",plan:"a06107975230f4d00f434572c831294fe4bf42e0",parentPlan:"6f672be6df376831c4ee6ae2ecd457e7f2c14d16"};
 for(const[k,p]of Object.entries(sourcePins))eq("selected."+k,I.pins[k].git_blob,p);
 const plan=JSON.parse(I.plan),parent=JSON.parse(I.parentPlan);
 eq("inherited.provider_count",Object.keys(plan.providers).length,124);
 eq("inherited.provider_keys",Object.keys(plan.providers),Object.keys(parent.providers));
 for(const[k,row]of Object.entries(parent.providers))eq("inherited.literal."+k,plan.providers[k],row);
 eq("plan.parent",plan.parent_plan,I.pins.parentPlan.git_blob);
 const all={...plan.providers,...plan.pending_providers,...Object.fromEntries(plan.targets.map(r=>[r.module,r]))};
 eq("graph.nodes",Object.keys(all).length,127);eq("graph.declared_nodes",plan.node_count,127);
 eq("graph.project_edges",Object.values(plan.graph).flat().filter(s=>s.startsWith("P196.")).length,195);
 eq("graph.declared_edges",plan.project_import_edges,195);
 eq("graph.roots",plan.standard_roots,["Lean","Std"]);
 eq("graph.pending",Object.keys(plan.pending_providers).length,2);
 eq("graph.targets",plan.targets.length,1);
 const pos=Object.fromEntries(plan.topological_order.map((m,i)=>[m,i]));
 eq("graph.topological_unique",new Set(plan.topological_order).size,127);
 eq("graph.node_keys",Object.keys(plan.graph).sort(),Object.keys(all).sort());
 for(const[m,r]of Object.entries(all)){
  eq("graph.imports."+m,plan.graph[m],r.imports);
  for(const dep of r.imports)yes("graph.edge."+m+"->"+dep,plan.standard_roots.includes(dep)||(dep in all&&pos[dep]<pos[m]));
 }
 const modules=[
  ["scalarThree","scalarThreeFull","scalarThreeImported","P196.Direct196Overflow.SelectedXSeventhSevenScalar",["three_steps_x_fifteen_seven_scalar"],[46]],
  ["scalarFour","scalarFourFull","scalarFourImported","P196.Direct196Overflow.SelectedHighSeventhFlatScalar",["four_flat_high_seventh_scalar"],[46]],
  ["physical","physicalFull","physicalImported","P196.Direct196Overflow.SelectedXSeventhSevenPhysical",["seven_physical_steps_x_fifteen_seven","selected_thirteen_port_x_fifteen_seven_impossible"],[39,40]]
 ];
 for(const[sk,ak,ik,m,names,counts]of modules){
  const s=I[sk],a=I[ak],ia=I[ik],row=all[m],ns=m.replace(/^P196\./,""),es=P.examples(a);
  eq("module.source."+m,row.source,I.pins[sk]);eq("module.audit."+m,row.audit,I.pins[ak]);eq("module.imported."+m,row.imported_audit,I.pins[ik]);
  eq("module.imports."+m,imports(s),row.imports);
  eq("module.public_names."+m,[...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names);
  eq("module.full_count."+m,es.length,names.length);
  eq("module.defined_predicates."+m,[...s.matchAll(/^def /gm)].length,0);
  eq("module.status."+m,row.status,"SOURCE_ONLY_UNCOMPILED");
  yes("module.no_placeholders."+m,!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(s.replace(/^#print axioms.*$/gm,"")));
  has("module.namespace."+m,s,"namespace "+ns);
  for(let j=0;j<names.length;j++){
   const name=names[j],sig=P.signature(s,name),head=es[j].split(":=")[0].trim(),argv=args(sig);
   eq("full_type."+name,P.norm(head),P.norm(sig));
   eq("argument_count."+name,argv.length,counts[j]);
   const body=es[j].split(":=").slice(1).join(":=").trim();
   eq("audit_application."+name,P.norm(body),P.norm(ns+"."+name+" "+argv.join(" ")));
   has("source.print."+name,s,"#print axioms "+name);
   has("full.print."+name,a,"#print axioms "+ns+"."+name);
   has("imported.print."+name,ia,"#print axioms "+ns+"."+name);
  }
  eq("imported.only_expected."+m,ia.trim().split("\n"),["import "+m,...names.map(n=>"#print axioms "+ns+"."+n)]);
 }
 const s=I.physical,main=P.signature(s,"seven_physical_steps_x_fifteen_seven"),wrap=P.signature(s,"selected_thirteen_port_x_fifteen_seven_impossible");
 const baseArgs=args(main),wrapArgs=args(wrap);
 eq("wrapper.same39",wrapArgs.slice(0,-1),baseArgs);eq("wrapper.added_only_port",wrapArgs.at(-1),"selectedPort");
 eq("wrapper.full_original_hypotheses",P.norm(wrap.split("(selectedPort")[0]),P.norm(main.split(") :").slice(0,-1).join(") :")+")"));
 has("wrapper.port",wrap,"(selectedPort : d 4=13 → d 5=5 ∨ d 5=14) : False");
 has("wrapper.same_call",s,"seven_physical_steps_x_fifteen_seven "+baseArgs.join(" "));
 has("wrapper.contradiction",s,"have selected := selectedPort propagated.1");
 has("main.eighth_retained",main,"(xEighth : 7≤x 7)");
 has("main.room",main,"(room : 8≤J)");
 has("main.conclusion",main,"d 4=13 ∧ 15≤d 5");
 yes("main.no_unconditional_false",!main.includes("False"));
 const frames=[["x","J","ax"],["w","J","aw"],["v","J+1","av"],["u","J+2","au"],["r3","J+2","a3"],["r2","J+2","a2"],["r1","J+2","a1"]];
 for(const[q,N,ad]of frames)has("admissible."+q,main,"("+ad+" : Admissible "+(N==="J"?N:"("+N+")")+" "+q+")");
 const maps=[["mx","x","J","w","J"],["mw","w","J","v","J+1"],["mv","v","J+1","u","J+2"],["mu","u","J+2","r3","J+2"],["m3","r3","J+2","r2","J+2"],["m2","r2","J+2","r1","J+2"],["m1","r1","J+2","d","J+2"]];
 for(const[m,q,N,r,R]of maps)has("map."+m,main,"("+m+" : ∀ i,i<"+R+" → nextColumns "+q+" "+(N==="J"?N:"("+N+")")+" i="+r+" i)");
 for(const[q,N,m,v]of [["x","J","zx",0],["w","J","gw",1],["v","J+1","gv",1],["u","J+2","zu",0],["r3","J+2","z3",0],["r2","J+2","z2",0],["r1","J+2","z1",0]])has("mode."+q,main,"("+m+" : carry "+q+" "+(N==="J"?N:"("+N+")")+"="+v+")");
 const heads={x:[4,9,15,5,11,15,7],w:[9,9,10,12,3],v:[10,9,0,4,6],u:[1,0,10,4,10],r3:[2,1,0,10],r2:[4,2,1,0],r1:[8,4,2,0]},headNames={x:"hx",w:"hw",v:"hv",u:"hu",r3:"h3",r2:"h2",r1:"h1"};
 for(const[q,vs]of Object.entries(heads)){
  has("head."+q,main,"("+headNames[q]+" : wordPrefix "+q+" "+vs.length+"=["+vs.join(",")+"])");
  vs.forEach((v,i)=>has("head_projection."+q+"."+i,s,"have "+q+"_"+i+" : "+q+" "+i+"="+v+" := congrArg (fun xs : List Nat => xs.getD "+i+" 0) "+headNames[q]));
 }

 const lowClosed=[["xLow5","x",5,1],["xLow6","x",6,1],["xLow7","x",7,0],["wLow5","w",5,0],["vLow5","v",5,0],["uLow4","u",4,0],["uLow5","u",5,1],["r3Low4","r3",4,1],["r2Low4","r2",4,0],["r1Low4","r1",4,0]];
 for(const[n,q,k,v]of lowClosed){
  has("low.closed."+n,s,"have "+n+" : carry "+q+" "+k+"="+v+" := by");
  let c=0;for(let i=0;i<k;i++)c=Math.floor((heads[q][i]+c)/10);
  eq("low.original_recurrence."+n,c,v);
 }
 const dynamics=[
 ["wLow6","carry w 6=w 5/10"],["wLow7","carry w 7=(w 6+w 5/10)/10"],
 ["vLow6","carry v 6=v 5/10"],["vLow7","carry v 7=(v 6+v 5/10)/10"],
 ["r3Low5","carry r3 5=(r3 4+1)/10"],["r3Low6","carry r3 6=(r3 5+(r3 4+1)/10)/10"],
 ["r2Low5","carry r2 5=r2 4/10"],["r2Low6","carry r2 6=(r2 5+r2 4/10)/10"],["r1Low5","carry r1 5=r1 4/10"]];
 for(const[n,v]of dynamics)has("low.dynamic."+n,s,"have "+n+" : "+v+" := by");
 const farSpecs=[["x","J","ax",[7,8],[6,7]],["w","J","aw",[6,7,8],[5,6,7]],["v","J+1","av",[6,7,8],[5,6,7]],["u","J+2","au",[6,7,8],[5,6,7]],["r3","J+2","a3",[6,7],[5,6]],["r2","J+2","a2",[6,7],[5,6]],["r1","J+2","a1",[6,7],[5,6]]];
 for(const[q,N,ad,bits,reverse]of farSpecs){
  for(const i of bits)has("bit_bound."+q+"."+i,s,"have "+q+"Far"+i+"Bit : carry "+q+" ("+N+"-"+i+")≤1 := carry_bounded "+q+" ("+N+") "+ad+".2.2.1 ("+N+"-"+i+") (by omega)");
  for(const i of reverse){
   has("reverse."+q+"."+i,s,"have "+q+"Far"+i+" := (folded_carry_transition "+q+" ("+N+") "+i+" (by omega) "+ad+".2.2.2.1).2");
   has("reverse.index."+q+"."+i,s,"rw [show "+N+"-1-"+i+"="+N+"-"+(i+1)+" by omega] at "+q+"Far"+i);
  }
 }
 has("x.reverse6.zero",s,"have xFar6Zero : carry x (J-6)=0 := by rw [x_6] at xFar6 omega");
 const emits=[
 ["xw6","x","J",5,"ax","zx","mx","x_5,xLow5,xFar6Zero"],
 ["xw7","x","J",6,"ax","zx","mx","x_6,xLow6"],
 ["xw8","x","J",7,"ax","zx","mx","xLow7,Nat.add_zero"],
 ["ur3f","u","J+2",4,"au","zu","mu","u_4,uLow4,Nat.add_zero,uFar5,xThree.1"],
 ["ur3s","u","J+2",5,"au","zu","mu","xThree.1,uLow5"],
 ["ur3t","u","J+2",6,"au","zu","mu","uLow6"],
 ["r3r2f","r3","J+2",4,"a3","z3","m3","r3Low4,r3Far5"],
 ["r3r2s","r3","J+2",5,"a3","z3","m3","r3Low5"],
 ["r3r2t","r3","J+2",6,"a3","z3","m3","r3Low6"],
 ["r2r1f","r2","J+2",4,"a2","z2","m2","r2Low4,Nat.add_zero,r2Far5"],
 ["r2r1s","r2","J+2",5,"a2","z2","m2","r2Low5"],
 ["r2r1t","r2","J+2",6,"a2","z2","m2","r2Low6"],
 ["r1df","r1","J+2",4,"a1","z1","m1","r1Low4,Nat.add_zero,r1Far5"],
 ["r1ds","r1","J+2",5,"a1","z1","m1","r1Low5"]];
 for(const[n,q,N,i,ad,mode,map,rewrites]of emits){
  has("flat.emission."+n,s,"have "+n+" := folded_emission_no_overflow "+q+" ("+N+") "+i+" (by omega) "+ad+".2.2.2.1 "+mode);
  has("flat.normalization."+n,s,"rw ["+map+" "+i+" (by omega),show "+N+"-1-"+i+"="+N+"-"+(i+1)+" by omega,"+rewrites+"] at "+n);
 }
 for(const[q,N,ad,mode,map,prefix]of [["w","J","aw","gw","mw","wv"],["v","J+1","av","gv","mv","vu"]]){
  for(const i of [5,6,7]){
   const n=prefix+(i+1);
   has("growing.emission."+n,s,"have "+n+" := xSevenGrowingEmission "+q+" ("+N+") "+i+" "+ad+" (by decide) (by omega) "+mode);
   const rs=i===5?q+"Low5,Nat.add_zero,"+q+"_4,"+q+"Far5":q+"Low"+i;
   has("growing.normalization."+n,s,"rw ["+map+" "+i+" (by omega),"+rs+"] at "+n);
  }
 }
 const apply3="(x 7) (w 5) (w 6) (w 7) (v 5) (v 6) (v 7) (u 5) (u 6) (u 7) (carry x (J-7)) (carry x (J-8)) (carry w (J-6)) (carry w (J-7)) (carry w (J-8)) (carry v (J+1-6)) (carry v (J+1-7)) (carry v (J+1-8)) (carry u (J+2-7)) (carry u (J+2-8)) xEighth xFar7Bit xFar8Bit wFar6Bit wFar7Bit wFar8Bit vFar6Bit vFar7Bit vFar8Bit uFar7Bit uFar8Bit xFar7 xw6 xw7 xw8 wFar6 wFar7 wv6 wv7 wv8 vFar6 vFar7 vu6 vu7 vu8 uFar7";
 has("scalar.three.all46_bindings",s,"have xThree := three_steps_x_fifteen_seven_scalar "+apply3);
 const apply4="(u 6) (r3 4) (r3 5) (r3 6) (r2 4) (r2 5) (r2 6) (r1 4) (r1 5) (r1 6) (d 4) (d 5) (carry u (J+2-6)) (carry u (J+2-7)) (carry r3 (J+2-6)) (carry r3 (J+2-7)) (carry r2 (J+2-6)) (carry r2 (J+2-7)) (carry r1 (J+2-6)) (carry r1 (J+2-7)) xThree.2.1 xThree.2.2.1 uFar6Bit uFar7Bit r3Far6Bit r3Far7Bit r2Far6Bit r2Far7Bit r1Far6Bit r1Far7Bit xThree.2.2.2 uFar6 ur3f ur3s ur3t r3Far6 r3r2f r3r2s r3r2t r2Far6 r2r1f r2r1s r2r1t r1Far6 r1df r1ds";
 has("scalar.four.all46_bindings",s,"exact four_flat_high_seventh_scalar "+apply4);
 has("intermediate.u_low6",s,"have uLow6 : carry u 6=1 := by change (u 5+carry u 5)/10=1 rw [uLow5,xThree.1] decide");
 has("alias.module",s,"let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn");
 has("alias.namespace",s,"let name := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission");
 has("alias.official_constructor",s,"Lean.mkPrivateNameCore supplier name");
 has("supplier.private_header",I.growingSupplier,"private theorem growing_emission (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hi : 0 < i) (hfit : i < L) (hg : carry p L = 1) : nextColumns p L i = (p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10");
 has("supplier.namespace",I.growingSupplier,"namespace Direct196Overflow.BTenEighteenZeroNineReturn");
 for(const[name,txt]of [
 ["carry","def carry (q : Nat → Nat) : Nat → Nat | 0 => 0 | i + 1 => (q i + carry q i) / 10"],
 ["bounded","∀ i, i ≤ L → carry q i ≤ 1"],
 ["reflected","carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"],
 ["emission","nextColumns q L i = (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10"]])has("foundation."+name,I.foundation,txt);
 for(const[k,module]of [["foundation","P196.Foundations.LychrelDigitSums"],["growingSupplier","P196.Direct196Overflow.BTenEighteenZeroNineReturn"],["agent107","P196.Agent107FoldedTransducer.Agent107TransducerDefs"]])eq("supplier_identity."+module,I.pins[k],{bytes:plan.providers[module].source.bytes,sha256:plan.providers[module].source.sha256,git_blob:plan.providers[module].source.git_blob});
 for(const[n,src]of [["three",I.scalarThree],["four",I.scalarFour]])yes("scalar.tactics_available."+n,!/\b(?:by_contra|aesop|linarith|nlinarith|exact_mod_cast|norm_num)\b/.test(src)&&imports(src).includes("Lean"));
 has("scalar.three.retained_condition",I.scalarThree,"u6=11 ∧ 13≤u7 ∧ u7≤15 ∧ (u7≤14 → uf7=1)");
 has("scalar.three.x0_split",I.scalarThree,"by_cases xZero : xf7=0");
 has("scalar.three.x1_ports",I.scalarThree,"have vZero : vf6=0 ∧ vf7=0 := by omega");
 has("scalar.four.retained_condition",I.scalarFour,"(uPort : t≤14 → uf7=1)");
 has("scalar.four.t_cases",I.scalarFour,"have tCases : t=13 ∨ t=14 ∨ t=15 := by omega");
 has("scalar.four.low_or_high",I.scalarFour,"r3t=8 ∨ (10≤r3t ∧ r3t≤12)");
 has("scalar.four.final_range",I.scalarFour,"df=13 ∧ 15≤ds");
 const original3=JSON.parse(I.originalThreeResult),original4=JSON.parse(I.originalFourResult);
 eq("retained.original_three_count",original3.count,200);eq("retained.original_four_count",original4.count,32);
 eq("retained.original_three_failures",original3.failures,[]);eq("retained.original_four_failures",original4.failures,[]);
 eq("retained.original_status3",original3.status,"EXECUTED_JS_NOT_LEAN");eq("retained.original_status4",original4.status,"EXECUTED_JS_NOT_LEAN");
 yes("scope.no_actual_orbit_premise",!main.includes("Canonical")&&!main.includes("orbit196"));
 yes("scope.no_statement_upgrade",wrap.includes("selectedPort")&&!main.includes("selectedPort"));

 return {qualification:"STATIC_SOURCE_API_REVIEW_ONLY; no Lean/native actions; no accepted proof replay; original 200/32 scalar records retained without rerunning enumeration",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length};
};
