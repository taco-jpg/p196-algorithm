function check(I,H) {
 const checks=[],add=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail?{detail}:{})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g,"");
 const im=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const split=s=>{let p=0,b=0,c=0,k=0,out=[];for(let j=0;j<s.length;j++){const x=s[j];if(x==="(")p++;if(x===")")p--;if(x==="[")b++;if(x==="]")b--;if(x==="⟨")c++;if(x==="⟩")c--;if(x==="∧"&&!p&&!b&&!c){out.push(s.slice(k,j).trim());k=j+1;}}out.push(s.slice(k).trim());return out;};
 for(const [key,expected]of Object.entries({firstbit:"928cd10bbd5929570fc1ffd2b02ce1c202693f2a",oldX:"897a510c5b517658cfaffda22cda427511ed63de",lateOne:"1b4b894f583aa9aeb33d38cadf99205149fb6240",physical:"088b5ba619f949f88acd9e29c27a7ed023680055",scalar:"da1b50475cbaf48b803f7ce3d2005e3bfd9b796c"}))add("parent.exact."+key,H.pin(I[key]).git_blob===expected);
 const cb=new Function(I.builders.core)()(I.coreBuildInputs),tb=new Function(I.builders.thin)()(I.thinBuildInputs),ab=new Function(I.builders.audit)()(I.auditBuildInputs),pb=new Function(I.builders.plan)()(I.planInputs,H);
 add("builder.core",cb.core===I.core);add("builder.thin",tb.thin===I.thin);
 for(const k of ["coreAudit","thinAudit","coreImported","thinImported"])add("builder."+k,ab[k]===I[k]);
 add("builder.plan",JSON.stringify(pb,null,2)+"\n"===I.plan);
 add("old.first_body.literal",I.core.includes("    (\n"+cb.firstBody+"\n    ) ∧ (u=0 → columnSum w W 5≠15)"));
 add("old.X_body.literal",I.core.includes("    (\n"+cb.xBody+"\n    ) ∧ ThirteenFiveNineFifteenSixthAt (t-1) R u r"));
 add("old.late_X_body.literal",I.thin.includes("      (\n"+tb.body+"\n      ) ∧\n"));
 const f=split(cb.firstBody),x=split(cb.xBody),late=split(tb.body);
 add("firstbit.field_count87",f.length===87);add("originalX.field_count31",x.length===31);add("lateX.field_count23",late.length===23);
 const fields={2:"11≤W",6:"Admissible K (columnSum y K)",7:"K=n",10:"(∀ i,i<n → nextColumns (columnSum y K) K i=columnSum d n i)",11:"carry (columnSum y K) K=0",22:"carry (columnSum y K) 5=0",31:"Admissible R (columnSum z R)",32:"R=K",35:"(∀ i,i<K → nextColumns (columnSum z R) R i=columnSum y K i)",36:"carry (columnSum z R) R=0",47:"carry (columnSum z R) 5=1",56:"Admissible W (columnSum w W)",57:"W+1=R",60:"(∀ i,i<R → nextColumns (columnSum w W) W i=columnSum z R i)",61:"carry (columnSum w W) W=1",62:"wordPrefix (columnSum w W) 5=[12,3+9*a,13,9,1+2*u]",72:"carry (columnSum w W) 5=0",86:"(u=1 → a=1)"};
 for(const[k,v]of Object.entries(fields))add("physical.field.f"+k,ws(f[k])===ws(v));
 add("X.width.exact",ws(x[5])==="R+1=n");
 add("X.low5.exact",ws(x[20])==="carry(columnSumrR)5=u");
 add("late.original_far5",ws(late[12])==="carry(columnSumxJ)(J-5)=(3+9*h-e)%2");
 add("late.original_bits",eq(late.slice(-3).map(ws),["b=1","e=0","h=0"]));
 add("no_predecessor_reselection",!I.core.includes("previous_columns")&&!I.thin.includes("previous_columns")&&!I.core.includes("canonical_unique")&&!I.thin.includes("canonical_unique"));
 add("one.originalX_call",(I.core.match(/Return\.previous_four_nine_fifteen_five_eleven\n/g)||[]).length===1);
 add("one.firstbit_call",(I.core.match(/FirstBit\.previous_thirteen_five_nine_fifteen_first_bit\n/g)||[]).length===1);
 add("one.lateOne_call",(I.thin.match(/LateOneCase\.actual_sixteen_eight_four_zero_late_one_case\n/g)||[]).length===1);
 add("no_new_scalar",!/^private theorem/m.test(I.core)&&!/^private theorem/m.test(I.thin)&&!I.core.includes("by decide")&&!I.thin.includes("by decide"));
 for(const[k,s]of[["core",I.core],["thin",I.thin]]){add("no_admissions."+k,!/\b(sorry|admit|axiom|native_decide)\b/.test(s.replace(/^#print axioms.*$/gm,"")));add("source_only."+k,s.includes("SOURCE_ONLY_UNCOMPILED"));}
 add("public.core.exact",I.core.includes(I.coreType+" := by"));
 add("public.thin.exact",I.thin.includes(I.thinType+" := by"));
 add("public.thin.no_extra_hypothesis",ws(I.thinType)==="theoremactual_sixteen_eight_four_zero_late_sixth_fifteen(tn:Nat)(d:Nat→Nat)(late:109≤t)(can:Canonical(orbit196t)dn)(head:wordPrefix(columnSumdn)4=[16,8,4,0]):LateOneCaseSixthFifteenAttnd");
 add("physical28arg_call",I.core.includes("wFifth bad dFifth f72 f47 f22 zeroD5\n        (by simpa only [widthN] using far5)"));
 add("thin_derive_port",I.thin.includes("simpa only [e0,h0] using farX5"));
 add("wholefirst_retained",I.core.includes("wholeEarlierBody,selectedSixth"));
 add("wholeX_retained",I.core.includes("wholeXBody,selectedEarlier"));
 add("wholelateX_retained",I.thin.includes("x,e,wholeXBody,selectedHistory"));
 const P=JSON.parse(I.plan),L=JSON.parse(I.planInputs.plans.lateOne_plan);
 for(const[m,row]of Object.entries(L.providers))add("literal.provider."+m,eq(P.providers[m],row));
 for(const[m,row]of Object.entries(L.pending_providers))add("literal.pending."+m,eq(P.pending_providers[m],row));
 for(const row of L.targets)add("literal.parent_target."+row.module,eq(P.pending_providers[row.module],row));
 const rows={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(r=>[r.module,r]))},positions=new Map(P.topological_order.map((m,j)=>[m,j]));
 add("graph199",Object.keys(rows).length===199&&positions.size===199&&Object.keys(P.graph).length===199);
 for(const[m,row]of Object.entries(rows)){add("graph.imports."+m,eq(P.graph[m],row.imports));add("graph.order."+m,row.imports.every(d=>P.standard_roots.includes(d)||positions.get(d)<positions.get(m)));}
 add("graph304edges",Object.values(P.graph).flat().filter(d=>!P.standard_roots.includes(d)).length===304);
 add("qualification139plus22",P.accepted_object_provider_count===139&&P.historical_source_rows_with_null_object_metadata===22&&P.inherited_source_provider_count===161);
 add("metadata_two_variants",P.new_pending_metadata_variants.length===2);
 for(const v of P.new_pending_metadata_variants){add("variant.source."+v.module,eq(v.selected_row.source,v.other_row.source));add("variant.audit."+v.module,eq(v.selected_row.audit,v.other_row.audit));add("variant.imports."+v.module,eq(v.selected_row.imports,v.other_row.imports));}
 add("all_reachable",P.omitted_union_nodes.length===0&&P.minimal_target_closures[P.targets[1].module].length===199&&P.minimal_target_closures[P.targets[0].module].length===168);
 for(const[k,target]of[["core",P.targets[0]],["thin",P.targets[1]]]){
  add("new_imports."+k,eq(im(I[k]),target.imports));add("new_source_pin."+k,eq(H.pin(I[k]),target.source));add("new_audit_pin."+k,eq(H.pin(I[k+"Audit"]),target.audit));
  add("new_imported_pin."+k,eq(H.pin(I[k+"Imported"]),target.imported_audit));
  for(const endpoint of [...target.theorem_endpoints,...target.definition_endpoints]){
   add("print.source."+endpoint,I[k].includes("#print axioms "+endpoint));add("print.fullaudit."+endpoint,I[k+"Audit"].includes("#print axioms "+endpoint));add("print.imported."+endpoint,I[k+"Imported"].includes("#print axioms "+endpoint));
  }
 }
 return {schema:"p196.case100.sixth15.consumer-author-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"AUTHOR_CHECK_FAILURE",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,native_actions:0,independent_peer_claim:false,finite_profile_reruns:0};
}return check;