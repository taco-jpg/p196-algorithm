
function review(I,H,U){
 const checks=[],add=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sort=x=>[...x].sort();
 const P=JSON.parse(I.plan),B=JSON.parse(I.parentPlan),Q=JSON.parse(I.physicalPlan);
 const {norm,decl,body,stripParens,splitAnd,examples,signature}=U;
 const pins={core:"af68db457764222a7a649c726a41f340068dcbb1",coreAudit:"cfb0d0a142162ea8c84e3871d4e3e4f1c09d6e92",coreImported:"df8810db6f501b27277561a492a70cffb01b16a8",thin:"dc64552b925952b06d72f86d9a4d98ed938ccaa3",thinAudit:"411c0eefe9505e8b9975db6652f4e38288c6daa5",thinImported:"95b6d85d82c285bb8ffdc3d02bd44c417106cc4c",plan:"bed95c25a3ecff22e9f1b1a8ef5739c5f2a68f0d",parentCore:"4c5f920b6bf71f977d87c22edbda618d095f6a69",parentThin:"513df0096393a1f8752fbc619b946c10a740cc15",parentPlan:"d73f4e9a3ef630ed9d9b6649f2d254f3df5cf3f5",physical:"ed4e9b41b231bd1dbe2912dca87289fd47d4b8ed",physicalAudit:"f79099bcc883184cb1068bfef42b2bbb7e494d3d",physicalPlan:"6f672be6df376831c4ee6ae2ecd457e7f2c14d16",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2"};
 for(const[k,p]of Object.entries(pins))add("whole_input."+k,H.pin(I[k]).git_blob===p);
 const d1=decl(I.core,"def","ThirteenFiveNineFifteenSeventhAt"),o1=decl(I.parentCore,"def","ThirteenFiveNineFifteenSixthAt"),anchor="(w : Nat → Nat) (W a k : Nat),";
 const newParts=body(d1).split(anchor),oldParts=body(o1).split(anchor),oldTail=oldParts[1].trim(),newTail=newParts[1].trim(),newConj=splitAnd(newTail);
 add("definition1.same_quantifiers",newParts.length===2&&oldParts.length===2&&norm(newParts[0])===norm(oldParts[0]));
 add("definition1.whole_parent_conjunct",newConj.length===2&&norm(stripParens(newConj[0]))===norm(oldTail));
 add("definition1.only_new_restriction",norm(newConj[1])===norm("(u=1 → (columnSum w W 5=7 ∨ columnSum w W 5=16) → (columnSum w W 6=3 ∨ columnSum w W 6=12) → False)"));
 const oldFields=splitAnd(stripParens(splitAnd(oldTail)[0]));
 add("old87.retained",oldFields.length===87);
 const labels=I.core.match(/rcases earlierFields with ⟨([\s\S]*?)⟩/)[1].replace(/\s+/g,"").split(",");
 add("old87.projection_names",eq(labels,[...Array(86).keys()].map(i=>"f"+String(i).padStart(2,"0")).concat("firstBit")));
 const d2=decl(I.core,"def","FourNineFifteenFiveElevenSeventhAt"),o2=decl(I.parentCore,"def","FourNineFifteenFiveElevenSixthAt");
 add("definition2.complete_inverse",norm(d2.replaceAll("SeventhAt","SixthAt"))===norm(o2));
 const dt=decl(I.thin,"def","LateOneCaseSeventhThreeTwelveAt"),ot=decl(I.parentThin,"def","LateOneCaseSixthFifteenAt");
 const rt=dt.replaceAll("LateOneCaseSeventhThreeTwelveAt","LateOneCaseSixthFifteenAt").replaceAll("BCase100SeventhThreeTwelveReturn.FourNineFifteenFiveElevenSeventhAt","BCase100SixthFifteenReturn.FourNineFifteenFiveElevenSixthAt");
 add("thin_definition.complete_inverse",norm(rt)===norm(ot));

 const coreName="refine_four_nine_fifteen_five_eleven_seventh",thinName="actual_sixteen_eight_four_zero_late_seventh_three_twelve";
 const cs=signature(I.core,coreName),ts=signature(I.thin,thinName);
 add("core.full_type",norm(cs)===norm("(t n : Nat) (x : Nat → Nat) (far5 : carry (columnSum x n) (n-5)=1) (original : _root_.Direct196Overflow.BCase100SixthFifteenReturn.FourNineFifteenFiveElevenSixthAt t n x) : FourNineFifteenFiveElevenSeventhAt t n x"));
 add("thin.full_type",norm(ts)===norm("(t n : Nat) (d : Nat → Nat) (late : 109≤t) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[16,8,4,0]) : LateOneCaseSeventhThreeTwelveAt t n d"));
 const oldts=signature(I.parentThin,"actual_sixteen_eight_four_zero_late_sixth_fifteen");
 add("thin.original_caller_exact",norm(ts.replaceAll("LateOneCaseSeventhThreeTwelveAt","LateOneCaseSixthFifteenAt"))===norm(oldts));
 const ae=examples(I.coreAudit),te=examples(I.thinAudit);
 add("audit.full_example_counts",ae.length===3&&te.length===2);
 add("audit.core_full_type",norm(ae[0].split(":=")[0])===norm(cs));
 add("audit.thin_full_type",norm(te[0].split(":=")[0])===norm(ts));
 for(const[id,example,definition]of [["oldest",ae[1],d1],["incoming",ae[2],d2],["late",te[1],dt]]){
  add("audit.literal_body."+id,example.split("↔")[1].split(":= Iff.rfl")[0].trim()===body(definition)&&example.includes(":= Iff.rfl"));
 }
 for(const[k,aud,imp,names]of [
 ["core",I.coreAudit,I.coreImported,[coreName,"ThirteenFiveNineFifteenSeventhAt","FourNineFifteenFiveElevenSeventhAt"]],
 ["thin",I.thinAudit,I.thinImported,[thinName,"LateOneCaseSeventhThreeTwelveAt"]]]){
  const prefix=P.targets[k==="core"?0:1].module.replace(/^P196\./,"");
  for(const name of names)for(const[type,s]of [["source",I[k]],["full",aud],["imported",imp]])add("axioms."+k+"."+type+"."+name,s.includes("#print axioms "+prefix+"."+name));
  add("axioms.count."+k,[I[k],aud,imp].every(s=>(s.match(/^#print axioms /gm)||[]).length===names.length));
 }
 add("physical.api_audit_exact",norm(examples(I.physicalAudit)[0].split(":=")[0])===norm(signature(I.physical,"physical_seventh_three_twelve_impossible")));
 const fieldExpected={
  2:"11≤W",6:"Admissible K (columnSum y K)",7:"K=n",
  10:"(∀ i,i<n → nextColumns (columnSum y K) K i=columnSum d n i)",11:"carry (columnSum y K) K=0",22:"carry (columnSum y K) 5=0",
  31:"Admissible R (columnSum z R)",32:"R=K",
  35:"(∀ i,i<K → nextColumns (columnSum z R) R i=columnSum y K i)",36:"carry (columnSum z R) R=0",47:"carry (columnSum z R) 5=1",
  56:"Admissible W (columnSum w W)",57:"W+1=R",
  60:"(∀ i,i<R → nextColumns (columnSum w W) W i=columnSum z R i)",61:"carry (columnSum w W) W=1",
  62:"wordPrefix (columnSum w W) 5=[12,3+9*a,13,9,1+2*u]",72:"carry (columnSum w W) 5=0",86:"(u=1 → a=1)"};
 for(const[i,s]of Object.entries(fieldExpected))add("physical.field."+i,norm(oldFields[Number(i)])===norm(s));
 add("physical.scope_room",I.physical.includes("(room : 8≤W)")&&norm(oldFields[2])==="11≤W");
 add("physical.same_rows",I.core.includes("W (columnSum w W) (columnSum z R) (columnSum y K)")&&I.core.includes("(columnSum r M) (columnSum x n)"));
 add("physical.low5_order",I.core.includes("wFifth sixthCase seventhCase dFifth f72 f47 f22 oneD5"));
 add("physical.lowD5",I.core.includes("have oneD5 : carry (columnSum r M) 5=1 := lowD5.trans uOne"));
 add("physical.same_far5",I.core.includes("(by simpa only [widthN] using far5)"));
 add("same_body.construct",I.core.includes("retainedEarlierBody,selectedSeventh")&&I.core.includes("wholeXBody,selectedEarlier")&&I.core.includes("have earlierFields := retainedEarlierBody.1"));
 add("same_history.no_reselection",!I.core.includes("previous_thirteen_five_nine_fifteen")&&!I.core.includes("previous_four_nine_fifteen_five_eleven_sixth"));
 add("thin.old_caller_once",(I.thin.match(/\.actual_sixteen_eight_four_zero_late_sixth_fifteen\b/g)||[]).length===1);
 add("thin.same_original_history",I.thin.includes("(t-7) J x selectedFar5 originalHistory")&&I.thin.includes("x,e,wholeXBody,selectedHistory"));
 add("thin.far5_original",I.thin.includes("simpa only [e0,h0] using farX5")&&dt.includes("carry (columnSum x J) (J-5)=(3+9*h-e)%2"));
 add("canonical_admissible.exact_api",I.foundation.includes("theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : Admissible L (columnSum d L) := by"));

 function terms(s){const out=[];let depth=0,start=-1;for(let i=0;i<s.length;i++){if(start<0&&!/\s/.test(s[i]))start=i;if("([⟨{".includes(s[i]))depth++;if(")]⟩}".includes(s[i]))depth--;if(depth===0&&/\s/.test(s[i])&&start>=0){out.push(s.slice(start,i));start=-1;}}if(start>=0)out.push(s.slice(start));return out;}
 const physicalName="_root_.Direct196Overflow.BCase100SeventhThreeTwelvePhysical.physical_seventh_three_twelve_impossible";
 const ci=I.core.indexOf(physicalName)+physicalName.length,ce=I.core.indexOf("\n  have selectedEarlier",ci),actualArgs=terms(I.core.slice(ci,ce));
 const expectedArgs=["W","(columnSum w W)","(columnSum z R)","(columnSum y K)","(columnSum r M)","(columnSum x n)","(by omega)","f56","(by simpa only [widthR] using f31)","(by simpa only [widthK] using f06)","(by simpa only [widthM] using adD)","(by simpa only [widthN] using adX)","f61","(by simpa only [widthR] using f36)","(by simpa only [widthK] using f11)","(by simpa only [widthM] using oneD)","(by simpa only [widthR] using f60)","(by simpa only [widthK,widthR] using f35)","(by simpa only [widthK,widthM] using f10)","(by simpa only [widthM,widthN] using mapsD)","wFifth","sixthCase","seventhCase","dFifth","f72","f47","f22","oneD5","(by simpa only [widthN] using far5)"];
 add("physical.29_arguments",actualArgs.length===29);
 for(let i=0;i<29;i++)add("physical.argument."+i,norm(actualArgs[i]||"")===norm(expectedArgs[i]));
 for(const[k,v]of Object.entries(B.providers))add("provider.literal."+k,eq(P.providers[k],v));
 add("provider161.no_extra",eq(sort(Object.keys(P.providers)),sort(Object.keys(B.providers)))&&Object.keys(P.providers).length===161);
 add("provider139plus22.retained",B.accepted_object_provider_count===139&&B.historical_source_rows_with_null_object_metadata===22);
 for(const[k,v]of Object.entries(B.pending_providers))add("old_pending.literal."+k,eq(P.pending_providers[k],v));
 for(const r of B.targets)add("old_target.literal."+r.module,eq(P.pending_providers[r.module],r));
 for(const r of Q.targets)add("new_physical.literal."+r.module,eq(P.pending_providers[r.module],r));
 for(const[k,v]of Object.entries(Q.pending_providers))add("physical_pending.literal."+k,eq(P.pending_providers[k],v));
 for(const[k,v]of Object.entries(B.graph))add("old_graph.literal."+k,eq(P.graph[k],v));
 const all={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(r=>[r.module,r]))},nodes=Object.keys(all),graphKeys=Object.keys(P.graph),order=P.topological_order,rank=new Map(order.map((m,i)=>[m,i]));
 add("graph203.nodes",nodes.length===203&&eq(sort(nodes),sort(graphKeys))&&order.length===203&&new Set(order).size===203&&eq(sort(order),sort(nodes)));
 let edges=0;for(const[m,imports]of Object.entries(P.graph))for(const imp of imports){
  if(imp.startsWith("P196.")){edges++;add("graph.edge."+m+"."+imp,!!all[imp]&&rank.get(imp)<rank.get(m));}
  else add("graph.standard."+m+"."+imp,P.standard_roots.includes(imp));
 }
 add("graph310.edges",edges===310&&P.project_import_edges===310&&P.node_count===203);
 add("graph.scope_counts",P.inherited_source_provider_count===161&&P.pending_provider_count===40&&P.target_count===2&&Object.keys(P.pending_providers).length===40);
 function closure(m,out=new Set()){if(out.has(m))return out;out.add(m);for(const d of P.graph[m]||[])if(d.startsWith("P196."))closure(d,out);return out;}
 const actualImports=s=>[...s.matchAll(/^import\s+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 for(let i=0;i<P.targets.length;i++){
  const r=P.targets[i],key=i?"thin":"core",a=i?"thinAudit":"coreAudit",imp=i?"thinImported":"coreImported";
  add("target.source."+key,eq(r.source,H.pin(I[key])));
  add("target.audit."+key,eq(r.audit,H.pin(I[a])));
  add("target.imported."+key,eq(r.imported_audit,H.pin(I[imp])));
  add("target.imports."+key,eq(r.imports,actualImports(I[key]))&&eq(r.imports,P.graph[r.module]));
  add("target.minimal."+key,closure(r.module).size===P.minimal_target_closures[r.module]&&closure(r.module).size===(i?203:171));
  add("target.pending."+key,r.status==="SOURCE_ONLY_UNCOMPILED"&&r.full_theorem_count===1&&r.definition_count===(i?1:2));
 }
 add("target.only_new_endpoints",P.targets.reduce((n,r)=>n+r.full_theorem_count,0)===2&&P.targets.reduce((n,r)=>n+r.definition_count,0)===3);
 add("parent_plan_pins",P.parent_plan===pins.parentPlan&&P.physical_subplan===pins.physicalPlan);
 for(const k of ["core","thin"]){
  add("source.no_new_unsafe."+k,!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(I[k]));
  add("source.options."+k,I[k].includes("set_option autoImplicit false")&&I[k].includes("set_option Elab.async false"));
  add("source.no_private_reproof."+k,!/^private |^macro /m.test(I[k]));
 }
 add("scalar.source_pin",H.pin(I.scalarReference).git_blob==="f1fe4b9f41fe02010e7ab6ee0320076d877698e0");
 for(const[k,m]of [["physical","P196.Direct196Overflow.BCase100SeventhThreeTwelvePhysical"],["scalarReference","P196.Direct196Overflow.BCase100SeventhThreeTwelveScalar"]])add("new_parent.graph_imports."+m,eq(actualImports(I[k]),P.graph[m])&&eq(P.pending_providers[m].imports,P.graph[m]));
 add("native0",I.runtime.native_actions===0&&P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
 return {schema:"p196-u1-consumer-distinct-peer-checks-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_API_NATIVE_PENDING":"FINDINGS",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,scope:{new_theorems:2,new_predicates:3,physical_arguments:29,inherited_body_fields:87,providers:161,pending:40,targets:2,nodes:203,project_edges:310,minimal_core:171,minimal_thin:203},runtime:{native_actions:0,provider_replays:0,object_acquisitions:0,ref_actions:0},qualification:"Independent new-consumer source/API/contract checks. No scalar or inverse enumeration, accepted-proof replay or Lean execution. The reviewer authored the existing W15 parents, not these new targets."};
}
return review;
