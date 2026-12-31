export function reviewExactFifth(B,pin,enumerateExactFifths){
 const checks=[],need=(id,ok,detail)=>checks.push({id,ok:!!ok,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const eqPin=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&(a.blob||a.git_blob)===(b.blob||b.git_blob);
 const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/\s+/g,"");
 const imports=s=>[...s.matchAll(/^import\s+([^\s]+)/gm)].map(m=>m[1]);
 const F=B.files,M=JSON.parse(B.map),S=F["BSixteenEightFourZeroExactFifth.lean"],A=F["BSixteenEightFourZeroExactFifth.full2.audit.lean"],P=JSON.parse(F["closure-plan.json"]),I=JSON.parse(F["complete-inputs.json"]),Q=JSON.parse(I.parent_plan_text),T=P.targets[0],ns="Direct196Overflow.BSixteenEightFourZeroExactFifth.";
 need("source.identity",pin(S).blob==="6248280ca88f446ad2886ca2f20637487e7eb40f");
 need("audit.identity",pin(A).blob==="82244082ae3369dd7965df690fa6ac947acae8e3");
 need("packet_count",M.files.length===9&&Object.keys(F).length===9);
 for(const r of M.files)need("packet."+r.relative_path,eqPin(pin(F[r.relative_path]),r));
 need("complete_source_in_inputs",I.source.body===S&&I.source.sha===pin(S).blob);need("complete_audit_in_inputs",I.audit.body===A&&I.audit.sha===pin(A).blob);
 need("complete_plan_in_inputs",I.plan_text===F["closure-plan.json"]);
 need("parent_source_literal",I.parent_source.body===B.parent_source&&I.parent_source.sha===pin(B.parent_source).blob);
 need("parent_audit_literal",I.parent_audit.body===B.parent_audit&&I.parent_audit.sha===pin(B.parent_audit).blob);
 need("parent_plan_literal",I.parent_plan_text===B.parent_plan);
 need("grandparent_source_literal",I.grandparent_source.body===B.grandparent_source&&I.grandparent_source.sha===pin(B.grandparent_source).blob);
 need("grandparent_audit_literal",I.grandparent_audit.body===B.grandparent_audit&&I.grandparent_audit.sha===pin(B.grandparent_audit).blob);
 need("parent_peer_literal",I.parent_peer.body===B.parent_peer&&I.parent_peer.sha===pin(B.parent_peer).blob&&same(I.parent_peer.data,JSON.parse(B.parent_peer)));
 need("grandparent_peer_literal",I.grandparent_peer.body===B.grandparent_peer&&I.grandparent_peer.sha===pin(B.grandparent_peer).blob&&same(I.grandparent_peer.data,JSON.parse(B.grandparent_peer)));
 need("source_target_binding",eqPin(T.source,pin(S))&&eqPin(T.audit,pin(A))&&same(T.imports,imports(S)));
 const scalarName="shared_fifth_scalar_forced",actualName="actual_sixteen_eight_four_zero_exact_fifths",defName="ExactLowBranchFifthsAt";
 const scalarBinders="(v u x y z a0 b0 a1 b1 a2 b2 f g : Nat) (lower : 5≤v) (upper : v≤9) (fb : f<2) (gb : g<2) (emission : u=v+4+f) (reverse : f=(v+g)/10) (c0 : acceptedExact16840Ten[NgCell] u 0 1 x a0 b0) (c1 : acceptedExact16840Ten[NgCell] x 1 0 y a1 b1) (c2 : acceptedExact16840Ten[NgCell] y 0 0 z a2 b2) (last : z≤9)";
 const actualBinders="(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[16,8,4,0])";
 const header=name=>{const a=S.indexOf("\ntheorem "+name)+1;return S.slice(a,S.indexOf(":= by",a));};
 need("scalar.full_source_type",clean(header(scalarName))===clean("theorem "+scalarName+" "+scalarBinders+" : v=6 ∧ u=10 ∧ f=0"));
 need("actual.full_source_type",clean(header(actualName))===clean("theorem "+actualName+" "+actualBinders+" : "+defName+" t n d"));
 const ac=A.split("#check ").slice(1).map(s=>s.split(/(?:\n#|\nexample)/)[0].trim());
 const scalarType="∀ "+scalarBinders+", v=6 ∧ u=10 ∧ f=0";
 const actualType="∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4=[16,8,4,0] → "+ns+defName+" t n d";
 need("scalar.full_audit_type",ac.some(s=>clean(s)===clean("(@"+ns+scalarName+" : "+scalarType+")")));
 need("actual.full_audit_type",ac.some(s=>clean(s)===clean("(@"+ns+actualName+" : "+actualType+")")));
 need("definition.signature",ac.some(s=>clean(s)===clean("(@"+ns+defName+" : Nat → Nat → (Nat → Nat) → Prop)")));
 need("declaration_counts",[...S.matchAll(/^theorem /gm)].length===2&&[...S.matchAll(/^def /gm)].length===1&&ac.length===3);
 const ds=S.indexOf("\ndef "+defName)+1,dbody=S.slice(S.indexOf(":=",ds)+2,S.indexOf("\ntheorem "+actualName)).trim();
 const example=A.slice(A.indexOf("\nexample ")+1).split(/^#print/m)[0],auditBody=example.match(/=\s*\(([\s\S]*)\)\s*:=\s*rfl\s*$/)?.[1];
 need("predicate.full_audit_body",auditBody!==undefined&&clean(auditBody)===clean(dbody));
 need("whole_parent_conjunct",clean(dbody).startsWith("LowBranchFifthsAttnd∧"));
 const parentDefStart=B.parent_source.indexOf("\ndef LowBranchFifthsAt")+1,parentBody=B.parent_source.slice(B.parent_source.indexOf(":=",parentDefStart)+2,B.parent_source.indexOf("\ntheorem actual_sixteen_eight_four_zero_shared_fifths")).trim(),oldExists=parentBody.slice(parentBody.indexOf("∃"));
 need("whole_old_existential_body",clean(dbody.slice(dbody.indexOf("∃"))).startsWith(clean(oldExists)+"∧"));
 const endpoints=[ns+scalarName,ns+actualName,ns+defName];
 for(const [label,text] of [["source",S],["audit",A]])need("axiom_endpoints."+label,same([...text.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),endpoints));
 need("target_endpoints",same(T.theorem_endpoints,endpoints.slice(0,2))&&same(T.definition_endpoints,endpoints.slice(2))&&T.full_theorem_count===2&&T.definition_count===1);
 need("no_holes",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 const providers=Object.keys(P.providers),pending=Object.keys(P.pending_providers),nodes=Object.keys(P.graph),order=P.topological_order,pos=Object.fromEntries(order.map((n,i)=>[n,i]));
 need("graph_counts",providers.length===139&&pending.length===2&&nodes.length===142&&P.project_import_edges===214&&P.accepted_provider_count===139&&P.pending_provider_count===2&&P.node_count===142);
 for(const n of providers)need("literal_accepted."+n,same(P.providers[n],Q.providers[n]));
 for(const [n,r] of Object.entries(Q.pending_providers))need("literal_grandparent."+n,same(P.pending_providers[n],r));
 need("literal_parent_pending",same(P.pending_providers[Q.targets[0].module],Q.targets[0]));
 for(const n of pending)need("no_pending_acceptance."+n,P.pending_providers[n].status==="SOURCE_ONLY_UNCOMPILED"&&!P.pending_providers[n].object);
 need("topological_node_set",order.length===nodes.length&&new Set(order).size===nodes.length&&same(order.slice().sort(),nodes.slice().sort()));
 const rows={...P.providers,...P.pending_providers,[T.module]:T};let edges=0;
 for(const n of nodes){
  need("graph_imports."+n,same(P.graph[n],rows[n]?.imports));
  for(const d of P.graph[n]){
   if(d.startsWith("P196.")){edges++;need("ordered_edge."+n+"<-"+d,pos[d]!==undefined&&pos[d]<pos[n]);}
   else need("standard_root."+n+"<-"+d,["Lean","Std"].includes(d));
  }
 }
 need("edge_count",edges===214);
 const seen=new Set();function visit(n){if(seen.has(n))return;seen.add(n);for(const d of P.graph[n]||[])if(d.startsWith("P196."))visit(d);}visit(T.module);
 need("minimal_closure",seen.size===142);
 for(const [n,body] of Object.entries(I.accepted_sources)){
  need("accepted_called_source."+n,eqPin(pin(body),P.providers[n].source));
  need("accepted_called_imports."+n,same(imports(body),P.providers[n].imports));
 }
 for(const a of B.apis)need("called_full_API."+a.name,(I.accepted_sources[a.module]||B.extra_sources[a.module]).includes(a.declaration||a.type));
 for(const [n,body] of Object.entries(B.extra_sources))need("extra_API_source."+n,eqPin(pin(body),P.providers[n].source));
 const anchors=[
 ["whole_parent_saved","have allKeep := all"],
 ["original_four_rows","r1,r2,r3,r4,h1,h2,h3,h4,_oldHistory⟩ := parent"],
 ["cell_U_to_A","(columnSum r4 n) n 4 0 1 (columnSum r3 n 4) ad4 (by omega) zero4"],
 ["cell_A_to_B","(columnSum r3 n) n 4 1 0 (columnSum r2 n 4) ad3 (by omega) zero3"],
 ["cell_B_to_C","(columnSum r2 n) n 4 0 0 (columnSum r1 n 4) ad2 (by omega) zero2"],
 ["C_far_bound","rw [far1] at reverse"],
 ["same_time_U","have can4' : Canonical (orbit 196 (t-4)) r4 n := by"],
 ["unique_actual_join","(SevenColumnKernel.PalindromeBridge.canonical_unique can4' canU).2"],
 ["column_join_both_digits","rw [digits 4 (by omega),digits (n-1-4) (by omega)]"],
 ["join_transported_to_cell","rw [fifthSame] at cell4"],
 ["V_actual_history","have headV : wordPrefix q 4=[10,9,0,4] := historyV.2.1"],
 ["V_low_recurrence","change (q 3+(q 2+(q 1+(q 0+0)/10)/10)/10)/10=0"],
 ["V_reverse_index","simpa only [Nat.sub_sub,Nat.reduceAdd] using hh"],
 ["V_growing_emission","change columnSum u n 4=(q 4+0)%10+(4+f)%10 at emissionV"],
 ["three_cells_and_last_bound","f g lower upper fbit gbit emission reverseV cell4 cell3 cell2 lastBound"],
 ["W_relation_preserved","change columnSum w J 4=q 4-3+9*h at relation"],
 ["prefix_U","rw [historyU.2.1,exactU]"],
 ["prefix_V","rw [headV,exactV]"],
 ["prefix_W","rw [headW,exactW]"],
 ["final_same_tuple","exact ⟨allKeep,u,v,w,R,J,b,h,canU,historyU,uFar4,canV,historyV,"],
 ["final_relation_not_overwritten","bbit,hbit,headW,lowW4,farW4,lower,upper,originalRelation,lowW5,"]
 ];
 for(const [id,fragment] of anchors)need("proof_binding."+id,S.includes(fragment));
 const enumerated=enumerateExactFifths(),saved=JSON.parse(F["scalar-results.json"]),key=r=>JSON.stringify([r.v,r.u,r.f,r.g,r.edges.map(e=>[e.x,e.lo,e.hi,e.y,e.a,e.b])]);
 need("complete_four_edge_profiles",same(enumerated.four.map(key).sort(),saved.rows.map(key).sort()));
 need("four_edge_profile_count",enumerated.four.length===30);
 need("three_cell_profile_count",enumerated.three.length===16);
 for(const [label,collection] of [["lemma_three",enumerated.three],["diagnostic_four",enumerated.four]]){
  for(const r of collection)need("scalar."+label+"."+key(r),r.v===6&&r.u===10&&r.f===0&&r.edges.every(e=>e.x<=18&&e.a<=1&&e.b<=1&&e.a===Math.floor((e.x+e.lo)/10)&&e.hi===Math.floor((e.x+e.b)/10)&&e.y+10*(e.a+e.hi)===2*e.x+e.lo+e.b));
 }
 need("both_next_far_bits_survive",[0,1].every(g=>enumerated.three.some(r=>r.g===g)));
 need("no_new_execution",P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
 return {schema:"p196.low16840-exact-fifth.independent-checks.v1",passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,checks,scalar_profiles:enumerated,contracts:{scalar:{name:ns+scalarName,type:scalarType},actual:{name:ns+actualName,type:actualType},predicate:{name:ns+defName,body:dbody},axiom_endpoints:endpoints},native_actions:0,accepted_provider_replays:0,raw_object_reads:0};
}
