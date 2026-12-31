export function reviewSharedFifths(B,pin,enumerateSharedFifths) {
 const C=[],need=(id,ok,detail)=>C.push({id,ok:!!ok,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const eqPin=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob||a.blob)===(b.git_blob||b.blob);
 const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/\s+/g,"");
 const imports=s=>[...s.matchAll(/^import\s+([^\s]+)/gm)].map(x=>x[1]);
 const {source:S,audit:A}=B,I=JSON.parse(B.inputs),P=JSON.parse(B.plan),Q=I.parent_plan,T=P.targets[0],ns="Direct196Overflow.BSixteenEightFourZeroFifth.";
 for(const [name,blob] of Object.entries(B.expected))need("identity."+name,pin(B[name]).blob===blob);
 need("complete_source_in_inputs",I.source===S);need("complete_audit_in_inputs",I.audit===A);
 need("parent_source_literal",I.parent_source===B.parent_source);need("parent_audit_literal",I.parent_audit===B.parent_audit);
 need("parent_plan_literal",same(Q,JSON.parse(B.parent_plan)));
 need("parent_peer_status",JSON.parse(B.parent_peer).status==="PASS_SOURCE_API_REVIEW_NATIVE_NOT_RUN");
 need("target_source_pin",eqPin(T.source,pin(S)));need("target_audit_pin",eqPin(T.audit,pin(A)));
 need("target_imports",same(T.imports,imports(S)));need("target_source_only",T.status==="SOURCE_ONLY_UNCOMPILED");
 const theorem="actual_sixteen_eight_four_zero_shared_fifths",definition="LowBranchFifthsAt";
 const expectedHeader="theorem "+theorem+" (t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[16,8,4,0]) : LowBranchFifthsAt t n d";
 const type="∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4=[16,8,4,0] → "+ns+definition+" t n d";
 const theoremStart=S.indexOf("\ntheorem "+theorem)+1;
 need("public_full_type",clean(S.slice(theoremStart,S.indexOf(":= by",theoremStart)))===clean(expectedHeader));
 const ac=A.split("#check ").slice(1).map(s=>s.split(/(?:\n#|\nexample)/)[0].trim());
 need("audit_full_type",ac.some(s=>clean(s)===clean("(@"+ns+theorem+" : "+type+")")));
 need("definition_signature",ac.some(s=>clean(s)===clean("(@"+ns+definition+" : Nat → Nat → (Nat → Nat) → Prop)")));
 need("declaration_counts",[...S.matchAll(/^theorem /gm)].length===1&&[...S.matchAll(/^def /gm)].length===1&&ac.length===2);
 const dstart=S.indexOf("\ndef "+definition)+1,dbody=S.slice(S.indexOf(":=",dstart)+2,theoremStart).trim();
 const example=A.slice(A.indexOf("\nexample ")+1).split(/^#print/m)[0];
 const body=example.match(/=\s*\(([\s\S]*)\)\s*:=\s*rfl\s*$/)?.[1];
 need("expanded_predicate_body",body!==undefined&&clean(body)===clean(dbody));
 need("one_full_parent_conjunct",clean(dbody).startsWith("SixteenEightFourZeroEarlierAttnd∧10≤n∧"));
 need("whole_U_history",dbody.includes("OneZeroTenFourEarlierAt (t-4) n u"));
 need("whole_V_history",dbody.includes("TenNineZeroFourEarlierAt (t-5) R v"));
 for(const [name,text] of [["source",S],["audit",A]]){
  const prints=[...text.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]);
  need("prints."+name,same(prints,[ns+theorem,ns+definition]));
 }
 need("endpoints",same(T.theorem_endpoints,[ns+theorem])&&same(T.definition_endpoints,[ns+definition])&&T.full_theorem_count===1&&T.definition_count===1);
 need("no_holes_or_axioms",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 need("options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
 const modules=Object.keys(P.providers),pending=Object.keys(P.pending_providers),nodes=Object.keys(P.graph),order=P.topological_order,pos=Object.fromEntries(order.map((x,i)=>[x,i]));
 need("graph_counts",modules.length===139&&pending.length===1&&nodes.length===141&&P.accepted_provider_count===139&&P.pending_provider_count===1&&P.node_count===141&&P.project_import_edges===213);
 need("pending_parent_entire_row",same(P.pending_providers[Q.targets[0].module],Q.targets[0]));
 need("pending_parent_no_object",!P.pending_providers[Q.targets[0].module].object&&P.pending_providers[Q.targets[0].module].status==="SOURCE_ONLY_UNCOMPILED");
 need("topological_node_set",order.length===nodes.length&&new Set(order).size===nodes.length&&same(order.slice().sort(),nodes.slice().sort()));
 for(const module of modules)need("literal_provider."+module,same(P.providers[module],Q.providers[module]));
 let edges=0;const rows={...P.providers,...P.pending_providers,[T.module]:T};
 for(const node of nodes){
  need("imports."+node,same(P.graph[node],rows[node]?.imports));
  for(const dep of P.graph[node]){
   if(dep.startsWith("P196.")){edges++;need("ordered_edge."+node+"<-"+dep,pos[dep]!==undefined&&pos[dep]<pos[node]);}
   else need("standard_root."+node+"<-"+dep,["Lean","Std"].includes(dep));
  }
 }
 need("project_edge_count",edges===213);
 const seen=new Set();function visit(n){if(seen.has(n))return;seen.add(n);for(const d of P.graph[n]||[])if(d.startsWith("P196."))visit(d);}visit(T.module);
 need("minimal_closure",seen.size===141);
 for(const [module,entry] of Object.entries(I.accepted_sources)){
  need("supplier_identity."+module,eqPin(pin(entry.body),entry.pin)&&eqPin(entry.pin,P.providers[module].source));
  need("supplier_imports."+module,same(imports(entry.body),P.providers[module].imports));
 }
 for(const a of B.apis)need("called_api."+a.name,I.accepted_sources[a.module].body.includes(a.type||a.declaration));
 const anchors=[
 ["select_parent","have parent := previous_sixteen_eight_four_zero t n d can head"],
 ["preserve_parent","have parentKeep := parent"],
 ["reuse_last_ng_witness","r1,r2,r3,u,_h1,_h2,_h3,h4,historyU⟩ := parent"],
 ["far4_from_same_h4","h4.2.2.2.2.2.2.2.2.1"],
 ["preserve_U","have historyUKeep := historyU"],
 ["same_V","_cutV1,_cutV2,_cutV3,_cutV4,historyVRaw⟩ := historyU"],
 ["preserve_V","have historyVKeep := historyV"],
 ["same_W","_cutW1,_cutW2,_cutW3,_cutW4,_seven,_eight⟩ := historyV"],
 ["U_far_normalized","change carry p (n-4)=1 at uFar4"],
 ["V_low_normalized","change carry q 4=0 at lowV4"],
 ["W_low_normalized","change carry r 4=b at lowW4"],
 ["W_far_normalized","change carry r (J-4)=h at farW4"],
 ["U_reverse","(folded_carry_transition p n 4 (by omega) adU.2.2.2.1).2"],
 ["U_lower","have uLower : 9≤p 4 := by omega"],
 ["full_V_map","change ∀ i,i<n → nextColumns q R i=p i at mapsV"],
 ["full_W_map","change ∀ i,i<R → nextColumns r J i=q i at mapsW"],
 ["V_image_fold","rw [imageV4,lowV4,sourceV3,farV4] at emissionV"],
 ["W_image_fold","rw [imageW4,lowW4,sourceW3,farW4] at emissionW"],
 ["V_reverse","have vReverse : f=(q 4+g)/10 := by"],
 ["interval_all_hypotheses","bbit hbit fbit gbit uLower emitU emitV vReverse"],
 ["coefficient_bound","have sourceBound : r 4<19 := by"],
 ["W_reverse","rw [farW4,show J-1-4=J-5 by omega] at hh"],
 ["balance_same_W","growing_source_balance 3 (q 4-3) b (r 4) h z"],
 ["balance_guarded","(by omega) (by omega) bbit sourceBound hbit zbit previous balance back"],
 ["low5_same_W","change (r 4+carry r 4)/10=h"],
 ["width7_reflection","rw [show J-1-2=4 by omega,sourceW2] at reflection"],
 ["whole_constructor","exact ⟨parentKeep,by omega,u,v,w,R,J,b,h,canU,historyUKeep,uFar4,"],
 ["time_V","have canV5 : Canonical (orbit 196 (t-5)) v R := by"],
 ["time_W","have canW6 : Canonical (orbit 196 (t-6)) w J := by"]
 ];
 for(const [name,fragment] of anchors)need("proof_binding."+name,S.includes(fragment));
 const rowsScalar=enumerateSharedFifths(),author=JSON.parse(B.scalar_results),key=r=>JSON.stringify([r.b,r.h,r.f,r.g,r.z,r.w,r.v,r.u]);
 need("scalar_complete_rows",same(rowsScalar.map(key).sort(),author.rows.map(key).sort()),{rows:rowsScalar.length});
 need("scalar_count80",rowsScalar.length===80);
 for(const r of rowsScalar){
  need("scalar_profile."+key(r),r.v>=5&&r.v<=9&&r.w===r.v-3+9*r.h&&Math.floor((r.w+r.b)/10)===r.h&&r.w!==10);
 }
 for(const b of [0,1])need("b_branch_"+b,rowsScalar.some(r=>r.b===b));
 for(const h of [0,1])need("h_branch_"+h,rowsScalar.some(r=>r.h===h));
 need("both_endpoints_survive",rowsScalar.some(r=>r.v===5)&&rowsScalar.some(r=>r.v===9));
 need("neutral9_both_far_carries",rowsScalar.some(r=>r.v===9&&r.f===0)&&rowsScalar.some(r=>r.v===9&&r.f===1));
 const relaxed={b:0,h:0,f:1,g:0,z:0,w:1,v:4,u:9};
 need("reverse_equation_essential",relaxed.u===relaxed.v%10+4+relaxed.f&&relaxed.v===(relaxed.w+relaxed.b)%10+(3+9*relaxed.b+relaxed.h)%10&&relaxed.f!==Math.floor((relaxed.v+relaxed.g)/10));
 need("no_execution",P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
 return {schema:"p196.low16840-fifths.independent-checks.v1",passed:C.filter(c=>c.ok).length,failed:C.filter(c=>!c.ok).length,checks:C,scalar_profiles:rowsScalar,reverse_equation_necessity_witness:relaxed,public_contract:{theorem:ns+theorem,full_type:type,definition:ns+definition,expanded_body:dbody},native_actions:0,accepted_provider_replays:0,raw_object_reads:0};
}
