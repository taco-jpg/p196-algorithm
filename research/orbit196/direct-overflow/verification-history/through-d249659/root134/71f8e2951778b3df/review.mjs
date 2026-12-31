export function reviewLow16840(B,pin,enumerateLocal) {
 const checks=[],scalar=[];
 const need=(id,ok,detail)=>checks.push({id,ok:!!ok,...(detail===undefined?{}:{detail})});
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&(a.blob||a.git_blob)===(b.blob||b.git_blob);
 const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/\s+/g,"");
 const imports=s=>[...s.matchAll(/^import\s+([^\s]+)/gm)].map(m=>m[1]);
 const F=B.files,M=JSON.parse(B.map),S=F["BTenNineZeroFourHistory.lean"],A=F["BTenNineZeroFourHistory.full4.audit.lean"],P=JSON.parse(F["dependency_plan.json"]),I=JSON.parse(F["AUTHOR_INPUTS.json"]),ns="Direct196Overflow.BTenNineZeroFourHistory.",T=P.targets[0];
 const sourcePin={bytes:34279,sha256:"9d81802619525cfdeaac967529e9a36820dd6a02718d333dac054f0a87a8e293",blob:"ca0b162b49ed90dc40dde98c006e54837b0eca2b"};
 const auditPin={bytes:6611,sha256:"18c0df0323fc8f0bb7df80053c5a3f62238c9672022077997be175ec0a361adf",blob:"bdce17b99a2f3a974da2535c723c7c3f2a38b72f"};
 need("source.identity",pinEq(pin(S),sourcePin)); need("audit.identity",pinEq(pin(A),auditPin));
 need("packet.file_count",M.files.length===18&&Object.keys(F).length===18);
 for(const r of M.files)need("packet."+r.path,pinEq(pin(F[r.path]),r));
 need("embedded.complete_source",I.source===S);need("embedded.complete_audit",I.audit===A);
 need("target.source",pinEq(T.source,sourcePin));need("target.audit",pinEq(T.audit,auditPin));
 need("target.module",T.module==="P196."+ns.slice(0,-1));need("target.imports",equal(imports(S),T.imports));
 const decls=[...S.matchAll(/^(private )?(theorem|def)\s+(\w+)\b/gm)].map(m=>({private:!!m[1],kind:m[2],name:m[3],start:m.index}));
 for(let j=0;j<decls.length;j++){const d=decls[j];d.text=S.slice(d.start,decls[j+1]?.start??S.indexOf("\nend ",d.start));d.header=d.text.split(":=")[0].trim();d.body=d.text.slice(d.text.indexOf(":=")+2).trim();}
 const byName=Object.fromEntries(decls.map(d=>[d.name,d]));
 const theoremNames=["actual_ten_nine_zero_fourth_bound","previous_ten_nine_zero_four","previous_one_zero_ten_four","previous_sixteen_eight_four_zero"];
 const defs=["TenNineZeroFourEarlierAt","OneZeroTenFourEarlierAt","NongrowingLinkAt","SixteenEightFourZeroEarlierAt"];
 need("public.theorems",equal(decls.filter(d=>d.kind==="theorem"&&!d.private).map(d=>d.name),theoremNames));
 need("public.definitions",equal(decls.filter(d=>d.kind==="def"&&!d.private).map(d=>d.name),defs));
 need("public.target_endpoints",equal(T.theorem_endpoints,theoremNames.map(n=>ns+n))&&equal(T.definition_endpoints,defs.map(n=>ns+n)));
 const contracts=[
  ["actual_ten_nine_zero_fourth_bound","(t n v : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[10,9,0,v]) : v≤10","∀ (t n v : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4=[10,9,0,v] → v≤10"],
  ["previous_ten_nine_zero_four","(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[10,9,0,4]) : TenNineZeroFourEarlierAt t n d","∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4=[10,9,0,4] → "+ns+"TenNineZeroFourEarlierAt t n d"],
  ["previous_one_zero_ten_four","(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[1,0,10,4]) : OneZeroTenFourEarlierAt t n d","∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4=[1,0,10,4] → "+ns+"OneZeroTenFourEarlierAt t n d"],
  ["previous_sixteen_eight_four_zero","(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[16,8,4,0]) : SixteenEightFourZeroEarlierAt t n d","∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4=[16,8,4,0] → "+ns+"SixteenEightFourZeroEarlierAt t n d"]
 ];
 const auditChecks=A.split("#check ").slice(1).map(s=>s.split(/(?:\n#|\nexample)/)[0].trim());
 for(const [name,header,type] of contracts){
  need("type.source."+name,clean(byName[name].header)===clean("theorem "+name+" "+header));
  need("type.audit."+name,auditChecks.some(s=>clean(s)===clean("(@"+ns+name+" : "+type+")")));
 }
 const examples=A.split(/^example /m).slice(1).map(s=>s.split(/^#(?:check|print)/m)[0].trim());
 need("audit.complete_body_examples",examples.length===4);
 for(const name of defs){
  const e=examples.find(s=>s.includes(ns+name+" "));
  const match=e?.match(/=\s*\(([\s\S]*)\)\s*:=\s*rfl\s*$/);
  need("body.audit."+name,!!match&&clean(match[1].split(ns).join(""))===clean(byName[name].body),{body_bytes:pin(byName[name].body).bytes});
 }
 need("audit.annotated_checks",auditChecks.length===8);
 for(const name of defs){
  const type=name==="NongrowingLinkAt"?"Nat → Nat → (Nat → Nat) → (Nat → Nat) → List Nat → List Nat → List Nat → List Nat → Prop":"Nat → Nat → (Nat → Nat) → Prop";
  need("type.definition."+name,auditChecks.some(s=>clean(s)===clean("(@"+ns+name+" : "+type+")")));
 }
 const endpoints=theoremNames.concat(defs).map(n=>ns+n);
 for(const [label,text] of [["source",S],["audit",A]]){
  const got=[...text.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
  need("prints."+label,got.length===8&&equal(got.slice().sort(),endpoints.slice().sort()));
 }
 need("no.holes_or_custom_axioms",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 need("options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
 const original=F["initial/source.lean"],oldPrefix=original.slice(0,original.indexOf("\nend "));
 need("initial_three_theorems.literal_prefix",S.startsWith(oldPrefix));
 const nodes=Object.keys(P.graph),providers=Object.keys(P.providers),order=P.topological_order,position=Object.fromEntries(order.map((n,i)=>[n,i]));
 need("graph.counts",providers.length===139&&Object.keys(P.pending_providers).length===0&&nodes.length===140&&P.accepted_provider_count===139&&P.pending_provider_count===0&&P.node_count===140&&P.project_import_edges===212);
 need("graph.order_node_set",order.length===nodes.length&&new Set(order).size===nodes.length&&equal(order.slice().sort(),nodes.slice().sort()));
 let edges=0;
 for(const node of nodes){
  const expected=node===T.module?T.imports:P.providers[node]?.imports;
  need("graph.imports."+node,equal(P.graph[node],expected));
  for(const dep of P.graph[node]){
   if(dep.startsWith("P196.")){edges++;need("edge."+node+"<-"+dep,position[dep]!==undefined&&position[dep]<position[node]);}
   else need("runtime_root."+node+"<-"+dep,dep==="Lean"||dep==="Std");
  }
 }
 need("graph.exact_edge_count",edges===212);
 const reached=new Set();function visit(n){if(reached.has(n))return;reached.add(n);for(const d of P.graph[n]||[])if(d.startsWith("P196."))visit(d);}visit(T.module);
 need("graph.minimal_reachable",reached.size===140&&nodes.every(n=>reached.has(n)));
 for(const [module,row] of Object.entries(I.base_138_plan.providers))need("base138.literal."+module,equal(P.providers[module],row));
 need("base138.count",Object.keys(I.base_138_plan.providers).length===138);
 const extra=I.added_provider;
 need("added.literal_record",equal(P.providers[extra.module],extra));
 need("source_maps.readonly",M.native_actions===0&&M.accepted_provider_rebuilds===0&&M.accepted_provider_replays===0&&M.raw_objects_read===0);
 for(const [module,entry] of Object.entries(I.accepted_sources)){
  need("api_source.identity."+module,pinEq(pin(entry.body),entry.pin)&&pinEq(entry.pin,P.providers[module].source));
  need("api_source.imports."+module,equal(imports(entry.body),P.providers[module].imports));
 }
 for(const entry of B.api_headers)need("api.complete_type."+entry.module+"."+entry.name,I.accepted_sources[entry.module].body.includes(entry.type));
 for(const entry of B.structural_apis)need("structural_api."+entry.module+"."+entry.name,I.accepted_sources[entry.module].body.includes(entry.declaration));
 const accepted=JSON.parse(F["reference/original1090_result.json"]);
 need("authority.original_result_literal",equal(accepted,I.original_1090_result));
 need("authority.source_object",pinEq(accepted.target.source,extra.source)&&pinEq(accepted.object,extra.object));
 need("authority.original_three_stages",accepted.status==="PASSED"&&accepted.proof_invocations===3&&equal(accepted.stages.map(s=>s.name),["strict-build","official-replay","imported-audit"]));
 for(const stage of accepted.stages)need("authority.stage."+stage.name,stage.exit_code===0&&stage.status==="passed"&&stage.wall_timeout===false&&stage.limits.cpu_seconds===1200&&stage.limits.wall_seconds===1210&&stage.limits.address_space_bytes===8589934592&&stage.limits.threads===1);
 need("authority.same_object",accepted.same_object_unchanged===true&&accepted.input_files_unchanged===true);
 need("authority.no_upgrade",extra.authority.qualification.original_required_stages===3&&extra.authority.qualification.no_fourth_gate_imputed&&extra.authority.qualification.no_canonical_upgrade);
 for(const [name,axs] of Object.entries(accepted.imported_axioms))need("authority.axioms."+name,axs.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)));

 const initial=I.exact_initial_four_ng_profiles.results, saved=JSON.parse(F["scalar/RESULTS.json"]).results;
 const rowKey=r=>JSON.stringify([r.mode,r.source,r.low,r.upper]);
 const sorted=rows=>rows.map(rowKey).sort();
 for(const [label,collection] of [["initial7",initial],["1090range",saved]]){
  for(const r of collection){
   const rows=enumerateLocal(r.target);scalar.push({origin:label,target:r.target,rows});
   need("scalar.complete_rows."+label+"."+r.target.join(","),equal(sorted(rows),sorted(r.rows)),{count:rows.length});
   for(const row of rows){
    let okay=row.low[0]===0&&row.upper[0]===(row.mode==="G"?1:0)&&row.source[0]>=1;
    for(let i=0;i<4;i++){
     const x=row.source[i],lo=row.low[i],hi=row.upper[i],far=row.upper[i+1];
     const y=row.mode==="NG"?(x+lo)%10+(x+far)%10:(i===0?1+x%10:(x+lo)%10+(row.source[i-1]+hi)%10);
     okay=okay&&x>=0&&x<=18&&Math.floor((x+lo)/10)===row.low[i+1]&&Math.floor((x+far)/10)===hi&&y===r.target[i]&&[lo,hi,far,row.low[i+1]].every(b=>b===0||b===1);
    }
    need("scalar.equations."+label+"."+r.target.join(",")+"."+rowKey(row),okay);
   }
  }
 }
 const ngExpected=[
 [[16,8,4,0],[8,4,2,0],[0,0,0,0,0],[0,0,0,0,0]],
 [[8,4,2,0],[4,2,1,0],[0,0,0,0,0],[0,0,0,0,0]],
 [[4,2,1,0],[2,1,0,10],[0,0,0,0,1],[0,0,0,1,0]],
 [[2,1,0,10],[1,0,10,4],[0,0,0,1,0],[0,0,1,0,1]]
 ];
 for(const [target,source,low,upper] of ngExpected)
  need("scalar.unique_ng."+target.join(","),equal(enumerateLocal(target),[{mode:"NG",source,low,upper}]));
 let allBound=true;for(let v=0;v<=18;v++)for(const r of enumerateLocal([10,9,0,v]))if(r.mode==="G"&&v>10)allBound=false;
 need("scalar.1090_g_fourth_bound",allBound);
 const g10904=enumerateLocal([10,9,0,4]).filter(r=>r.mode==="G");
 const g10104=enumerateLocal([1,0,10,4]).filter(r=>r.mode==="G");
 const exp10904=[],exp10104=[];
 for(let b=0;b<2;b++)for(let f=0;f<2;f++){
  exp10904.push({mode:"G",source:[9,9,10,3+9*b],low:[0,0,0,1,b],upper:[1,1,1,b,f]});
  exp10104.push({mode:"G",source:[10,9,0,4+9*b],low:[0,1,1,0,b],upper:[1,0,0,b,f]});
 }
 need("scalar.both_b_and_f_10904",equal(sorted(g10904),sorted(exp10904)));
 need("scalar.both_b_and_f_10104_before_bound",equal(sorted(g10104),sorted(exp10104)));
 need("scalar.legal_low1_zero_kept",g10904.every(r=>r.low[1]===0));
 need("scalar.local_NG_not_deleted",enumerateLocal([10,9,0,4]).some(r=>r.mode==="NG"&&equal(r.source,[5,4,10,1])));
 need("scalar.no_G109013",enumerateLocal([10,9,0,13]).every(r=>r.mode!=="G"));
 const anchors=[
 ["growing_actual_selection","actual_five_family_ten_nine_zero_growing_predecessor\n      t n d room can head3"],
 ["actual1090_width_guard","t n 10 9 0 d can head3 (by decide) (by decide)"],
 ["actual1010_width_guard","t n 1 0 10 d can head3 (by decide) (by decide)"],
 ["actual1684_width_guard","t n 16 8 4 d can head3 (by decide) (by decide)"],
 ["reverse3_normalized","rw [show R-1-3=R-4 by omega] at h"],
 ["10904_balance","growing_source_balance 1 3 1 (q 3) b f"],
 ["10104_balance","growing_source_balance 0 4 0 (q 3) b f"],
 ["same_1090_bound","actual_ten_nine_zero_fourth_bound (t-1) R (4+9*b) r canR source"],
 ["same_10904_history","previous_ten_nine_zero_four (t-1) R r canR source"],
 ["r5_reflection","rw [show R-1-1=3 by omega,source1,source3] at reflected"],
 ["r6_reflection","rw [show R-1-2=3 by omega,source2,source3] at reflected"],
 ["r7_parity","have center := ad.2.2.2.2 3 (by omega) (by omega)"],
 ["r7_far4","rw [show R-4=3 by omega,low3] at far4"],
 ["r8_far4","rw [show R-4=4 by omega,low4] at far4"],
 ["actual_ng_select","actual_nongrowing_four_relation\n      t n a b c e d room can head modeProof"],
 ["ng_width_identical","subst R\n  let q := columnSum r n"],
 ["growing_21010_dead","rw [a9,f0] at emission2"],
 ["allwidth_maps","(∀ i,i<n → nextColumns (columnSum r n) n i=columnSum d n i)"],
 ["all4_ngcuts","∀ i,i<4 → actualState n (columnSum r n) (i+1)="],
 ["one_selected_r1","obtain ⟨r1,h1⟩ := make_nongrowing_link t n 16 8 4 0 d"],
 ["one_selected_r2","obtain ⟨r2,h2⟩ := make_nongrowing_link (t-1) n 8 4 2 0 r1"],
 ["one_selected_r3","obtain ⟨r3,h3⟩ := make_nongrowing_link (t-2) n 4 2 1 0 r2"],
 ["one_selected_r4","obtain ⟨r4,h4⟩ := make_nongrowing_link (t-3) n 2 1 0 10 r3"],
 ["same_final_history","previous_one_zero_ten_four (t-4) n r4 can4 head4"],
 ["clock_from_final_history","have clock5 : 5≤t-4 := history.2.2.2.1"],
 ["whole_final_constructor","exact ⟨can,head,room9,by omega,r1,r2,r3,r4,h1,h2,h3,h4,history⟩"]
 ];
 for(const [name,fragment] of anchors)need("proof_binding."+name,S.includes(fragment));
 for(const name of ["ng_cell","ng_old_inverse","ng_zero_zero_zero","ng_zero_one_zero","growing_emission","growing_next_cut","nongrowing_next_cut","actual_room_five_of_three"]){
  need("private_alias."+name,S.includes("accepted10904Ten["+name+"]")&&B.api_headers.some(a=>a.name===name&&a.module==="P196.Direct196Overflow.BTenEighteenZeroNineReturn"));
 }
 need("private_alias.module",S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)")&&S.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn"));
 need("scope.explicit_no_occurrence",S.includes("No occurrence or exclusion of the surviving99103/991012 rows is claimed."));
 need("scope.source_only",M.status==="SOURCE_ONLY_UNCOMPILED"&&T.status==="SOURCE_ONLY_UNCOMPILED");
 return {schema:"p196.low16840.independent-source-review.checks.v1",passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,checks,scalar_results:scalar,contracts:{theorems:contracts.map(([name,header,type])=>({name,source_header:header,full_audit_type:type})),definitions:defs.map(name=>({name,header:byName[name].header,body:byName[name].body})),endpoints},native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,raw_object_reads:0};
}
