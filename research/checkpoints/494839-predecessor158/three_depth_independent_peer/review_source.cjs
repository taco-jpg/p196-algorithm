"use strict";
const fs=require("fs"),crypto=require("crypto");
const pin=text=>{const b=Buffer.from(text,"utf8");return {git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex"),bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex")};};
const extractDeclaration=function extractDeclaration(text,name){
 const esc=name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 const re=new RegExp("^(?:(private|protected)\\s+)?(theorem|def|abbrev|structure|inductive)\\s+"+esc+"(?=\\s|\\(|:)","m");
 const m=re.exec(text);if(!m)throw Error("Missing declaration "+name);
 const rest=text.slice(m.index),tail=rest.slice(m[0].length);
 const next=tail.search(/\n(?:(?:(?:private|protected)\s+)?(?:theorem|def|abbrev|structure|inductive|elab)\s|#print\s|end\s)/);
 let full=(next<0?rest:rest.slice(0,m[0].length+next)).trimEnd();
 while(full.endsWith("-/")){const p=full.lastIndexOf("\n/--");if(p<0)break;full=full.slice(0,p).trimEnd();}
 let at=full.indexOf(" :="); const proof=full.search(/ :=\s*by\b/); if(m[2]==="theorem"&&proof>=0)at=proof; const branches=full.indexOf("\n  |"),where=full.indexOf(" where");
 if(branches>=0&&(at<0||branches<at))at=branches;
 if(where>=0&&(at<0||where<at))at=where;
 if(at<0)at=full.length;
 const type=full.slice(0,at).trimEnd();let start=at;
 if(full.slice(at,at+3)===" :="){start=at+3;while(/\s/.test(full[start]??""))start++;}
 const body=full.slice(start);
 return {name,kind:m[2],private:!!m[1],full,type,body,separator:full.slice(type.length,start),source_offset:m.index};
};
const reviewThreeDepth=function reviewThreeDepth(input,pin,extractDeclaration){
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),strip=s=>s.replace(/\s+/g,"");
 const check=(id,ok,details)=>checks.push({id,pass:!!ok,...(details===undefined?{}:{details})});
 const own=input.subject,api=input.author_api.value,man=input.author_manifest.value;
 const sources=[own,...input.sources],bySha=new Map(sources.map(s=>[s.pin.git_blob,s]));
 const byModule=new Map(sources.map(s=>[s.module,s]));
 const sourceImports=t=>[...t.matchAll(/^import\s+(.+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const projectImports=t=>sourceImports(t).filter(m=>m.startsWith("P196."));
 const namespace=t=>/^namespace\s+([^\n]+)/m.exec(t)?.[1].trim();
 const scope="W20ScalarT240.PrefixTreeThreeDepth";
 check("subject.full_pin",same(pin(own.text),own.pin));
 check("subject.frozen_identity",own.pin.git_blob==="f74b44efb872e3c229d945c9edf6af456bc7d5b4");
 for(const key of ["author_api","author_manifest"]){
  check(key+".full_pin",same(pin(input[key].text),input[key].pin));
  check(key+".parsed_value",same(JSON.parse(input[key].text),input[key].value));
 }
 check("manifest.source_binding",same(man.source,own.pin));
 check("manifest.api_binding",same(man.api,input.author_api.pin));
 check("subject.direct_import",same(projectImports(own.text),["P196.W20ScalarT240.PrefixTreeMixedDepth"]));
 check("subject.namespace",namespace(own.text)===scope);
 check("subject.no_new_axiom_or_admission",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\s/gm.test(own.text));
 check("subject.no_macro_or_external_evaluator",!/^\s*(?:elab|macro|run_cmd|#eval)\b/gm.test(own.text));
 for(const s of sources){
  check("source."+s.module+".pin",same(pin(s.text),s.pin));
  if(s.module===own.module)continue;
  check("source."+s.module+".header_matches_retained_graph",same(sourceImports(s.text),input.inherited_graph.imports[s.module]));
  const old=input.inherited_graph.records.find(r=>r.module===s.module)?.original_record;
  check("source."+s.module+".retained_record",!!old);
  check("source."+s.module+".retained_source",old?.source?same(old.source,s.pin):old?.source_sha256===s.pin.sha256);
 }
 const expectedNames=["projectedForestStepClaim","from_projected_tree_step","extend_projected_forests","append_projected_sources","caps_projected_forests_forward_mem","tripleTreeStepClaim","caps_triple_forward_mem","caps_three_depth_forward_mem"];
 check("declarations.exact_eight_order",same([...own.text.matchAll(/^(?:theorem|def)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]),expectedNames));
 check("author_api.eight_own",same(api.declarations.map(r=>r.name),expectedNames));
 check("author_api.twenty_two_called",api.called_project_declarations.length===22);
 const prints=[...own.text.matchAll(/^#print axioms\s+([^\n]+)/gm)].map(m=>scope+"."+m[1].trim());
 check("prints.exact_six",prints.length===6&&same(prints,man.printed_declarations));
 check("prints.only_theorems",same(prints,api.declarations.filter(r=>r.kind==="theorem").map(r=>r.qualified_name)));
 const canonical=[],formatConventions=[];
 for(const [role,list]of [["own",api.declarations],["called",api.called_project_declarations]]){
  for(const r of list){
   const id="api."+r.qualified_name,source=bySha.get(r.source.git_blob);
   check(id+".source_read",!!source);if(!source)continue;
   const ex=extractDeclaration(source.text,r.name);
   check(id+".source_pin",same(source.pin,r.source));
   check(id+".full_source_interval",ex.full===r.full);
   check(id+".kind",ex.kind===r.kind);
   check(id+".public",ex.private===false);
   check(id+".namespace",r.qualified_name===namespace(source.text)+"."+r.name);
   if(r.module)check(id+".physical_module",r.module===source.module);
   check(id+".full_pin",same(pin(r.full),r.full_pin));
   check(id+".type_pin",same(pin(r.type),r.type_pin));
   if(r.body_pin)check(id+".body_pin",same(pin(r.body),r.body_pin));
   check(id+".complete_type_boundary",strip(r.type).replace(/where$/,"")===strip(ex.type).replace(/where$/,""));
   check(id+".type_exact_prefix",r.full.startsWith(r.type));
   check(id+".body_exact_suffix",r.full.endsWith(r.body));
   const end=r.full.length-r.body.length,sep=r.full.slice(r.type.length,end);
   check(id+".ordered_nonoverlapping_parts",end>=r.type.length);
   check(id+".separator_token_preserved",strip(sep)===strip(r.separator));
   check(id+".canonical_whole_roundtrip",r.type+sep+r.body===r.full);
   if(sep!==r.separator)formatConventions.push({qualified_name:r.qualified_name,author_separator:r.separator,exact_separator:sep,source_changed:false,type_changed:false,body_changed:false});
   canonical.push({role,module:source.module,namespace:namespace(source.text),name:r.name,qualified_name:r.qualified_name,kind:r.kind,source:source.pin,source_offset:ex.source_offset,full:r.full,type:r.type,separator:sep,body:r.body,full_pin:pin(r.full),type_pin:pin(r.type),body_pin:pin(r.body),independent_extracted_type:ex.type,independent_extracted_body:ex.body,independent_extracted_separator:ex.separator});
  }
 }
 const supplementSpecs=[
 ["P196.W20ScalarT240.Spec","capsB","physical_assumption_definition"],
 ["P196.W20ScalarT240.Spec","edgeB","physical_assumption_definition"],
 ["P196.W20ScalarT240.ActualPrefixGuardedForward","caps_guarded_forward_mem","existing_shortest_branch_template"],
 ["P196.W20ScalarT240.PrefixTreeMixedDepth","caps_projected_or_full_forward_mem","existing_two_depth_template"]];
 const supplemental=supplementSpecs.map(([module,name,role])=>{
  const source=byModule.get(module),r=extractDeclaration(source.text,name);
  check("supplement."+name+".whole_roundtrip",r.type+r.separator+r.body===r.full);
  return {role,module,namespace:namespace(source.text),qualified_name:namespace(source.text)+"."+name,source:source.pin,...r,full_pin:pin(r.full),type_pin:pin(r.type),body_pin:pin(r.body)};
 });
 const byName=new Map(canonical.map(r=>[r.name,r])),body=n=>byName.get(n).body,typ=n=>byName.get(n).type;

 for(const name of ["caps_projected_forests_forward_mem","caps_triple_forward_mem","caps_three_depth_forward_mem"]){
  const t=strip(typ(name));
  for(const [label,piece]of [["capsB","(hc:capsBwidthrows=true)"],["offsets","(hb:b=0∨b=80∨b=160)"],["phase_bound","(hs:s≤52)"],["width_bound","(hkw:k≤width)"],["actual_source_row","rows.getD(b+s)[]"],["actual_target_row","rows.getD(b+(s+1))[]"]])
   check("physical."+name+"."+label,t.includes(piece));
 }
 const directExpected=[
 ["same_actual_inward","let inward := (norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2"],
 ["actual_edge_api","caps_window_partial_edge width rows hc b hb s hs k hk0 hkw"],
 ["carry_bound_and_output","partial_edge_forward s src dst inward he"],
 ["fin2_from_actual_bound","let c : Fin 2 := ⟨inward,Nat.lt_succ_of_le hf.1⟩"],
 ["selected_source_membership","List.all_eq_true.mp (hstep c) src hsrc"],
 ["rewrite_same_output","rw [←hf.2] at certificate"],
 ["target_phase_bound","have ht : b+(s+1)<240 := by\n    rcases hb with rfl | rfl | rfl <;> omega"],
 ["target_length_from_caps","(caps_head_data width rows hc (b+(s+1)) ht).source_length"],
 ["trim_bound","trim_take_eq _ _ (by rw [hlen]; omega)"],
 ["same_actual_guard","have hEither := certificate he htrimGuard"]];
 for(const name of ["caps_projected_forests_forward_mem","caps_triple_forward_mem"]){
  check("physical."+name+".positive_depth",strip(typ(name)).includes("(hk0:0<k)"));
  for(const [label,piece]of directExpected)check("physical."+name+"."+label,body(name).includes(piece));
 }
 check("lift.exact_identity_proof",body("from_projected_tree_step")==="h");
 check("lift.singleton_forest_type",typ("from_projected_tree_step").includes("projectedForestStepClaim s srcs oneDst (.leaf twoDst) guardOne"));
 check("lift.leaf_contains",body("forestContains").includes(".leaf t => contains q t"));
 check("lift.leaf_members",body("forestMembers").includes(".leaf t => members t"));
 const assertions={
 extend_projected_forests:[
 ["source_membership","List.all_eq_true.mp (h c) q hq"],
 ["same_edge_guard","have hEither := certificate he hg"],
 ["existing_one_or_extra_one","oneDst ||\n      forestContains"],
 ["existing_two_or_extra_two","twoDst ||\n      forestContains"],
 ["parenthesized_target","extraTwo))=true"],
 ["left_branch","| true => simp only [hOne, Bool.true_or]"],
 ["right_branch","simp only [hTwo, Bool.true_or, Bool.or_true]"]],
 append_projected_sources:[
 ["list_append_all","simp only [List.all_append, Bool.and_eq_true]"],
 ["original_certificates","exact ⟨hx c,hy c⟩"]],
 projectedForestStepClaim:[
 ["same_edge","partialEdgeB s q ((partialRaw s q c.val).drop (advance s)) c.val=true →"],
 ["shortest_guard","guardOne (trimLast ((partialRaw s q c.val).drop (advance s)))=true →"],
 ["parenthesized_or","twoDst)=true))=true"]],
 tripleTreeStepClaim:[
 ["same_edge","partialEdgeB s q ((partialRaw s q c.val).drop (advance s)) c.val=true →"],
 ["double_trim_guard","guardOne (trimLast (trimLast ((partialRaw s q c.val).drop (advance s))))=true →"],
 ["parenthesized_nested_or","threeDst))=true))=true"]],
 caps_triple_forward_mem:[
 ["double_trim_equality","((k-advance s)-1)-1=(k-advance s)-2"],
 ["second_trim_bound","trim_take_eq (rows.getD (b+(s+1)) []) ((k-advance s)-1)"],
 ["first_or_branch","exact Or.inl (by simpa only [htrim2] using membership)"],
 ["second_or_branch","exact Or.inr (Or.inl (by simpa only [htrim1] using membership))"],
 ["third_or_branch","exact Or.inr (Or.inr (contains_mem _ threeDst hThree))"]],
 caps_three_depth_forward_mem:[
 ["source_disjunction","rcases hsrc with hsmall | hmid | hfull"],
 ["depth_one","(k-2)-advance s=(k-advance s)-2"],
 ["depth_two","(k-1)-advance s=(k-advance s)-1"],
 ["depth_two_projection","((k-1)-advance s)-1=(k-advance s)-2"],
 ["one_call","caps_forest_forward_mem width rows hc b hb s hs\n      (k-2) (by omega) (by omega) oneSrc oneDst guardOne hsmall hsmallGuard hOne"],
 ["two_call","caps_projected_forests_forward_mem width rows hc b hb s hs\n      (k-1) (by omega) (by omega) twoSrc oneDst twoDst guardOne hmid hmidGuard hTwo"],
 ["three_call","caps_triple_forward_mem width rows hc b hb s hs k\n      (by omega) hkw threeSrc oneDst twoDst threeDst guardOne hfull hguard hThree"],
 ["one_injection","exact Or.inl (by simpa only [hdepth1] using hnext)"],
 ["two_injection","exact Or.inr (Or.inl (by simpa only [hdepth2] using hnextMid))"]]
 };
 for(const [name,rows]of Object.entries(assertions))for(const [label,piece]of rows)check("structure."+name+"."+label,body(name).includes(piece));
 check("three_depth.minimum_depth",strip(typ("caps_three_depth_forward_mem")).includes("(hk3:3≤k)"));
 check("dispatch.no_identified_inward_carry",!/\b(?:inward|Fin\s+2)\b/.test(body("caps_three_depth_forward_mem")));
 const oldProjected=supplemental.find(r=>r.name==="caps_projected_or_full_forward_mem").full;
 const newProjected=byName.get("caps_projected_forests_forward_mem").full;
 const adapted=oldProjected.replaceAll("caps_projected_or_full_forward_mem","caps_projected_forests_forward_mem").replaceAll("(oneDst : Forest) (twoDst : PrefixTree)","(oneDst twoDst : Forest)").replaceAll("projectedTreeStepClaim","projectedForestStepClaim").replaceAll("∈ members twoDst","∈ forestMembers twoDst").replaceAll("contains ((partialRaw","forestContains ((partialRaw").replaceAll("contains dst twoDst","forestContains dst twoDst").replaceAll("contains_mem _ twoDst","forest_contains_mem _ twoDst");
 check("template.projected_complete_source_preserved_modulo_forest_generalization_and_whitespace",strip(adapted)===strip(newProjected));

 const imports={...input.inherited_graph.imports,[own.module]:projectImports(own.text)};
 const seen=new Set(),active=new Set(),order=[],unresolved=[],cycles=[];
 function dfs(n){if(active.has(n)){cycles.push(n);return;}if(seen.has(n))return;if(!imports[n]){unresolved.push(n);return;}active.add(n);for(const d of imports[n])if(d.startsWith("P196."))dfs(d);active.delete(n);seen.add(n);order.push(n);}
 dfs(own.module);
 check("graph.no_cycles",cycles.length===0);
 check("graph.no_unresolved",unresolved.length===0);
 check("graph.thirty_nodes",order.length===30);
 const inherited=input.inherited_graph.records.filter(r=>seen.has(r.module));
 check("graph.twenty_nine_retained_nodes",inherited.length===29);
 check("graph.twenty_three_foundation",inherited.filter(r=>r.category==="foundation").length===23);
 check("graph.three_other_originals",inherited.filter(r=>r.category==="other_original").length===3);
 check("graph.three_uninvoked_suppliers",inherited.filter(r=>r.category==="uninvoked_next304").length===3);
 check("graph.no_active_native195",inherited.every(r=>r.category!=="pending_native195"));
 for(const r of canonical.filter(r=>r.role==="called"))check("graph.api_reachable."+r.qualified_name,seen.has(r.module));
 for(const r of inherited){
  check("graph.original_record."+r.module+".identity",r.module===r.original_record.module);
  check("graph.original_record."+r.module+".import_presence",Object.hasOwn(input.inherited_graph.imports,r.module));
  if(r.category==="uninvoked_next304")check("graph.original_record."+r.module+".not_invoked",r.original_record.prior_status==="NOT_INVOKED");
 }
 const nodes=order.map(module=>module===own.module?{module,category:"new_reviewed_subject",prior_status:"NOT_INVOKED",source:own.pin,imports:imports[module],printed_declarations:prints}:{...inherited.find(r=>r.module===module),imports:imports[module]});
 return {
  schema:"p196-three-depth-independent-full-comparison-v1",
  source:own.pin,author_api:input.author_api.pin,author_manifest:input.author_manifest.pin,
  result:checks.every(c=>c.pass)?"PASS":"FAIL",
  counts:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,own_declarations:8,author_called_declarations:22,supplemental_context_declarations:4,prints:6,independent_full_source_reads:sources.length,graph_nodes:order.length,inherited_foundations:23,inherited_other_originals:3,uninvoked_imported_suppliers:3,new_uninvoked_subjects:1},
  checks,formatting_conventions:formatConventions,
  canonical_full_api:{schema:"p196-three-depth-canonical-complete-api-v1",source:own.pin,author_api:input.author_api.pin,records:canonical,supplemental_context:supplemental,qualification:"Exact saved declarations and complete type/body boundaries. Formatting-only separator normalization; source/type/body unchanged. No kernel invocation."},
  import_closure:{schema:"p196-three-depth-independent-import-closure-v1",inherited_graph:input.inherited_graph.source,module:own.module,topological_order:order,nodes,counts:{total:30,retained_originals:26,uninvoked_imported:3,new_subject:1,active_native195:0},external_imports:[...new Set(order.flatMap(m=>imports[m]).filter(m=>!m.startsWith("P196.")))].sort(),sealed_next304_changed:false,old_objects_read:false},
  template_comparison:{prior_source:byModule.get("P196.W20ScalarT240.PrefixTreeMixedDepth").pin,prior_full:oldProjected,current_full:newProjected,adapted_prior_full:adapted,equal_ignoring_whitespace:strip(adapted)===strip(newProjected)},
  execution:{reviewer_metadata_only:true,lean_invocations:0,transition_evaluations:0,model_or_query_runs:0,finite_assignments_checked:0,original_object_reads:0,fixture_runs:0,source_mutations:0,sealed_cohort_mutations:0}
 };
};
const input=JSON.parse(fs.readFileSync(process.argv[2]||"REVIEW_INPUTS.json","utf8"));
const result=reviewThreeDepth(input,pin,extractDeclaration);
fs.writeFileSync(process.argv[3]||"FULL_COMPARISON.json",JSON.stringify(result,null,2)+"\n");
process.stdout.write(JSON.stringify({result:result.result,counts:result.counts,failed:result.checks.filter(c=>!c.pass)})+"\n");
if(result.result!=="PASS")process.exitCode=1;
