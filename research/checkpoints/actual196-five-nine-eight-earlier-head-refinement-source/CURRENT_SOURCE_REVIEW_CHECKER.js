function reviewCurrent(input,H) {
 const R = new Function(input.utilities.reader+";return makeTypeReader();")();
 const X = new Function(input.utilities.list_adapter+";return expandListLiterals;")();
 const source=input.source, audit=input.audit, parent=input.origins.parent_source.raw;
 const normalizedSource=X(source), normalizedAudit=X(audit), normalizedParent=X(parent);
 const canonical=R.defFrom(input.origins.foundation.raw,"Canonical");
 const definitions={Canonical:{params:canonical.params,ast:canonical.ast}};
 const N=R.normalizer(definitions);
 const observations=[];
 const add=(name,pass,detail=null)=>observations.push({name,pass:!!pass,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const clean=s=>s.replace(/\s+/g," ").trim();
 const names=["actual_eleven_seven_seven_two_impossible","actual_five_nine_eight_same_earlier_head_restriction"];
 const contracts=[];
 for(const [label,raw,pin] of [["source",source,input.source_pin],["audit",audit,input.audit_pin]]) {
  const f=H.fingerprint(raw);
  add(label+".bytes",f.bytes===pin.bytes);
  add(label+".git",f.git_blob_sha1===pin.git_blob_sha1);
  add(label+".sha256",f.sha256===pin.sha256);
 }
 for(const [label,o] of Object.entries(input.origins)) {
  const f=H.fingerprint(o.raw);add("origin."+label, f.bytes===o.pin.bytes&&f.git_blob_sha1===o.pin.git_blob_sha1&&f.sha256===o.pin.sha256,o.pin);
 }
 add("source.exact_import",/^import Actual196FiveNineEightTwoStepPredecessorCore\n/.test(source)&&source.match(/^import /gm).length===1);
 add("audit.exact_import",/^import Actual196FiveNineEightEarlierHeadRefinementCore\n/.test(audit)&&audit.match(/^import /gm).length===1);
 add("source.namespace",/^namespace P196\.Direct196Nongrowth\.FiveNineEightEarlierHeadRefinement$/m.test(source));
 add("audit.namespace",/^namespace P196\.Direct196Nongrowth\.FiveNineEightEarlierHeadRefinementLiteralAudit$/m.test(audit));
 add("public.inventory",eq(source.match(/^theorem (\w+)/gm),names.map(n=>"theorem "+n)));
 add("private.inventory",eq(source.match(/^private theorem (\w+)/gm),["private theorem growing_nine_four_support","private theorem growing_six_four_support"]));
 add("audit.inventory",eq(audit.match(/^theorem (\w+)/gm),names.map(n=>"theorem "+n+"_literal")));
 add("source.query_order",eq(source.match(/^#(?:check |print axioms ).+$/gm),names.flatMap(n=>["#check "+n,"#print axioms "+n])));
 add("audit.query_order",eq(audit.match(/^#(?:check |print axioms ).+$/gm),names.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"])));
 add("proof.forbidden_forms_absent",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(R.strip(source))&&!/^#eval/m.test(source));
 add("audit.forbidden_forms_absent",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(R.strip(audit))&&!/^#eval/m.test(audit));
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 16000","maxHeartbeats 4000000"]) {
  add("source.option."+option,source.includes("set_option "+option));
  add("audit.option."+option,audit.includes("set_option "+option));
 }
 add("Canonical.exact_definition",eq(N(R.parse(input.canonical_text.replace(/^.*?:=\s*/s,""))),N(canonical.ast)));
 const sourceDecls=names.map(n=>R.declaration(normalizedSource,n));
 for(let i=0;i<names.length;i++){
  const n=names[i],s=sourceDecls[i],a=R.declaration(normalizedAudit,n+"_literal");
  add(n+".input_count",s.groups.length===[6,10][i]&&a.groups.length===[6,10][i]);
  add(n+".binder_names",eq(s.groups.map(g=>g.name),a.groups.map(g=>g.name)));
  for(let j=0;j<s.groups.length;j++)add(n+".full_input."+j,eq(N(s.groups[j].ast),N(a.groups[j].ast)),{name:s.groups[j].name});
  add(n+".complete_result",eq(N(s.resultAst),N(a.resultAst)));
  add(n+".literal_exact_application",clean(a.body)==="by exact P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinement."+n+" "+s.groups.map(g=>g.name).join(" "));
  contracts.push({name:n,input_count:s.groups.length,inputs:s.groups.map(g=>({name:g.name,type:g.type,normalized:N(g.ast)})),result:s.result,normalized_result:N(s.resultAst),literal_normalized_result:N(a.resultAst)});
 }
 const p=R.declaration(normalizedParent,"actual_five_nine_eight_same_two_step_predecessors");
 const s=sourceDecls[1];
 for(let j=0;j<p.groups.length;j++)add("parent.same_input."+j,p.groups[j].name===s.groups[j].name&&eq(N(p.groups[j].ast),N(s.groups[j].ast)));
 function appendRight(a,extra){
  if(a[0]==="op"&&a[1]==="∧")return["op","∧",a[2],appendRight(a[3],extra)];
  if(a[0]==="bind"&&a[1]==="∃")return["bind",a[1],a[2],a[3],appendRight(a[4],extra)];
  return["op","∧",a,extra];
 }
 const extra=R.parse("columnSum f (L-1) 2=16 ∨ columnSum f (L-1) 3=11");
 add("parent.exact_complete_result_extension",eq(N(appendRight(p.resultAst,extra)),N(s.resultAst)));
 add("parent.exact_single_call",(s.body.match(/actual_five_nine_eight_same_two_step_predecessors/g)||[]).length===1);
 add("parent.same_selected_tuple",clean(s.body).includes("obtain ⟨timeBound,bitSum,e,f,canE,flatE,mapE,relation, canF,growF,mapF,options,headF⟩"));
 add("parent.exact_return_tuple",clean(s.body).endsWith("exact ⟨timeBound,bitSum,e,f,canE,flatE,mapE,relation, canF,growF,mapF,options,headF,refined⟩"));
 add("refinement.is_columnSum_not_digit",s.result.includes("columnSum f (L-1) 2=16 ∨ columnSum f (L-1) 3=11"));
 const rawHeader=(raw,name)=>{const at=raw.indexOf("theorem "+name);if(at<0)return null;return raw.slice(at,raw.indexOf(":=",at));};
 for(const[name,h]of Object.entries(input.api_headers)){
  const entry=Object.values(input.origins).find(o=>o.pin.git_blob_sha1===h.source.git_blob_sha1);
  const actual=entry?rawHeader(entry.raw,name):null;
  add("api."+name+".public_header",actual!==null&&clean(X(actual))===clean(h.header));
  add("api."+name+".not_private",entry?!new RegExp("^private theorem "+name+"\\b","m").test(entry.raw):false);
 }
 for(const[label,n]of[["previous_columns","previous_columns"],["growth_width","actual_width_four_positive"],["actual_prefix","actual_mem_prefixPredecessors"],["prefix_inverse","NoOverflow.mem_noOverflowPred"],["prefix_inverse","OverflowTail.mem_overflowTailPred"]]){
  add("api.visibility."+n,new RegExp("^theorem "+n.replaceAll(".","\\.")+"\\b","m").test(input.origins[label].raw));
 }
 const b=sourceDecls[0].body;
 for(const[key,span]of Object.entries({
  actual_positive:"have positive := actual_width_four_positive t L d",
  first_same_predecessor:"ZeroGapASecondActual.previous_columns t L d positive hd",
  head_eleven:"have imageHead : nextColumns q K 0=11",
  head_forces_flat:"forward_head_gt_ten_nongrowing q K admissible",
  same_width:"have sameWidth : K=L",
  prefix_relation:"nongrowing_prefix q L 4",
  inverse_membership:"have member := relation.mem_noOverflowPred",
  positive_second_time:"actual_width_four_positive (t-1) L e",
  second_same_predecessor:"ZeroGapASecondActual.previous_columns (t-1) L e previousPositive canE",
  width_bound:"have widthBound : L≤J+1",
  internal_four_room:"have sourceRoom : 4≤J",
  full_previous_map:"(image_four r J L e",
  inverse_soundness:"have earlier := actual_mem_prefixPredecessors r J 4",
  empty_prefix_contradiction:"simpa only [empty,List.not_mem_nil] using earlier"
 }))add("new_exclusion."+key,(key==="empty_prefix_contradiction"?source:b).includes(span));
 add("new_exclusion.time_selections_only_two",(b.match(/ZeroGapASecondActual.previous_columns/g)||[]).length===2);
 const nine=R.declaration(normalizedSource,"growing_nine_four_support"),six=R.declaration(normalizedSource,"growing_six_four_support");
 add("nine.accepted_growing_frame",nine.body.includes("growing_four_frame 2 9 14 9"));
 add("nine.actual_head_filter",nine.body.includes("classify (segment q 1 3) member headOne"));
 add("nine.exact_head_index",nine.body.includes("xs.getD 1 0"));
 add("nine.tail_soundness",nine.body.includes("tail.mem_overflowTailPred"));
 add("nine.correlated_alternatives",eq(N(nine.resultAst),N(R.parse(X("wordPrefix q 4=[11,7,7,2] ∨ q 2=16 ∨ q 3=11")))));
 add("six.accepted_growing_frame",six.body.includes("growing_four_frame 2 9 14 6"));
 add("six.tail_soundness",six.body.includes("tail.mem_overflowTailPred"));
 add("six.exact_second_index",(six.body.match(/xs.getD 1 0/g)||[]).length===2);
 add("six.only_conclusion",eq(N(six.resultAst),N(R.parse("q 2=16"))));
 add("refinement.same_f_canonical",s.body.includes("(t-2) (L-1) f (by omega) canF bad"));
 add("refinement.uses_original_options",s.body.includes("rcases options with"));
 add("refinement.maps_same_f_to_e",(s.body.match(/image_four q \(L-1\) L e/g)||[]).length===2);
 add("refinement.no_additional_predecessor_selection",!s.body.includes("previous_columns"));
 add("current.parent_failed_qualification",input.parent_status.status==="ORIGINAL_PARENT296_NATIVE_FAILED_NO_ADMISSION");
 return {schema:"p196-independent-earlier-head-current-comparisons-v1",status:observations.every(o=>o.pass)?"PASS":"FINDING",count:observations.length,passed:observations.filter(o=>o.pass).length,failed:observations.filter(o=>!o.pass),observations,contracts,canonical_definition:{params:canonical.params,ast:canonical.ast,raw:canonical.raw},execution:{kind:"JavaScript structural and complete literal comparisons only",author_tables_executed:0,author_checker_executed:0,old_suites_executed:0,native:0,provider:0,registry:0,ref:0}};
}
