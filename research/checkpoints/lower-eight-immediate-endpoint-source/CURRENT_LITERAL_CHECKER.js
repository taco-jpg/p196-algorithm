function checkCurrent(input,H) {
 const R=new Function(input.reader.text+";return makeTypeReader();")();
 const N=R.normalizer(input.definitions),obs=[];
 const add=(name,pass,detail=null)=>obs.push({name,pass:!!pass,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const names=["same_selected_five_four_nine_lower_eight_high_return","same_selected_five_four_nine_immediate_endpoint"];
 const decl=names.map(n=>({s:R.declaration(input.source,n),a:R.declaration(input.audit,n+"_literal")}));
 for(const[label,raw,pin]of [["source",input.source,input.source_pin],["audit",input.audit,input.audit_pin],["old_source",input.old_source,input.old_source_pin],["old_audit",input.old_audit,input.old_audit_pin]]){
  const p=H.fingerprint(raw);add(label+".whole_pin",p.bytes===pin.bytes&&p.git_blob_sha1===pin.git_blob_sha1&&p.sha256===pin.sha256);
 }
 for(let i=0;i<2;i++){
  const {s,a}=decl[i];add(names[i]+".22_inputs",s.groups.length===22&&a.groups.length===22);
  add(names[i]+".same_binder_names",eq(s.groups.map(g=>g.name),a.groups.map(g=>g.name)));
  if(input.retained_type_observations){for(const o of input.retained_type_observations.filter(o=>o.name.startsWith(names[i]+".")))obs.push(o);}
  else{
   for(let j=0;j<22;j++)add(names[i]+".full_type."+j,eq(N(s.groups[j].ast),N(a.groups[j].ast)));
   add(names[i]+".full_result",eq(N(s.resultAst),N(a.resultAst)));
  }
  add(names[i]+".literal_calls_original",a.body.replace(/\s+/g," ").trim()==="by exact "+names[i]+" "+s.groups.map(g=>g.name).join(" "));
 }
 add("new_same_caller_header_types",decl[0].s.groups.every((g,i)=>g.name===decl[1].s.groups[i].name&&eq(g.ast,decl[1].s.groups[i].ast)));
 add("new_whole_old_result_left",eq(decl[1].s.resultAst[2],decl[0].s.resultAst));
 const old=R.declaration(input.old_source,names[0]),litOld=R.declaration(input.old_audit,names[0]+"_literal");
 add("old_export_header_unchanged",old.header===decl[0].s.header);
 add("old_export_proof_unchanged",old.body===decl[0].s.body);
 add("old_literal_whole_result_verbatim",decl[0].a.result===litOld.result);
 add("new_literal_contains_old_full_result_verbatim",input.audit.includes("("+litOld.result+") ∧"));
 const oldPrefix=input.old_source.slice(0,input.old_source.indexOf("#check "+names[0])).trimEnd()
  .replaceAll("P196.Research.OneEightLow111ZeroNineLow100LowerEightHighReturn","P196.Research.OneEightLow111LowerEightImmediateEndpoint");
 const newPrefix=input.source.slice(0,input.source.indexOf("def ImmediateEndpointPattern")).trimEnd();
 add("old_whole_core_prefix_retained",newPrefix.startsWith(oldPrefix));
 add("only_comment_before_new_definitions",R.strip(newPrefix.slice(oldPrefix.length)).trim()==="");
 for(const[name,d]of Object.entries(input.old_definitions)){
  add("retained_template."+name,eq(input.definitions[name].params,d.params)&&eq(input.definitions[name].ast,d.ast));
 }
 for(const name of input.new_names){
  const actual=R.defFrom(input.source,name);
  add("new_definition."+name,eq(actual.params,input.definitions[name].params)&&eq(actual.ast,input.definitions[name].ast));
 }
 const reached=new Set();function walk(a){if(!Array.isArray(a))return;if(a[0]==="id"&&input.definitions[a[1]]&&!reached.has(a[1])){reached.add(a[1]);walk(input.definitions[a[1]].ast);}for(const x of a.slice(1))if(Array.isArray(x))walk(x);}
 for(const d of decl){d.s.groups.forEach(g=>walk(g.ast));walk(d.s.resultAst);}
 add("template_inventory_29",Object.keys(input.definitions).length===29);
 add("actual_reached_28",reached.size===28);
 add("only_unused_UpperMismatch",eq(Object.keys(input.definitions).filter(n=>!reached.has(n)),["UpperMismatch"]));
 for(const name of reached)add("expanded_in_literals."+name,!new RegExp("\\b"+name+"\\b").test(decl.map(d=>d.a.header).join("\n")));
 add("source_imports",eq(input.source.match(/^import .+$/gm),["import OneEightLow111ZeroNineLow100SixExitExclusionCore","import Lean.PrivateName"]));
 add("audit_import",eq(input.audit.match(/^import .+$/gm),["import OneEightLow111LowerEightImmediateEndpointCore"]));
 add("source_public_inventory",eq(input.source.match(/^theorem \w+/gm),names.map(n=>"theorem "+n)));
 add("audit_literal_inventory",eq(input.audit.match(/^theorem \w+/gm),names.map(n=>"theorem "+n+"_literal")));
 add("source_query_order",eq(input.source.match(/^#(?:check |print axioms ).+$/gm),names.flatMap(n=>["#check "+n,"#print axioms "+n])));
 add("audit_query_order",eq(input.audit.match(/^#(?:check |print axioms ).+$/gm),names.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"])));
 add("seven_finite_bit_binders",input.source.includes("∀ tag a b c e beta gamma : Fin 2,"));
 add("full_pattern_definition",eq(input.definitions.ImmediateEndpointPattern.ast,R.parse(input.expected_pattern)));
 add("incoming_B_C_derived",input.source.includes("same_zero_nine_B_transport P U W L start last")&&input.source.includes("have bIn : carry B k=0")&&input.source.includes("have cIn : carry C k=1"));
 add("original_caller_no_extra_B_assumptions",decl[1].s.groups.length===old.groups.length&&decl[1].s.groups.every((g,i)=>eq(g.ast,old.groups[i].ast)));
 add("no_bypass_forms",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(R.strip(input.source))&&!/^#eval/m.test(input.source));
 add("literal_no_bypass_forms",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(R.strip(input.audit))&&!/^#eval/m.test(input.audit));
 return {schema:"p196-lower-eight-immediate-current-literal-construction-comparisons-v1",status:obs.every(x=>x.pass)?"PASS":"FINDING",count:obs.length,passed:obs.filter(x=>x.pass).length,failed:obs.filter(x=>!x.pass),observations:obs,reached:[...reached],execution:{current_literal_reconstruction_only:true,retained_current_type_observations:input.retained_type_observations?.length??0,old_source_suites:0,finite_tables:0,native:0,provider:0,registry:0,ref:0}};
}

