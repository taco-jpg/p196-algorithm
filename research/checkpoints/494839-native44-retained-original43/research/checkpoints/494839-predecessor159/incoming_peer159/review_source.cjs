"use strict";
const fs=require("fs"),crypto=require("crypto");
const pin=text=>{const b=Buffer.from(text,"utf8");return {git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex"),bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex")};};
const extract=function extractDeclaration(text,name){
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
const reviewIncoming=function reviewIncoming(input,pin,extract){
 const checks=[],check=(id,ok,details)=>checks.push({id,pass:!!ok,...(details===undefined?{}:{details})}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),strip=t=>t.replace(/\s+/g,"");
 const own=input.subject,A=input.author_api.value,M=input.author_manifest.value,sources=[own,...input.sources],bySha=new Map(sources.map(s=>[s.pin.git_blob,s])),byModule=new Map(sources.map(s=>[s.module,s]));
 const headers=t=>[...t.matchAll(/^import\s+(.+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),ns=t=>/^namespace\s+([^\n]+)/m.exec(t)?.[1].trim();
 check("subject.frozen",own.pin.git_blob==="4634ce3e6b3dcd9a7c345d0ee50601c75a93d194");
 for(const key of ["author_api","author_manifest"]){check(key+".pin",same(pin(input[key].text),input[key].pin));check(key+".value",same(JSON.parse(input[key].text),input[key].value));}
 check("manifest.source",same(M.source,own.pin));check("manifest.api",same(M.api,input.author_api.pin));
 for(const s of sources){check("source."+s.module+".pin",same(pin(s.text),s.pin));if(s.module===own.module)continue;
  check("source."+s.module+".headers",same(headers(s.text),input.inherited_graph.imports[s.module]));
  const row=input.inherited_graph.records.find(r=>r.module===s.module),r=row?.original_record?.original_pre_run_record??row?.original_record;
  check("source."+s.module+".original_record",!!r);
  check("source."+s.module+".retained_identity",r?.source?same(r.source,s.pin):r?.source_sha256===s.pin.sha256);
 }
 const expected=["zero_one_preimage_unique","five_four_preimage_unique","actual_thirteenth_relation","caps_six_zero_one_preimage","caps_six_five_four_preimage","caps_six_zero_one_first_extra_ne","caps_six_five_four_first_extra_ne"];
 check("subject.exact_import",same(headers(own.text),["P196.W20ScalarT240.Terminal21IncomingTwoColumnActual"]));
 check("subject.namespace",ns(own.text)==="W20ScalarT240.Terminal22ThirdColumnIncomingGuards");
 check("subject.exact_declaration_names",same([...own.text.matchAll(/^(?:private\s+)?theorem\s+(\w+)/gm)].map(m=>m[1]),expected));
 check("subject.exact_private_helper",same([...own.text.matchAll(/^private\s+theorem\s+(\w+)/gm)].map(m=>m[1]),["actual_thirteenth_relation"]));
 check("subject.explicit_namespaces",own.text.includes("open ExceptionalPrefix PrefixWindow45 JointChargeSupport\nopen Terminal20ThreeFiveFourteenLowCoreSupport\n"));
 check("subject.no_admission_or_external_evaluation",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|elab|macro|#eval)\b/gm.test(own.text));
 check("author.seven_own",same(A.declarations.map(r=>r.name),expected));
 check("author.eight_called",A.called_project_declarations.length===8);
 const records=[],formatting=[];
 for(const [role,list]of [["own",A.declarations],["called",A.called_project_declarations]])for(const r of list){
  const s=bySha.get(r.source.git_blob),id="api."+r.qualified_name;check(id+".source_present",!!s);if(!s)continue;
  const d=extract(s.text,r.name);
  check(id+".source_pin",same(r.source,s.pin));check(id+".full",d.full===r.full);
  check(id+".namespace",r.qualified_name===ns(s.text)+"."+r.name);
  if(r.module)check(id+".physical_module",r.module===s.module);
  if(r.kind)check(id+".kind",r.kind===d.kind);
  if(r.private!==undefined)check(id+".private",r.private===d.private);
  for(const f of ["full","type","body"])if(r[f+"_pin"])check(id+"."+f+"_pin",same(pin(r[f]),r[f+"_pin"]));
  check(id+".complete_type",strip(r.type)===strip(d.type));
  check(id+".type_prefix",r.full.startsWith(r.type));check(id+".body_suffix",r.full.endsWith(r.body));
  const sep=r.full.slice(r.type.length,r.full.length-r.body.length);
  check(id+".delimiter",strip(sep)===strip(r.separator));check(id+".whole_roundtrip",r.type+sep+r.body===r.full);
  if(sep!==r.separator)formatting.push({qualified_name:r.qualified_name,author_separator:r.separator,exact_separator:sep,source_changed:false,type_changed:false,body_changed:false});
  records.push({role,module:s.module,namespace:ns(s.text),qualified_name:r.qualified_name,source:s.pin,name:r.name,kind:d.kind,private:d.private,source_offset:d.source_offset,full:r.full,type:r.type,separator:sep,body:r.body,full_pin:pin(r.full),type_pin:pin(r.type),body_pin:pin(r.body)});
 }
 const supplemental=[];
 for(const [module,name]of [
 ["P196.W20ScalarT240.Spec","capsB"],["P196.W20ScalarT240.Spec","norm"],
 ["P196.W20ScalarT240.ExceptionalPrefix","partialRaw"],["P196.W20ScalarT240.ExceptionalPrefix","partialEdgeB"],
 ["P196.W20ScalarT240.JointPhysical","highCarry"],["P196.W20ScalarT240.OuterHead","HeadData"],
 ...["stationary_output","partial_bounds","take_succ_getD","high_carry_step"].map(n=>["P196.W20ScalarT240.Terminal16To18LowProfiles",n])
 ]){
  const s=byModule.get(module),d=extract(s.text,name);check("supplement."+module+"."+name+".roundtrip",d.type+d.separator+d.body===d.full);
  supplemental.push({module,namespace:ns(s.text),qualified_name:ns(s.text)+"."+name,source:s.pin,...d,full_pin:pin(d.full),type_pin:pin(d.type),body_pin:pin(d.body)});
 }
 const byName=new Map(records.map(r=>[r.name,r])),body=n=>byName.get(n).body,typ=n=>byName.get(n).type;
 const prints=[...own.text.matchAll(/^#print axioms\s+([^\n]+)/gm)].map(m=>ns(own.text)+"."+m[1].trim());
 check("prints.six_exact",prints.length===6&&same(prints,M.printed_declarations));
 check("prints.only_public",same(prints,A.declarations.filter(r=>!r.private).map(r=>r.qualified_name)));
 for(const n of ["zero_one_preimage_unique","five_four_preimage_unique"])check("arithmetic."+n+".omega_only",strip(body(n))==="byomega");
 check("arithmetic.zero_one_exact_result",typ("zero_one_preimage_unique").endsWith("a=0 ∧ d=0 ∧ c=1"));
 check("arithmetic.five_four_exact_result",typ("five_four_preimage_unique").endsWith("a=2 ∧ d=12 ∧ c=0"));
 for(const n of ["caps_six_zero_one_preimage","caps_six_five_four_preimage","caps_six_zero_one_first_extra_ne","caps_six_five_four_first_extra_ne","actual_thirteenth_relation"]){
  const t=strip(typ(n));
  for(const [label,piece]of [["caps","(hc:capsBwidthrows=true)"],["offset","(hb:b=0∨b=80∨b=160)"],["same_source","rows.getD(b+21)[]"],["same_target","rows.getD(b+22)[]"]])check("scope."+n+"."+label,t.includes(piece));
  check("scope."+n+".no_later_guard",!/(?:h27|h36|h45|h53|preimageList|seedRows|futureTree)/.test(t));
  check("scope."+n+".explicit_width",t.includes(n.endsWith("_preimage")?"(hw12:12≤width)":"(hw13:13≤width)"));
 }

 const requirements={
 actual_thirteenth_relation:[
 ["actual_q","let q := Q.getD 12 0"],
 ["actual_eta","let eta := highCarry (b+21) Q 13"],
 ["physical_row_length","(caps_head_data width rows hc (b+21) ht).source_length"],
 ["exact_take_succ","take_succ_getD Q 12 (by omega)"],
 ["exact_depth13_edge","21 (by decide) 13 (by decide) hw13"],
 ["same_edge","change partialEdgeB 21 (Q.take 13) (R.take 13) eta=true at edge"],
 ["bounded_coefficient","have hq : q≤18 := bounds.1 q (by simp)"],
 ["bounded_eta","have heta : eta≤1 := bounds.2"],
 ["same_actual_carry","high_carry_step (b+21) Q 12 (by omega)"],
 ["quotient","have quotient : (q+eta)/10=C := carry12.symm.trans hC"],
 ["unshifted_stationary_output","stationary_output 21 _ _ _ (by decide) edge"],
 ["target_getD_before_take","List.getElem?_take_of_lt (by decide : 12<13)"],
 ["shared_witnesses","⟨q,eta,hq,heta,quotient,output.symm.trans (hformula q eta)⟩"]],
 caps_six_zero_one_preimage:[
 ["incoming_same_rows","width rows hc b hb hw12 6 h21"],
 ["same_scalar_formula","incoming_twelfth_output_formula 6 a d c"],
 ["first_output","formula.1.symm.trans outx"],
 ["second_output","formula.2.symm.trans outy"],
 ["exact_inverse","zero_one_preimage_unique"],
 ["same_K_x_y","(carry10.symm.trans hK) (first.trans hx) (second.trans hy)"],
 ["same_prefix","simpa only [haEq,hdEq] using prefix12"]],
 caps_six_five_four_preimage:[
 ["incoming_same_rows","width rows hc b hb hw12 6 h21"],
 ["same_scalar_formula","incoming_twelfth_output_formula 6 a d c"],
 ["first_output","formula.1.symm.trans outx"],
 ["second_output","formula.2.symm.trans outy"],
 ["exact_inverse","five_four_preimage_unique"],
 ["same_K_x_y","(carry10.symm.trans hK) (first.trans hx) (second.trans hy)"],
 ["same_prefix","simpa only [haEq,hdEq] using prefix12"]],
 caps_six_zero_one_first_extra_ne:[
 ["same_preimage","width rows hc b hb (by omega) h21 hK hx hy"],
 ["actual_thirteenth","actual_thirteenth_relation width rows hc b hb hw13"],
 ["fixed_C1_L0","[9,5,13,6,8,7,9,13,12,6,0,0] 1 0 fixed boundary formula"],
 ["literal_formula","(q+0)%10+(q+eta)%10 := by\n    rfl"],
 ["arithmetic_contradiction","intro prohibited\n  omega"]],
 caps_six_five_four_first_extra_ne:[
 ["same_preimage","width rows hc b hb (by omega) h21 hK hx hy"],
 ["actual_thirteenth","actual_thirteenth_relation width rows hc b hb hw13"],
 ["fixed_C0_L1","[9,5,13,6,8,7,9,13,12,6,2,12] 0 1 fixed boundary formula"],
 ["literal_formula","(q+1)%10+(q+eta)%10 := by\n    rfl"],
 ["arithmetic_contradiction","intro prohibited\n  omega"]]
 };
 for(const [name,list]of Object.entries(requirements))for(const [label,piece]of list)check("structure."+name+"."+label,body(name).includes(piece));
 const incoming=byName.get("caps_phase21_incoming_twelfth");
 check("api.let_return_complete",incoming.type.includes("let Q :=")&&incoming.type.includes("let y :=")&&incoming.type.trimEnd().endsWith("c).getD 11 0=y"));
 check("api.let_return_body_boundary",incoming.body.trimStart().startsWith("by"));
 check("public.zero_one_excluded_value",typ("caps_six_zero_one_first_extra_ne").trimEnd().endsWith("getD 12 0≠18"));
 check("public.five_four_excluded_value",typ("caps_six_five_four_first_extra_ne").trimEnd().endsWith("getD 12 0≠0"));
 const lowCore=byModule.get("P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport");
 const start=lowCore.text.indexOf('elab "retainedLowProfiles% "'),end=lowCore.text.indexOf("\ntheorem stationary_output",start);
 const macro=lowCore.text.slice(start,end).trimEnd();
 check("retained_accessor.present",start>=0&&end>start);
 check("retained_accessor.exact_private_module",macro.includes("Lean.Name.num "+String.fromCharCode(96)+"_private.P196.W20ScalarT240.Terminal16To18LowProfiles 0"));
 check("retained_accessor.environment_guard",macro.includes("unless (← Lean.getEnv).contains name do"));
 for(const n of ["stationary_output","partial_bounds","take_succ_getD","high_carry_step"]){
  const old=supplemental.find(r=>r.name===n&&r.private),current=byName.get(n);
  check("retained_accessor."+n+".exact_type",strip(old.type.replace(/^private /,""))===strip(current.type));
  check("retained_accessor."+n+".exact_named_call",current.body.includes("(retainedLowProfiles% "+n+")"));
 }
 const imports={...input.inherited_graph.imports,[own.module]:headers(own.text)},seen=new Set(),active=new Set(),order=[],unresolved=[],cycles=[];
 function dfs(n){if(active.has(n)){cycles.push(n);return;}if(seen.has(n))return;if(!imports[n]){unresolved.push(n);return;}active.add(n);for(const d of imports[n])if(d.startsWith("P196."))dfs(d);active.delete(n);seen.add(n);order.push(n);}
 dfs(own.module);
 check("graph.no_cycles",cycles.length===0);check("graph.no_unresolved",unresolved.length===0);check("graph.total87",order.length===87);
 const retained=input.inherited_graph.records.filter(r=>seen.has(r.module));
 check("graph.originals83",retained.filter(r=>["foundation","other_original"].includes(r.category)).length===83);
 check("graph.foundations50",retained.filter(r=>r.category==="foundation").length===50);
 check("graph.other_originals33",retained.filter(r=>r.category==="other_original").length===33);
 check("graph.pending195_three",retained.filter(r=>r.category==="pending_native195").length===3);
 for(const r of records.filter(r=>r.role==="called"))check("graph.called_reachable."+r.qualified_name,seen.has(r.module));
 for(const r of retained){
  check("graph.retained."+r.module+".record",r.module===r.original_record.module);
  check("graph.retained."+r.module+".imports",Object.hasOwn(input.inherited_graph.imports,r.module));
 }
 const pending=retained.filter(r=>r.category==="pending_native195");
 for(const r of pending)check("qualification."+r.module+".outcome_unobserved",r.original_record.original_outcome_observed_here===false);
 check("qualification.incoming_twelfth_UNKNOWN_history",pending.find(r=>r.module.endsWith(".Terminal21IncomingTwelfth")).original_record.original_pre_run_record.prior_status==="UNKNOWN");
 const canonical={schema:"p196-third-column-incoming-independent-complete-api-v1",source:own.pin,author_api:input.author_api.pin,records,supplemental_context:supplemental,retained_macro:{source:lowCore.pin,full:macro,pin:pin(macro)},qualification:"Full source/type/body verification only. Private names are logical source names; kernel elaboration is pending."};
 const graph={schema:"p196-third-column-incoming-independent-import-closure-v1",source:own.pin,inherited_graph:input.inherited_graph.source,topological_order:order,nodes:order.map(module=>module===own.module?{module,category:"new_subject",source:own.pin,prior_status:"NOT_INVOKED",imports:imports[module]}:{...retained.find(r=>r.module===module),imports:imports[module]}),external_imports:[...new Set(order.flatMap(n=>imports[n]).filter(n=>!n.startsWith("P196.")))].sort(),counts:{total:87,foundation:50,other_originals:33,pending_native195:3,new_subject:1},cohort_mutation:false};
 return {schema:"p196-third-column-incoming-independent-full-comparison-v1",source:own.pin,result:checks.every(c=>c.pass)?"PASS":"FAIL",counts:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,own_declarations:7,public_prints:6,private_helpers:1,called_APIs:8,supplemental_declarations:10,retained_macros:1,full_source_reads:sources.length,graph_nodes:87},checks,formatting_conventions:formatting,canonical_api:canonical,import_closure:graph,execution:{reviewer_metadata_only:true,native_invocations:0,arithmetic_enumerations:0,model_or_query_calls:0,source_mutations:0,original_object_reads:0,cohort_mutations:0}};
};
const input=JSON.parse(fs.readFileSync(process.argv[2]||"REVIEW_INPUTS.json","utf8"));
const result=reviewIncoming(input,pin,extract);
fs.writeFileSync(process.argv[3]||"FULL_COMPARISON.json",JSON.stringify(result,null,2)+"\n");
process.stdout.write(JSON.stringify({result:result.result,counts:result.counts,failed:result.checks.filter(c=>!c.pass)})+"\n");
if(result.result!=="PASS")process.exitCode=1;
