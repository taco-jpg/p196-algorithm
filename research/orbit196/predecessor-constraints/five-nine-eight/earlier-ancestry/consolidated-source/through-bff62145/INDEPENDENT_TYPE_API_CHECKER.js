function reviewConsolidatedEarlierHead(I) {
  const H=(0,eval)(I.hash_code+"\n({fingerprint})");
  const R=(0,eval)(I.reader_code+"\nmakeTypeReader()"); 
  const E=(0,eval)(I.list_adapter_code+"\nexpandListLiterals");
  const results=[]; const add=(name,condition,detail={})=>results.push({name,status:condition?"PASS":"FAIL",...detail});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const body=n=>I.origins[n].body;
  const compact=x=>x.replace(/\s+/g," ").trim();
  const declarations=s=>[...R.strip(s).matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]);
  const NS=["P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinement","P196.Direct196Nongrowth.FiveNineEightOneSixColumnAncestry","P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusions"];
  const sets=[declarations(body("old_exact")),declarations(body("a1_source")),declarations(body("a0_source"))];
  const names=sets.flat();
  const qualify=(s,ns)=>s.replace(/^(#check |#print axioms )(\w+)$/gm,(_,p,n)=>p+ns+"."+n);
  const removeImport=s=>s.replace(/^import Actual196FiveNineEightEarlierHeadRefinementCore\n\n/,"");
  const composed=qualify(body("old_exact"),NS[0]).trimEnd()+"\n\n\n"+
    qualify(removeImport(body("a1_source")),NS[1]).trimEnd()+"\n\n\n"+
    qualify(removeImport(body("a0_source")),NS[2]).trimEnd()+"\n";
  for(const [name,v] of Object.entries(I.origins)){
    const p=H.fingerprint(v.body);
    add("whole_origin_"+name,p.bytes===v.pin.bytes&&p.sha256===v.pin.sha256&&p.git_blob_sha1===v.pin.git_blob_sha1,{pin:p});
  }
  add("critical_source_pin",I.origins.consolidated_source.pin.git_blob_sha1==="9bed778195e3a325529753e5e6b6befd93d801b8");
  add("critical_literal_pin",I.origins.consolidated_audit.pin.git_blob_sha1==="d354fda1527dc011a8c8432de793a493b8e8661c");
  add("whole_three_constituent_composition",composed===body("consolidated_source"));
  add("two_self_import_removals",["a1_source","a0_source"].every(n=>body(n).startsWith("import Actual196FiveNineEightEarlierHeadRefinementCore\n\n")));
  add("sole_accepted_parent_import",same(body("consolidated_source").match(/^import .+$/gm),["import Actual196FiveNineEightTwoStepPredecessorCore"]));
  add("sole_current_audit_import",same(body("consolidated_audit").match(/^import .+$/gm),["import Actual196FiveNineEightEarlierHeadRefinementCore"]));
  add("seven_public_order",same(declarations(body("consolidated_source")),names)&&names.length===7);
  add("seven_literal_order",same(declarations(body("consolidated_audit")),names.map(n=>n+"_literal")));
  const canonical=R.defFrom(body("foundation"),"Canonical");
  add("literal_Canonical_template_exact",same(canonical.params,I.canonical_template.params)&&same(canonical.ast,I.canonical_template.ast));
  const norm=R.normalizer({Canonical:canonical});
  const rawNorm=R.normalizer({});
  const S=E(body("consolidated_source")), A=E(body("consolidated_audit"));
  const expectedArities=[6,10,10,10,6,6,10], current=[];
  for(let i=0;i<names.length;i++){
    const name=names[i],s=R.declaration(S,name),a=R.declaration(A,name+"_literal");
    add(name+":full_arity",s.groups.length===expectedArities[i]&&a.groups.length===expectedArities[i],{source:s.groups.length,literal:a.groups.length});
    for(let j=0;j<s.groups.length;j++)add(name+":input_"+(j+1),s.groups[j].name===a.groups[j]?.name&&same(norm(s.groups[j].ast),norm(a.groups[j].ast)),{binder:s.groups[j].name});
    add(name+":entire_result",same(norm(s.resultAst),norm(a.resultAst)));
    const ns=NS[sets[0].includes(name)?0:sets[1].includes(name)?1:2];
    add(name+":explicit_literal_application",compact(a.body)===compact("by exact "+ns+"."+name+" "+s.groups.map(g=>g.name).join(" ")));
    current.push({name,namespace:ns,arity:s.groups.length,input_names:s.groups.map(g=>g.name),result_ast:s.resultAst});
  }
  const sourceOutputs=sets.flatMap((x,i)=>x.flatMap(n=>["#check "+NS[i]+"."+n,"#print axioms "+NS[i]+"."+n]));
  const auditOutputs=sets.flatMap((x,i)=>x.flatMap(n=>["#check "+NS[i]+"LiteralAudit."+n+"_literal","#print axioms "+NS[i]+"LiteralAudit."+n+"_literal"]));
  add("fourteen_source_outputs_exact",same(body("consolidated_source").match(/^#.+$/gm),sourceOutputs));
  add("fourteen_audit_outputs_exact",same(body("consolidated_audit").match(/^#.+$/gm),auditOutputs));
  add("no_unsafe_or_missing_proof",!/\b(?:sorry|admit|native_decide|axiom)\b|#eval|set_option\s+linter\.[^\n]*false/.test(R.strip(body("consolidated_source"))));
  add("audit_has_no_Canonical_abbreviation",!/\bCanonical\b/.test(R.strip(body("consolidated_audit"))));
  const oldNames=sets[0];
  const oldLiteralBody=qualify(body("old_exact_audit"),NS[0]+"LiteralAudit").trimEnd();
  add("whole_old_literal_block_retained",body("consolidated_audit").startsWith(oldLiteralBody+"\n\n"));
  const parent=JSON.parse(body("parent_admission"));
  add("actual_parent_status",parent.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&parent.module==="Actual196FiveNineEightTwoStepPredecessorCore");
  add("actual_parent_source_join",parent.source.git_blob_sha1===I.origins.parent_source.pin.git_blob_sha1&&parent.source.sha256===I.origins.parent_source.pin.sha256&&parent.source.bytes===I.origins.parent_source.pin.bytes);
  add("actual_parent_full_join",parent.full_literal_audit.git_blob_sha1===I.origins.parent_audit.pin.git_blob_sha1&&parent.full_literal_audit.sha256===I.origins.parent_audit.pin.sha256&&parent.full_literal_audit.bytes===I.origins.parent_audit.pin.bytes);
  const rawDecl=(text,name)=>{const clean=R.strip(text),re=new RegExp("^(?:private )?(?:theorem|def)\\s+"+name+"\\b","m"),m=re.exec(clean);if(!m)throw Error("Missing declaration "+name);const rest=text.slice(m.index);const next=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(rest);return rest.slice(0,next?next.index:rest.length).trim();};
  for(const n of ["image_prefix","actual_empty_prefix"])add("zero_credit_copy_"+n,rawDecl(body("a0_source"),n)===rawDecl(body("parent_source"),n));
  function isWholeAppend(oldAst,newAst){
    if(oldAst[0]==="op"&&oldAst[1]==="∧")return newAst[0]==="op"&&newAst[1]==="∧"&&same(rawNorm(oldAst[2]),rawNorm(newAst[2]))&&isWholeAppend(oldAst[3],newAst[3]);
    if(oldAst[0]==="bind")return newAst[0]==="bind"&&oldAst[1]===newAst[1]&&oldAst[2]===newAst[2]&&same(oldAst[3],newAst[3])&&isWholeAppend(oldAst[4],newAst[4]);
    return newAst[0]==="op"&&newAst[1]==="∧"&&same(rawNorm(oldAst),rawNorm(newAst[2]));
  }
  const oldResult=R.declaration(E(body("old_exact")),"actual_five_nine_eight_same_exact_earlier_prefix").resultAst;
  for(const name of [sets[1][0],sets[2][2]])add(name+":whole_old_result_same_witnesses",isWholeAppend(oldResult,R.declaration(S,name).resultAst));
  const a1=body("a1_source"),a0=body("a0_source");
  add("a1_extraction_precedes_tables",a1.indexOf("ZeroGapASecondActual.previous_columns")<a1.indexOf("have member := actual_mem_prefixPredecessors"));
  add("a1_no_hidden_width_premise",R.declaration(E(a1),sets[1][0]).groups.every(x=>x.name!=="hL11")&&a1.includes("have interior : 11≤L := one_actual_prefix_room"));
  add("a1_true_width_recovered",a1.includes("have sameWidth : K=N := by")&&a1.includes("simpa only [nextWidth,flat,if_pos] using width")&&a1.includes("subst K"));
  add("a1_growing_branch_excluded_by_own_actual_membership",a1.includes("have member := actual_growing_six_mem q K admissible sourceRoom grow")&&a1.includes("simp only [empty,List.not_mem_nil] at member"));
  add("a1_three_actual_predecessors_same_bit",["actual_flat_six_predecessor (t-2)","actual_flat_six_predecessor (t-3)","actual_flat_six_predecessor (t-4)"].every(x=>a1.includes(x))&&["[5,13,17,14,2,14+4*u]","[2,16,18,6,11,6+2*u]","[1,8,9,3,5,13+u]"].every(x=>a1.includes(x)));
  add("a1_exact_saturated_time_join",a1.includes("(t-k)-1=t-(k+1)")&&(a1.match(/rw \[predecessor_time\] at can[GHPRaw]+/g)||[]).length===3&&a1.includes("positive_four_sub_time t positiveH"));
  add("a1_original_parent_called_once",(a1.match(/\n\s+actual_five_nine_eight_same_exact_earlier_prefix\n/g)||[]).length===1);
  add("a0_original_parent_called_once",(a0.match(/\n\s+actual_five_nine_eight_same_exact_earlier_prefix\n/g)||[]).length===1);
  add("a0_internal_width_symmetry",a0.includes("have room : 11≤L := guarded_six_prefix_room")&&[1,2,3,4].every(j=>a0.includes("q "+j+"=q 5")));
  add("a0_seventeen_exact_one_predecessor_then_empty",["[11,7,16,11,4,17] [5,13,17,15,1,18]","actual_empty_prefix (t-1) K 6 e [5,13,17,15,1,18]"].every(x=>a0.includes(x)));
  add("a0_six_exact_three_predecessors_then_empty",["[11,7,16,11,4,6] [5,13,17,15,1,13]","[5,13,17,15,1,13] [2,16,18,7,0,16]","[2,16,18,7,0,16] [1,8,9,3,10,7]","actual_empty_prefix (((t-1)-1)-1) I 6 g [1,8,9,3,10,7]"].every(x=>a0.includes(x)));
  const tables=[...a0.matchAll(/^private theorem ((?:growing_a0|high_eleven_)\w*)\s*:[^\n]+:= by decide$/gm)];
  add("eighty_three_private_table_declarations_retained_unevaluated",tables.length===83,{table_count:tables.length});
  add("private_tables_not_used_in_new_public_proofs",tables.every(x=>!a0.slice(0,a0.indexOf("/- Kernel-checked")).includes(x[1])));
  for(const api of I.api_headers){
    const text=body(api.origin),ix=text.indexOf(api.header);
    add("actual_API_"+api.name,ix>=0,{origin:I.origins[api.origin].pin.git_blob_sha1,header:api.header});
  }
  return {schema:"P196_CONSOLIDATED_EARLIER_HEAD_CURRENT_INDEPENDENT_COMPARISONS_V1",comparisons:results,public_contracts:current,normalization:{expanded:["Canonical"],list_adapter:I.list_adapter_pin,reader:I.reader_pin,binders:"lexical alpha equivalence",computational_constants:"unchanged",NoOverflow:"retained exact imported inductive"},execution:{native:0,provider:0,author_suites:0,old_suites:0,finite_tables_evaluated:0}};
}