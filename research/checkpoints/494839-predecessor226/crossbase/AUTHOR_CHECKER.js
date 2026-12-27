function checkCrossBase(api, subject, references, H) {
 const checks=[];
 const check=(name,pass)=>checks.push({name,pass:!!pass});
 for(const r of [...api.own,...api.called]){
  const source=r.module===api.subject.module?subject:references[r.module];
  const text=source.text;
  check(r.qualified_name+":source_pin",JSON.stringify(source.pin)===JSON.stringify(r.source));
  check(r.qualified_name+":full_span",text.slice(r.span.char_start,r.span.char_end)===r.full);
  check(r.qualified_name+":type_separator_body",r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])check(r.qualified_name+":"+k+"_pin",JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));
  check(r.qualified_name+":byte_span",H.utf8(text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(text.slice(0,r.span.char_end)).length===r.span.byte_end);
 }
 check("own_count11",api.own.length===11);
 check("called_count19",api.called.length===19);
 check("print_count7",(subject.text.match(/^#print axioms /gm)||[]).length===7);
 check("single_current_import",subject.text.startsWith("import P196.W20ScalarT240.Terminal73ThreeCellActual\n\n"));
 check("no_holes_axioms",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(subject.text.replace(/#print axioms .*/g,"")));
 check("same_actual_norm_drop2",subject.text.includes("Terminal73TwoCell.actualInlet rows b 73"));
 check("no_physical_query_body",!/\bpartialEdgeB\b|\brawWindow\b/.test(api.own.map(x=>x.body).join("\n")));
 check("source_witness_not_caps",!api.own.find(x=>x.name==="independent_source_port_choices").type.includes("capsB"));
 check("source_witness_only6cases",api.own.find(x=>x.name==="independent_source_port_choices").type.startsWith("theorem independent_source_port_choices (i : Fin 3) (choice : Bool)"));
 const finite=references["P196.W20ScalarT240.Terminal73ThreeCellFinite"].text;
 for(const q of ["[11,12,11]","[11,17,1]"])
  check("source_choice_literal:"+q,finite.replace(/ /g,"").includes(q));
 return {schema:"p196-terminal73-cross-base-static-comparison-v1",source:subject.pin,status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NOT_INVOKED":"FAIL",checks,counts:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},evaluations:{physical:0,predicates:0,native:0,fixtures:0}};
}
