function inspectSpatialPacket(packet,H) {
 const checks=[];const ck=(name,condition,detail=null)=>{checks.push({name,pass:!!condition,detail});};
 const files=packet.sources,api=packet.api;
 for(const f of files){ck("source_pin:"+f.path,JSON.stringify(H.pin(f.text))===JSON.stringify(f.pin));}
 for(const r of [...api.own,...api.called]){
  const f=files.find(x=>x.module===r.module);
  ck("source_binding:"+r.name,!!f&&JSON.stringify(f.pin)===JSON.stringify(r.source)&&f.path===r.source_file);
  ck("declaration_reconstruct:"+r.name,r.type+r.separator+r.body===r.full);
  for(const part of ["full","type","body"])ck(part+"_pin:"+r.name,JSON.stringify(H.pin(r[part]))===JSON.stringify(r[part+"_pin"]));
  if(f){const bytes=H.utf8(f.text).slice(r.span.start_byte,r.span.end_byte);ck("span:"+r.name,JSON.stringify(bytes)===JSON.stringify(H.utf8(r.full)));}
 }
 const data=packet.relaxation.text.match(/def budgets : List Budget := \[([\s\S]*?)\n\]/);
 const tuples=[...data[1].matchAll(/⟨([0-9, ]+)⟩/g)].map(m=>m[1].split(",").map(Number));
 ck("literal_count",tuples.length===240);
 const rows=packet.result.bounded_extension.phase_rows;
 for(let i=0;i<240;i++){
  const r=rows[i],x=r.extension;
  const expected=[r.row_moment,x.low_carry,x.high_carry,x.low_carry_moment,x.high_carry_moment,x.low_digit_sum,x.high_digit_sum,x.low_digit_moment,x.high_digit_moment];
  ck("saved_nine_field_projection:"+i,JSON.stringify(tuples[i])===JSON.stringify(expected));
  ck("saved_phase:"+i,r.phase===i);
 }
 const parts=[...packet.relaxation.text.matchAll(/private theorem checked(\d\d) :\n    \(List.range' (\d+) 16\)/g)];
 ck("finite_parts_count",parts.length===15);
 parts.forEach((p,i)=>ck("finite_part_span:"+i,Number(p[1])===i&&Number(p[2])===16*i));
 ck("all_subjects_no_sorry_axiom",packet.subjects.every(f=>!/\b(sorry|axiom|unsafe|native_decide)\b/.test(f.text.replace(/\/-[\s\S]*?-\//g,""))));
 ck("expected_prints",packet.subjects.reduce((n,f)=>n+[...f.text.matchAll(/^#print axioms /gm)].length,0)===10);
 ck("original_result_pin",JSON.stringify(H.pin(packet.resultText))===JSON.stringify(packet.resultPin));
 ck("original_program_not_called_by_observer",true,"Only saved literals and API/source bindings are inspected.");
 return {schema:"p196-spatial-moment-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",counts:{checks:checks.length,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length},checks,physical_evaluations:0,query_replays:0,native_invocations:0};
}