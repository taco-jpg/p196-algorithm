export function check(input, integrity) {
  const {pin,utf8}=integrity, out=[];
  function assert(name,pass){out.push({name,pass:!!pass});if(!pass)throw new Error(name);}
  const {baseline,current,baselineAPI,api,inverse,projection,baselineProjection,pure,baselinePure}=input;
  assert("baseline identity",pin(baseline).git_blob==="b9db336464853c598cc0cdebd52b47af4e102b5a");
  assert("current identity",pin(current).git_blob==="803c155303f41ebe52e073b35913929d3588d209");
  assert("one inverse region",inverse.regions.length===1);
  const r=inverse.regions[0];
  assert("before region unique",baseline.split(r.before).length===2);
  assert("after region unique",current.split(r.after).length===2);
  assert("exact forward reconstruction",baseline.replace(r.before,r.after)===current);
  assert("exact whole inverse",current.replace(r.after,r.before)===baseline);
  assert("four instance declarations",api.own_declarations.filter(x=>x.kind==="instance").length===4);
  assert("29 complete own declarations",api.own_declarations.length===29);
  assert("20 complete called declarations",api.called_declarations.length===20);
  assert("11 complete source texts",api.whole_sources.length===11);
  assert("nine unchanged audits",JSON.stringify(api.prints)===JSON.stringify(baselineAPI.prints)&&api.prints.length===9);
  assert("imports/options unchanged",current.match(/^(import|set_option) .+$/gm).join("\n")===baseline.match(/^(import|set_option) .+$/gm).join("\n"));
  assert("no new axioms or admitted proof",!/\b(sorry|admit|axiom)\b/.test(r.after));
  assert("private providers computable",api.own_declarations.filter(x=>x.kind==="instance"&&x.visibility==="private").every(x=>!/\b(Classical|noncomputable)\b/.test(x.full)));
  for(const old of baselineAPI.own_declarations.filter(x=>x.kind!=="instance")){
    const cur=api.own_declarations.find(x=>x.source_scoped_id===old.source_scoped_id);
    assert(old.source_scoped_id+" exact type",!!cur&&cur.type===old.type);
    assert(old.source_scoped_id+" exact body",!!cur&&cur.body===old.body);
  }
  for(const rec of [...api.own_declarations,...api.called_declarations]){
    const s=api.whole_sources.find(x=>x.module===rec.module);
    assert(rec.source_scoped_id+" source exists",!!s);
    assert(rec.source_scoped_id+" full char span",Array.from(s.source_text).slice(rec.span.char_start,rec.span.char_end).join("")===rec.full);
    assert(rec.source_scoped_id+" full byte span",utf8(s.source_text).slice(rec.span.byte_start,rec.span.byte_end).join(",")===utf8(rec.full).join(","));
    assert(rec.source_scoped_id+" complete type and body",rec.type+rec.separator+rec.body===rec.full);
    assert(rec.source_scoped_id+" whole declaration identity",JSON.stringify(pin(rec.full))===JSON.stringify(rec.full_pin));
  }
  for(const s of api.whole_sources)assert(s.module+" whole source identity",JSON.stringify(pin(s.source_text))===JSON.stringify(s.pin));
  for(const [name,p,b] of [["full",projection,baselineProjection],["pure",pure,baselinePure]]){
    assert(name+" accepted rows unchanged",JSON.stringify(p.accepted_rows)===JSON.stringify(b.accepted_rows));
    assert(name+" exact dependency order",JSON.stringify(p.dependency_order)===JSON.stringify(b.dependency_order));
    assert(name+" limits unchanged",JSON.stringify(p.limits)===JSON.stringify(b.limits));
    assert(name+" current source",p.subjects[0].source.git_blob===pin(current).git_blob);
  }
  return {schema:"P196_PHASE17_DECIDABLE_CLOUD_COMPARISON_V1",checks:out,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,native_invocations:0,physical_query_invocations:0,host_calls:0};
}
