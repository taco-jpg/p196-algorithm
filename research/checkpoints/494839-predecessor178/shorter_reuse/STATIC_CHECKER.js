function checkReuse(api,files,H){
 const checks=[];const ck=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Error(id);};
 for(const r of [...api.own,...api.called]){
  const t=files[r.source_file];ck("source."+r.qualified_name,!!t&&JSON.stringify(H.pin(t))===JSON.stringify(r.source));
  const start=t.indexOf(r.full);ck("full_interval."+r.qualified_name,start>=0&&H.pin(t.slice(0,start)).bytes===r.start_byte&&H.pin(t.slice(0,start+r.full.length)).bytes===r.end_byte);
  ck("parts."+r.qualified_name,r.type+r.separator+r.body===r.full);
  for(const key of ["full","type","body"])ck(key+"_pin."+r.qualified_name,JSON.stringify(H.pin(r[key]))===JSON.stringify(r[key+"_pin"]));
 }
 const src=files["source/P196/W20ScalarT240/Terminal22Selected16ShorterProvidersReuse.lean.txt"];
 ck("own.seven",api.own.length===7);ck("prints.seven",(src.match(/^#print axioms /gm)||[]).length===7);
 ck("no_escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(src.replace(/^#print axioms .*$/gm,"")));
 ck("all_universal_inlets_preserved",(src.match(/intro eta\n/g)||[]).length===7);
 ck("three_step_same_gate",src.includes("oldOne oldTwo oldThree gate guardOne")&&src.includes("newOne newTwo newThree gate guardOne"));
 return checks;
}
