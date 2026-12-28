function checkFifth(d,H){
 const checks=[],ck=(name,ok)=>checks.push({name,ok:!!ok}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("27 own",d.api.own.length===27);ck("16 called",d.api.called.length===16);ck("24 whole",d.api.whole_sources.length===24);ck("10 prints",d.api.prints.length===10);
 for(const s of d.api.whole_sources)ck("whole "+s.module,same(H.pin(s.source_text),s.pin));
 for(const r of [...d.api.own,...d.api.called]){
  const s=d.api.whole_sources.find(x=>x.module===r.module);
  ck("source "+r.qualified_name,!!s&&same(s.pin,r.source));
  ck("path "+r.qualified_name,s&&r.source_file===s.path);
  ck("full "+r.qualified_name,s&&s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);
  ck("byte start "+r.qualified_name,s&&H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start);
  ck("byte end "+r.qualified_name,s&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);
  ck("full pin "+r.qualified_name,same(H.pin(r.full),r.full_pin));
  ck("type pin "+r.qualified_name,same(H.pin(r.type),r.type_pin));
  ck("body pin "+r.qualified_name,same(H.pin(r.body),r.body_pin));
  ck("split "+r.qualified_name,r.type+r.separator+r.body===r.full);
 }
 for(const r of d.api.prints)ck("print "+r.selector,d.api.own.some(x=>x.module===r.module&&x.qualified_name===r.selector));
 ck("guard forward",d.guard.before_text.replace(d.guard.operation.before,d.guard.operation.after)===d.actual.text);
 ck("guard reverse",d.actual.text.replace(d.guard.operation.after,d.guard.operation.before)===d.guard.before_text);
 ck("no unsafe proof escapes",!/(^|\n)\s*(?:axiom|unsafe|opaque)\s|\bsorry\b|\badmit\b|native_decide/.test(d.algebra.text+d.actual.text));
 ck("six actual edge calls",(d.actual.text.match(/:= caps_forward_prefix width rows hc base hb/g)||[]).length===6);
 for(const e of d.map.edges){
  const block=e.phase+" (by decide) "+e.source_depth+" (by decide) "+(e.source_depth===5?"hw":"hw4")+" "+e.target_depth+" (by decide)";
  ck("edge "+e.phase+" depth",d.actual.text.includes(block));
 }
 for(const [s,i,k,port]of [[11,4,"a","port11"],[12,4,"b","port12"],[13,3,"c","port13"],[15,3,"e","port15"]]){
  ck("actual recurrence "+s,d.actual.text.includes("actual_recurrence width rows hc base hb "+s+" "+i+" (by decide) hi"+i));
  ck("typed carry "+s,d.actual.text.includes("have "+k+"cut : highCarryAt (rows.getD (base+"+s+") []) (scalarCarry (base+"+s+")) "+(i+1)+"="+k+".val"));
  ck("port used "+s,d.actual.text.includes("rw ["+port));
 }
 ck("actual final inlet",d.actual.text.includes("let g := highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3"));
 ck("same witness final supplier",d.actual.text.includes("width rows hc base hb hw3 t q17"));
 for(const n of ["caps_phase11_1764_fifth_profile","caps_phase11_1764_fifth_cover"]){const r=d.api.own.find(x=>x.name===n);ck("width5 "+n,r.type.includes("(hw : 5≤width)"));ck("entry "+n,r.type.includes("take 4=[1,7,6,4]"));}
 const profile=d.api.own.find(x=>x.name==="FifthProfile").body.replace(/\s/g,"");
 for(const row of d.map.profiles)ck("profile row "+row.join(","),profile.includes(d.map.columns.map((n,i)=>n+"="+row[i]).join("∧")));
 ck("full Q16 coordinates",d.map.profiles.every(x=>x[9]===12||x[9]===13));
 ck("89 unique imports",d.imports.installed.length===89&&new Set(d.imports.installed.map(x=>x.module)).size===89);
 ck("prior85 exact",same(d.imports.installed.slice(0,85),d.priorImports.installed));
 ck("accepted future2 exact",same(d.imports.installed.slice(85,87),d.futureAccepted));
 for(const r of d.phase17){const q=JSON.parse(r.receipt_text),row=d.imports.installed.find(x=>x.module===q.module);ck("phase17 PASS "+q.module,q.status==="PASS"&&q.exit_code===0);ck("phase17 source "+q.module,q.source_git_blob===H.pin(r.source_text).git_blob);ck("phase17 object "+q.module,r.object.bytes===q.object_bytes&&r.object.sha256===q.object_sha256);ck("phase17 row "+q.module,same(row.object,r.object)&&row.read_only===r.read_only);ck("phase17 closure "+q.module,row.subject_dependencies.every(m=>m==="Std"||d.imports.installed.some(x=>x.module===m)));}
 ck("native2/89/91/10",d.scope.new_subjects===2&&d.scope.retained_originals===89&&d.scope.total_modules===91&&d.scope.prints===10);
 return {schema:"phase11-fifth-static-comparison-v1",pass:checks.filter(x=>x.ok).length,fail:checks.filter(x=>!x.ok).length,checks,no_query_or_native_invocation:true};
}
