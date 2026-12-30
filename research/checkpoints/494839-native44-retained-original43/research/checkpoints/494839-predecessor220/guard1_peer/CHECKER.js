function checkFourGuardRepair(E,H){
 const rows=[],check=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const old=E.old,current=E.current,inv=E.inverse,api=E.api;
 for(const [name,x]of Object.entries({old,current,stdout:E.stdout,inverse:E.inverse_file})){
  check("pin."+name,eq(H.pin(x.text),x.pin));
  check("readback."+name,x.remote_full_readback===true);
 }
 check("inverse.original",eq(inv.original,old.pin));
 check("inverse.current",eq(inv.current,current.pin));
 check("inverse.stdout",eq(inv.observed_stdout,E.stdout.pin));
 check("edit.occurrence",old.text.split(inv.edit.before).length===2&&inv.edit.occurrences===1);
 check("edit.exact_before",inv.edit.before==="  exact Or.inl (by rw [hthird]; decide)");
 check("edit.exact_after",inv.edit.after==="  exact Or.inl (by rw [hthird])");
 check("whole.forward",old.text.replace(inv.edit.before,inv.edit.after)===current.text);
 check("whole.reverse",current.text.replace(inv.edit.after,inv.edit.before)===old.text);
 check("whole.byte_delta",old.pin.bytes-current.pin.bytes===8);
 check("whole.only_removed_bytes",inv.edit.before.replace("; decide","")===inv.edit.after&&inv.edit.removed==="; decide");
 check("diagnostic.error",E.stdout.text.split("\n")[0]==="P196/W20ScalarT240/Terminal22Selected16Phase53FourGuard.lean:55:32: error: no goals to be solved");
 check("diagnostic.source_line",old.text.split("\n")[54]===inv.edit.before);
 check("diagnostic.audit_count",(E.stdout.text.match(/depends on axioms:/g)||[]).length===4);
 check("api.current_count",api.current.length===6);
 check("api.old_count",api.historical.length===6);
 const imports=s=>s.split("\n").filter(x=>x.startsWith("import "));
 const options=s=>s.split("\n").filter(x=>x.startsWith("set_option "));
 const names=s=>s.split("\n").filter(x=>/^(namespace|open|end)\b/.test(x));
 const prints=s=>s.split("\n").filter(x=>x.startsWith("#print axioms "));
 check("imports.exact",eq(imports(old.text),imports(current.text))&&imports(current.text).length===2);
 check("options.exact",eq(options(old.text),options(current.text)));
 check("namespaces.exact",eq(names(old.text),names(current.text)));
 check("prints.exact",eq(prints(old.text),prints(current.text))&&prints(current.text).length===4);
 check("api.source.current",eq(api.current_source,current.pin));
 check("api.source.original",eq(api.original_source,old.pin));
 for(const [kind,rs,source]of [["current",api.current,current],["original",api.historical,old]])for(const r of rs){
  const stem=kind+"."+r.name;
  check(stem+".full_reconstruction",r.type+r.separator+r.body===r.full);
  check(stem+".full_identity",eq(H.pin(r.full),r.full_pin));
  check(stem+".type_identity",eq(H.pin(r.type),r.type_pin));
  check(stem+".body_identity",eq(H.pin(r.body),r.body_pin));
  check(stem+".source_span",source.text.slice(r.start,r.end)===r.full&&H.utf8(source.text.slice(0,r.start)).length===r.source_start_utf8&&H.utf8(source.text.slice(0,r.end)).length===r.source_end_utf8);
  check(stem+".source",eq(r.source,source.pin));
 }
 for(let j=0;j<api.current.length;j++){
  const a=api.historical[j],b=api.current[j],stem="preserved."+b.name;
  check(stem+".name_kind",a.name===b.name&&a.kind===b.kind&&a.private===b.private);
  check(stem+".type",a.type===b.type);
  check(stem+".separator",a.separator===b.separator);
  if(b.name==="caps_third_four_boundary"){
   check(stem+".only_proof_edit",a.body.replace(inv.edit.before,inv.edit.after)===b.body);
   check(stem+".rewritten_goal_context",a.type===b.type&&b.body.includes("apply hp\n  exact Or.inl (by rw [hthird])"));
  }else check(stem+".whole_body",a.body===b.body&&a.full===b.full);
 }
 return {schema:"p196.phase53.fourguard.redundant_tactic_independent_comparison.v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks:rows.length,failed:rows.filter(x=>!x.pass).length,source:current.pin,original:old.pin,observed_stdout:E.stdout.pin,public_types:5,private_types:1,unchanged_full_declarations:5,changed_proof_bodies:1,prints:4,source_byte_delta:-8,invocations:{lean:0,native:0,physical_predicate:0,query:0,original_endpoint:0},rows};
}
