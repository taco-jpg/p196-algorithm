function compareGenericLengthRepair1Source(input) {
 const checks=[],eq=(id,observed,expected)=>checks.push({id,pass:JSON.stringify(observed)===JSON.stringify(expected),observed,expected});
 const old=input.old_source,current=input.new_source,e=input.edit;
 eq("single_old_span",old.split(e.before).length-1,1);
 eq("single_new_span",current.split(e.after).length-1,1);
 eq("forward_exact",old.replace(e.before,e.after),current);
 eq("inverse_exact",current.replace(e.after,e.before),old);
 const declarations=s=>[...s.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)[\s\S]*?(?=^(?:private )?(?:def|theorem) |^#print|^end |$(?![\s\S]))/gm)].map(m=>{
  const b=m[0],assign=b.indexOf(":="),where=b.indexOf(" where");
  const stop=assign<0?where:where<0?assign:Math.min(assign,where);
  if(stop<0)throw Error("No declaration body boundary "+m[1]);
  return {name:m[1],header:b.slice(0,stop),body:b.slice(stop),is_definition:/^(?:private )?def /.test(b)};
 });
 const a=declarations(old),b=declarations(current);
 eq("declaration_names",b.map(d=>d.name),a.map(d=>d.name));
 for(let i=0;i<a.length;i++) {
  eq("header/"+a[i].name,b[i].header,a[i].header);
  if(a[i].name!=="lengths_distinguish")eq("unchanged_body/"+a[i].name,b[i].body,a[i].body);
 }
 eq("import_header",current.split("\n").filter(l=>l.startsWith("import ")),old.split("\n").filter(l=>l.startsWith("import ")));
 eq("resource_options",current.split("\n").filter(l=>l.startsWith("set_option ")),old.split("\n").filter(l=>l.startsWith("set_option ")));
 eq("ordered_axiom_prints",current.split("\n").filter(l=>l.startsWith("#print axioms ")),old.split("\n").filter(l=>l.startsWith("#print axioms ")));
 eq("no_new_sorry_admit_axiom",/\b(?:sorry|admit|axiom)\b/.test(e.after),false);
 eq("no_new_import",e.after.includes("import "),false);
 eq("repair_has_explicit_transitivity",e.after.includes(".symm.trans")&&e.after.includes(").trans"),true);
 eq("source_snapshot_pin",input.failed_snapshot,input.old_pin);
 eq("failed_log_link",input.receipt.compiler_log_sha256,input.log_pin.sha256);
 eq("failed_source_link",input.receipt.source_sha256,input.old_pin.sha256);
 return {schema:"p196.generic_length.repair1.new_source_comparisons.v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_TEXT_DELTA_ONLY":"FAIL_SOURCE_TEXT_DELTA",declaration_count:a.length,definition_count:a.filter(d=>d.is_definition).length,declaration_names:a.map(d=>d.name),checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,proof_or_compiler_calls:0,old_validators_replayed:0};
}
