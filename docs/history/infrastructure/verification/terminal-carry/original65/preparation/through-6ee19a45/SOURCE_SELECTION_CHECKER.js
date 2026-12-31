function buildNative65(load,H) {
 const imports=s=>s.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).trim().split(/\s+/));
 const audits=s=>s.split("\n").filter(l=>l.startsWith("#print axioms "));
 const options=s=>s.split("\n").filter(l=>l.startsWith("set_option "));
 const old=load("native64_atomic_manifest"),batch=load("native64_original_BATCH_RECEIPT.json");
 const accepted=new Set(load("native65_registry").map(r=>r.module));
 const consumed=new Set(load("native65_consumption").consumed_source_ids),uninvoked=new Set(batch.uninvoked);
 const repairs=new Map(load("native65_five_repair_rows").map(r=>[r.index,r]));
 repairs.set(2,{index:2,old:old.subjects[2].source,fresh:H.textPin(load("native65_repair2_raw")),after:load("native65_repair2_raw")});
 const inv={2:"cbb363ab4a5eaf0e8f0b704dc415ea0ba7f0978c",23:"fffb35a73473ed849756806836e90bba49647553",42:"5f787ce0b9beba09b40eb716a3568a283d7f103c",45:"97f82afda630013d0149c42f1c581e99811f10ca",47:"fffb35a73473ed849756806836e90bba49647553",64:"5f787ce0b9beba09b40eb716a3568a283d7f103c"};
 const rows=[],checks=[];function check(ok,label){checks.push({ok,label});if(!ok)throw Error(label);}
 for(const t of old.subjects){
  if(accepted.has(t.module))continue;
  const repair=repairs.get(t.index),raw=repair?repair.after:load("native65_source_"+t.source.git_blob);
  check(typeof raw==="string","Source present "+t.index);
  const source=repair?repair.fresh:t.source;
  check(H.equal(H.textPin(raw),source),"Exact source "+t.index);
  const printed=t.index===70?load("native65_source70").audits:t.audits,commands=audits(raw);
  check(commands.length===printed.length && printed.every(n=>n.startsWith("W20ScalarT240.")||n.startsWith("_private.P196.")),"Qualified public/private audits "+t.index);
  check(H.equal(commands,t.literal_ordered_audits),"Unchanged audit commands "+t.index);
  if(repair)check(consumed.has(t.source.git_blob)&&!consumed.has(source.git_blob)&&source.git_blob!==t.source.git_blob,"Fresh measured repair "+t.index);
  else check(uninvoked.has(source.git_blob)&&!consumed.has(source.git_blob),"Explicit uninvoked "+t.index);
  rows.push({index:rows.length,module:t.module,relative_source:t.module.replaceAll(".","/")+".lean",source,imports:imports(raw),options:options(raw),audits:printed,literal_ordered_audits:commands,status:repair?"MEASURED_ORIGINAL64_REPAIR_UNINVOKED":"ORIGINAL64_EXPLICITLY_UNINVOKED",partition:repair?"measured_repair":"unchanged_uninvoked",original64_index:t.index,original64_source:t.source,source_review_authority:repair?{source,measured_original_receipt:load("native64_file_critical/source_"+t.index+"/RECEIPT.json").pin,measured_stdout:load("native64_file_critical/source_"+t.index+"/STDOUT.txt").pin,whole_inverse:inv[t.index],independent_peer:t.index===2?"4ecf7724f6728977f4ed9ac6a34e30d4757ee536":"46dcb8cec0c4c3c07239b5682a280dc9cb11b59e"}:{source,original64_manifest:"488887d1a6011538df727733338b093ce3ba8d6e",original64_source_review_authority:t.source_review_authority,uninvoked_record:load("native64_file_critical/source_"+t.index+"/UNINVOKED.json").pin},...(t.index===70?{audit_metadata_correction:{corrected_row:"309cfe7dd69a4a115c4497dd2650cbd6a06512da",inverse:"0ab76d48ec00e4b88524db3f53da1fbf9c0d370c",source_changed:false}}:{})});
 }
 check(rows.length===62,"Six repairs plus56 uninvoked");
 const known=new Set(accepted);for(const n of ["Lean","Std","Init"])known.add(n);
 for(const r of rows){check(!known.has(r.module),"No collision "+r.index);check(r.imports.every(m=>known.has(m)),"Topological imports "+r.index);known.add(r.module);}
 check(rows.length===62&&new Set(rows.map(r=>r.source.git_blob)).size===62,"62 unique sources");
 return {subjects:rows,counts:{selected:rows.length,unchanged_uninvoked:56,measured_repairs:6,new_mathematical:0,audits:rows.reduce((n,r)=>n+r.audits.length,0),source_bytes:rows.reduce((n,r)=>n+r.source.bytes,0),accepted_providers:1084,consumed_identities:773},checks};
}