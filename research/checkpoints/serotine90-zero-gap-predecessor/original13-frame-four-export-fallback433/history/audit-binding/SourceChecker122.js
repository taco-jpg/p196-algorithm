function checkFrameExtractionSource(I,U){
 const checks=[],check=(label,pass,detail)=>checks.push({label,pass:!!pass,detail}),id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),eq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256,take=h=>I.pool[h].body;
 const decl=s=>[...s.matchAll(/^(?:private\s+)?theorem\s+([A-Za-z0-9_']+)/gm)].map(m=>m[1]);
 for(const[h,x]of Object.entries(I.pool))check("whole body "+h,eq(id(x.body),x.record)&&x.record.computed_git_blob===h,x.record);
 for(const role of ["Forward","Actual"]){
  const s=I.selected[role],old=take(s.original_record.computed_git_blob),now=take(s.source_record.computed_git_blob),rs=I.closure.rows.filter(r=>"P196.Direct196Nongrowth."+r.module===s.module).sort((a,b)=>a.offset-b.offset);
  check(role+" exact declaration sequence",JSON.stringify(decl(now))===JSON.stringify(rs.map(r=>r.name)),rs.map(r=>r.name));let last=-1;
  for(const r of rs){const p=now.indexOf(r.body);check(role+" literal "+r.name,old.slice(r.offset,r.end)===r.body&&p>last&&p>=0,{original:r.offset,selected:p,identity:id(r.body)});last=p;}
  for(const[k,re]of [["namespace",/^(?:namespace|end) /],["options",/^set_option /],["opens",/^open /]])check(role+" literal "+k,JSON.stringify(old.split("\n").filter(x=>re.test(x)))===JSON.stringify(now.split("\n").filter(x=>re.test(x))),null);
  const imports=I.map.selected.find(x=>x.role===role).imports.map(x=>"import "+x);check(role+" direct imports",JSON.stringify(now.split("\n").filter(x=>/^import /.test(x)))===JSON.stringify(imports),imports);
  const names=new Set(rs.map(r=>r.name)),qs=old.split("\n").filter(x=>/^#print axioms /.test(x)&&names.has(x.slice(14)));
  check(role+" complete original queries",JSON.stringify(qs)===JSON.stringify(now.split("\n").filter(x=>/^#print axioms /.test(x))),qs);
  check(role+" unavailable module absent",!now.includes("HighSeventeenOneFourFollowing"),null);
 }
 check("whole inverse identity",eq(id(I.inverse.body),I.inverse.record),I.inverse.record);
 const inv=JSON.parse(I.inverse.body);
 check("complete inverse counts",inv.pair_count===4&&inv.stage_count===9&&inv.position_count===9&&inv.body_count===12,{pairs:inv.pair_count,stages:inv.stage_count,positions:inv.position_count,bodies:inv.body_count});
 for(const p of inv.pairs){
  let s=inv.pool[p.before.computed_git_blob].body;
  for(const t of p.stages){const next=s.slice(0,t.offset_utf16)+t.inserted_body+s.slice(t.offset_utf16+t.removed_body.length);check(p.role+" forward "+t.ordinal,eq(id(s),t.before)&&s.slice(t.offset_utf16,t.offset_utf16+t.removed_body.length)===t.removed_body&&eq(id(next),t.after)&&U.utf8Encode(s.slice(0,t.offset_utf16),U.LIMITS.logical_record_bytes).length===t.offset_utf8,{before:t.before,after:t.after});s=next;}
  check(p.role+" final body",s===take(p.after.computed_git_blob),p.after);
  for(const t of [...p.stages].reverse()){const old=s.slice(0,t.offset_utf16)+t.removed_body+s.slice(t.offset_utf16+t.inserted_body.length);check(p.role+" reverse "+t.ordinal,s.slice(t.offset_utf16,t.offset_utf16+t.inserted_body.length)===t.inserted_body&&eq(id(old),t.before),t.before);s=old;}
  check(p.role+" original body",s===take(p.before.computed_git_blob),p.before);
 }
 const esc=s=>s.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 for(const c of I.map.consumers){const s=take(c.source_record.computed_git_blob),refs=[...new Set(s.match(/HighSeventeenZero(?:Forward|Actual)Guard\.[A-Za-z0-9_']+/g)||[])];check(c.label+" exactly four exports",refs.length===4&&refs.every(x=>I.closure.targets.includes(x)),refs);for(const c2 of I.map.consumer_call_operands)check(c.label+" operands "+c2.export,new RegExp(esc(c2.export)+"\\s+"+c2.operands.map(esc).join("\\s+")+"(?=\\s|$)").test(s),c2.operands);}
 for(const a of I.map.imported_audits){
  const body=take(a.audit_record.computed_git_blob);check(a.role+" audit public count",(body.match(/^example\b/gm)||[]).length===a.public_count&&a.public_count===(a.role==="Forward"?4:2),a.public_count);
  for(const h of a.headers){const d=I.closure.rows.find(x=>"P196.Direct196Nongrowth."+x.module+"."+x.name===h.qualified_name),cut=d.body.indexOf(" := by\n"),original=d.body.slice(0,cut),suffix=original.slice(("theorem "+d.name).length),example="example"+suffix+" :=\n  "+h.qualified_name+" "+h.explicit_arguments.join(" ")+"\n\n#print axioms "+h.qualified_name+"\n";check("literal full imported audit "+h.qualified_name,original===h.original_header&&suffix===h.literal_binder_and_type&&body.includes(example)&&example===h.audit_example,h.explicit_arguments);}
 }
 check("unselected source-only boundary",I.status==="SOURCE_ONLY_FALLBACK_PENDING_INDEPENDENT_REVIEW"&&I.current_execution===null&&I.native_result===null&&I.object===null&&I.operations.native===0&&I.operations.provider_original_intake===0&&I.operations.ref_mutation===0,I.operations);
 return{schema:"p196-original13-frame-extraction-source-checks-v2",status:checks.every(c=>c.pass)?"PASS_SOURCE_DATA_ONLY":"FAIL_SOURCE_DATA_ONLY",check_count:checks.length,all_pass:checks.every(c=>c.pass),checks,qualification:"Source byte/type-text/import-operand/inverse verification only; no Lean, native, fixture, actual reader, decoder or historical source gate."};
}
