function checkDirect(I,H){
const checks=[...(function checkSourceApi(A,H){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("own-count",A.own.length===A.counts.own);ck("called-count",A.called.length===A.counts.called);ck("whole-count",A.whole_sources.length===A.counts.whole_sources);ck("print-count",A.prints.length===A.counts.prints);
 ck("own-names-unique",new Set(A.own.map(r=>r.qualified_name)).size===A.own.length);
 for(const s of A.whole_sources){ck("source:"+s.module,eq(H.pin(s.source_text),s.pin));}
 for(const r of [...A.own,...A.called]){
  const s=A.whole_sources.find(s=>s.pin.git_blob===r.source.git_blob),a=r.span.byte_start??r.span.start_byte,b=r.span.byte_end??r.span.end_byte;
  ck("source-found:"+r.qualified_name,!!s);if(!s)continue;
  ck("full-span:"+r.qualified_name,H.sha256Bytes(H.utf8(s.source_text).slice(a,b))===r.full_pin.sha256);
  ck("full-identity:"+r.qualified_name,eq(H.pin(r.full),r.full_pin));
  ck("type-identity:"+r.qualified_name,eq(H.pin(r.type),r.type_pin));
  ck("body-identity:"+r.qualified_name,eq(H.pin(r.body),r.body_pin));
  ck("whole-decomposition:"+r.qualified_name,r.type+r.separator+r.body===r.full);
 }
 for(const p of A.prints){ck("print-own:"+p.name,A.own.some(r=>r.qualified_name===p.name&&r.module===p.module));ck("print-exact:"+p.name,A.whole_sources.find(s=>s.module===p.module).source_text.includes(p.command+"\n"));}
 for(const mod of new Set(A.own.map(r=>r.module))){
  const s=A.whole_sources.find(s=>s.module===mod);
  ck("no-holes:"+mod,!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(s.source_text));
  ck("autoImplicit:"+mod,s.source_text.includes("set_option autoImplicit false"));
  ck("async:"+mod,s.source_text.includes("set_option Elab.async false"));
 }
 return{schema:"p196-terminal73-incoming-trap-source-api-comparison-v1",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
})(I.api,H).checks],ck=(id,p)=>checks.push({id,pass:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const V=I.inverse,old=V.before.source_text,now=V.after.source_text;
ck("before-whole-pin",eq(H.pin(old),V.before.pin));ck("after-whole-pin",eq(H.pin(now),V.after.pin));
let f=old;for(const c of V.changes){ck("forward-region:"+c.before.slice(0,55),f.split(c.before).length===2);f=f.replace(c.before,c.after);}ck("whole-forward",f===now);
let r=now;for(const c of [...V.changes].reverse()){ck("inverse-region:"+c.after.slice(0,55),r.split(c.after).length===2);r=r.replace(c.after,c.before);}ck("whole-inverse",r===old);
ck("two-declarations",I.api.own.length===2&&[...now.matchAll(/^(?:private )?theorem /gm)].length===2);
for(const n of I.api.own){const o=I.old_records.find(x=>x.name===n.name);ck("type-exact:"+n.name,o.type===n.type);ck("name-exact:"+n.name,o.qualified_name===n.qualified_name);if(n.visibility==="private")ck("private-body-exact",o.full===n.full);}
ck("single-public-proof-replaced",I.api.own.filter(n=>n.body!==I.old_records.find(o=>o.name===n.name).body).length===1);
ck("audit-exact",eq(old.match(/^#print axioms .+$/gm),now.match(/^#print axioms .+$/gm)));
ck("options-exact",eq(old.match(/^set_option .+$/gm),now.match(/^set_option .+$/gm)));
ck("old-held-import-absent",!now.includes("Terminal77FourReturnRefined")&&!now.includes("Terminal77FourFourth"));
ck("same-row-direct-cuts",now.includes("width rows hc base hb (Nat.le_trans (by decide : 4≤6) hw) prefix4"));
ck("same-conditional-cuts",now.includes("width rows hc base hb hw w hcandidate hentry cuts.1 cuts.2.1"));
const P=I.projection;ck("scope-1-39-40-1",eq(P.counts,{new_sources:1,accepted_imports:39,total_modules:40,prints:1}));
ck("sole-subject",P.subjects.length===1&&P.subjects[0].source.git_blob===V.after.pin.git_blob);
const set=new Set(P.accepted_rows.map(r=>r.module));ck("39-distinct-accepted",set.size===39);ck("actual-not-accepted",!set.has(V.after.module));
const done=new Set();for(const m of P.dependency_order){ck("has-row-or-subject:"+m,m===V.after.module||set.has(m));for(const d of P.complete_import_map[m])ck("ordered-import:"+m+"->"+d,d==="Std"||done.has(d));done.add(m);}
ck("40-module-closure",done.size===40);
ck("no-held-cone",!P.dependency_order.some(m=>/Terminal73TwoCell|Terminal73ThreeCell|Terminal77FourReturnRefined|Terminal77FourFourthClosed|Terminal76BoundaryActual|WholeSuffix/.test(m)));
for(const s of I.api.whole_sources){if(P.complete_import_map[s.module])ck("source-import-list:"+s.module,eq([...s.source_text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),P.complete_import_map[s.module]));}
for(const row of P.accepted_rows){ck("raw-locator:"+row.module,!!(row.path||row.object_path)&&!!row.object);ck("accepted-source-or-historical-sha:"+row.module,!!(row.source||row.source_sha256));}
for(const row of I.root_custody.objects){ck("root-original-pass:"+row.module,row.status==="PASS"&&row.exit_code===0&&row.adoptable_object===true);ck("root-source-exact:"+row.module,I.api.whole_sources.some(s=>s.module===row.module&&eq(s.pin,row.source)));ck("root-audits-clean:"+row.module,row.printed_axioms.every(p=>(p.axioms||[]).every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));}
ck("no-native-author-call",P.qualifications.accepted_recompiles===0&&P.qualifications.original_endpoint_requests===0&&P.qualifications.raw_decode_or_install_in_author_lane===0);
ck("source-uninvoked",V.after.native_status==="NOT_INVOKED");
return {schema:"p196-terminal76-fifth-thirteen-direct-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,operations:{native:0,physical:0,original:0}};
}
