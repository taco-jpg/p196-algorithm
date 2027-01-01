function checkLineageRepair(I,H) {
 const cs=[]; const eq=(a,b)=>H.equal(a,b); const add=(name,pass)=>cs.push({name,pass:!!pass});
 add("whole current source",eq(H.textPin(I.source),I.sourcePin));
 add("unchanged driver",eq(H.textPin(I.driver),I.oldAPI.subject.driver));
 add("25 complete declarations",I.declarations.length===25);
 add("15 complete public types",I.types.length===15);
 add("exact five measured bodies",eq(I.inverse.changed_proof_bodies,["stock_lengths_length","rank_equal_step","push_stock_differences","block_prefix_differences","greatest_actual_stock_step"]));
 let forward=I.oldSource;
 for(const r of I.inverse.regions){add(r.declaration+" sequential original span",forward.slice(r.before_offset_utf16,r.before_offset_utf16+r.old_text.length)===r.old_text);forward=forward.slice(0,r.before_offset_utf16)+r.new_text+forward.slice(r.before_offset_utf16+r.old_text.length);}
 add("whole forward exact",forward===I.source);
 let back=I.source;
 for(const r of I.inverse.regions.slice().reverse()){add(r.declaration+" sequential revised span",back.slice(r.before_offset_utf16,r.before_offset_utf16+r.new_text.length)===r.new_text);back=back.slice(0,r.before_offset_utf16)+r.old_text+back.slice(r.before_offset_utf16+r.new_text.length);}
 add("whole reverse exact",back===I.oldSource);
 let changed=0;
 for(const d of I.declarations){
  const old=I.oldAPI.own_declarations.find(x=>x.name===d.name);
  add(d.name+" unchanged full header",d.full_header===old.full_header);
  add(d.name+" unchanged full type",d.full_type===old.full_type);
  add(d.name+" exact header identity",eq(d.header_identity,old.header_identity)&&eq(H.textPin(d.full_header),d.header_identity));
  add(d.name+" current complete span",I.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  add(d.name+" current defining identity",eq(H.textPin(d.full_declaration),d.declaration_identity));
  add(d.name+" current source pin",eq(d.source,I.sourcePin));
  const differs=d.full_declaration!==old.full_declaration;if(differs)changed++;
  add(d.name+" changed-body allowlist",differs===I.inverse.changed_proof_bodies.includes(d.name));
  if(d.kind!=="theorem")add(d.name+" unchanged definition",!differs);
 }
 add("exactly five changed definitions/proofs",changed===5);
 for(const t of I.types){
  const old=I.oldAPI.public_types.find(x=>x.name===t.name),d=I.declarations[t.api_declaration_locator[1]];
  add(t.name+" all complete type bytes unchanged",t.full_type===old.full_type&&t.full_header===old.full_header&&t.full_imported_example===old.full_imported_example);
  add(t.name+" current source/unchanged driver",eq(t.source,I.sourcePin)&&eq(t.driver,I.oldAPI.subject.driver));
  add(t.name+" source declaration span",t.source_start_utf16===d.source_start_utf16&&t.source_end_utf16===d.source_end_utf16);
  add(t.name+" source header span",I.source.slice(t.source_header_start_utf16,t.source_header_end_utf16)===t.full_header);
  add(t.name+" exact driver span",I.driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);
  add(t.name+" original example identity",eq(H.textPin(t.full_imported_example),t.example_identity));
 }
 const auditLines=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 add("all11 source audit labels literal",auditLines(I.source).length===11&&eq(auditLines(I.source),auditLines(I.oldSource)));
 add("ordered public audit metadata unchanged",eq(I.audits,I.oldAPI.ordered_audits));
 add("no proof bypass",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(I.source));
 const rc=I.receipt;
 add("exact measured rejected source",rc.status==="REJECTED"&&rc.exit_code===1&&!rc.adoptable_object&&eq(rc.source,I.oldAPI.subject.source));
 add("exact measured stdout",H.textPin(I.stdout).sha256===rc.stdout.sha256&&H.textPin(I.stdout).bytes===rc.stdout.bytes);
 add("original invocation once",rc.original_invocations===1&&rc.dependency_cache_compiler_invocations===0);
 const rejected=I.adoption.rejected_sources.find(r=>r.module===I.oldAPI.subject.module);
 add("Root rejected whole source",!!rejected&&rejected.status==="REJECTED"&&eq(rejected.source,I.oldAPI.subject.source));
 add("Root saved actual partition",I.adoption.source_and_type_admissions.length===2&&I.adoption.rejected_sources.length===2&&I.adoption.uninvoked.length===10&&I.adoption.findings.length===0&&I.adoption.comparisons===1448);
 const by=new Map(I.closure.modules.map(r=>[r.module,r]));
 add("45 whole current modules",by.size===45);
 add("44 actual suppliers and one fresh source",I.closure.modules.filter(r=>r.object).length===44&&!by.get(I.oldAPI.subject.module).object);
 add("fresh own closure source",eq(by.get(I.oldAPI.subject.module).source,I.sourcePin));
 for(const r of I.adoption.source_and_type_admissions){
  const p=by.get(r.module);
  add(r.module+" original source and object",!!p&&eq(p.source,r.source)&&eq(p.object,r.object));
  add(r.module+" full source+type pass",r.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"&&p.status==="ACTUAL_GUARD30_SOURCE_AND_EXACT_IMPORTED_TYPES_PASS");
 }
 for(const old of I.oldAPI.complete_source_closure.modules.filter(r=>r.object)){
  const p=by.get(old.module);add(old.module+" original object scope literal",eq(p,old));
 }
 add("77 inherited/current defining contracts",I.contracts.contracts.length===77);
 for(const c of I.contracts.contracts){
  add(c.qualified_name+" current owner source",eq(by.get(c.module).source,c.source));
  add(c.qualified_name+" exact defining bytes",eq(H.textPin(c.full_declaration),c.declaration_identity));
  add(c.qualified_name+" exact header bytes",eq(H.textPin(c.full_header),c.header_identity));
  if(c.module==="P196.CarrySwitchOriginalProfileSuccessor")add(c.qualified_name+" native PASS parent extent",I.rankSource.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
 }
 for(const c of I.standard.contracts){
  add(c.qualified_name+" exact official419 span",I.standardSource.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
  add(c.qualified_name+" official source hash",eq(H.textPin(I.standardSource),c.source));
  add(c.qualified_name+" explicit use",I.source.includes(c.qualified_name));
 }
 return{schema:"P196_STOCK_LINEAGE_MEASURED_REPAIR_CHECKS_V1",status:cs.every(c=>c.pass)?"PASS":"FINDINGS",comparisons:cs.length,findings:cs.filter(c=>!c.pass),checks:cs,execution:{static_javascript_only:true,lean:0,provider:0,type:0,original_endpoint:0,refs:0}};
}
