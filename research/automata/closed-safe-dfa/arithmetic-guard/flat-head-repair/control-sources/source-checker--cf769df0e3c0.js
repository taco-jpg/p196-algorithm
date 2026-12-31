function checkHeadPacket(source,sourcePin,driver,driverPin,decls,audits,closure,contracts,adoption,cache,H){
const checks=[],C=(n,p)=>checks.push({name:n,pass:!!p}),eq=H.equal,pin=H.textPin,id=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
const module="P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary";
C("source_identity",eq(pin(source),sourcePin));C("driver_identity",eq(pin(driver),driverPin));
C("seven_public_declarations",decls.length===7&&decls.every(d=>d.visibility==="public"));
const examples=[...driver.matchAll(/example\s*:\s*([\s\S]*?)\s*:=\s*\n\s*(P196\.[A-Za-z0-9_.]+)\s*(?=\n)/g)].map(m=>({type:m[1].trim(),target:m[2]}));
C("seven_full_type_examples",examples.length===7);
decls.forEach((d,i)=>{
 C(d.name+".literal_header",source.startsWith(d.full_header,d.source_start_utf16));
 C(d.name+".literal_body",source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 C(d.name+".header_hash",eq(pin(d.full_header),d.header_identity));
 C(d.name+".body_hash",eq(pin(d.full_declaration),d.declaration_identity));
 C(d.name+".type_driver",examples[i]?.type===d.full_type&&examples[i]?.target===d.qualified_name);
});
const labs=r=>[...r.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
C("source_audit_order",eq(labs(source).map(n=>module+"."+n),audits)&&audits.length===7);
C("driver_audit_order",eq(labs(driver),audits));C("child_driver_scope",driver.includes("namespace "+module+".ImportedPublicTypes\n")&&driver.includes("noncomputable section"));
C("no_unchecked_or_evaluated_source",!/\b(sorry|admit|native_decide|unsafe)\b|#eval/.test(source));
const ms=new Map(closure.modules.map(m=>[m.module,m])),es=[];
C("ten_whole_modules",ms.size===10);
let providers=0;
for(const m of closure.modules){
 C(m.module+".whole_source_pin",eq(pin(m.source_text),id(m.source)));
 const imports=[...m.source_text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);C(m.module+".exact_imports",eq(imports,m.imports));
 for(const to of imports){const kind=to.startsWith("P196.")?"project":"sdk";es.push({from:m.module,to,kind});C(m.module+".import."+to,kind==="sdk"||ms.has(to));}
 if(m.module!==module){providers++;const row=adoption.accepted.find(r=>r.module===m.module)||cache.restored_rows.find(r=>r.module===m.module);
 C(m.module+".actual_source",!!row&&eq(id(row.source),id(m.source)));C(m.module+".actual_object",!!row&&eq(row.object,m.object));}
}
C("nine_actual_providers",providers===9);C("exact_graph",eq(es,closure.edges));C("ten_project_edges",es.filter(e=>e.kind==="project").length===10);C("one_sdk_edge",es.filter(e=>e.kind==="sdk").length===1);
const active=new Set(),done=new Set();function visit(n){if(active.has(n))return false;if(done.has(n))return true;active.add(n);for(const e of es.filter(e=>e.from===n&&e.kind==="project"))if(!visit(e.to))return false;active.delete(n);done.add(n);return true;}
C("acyclic_graph",visit(module));C("whole_cone_reachable",done.size===10);
C("23_direct_contracts",contracts.length===23);
for(const d of contracts){const m=ms.get(d.module);
 C(d.qualified_name+".source",!!m&&eq(id(m.source),id(d.source)));
 C(d.qualified_name+".header",!!m&&m.source_text.startsWith(d.full_header,d.source_start_utf16));
 C(d.qualified_name+".body",!!m&&m.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 C(d.qualified_name+".header_pin",eq(pin(d.full_header),d.header_identity));
 C(d.qualified_name+".body_pin",eq(pin(d.full_declaration),d.declaration_identity));
 C(d.qualified_name+".full_type",d.full_type.length>0);
 C(d.qualified_name+".actual_object",!!m&&eq(m.object,d.provider_object));
}
C("original_positive_first_cell",source.includes("have hpos : 0 < q := ht.2.1 rfl"));
C("accepted_actual_contracts_reused",source.includes("actual_transition L q ha 0 hi")&&source.includes("actual_initial L q ha")&&source.includes("actual_emit L q ha 0 hi"));
C("width_internal_to_ready_wrapper",decls.find(d=>d.name==="ready_flat_pair_head_lower").full_header.includes("(hpairs : (stepWord w).pairs ≠ [])")&&!decls.find(d=>d.name==="ready_flat_pair_head_lower").full_header.includes("(hL"));
C("same_first_image_retained",decls.find(d=>d.name==="same_pair_head_one_growing").full_header.includes("(himage : stepWord z = stepWord w)"));
C("two_literal_even_caps",decls.find(d=>d.name==="even_caps_force_growing").full_header.includes("collarWord 1 7 12 (2 * k)")&&decls.find(d=>d.name==="even_caps_force_growing").full_header.includes("collarWord 1 8 14 (2 * k)"));
return {schema:"p196-original-flat-head-static-checks-v1",scope:"Static source/type/contract/identity/import comparisons only; no source/provider/certificate execution.",comparison_count:checks.length,findings:checks.filter(x=>!x.pass),checks};}

function checkHeadMeasured(I,H){
 const base=checkHeadPacket(I.after,I.afterPin,I.driver,I.driverPin,I.newDecls,I.audits,I.closure,I.contracts,{accepted:[]},I.cache,H);
 const checks=base.checks.slice(),C=(name,p)=>checks.push({name,pass:!!p}),eq=H.equal,pin=H.textPin;
 C("measured.original_source_pin",eq(pin(I.before),I.beforePin));
 C("measured.original_stdout_pin",eq(pin(I.stdout),I.stdoutPin));
 C("measured.current_source_is_distinct",I.afterPin.git_blob!==I.beforePin.git_blob);
 C("measured.three_regions",I.inverse.substitutions.length===3);
 let f=I.before,b=I.after;
 for(const s of [...I.inverse.substitutions].sort((x,y)=>y.old_start_utf16-x.old_start_utf16)){
  C("measured.before_region."+s.old_start_utf16,I.before.slice(s.old_start_utf16,s.old_end_utf16)===s.before);
  f=f.slice(0,s.old_start_utf16)+s.after+f.slice(s.old_end_utf16);
 }
 for(const s of [...I.inverse.substitutions].sort((x,y)=>y.new_start_utf16-x.new_start_utf16)){
  C("measured.after_region."+s.new_start_utf16,I.after.slice(s.new_start_utf16,s.new_end_utf16)===s.after);
  b=b.slice(0,s.new_start_utf16)+s.before+b.slice(s.new_end_utf16);
 }
 C("measured.whole_forward",f===I.after);C("measured.whole_reverse",b===I.before);
 C("measured.inverse_whole_before",I.inverse.before.text===I.before&&eq(pin(I.before),{git_blob:I.inverse.before.git_blob,bytes:I.inverse.before.bytes,sha256:I.inverse.before.sha256}));
 C("measured.inverse_whole_after",I.inverse.after.text===I.after&&eq(pin(I.after),{git_blob:I.inverse.after.git_blob,bytes:I.inverse.after.bytes,sha256:I.inverse.after.sha256}));
 C("measured.inverse_original_stdout",I.inverse.original_stdout.text===I.stdout);
 C("measured.original_decl_count",I.oldDecls.length===7);
 for(let i=0;i<I.newDecls.length;i++){
  const a=I.oldDecls[i],b=I.newDecls[i];
  C("preserved."+b.name+".name",a.qualified_name===b.qualified_name);
  C("preserved."+b.name+".header",a.full_header===b.full_header);
  C("preserved."+b.name+".type",a.full_type===b.full_type);
  if(b.name!=="ready_flat_pair_head_lower")C("preserved."+b.name+".whole_declaration",a.full_declaration===b.full_declaration);
 }
 C("preserved.driver",I.driver===I.priorApi.imported_type_driver.source_text&&eq(I.driverPin,I.priorApi.imported_type_driver.source));
 C("preserved.options_imports",(I.before.split("\ntheorem ")[0])===(I.after.split("\ntheorem ")[0]));
 const labs=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 C("preserved.ordered_audits",eq(labs(I.before),labs(I.after)));
 C("measured.only_target_body_changed",I.oldDecls.filter((d,i)=>d.full_declaration!==I.newDecls[i].full_declaration).map(d=>d.name).join(",")==="ready_flat_pair_head_lower");
 C("measured.original_three_error_headers",(I.stdout.match(/: error: unsolved goals/g)||[]).length===3);
 C("measured.original_if_true_residual",I.stdout.includes("(if True then width w else width w + 1) / 2 = width w / 2")&&I.stdout.includes("(if True then width w else width w + 1) = width w"));
 C("measured.original_getD_some_residual",I.stdout.includes("(some (nextColumns (columns w) (width w) 0)).getD 0 = nextColumns (columns w) (width w) 0"));
 C("measured.no_acceptance_from_rejected_audits",I.stdout.includes("sorryAx")&&I.closure.current_status_qualification.actual_guard16.status==="SOURCE_REJECTED_EXIT1");
 C("measured.two_if_true_additions",(I.after.match(/\bif_true\b/g)||[]).length-(I.before.match(/\bif_true\b/g)||[]).length===2);
 C("measured.one_getD_some_addition",(I.after.match(/Option\.getD_some/g)||[]).length-(I.before.match(/Option\.getD_some/g)||[]).length===1);
 const directPrior=I.priorApi.direct_defining_contracts;
 C("preserved.direct_contract_count",I.contracts.length===directPrior.length);
 for(let i=0;i<I.contracts.length;i++){
  const a=directPrior[i],b=I.contracts[i];
  C("preserved.direct."+b.qualified_name,["module","full_header","full_type","full_declaration","source_start_utf16","source_end_utf16"].every(k=>eq(a[k],b[k])));
 }
 C("current.uncompiled",I.closure.current_status_qualification.successor.status==="UNCOMPILED_NOT_ADMITTED");

 C("current.receipt_pin",eq(pin(I.receiptRaw),I.nativePins.receipt));
 C("current.qualified_receipt_pin",eq(pin(I.qualifiedReceiptRaw),I.nativePins.qualified_receipt));
 C("current.receipt_source",eq(I.receipt.source,I.beforePin));
 C("current.receipt_failure",I.receipt.status==="REJECTED"&&I.receipt.exit_code===1&&I.receipt.adoptable_object===false);
 C("current.receipt_stdout",I.receipt.stdout.bytes===I.stdoutPin.bytes&&I.receipt.stdout.sha256===I.stdoutPin.sha256);
 C("current.qualified_original",eq(I.qualifiedReceipt.original,I.receipt));
 C("current.qualified_failure",I.qualifiedReceipt.status==="REJECTED"&&I.qualifiedReceipt.usable_fresh_object===false&&I.qualifiedReceipt.index===6);
 C("current.adoption_failure_row",I.adoption.failed.some(r=>r.module===I.receipt.module&&eq(r.source,I.beforePin)&&eq(r.receipt,I.nativePins.receipt)&&eq(r.stdout,I.stdoutPin)));
 C("current.original_run",I.batch.run_id===53001143093&&I.batch.results.some(r=>r.index===6&&r.status==="REJECTED"&&eq(r.source,I.beforePin)));
 C("current.no_accepted_original",!I.adoption.accepted.some(r=>r.module===I.receipt.module));

 return {schema:"p196-original-flat-head-guard16-measured-static-checks-v1",scope:"Static measured-edit, whole inverse, exact headers/types/audits, full source import closure and literal actual-provider identity checks only.",comparison_count:checks.length,findings:checks.filter(x=>!x.pass),checks};
}
