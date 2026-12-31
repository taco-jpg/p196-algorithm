function checkFamilyRepair(I,H){
 const C=[];const ck=(label,p)=>C.push({label,pass:!!p});
 ck("old exact source",H.equal(H.textPin(I.old),I.inverse.old_source));
 ck("fresh exact source",H.equal(H.textPin(I.now),I.inverse.new_source));
 ck("exact measured stdout",H.equal(H.textPin(I.stdout),I.stdout_pin));
 ck("original source receipt binding",H.equal(I.receipt.source,I.inverse.old_source));
 ck("original rejection consumed invocation",I.receipt.status==="REJECTED"&&I.receipt.exit_code===1&&I.receipt.original_invocations===1&&!I.receipt.adoptable_object);
 ck("original stdout binding",I.receipt.stdout.bytes===I.stdout_pin.bytes&&I.receipt.stdout.sha256===I.stdout_pin.sha256);
 for(const line of [109,110,131])ck("measured emission failure line "+line,I.stdout.includes("lean:"+line+":")&&I.stdout.includes("error: omega could not prove the goal"));
 ck("original sorryAx qualified as rejection",I.stdout.includes("sorryAx"));
 ck("three repair operations",I.inverse.operations.length===3);
 let f=I.old;for(const o of I.inverse.operations){ck("forward exact "+o.label,f.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);f=f.slice(0,o.offset_utf16)+o.after+f.slice(o.offset_utf16+o.before.length);}
 ck("whole forward",f===I.now);let r=I.now;
 for(const o of I.inverse.operations.slice().reverse()){ck("reverse exact "+o.label,r.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after);r=r.slice(0,o.offset_utf16)+o.before+r.slice(o.offset_utf16+o.after.length);}
 ck("whole inverse",r===I.old);
 ck("eighteen headers",I.old_decls.length===18&&I.new_decls.length===18);
 ck("ten public types",I.new_decls.filter(d=>d.modifier==="public").length===10);
 const changed=[];
 for(let i=0;i<I.old_decls.length;i++){
  const a=I.old_decls[i],b=I.new_decls[i];
  ck("same header "+a.name,a.full_header===b.full_header);
  ck("fresh declaration exact "+b.name,I.now.slice(b.source_start_utf16,b.source_end_utf16)===b.full_declaration);
  ck("fresh declaration hash "+b.name,H.equal(H.textPin(b.full_declaration),b.declaration_identity));
  if(a.full_declaration!==b.full_declaration)changed.push(a.name);
  else ck("unchanged other body "+a.name,a.full_declaration===b.full_declaration);
 }
 ck("only two private proof bodies",H.equal(changed,["steady_tail","first_tail"]));
 const audit=s=>[...s.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]);
 ck("eight audits exact",audit(I.now).length===8&&H.equal(audit(I.old),audit(I.now)));
 ck("imports exact",H.equal([...I.old.matchAll(/^import .+$/gm)].map(x=>x[0]),[...I.now.matchAll(/^import .+$/gm)].map(x=>x[0])));
 ck("options exact",H.equal([...I.old.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...I.now.matchAll(/^set_option .+$/gm)].map(x=>x[0])));
 ck("no new admission",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(I.now.replace(/^#print axioms.*$/gm,"")));
 ck("explicit zero first emission",I.now.includes("(show emit (steady a) (9 - a) 0 = 9 from e0.2.trans hs)"));
 ck("two exact tail equalities",(I.now.match(/eh\.2\.trans \(Nat\.add_comm h \(9 - a\)\)/g)||[]).length===2);
 ck("unchanged existing driver",H.equal(H.textPin(I.driver.source_text),I.driver.source));
 ck("ten complete existing type examples",(I.driver.source_text.match(/^example\b/gm)||[]).length===10);
 ck("exact driver audit order",H.equal([...I.driver.source_text.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),I.audit_records.map(x=>x.expected_output)));
 for(const p of I.providers){const old=I.old_providers.find(x=>x.module===p.module);ck("same provider source "+p.module,H.equal(p.source,old.source));ck("same actual provider object "+p.module,H.equal(p.object,old.object));}
 return{schema:"P196_GUARD8_FAMILY_MEASURED_REPAIR_CHECKS_V1",comparisons:C.length,checks:C,findings:C.filter(x=>!x.pass),source_execution:false};
}
