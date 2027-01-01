function checkOuterLossRepair(d, textPin) {
 const checks=[];const ok=(name,x)=>checks.push({name,ok:!!x});const eq=(name,a,b)=>ok(name,JSON.stringify(a)===JSON.stringify(b));const pin=(a,b)=>a&&b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 ok("fresh whole source identity",pin(textPin(d.source.raw),d.source.pin));
 ok("unchanged whole driver identity",pin(textPin(d.driver.raw),d.oldAPI.subject.driver));
 eq("exact source receipt rejection",d.receipt.status,"REJECTED");
 eq("receipt exact consumed source",d.receipt.source.git_blob,d.oldAPI.subject.source.git_blob);
 ok("two measured helper positions",d.stdout.raw.includes(":37:12: error:")&&d.stdout.raw.includes(":42:12: error:"));
 eq("only two measured errors",(d.stdout.raw.match(/error:/g)||[]).length,2);
 const names=["potential_two","potential_one"];
 eq("thirteen complete declarations",d.declarations.declarations.length,13);
 for(let i=0;i<d.declarations.declarations.length;i++){
   const a=d.oldAPI.own_declarations[i],b=d.declarations.declarations[i];
   eq(b.name+" name retained",a.name,b.name);eq(b.name+" complete header retained",a.full_header,b.full_header);
   eq(b.name+" source extent exact",d.source.raw.slice(b.source_start_utf16,b.source_end_utf16),b.full_declaration);
   ok(b.name+" source owner exact",pin(b.source,d.source.pin));
   ok(b.name+" declaration hash",pin(textPin(b.full_declaration),b.declaration_identity));
   if(!names.includes(b.name))eq(b.name+" whole body literal",a.full_declaration,b.full_declaration);
 }
 const two=d.declarations.declarations.find(x=>x.name==="potential_two").full_declaration;
 const one=d.declarations.declarations.find(x=>x.name==="potential_one").full_declaration;
 ok("two has only three literal cases",two.includes("a = 3 ∨ a = 4 ∨ a = 5")&&two.includes("rcases h with rfl | rfl | rfl <;> rfl"));
 ok("one has only five literal cases",one.includes("a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10")&&one.includes("rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl"));
 eq("eight full types",d.types.types.length,8);
 for(let i=0;i<d.types.types.length;i++){const a=d.oldAPI.public_types[i],b=d.types.types[i];
  eq(b.name+" full imported type unchanged",a.complete_imported_type,b.complete_imported_type);
  eq(b.name+" full example unchanged",a.full_imported_example,b.full_imported_example);
  eq(b.name+" example source slice",d.driver.raw.slice(b.driver_example_start_utf16,b.driver_example_end_utf16),b.full_imported_example);
  eq(b.name+" own declaration extent",d.source.raw.slice(b.source_declaration_start_utf16,b.source_declaration_end_utf16),b.full_declaration);
  ok(b.name+" current type owner",pin(b.source,d.source.pin));
 }
 eq("source audit order literal",d.source.raw.match(/^#print axioms .*$/gm),d.oldAPI.source_axiom_commands);
 eq("driver audit order literal",d.driver.raw.match(/^#print axioms .*$/gm),d.oldAPI.source_axiom_commands);
 let forward=d.inverse.full_before_utf8;
 for(const r of d.inverse.regions){eq(r.name+" forward old region",forward.slice(r.current_start_utf16,r.current_start_utf16+r.before_utf8.length),r.before_utf8);forward=forward.slice(0,r.current_start_utf16)+r.after_utf8+forward.slice(r.current_start_utf16+r.before_utf8.length);}
 eq("whole source forward",forward,d.source.raw);
 let inverse=d.source.raw;
 for(const r of [...d.inverse.regions].reverse()){eq(r.name+" inverse fresh region",inverse.slice(r.current_start_utf16,r.current_start_utf16+r.after_utf8.length),r.after_utf8);inverse=inverse.slice(0,r.current_start_utf16)+r.before_utf8+inverse.slice(r.current_start_utf16+r.after_utf8.length);}
 eq("whole source inverse",inverse,d.inverse.full_before_utf8);
 eq("thirty current modules",d.closure.nodes.length,30);
 for(const n of d.closure.nodes){ok(n.module+" full source hash",pin(textPin(n.full_source_utf8),n.source));
  if(n.module==="P196.OriginalMotifOuterLoss"){ok("fresh own closure owner",pin(n.source,d.source.pin));eq("own object absent",n.object,null);continue;}
  const q=n.qualification;ok(n.module+" exact current pool locator",pin(q.document,d.providers_pin)&&q.path[0]==="providers"&&Number.isInteger(q.path[1])&&q.path[1]>=0);
  const r=d.providers.providers[q.path[1]];eq(n.module+" provider module",r.module,n.module);ok(n.module+" provider source",pin(r.source,n.source));ok(n.module+" provider object",pin(r.object,n.object));eq(n.module+" import scope",r.imports,n.imports);
 }
 eq("twenty-nine qualified parents",d.closure.counts.qualified_project_providers,29);
 eq("zero pending parent sources",d.closure.counts.pending_parent_sources,0);
 return {schema:"P196_OUTER_LOSS_NATIVE12_NARROW_STATIC_CHECKS_V1",comparisons:checks.length,passed:checks.filter(x=>x.ok).length,findings:checks.filter(x=>!x.ok),checks,scope:"Exact two-body repair/type/owner joins only; prior full proof/supplier review retained. No compiler/native execution."};
}
