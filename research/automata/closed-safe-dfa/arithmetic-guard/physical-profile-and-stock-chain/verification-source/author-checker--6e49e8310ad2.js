function checkGuard26Observer(i,H){
 const checks=[],ok=(name,p)=>checks.push({name,pass:!!p}),eq=(n,a,b)=>ok(n,H.equal(a,b)),J=k=>JSON.parse(i[k].raw);
 const P=J("plan"),oldP=J("parent_plan"),m=J("manifest"),s=i.source.raw,old=i.parent_source.raw,v=J("inverse");
 for(const [name,r]of Object.entries(i))if(r?.raw&&r.pin)eq("Exact text "+name,H.textPin(r.raw),r.pin);
 let t=v.previous.text;for(const r of v.operations){ok("Forward region "+r.offset_utf16,t.slice(r.offset_utf16,r.offset_utf16+r.before.length)===r.before);t=t.slice(0,r.offset_utf16)+r.after+t.slice(r.offset_utf16+r.before.length);}
 eq("Whole observer forward",t,s);for(const r of v.operations.slice().reverse()){ok("Reverse region "+r.offset_utf16,t.slice(r.offset_utf16,r.offset_utf16+r.after.length)===r.after);t=t.slice(0,r.offset_utf16)+r.before+t.slice(r.offset_utf16+r.after.length);}
 eq("Whole observer reverse",t,old);
 const span=(text,a,b)=>text.slice(text.indexOf(a),text.indexOf(b));
 eq("Hash and strict UTF8 library literal",old.slice(0,old.indexOf("async function observe")),s.slice(0,s.indexOf("async function observe")));
 eq("Byte JSON audit readers literal",span(old," const limit="," const expectedCatalogue="),span(s," const limit="," const expectedCatalogue="));
 eq("Original38 omission witnesses literal",span(old," const expectedCatalogue="," const act="),span(s," const expectedCatalogue="," const act="));
 const gate=text=>span(text," for(const t of P.targets){"," if(!complete){");
 eq("Whole source/type/blocked gate literal",gate(s),gate(old).replaceAll("p196-original-guard25-","p196-original-guard26-").replaceAll("ORIGINAL_GUARD25_SOURCE_BUILD","ORIGINAL_GUARD26_SOURCE_BUILD"));
 eq("Incomplete outcome branch literal",span(s," if(!complete){",' ok("Batch exact origin'),span(old," if(!complete){",' ok("Batch exact origin'));
 eq("Parent38 provider expectations literal",P.providers,oldP.providers);eq("Prior catalogue literal",P.prior_carrier_catalog,oldP.prior_carrier_catalog);eq("Old restoration result literal",P.restoration_output.path,oldP.restoration_output.path);eq("Old restoration schema literal",P.restoration_output.schema,oldP.restoration_output.schema);
 eq("Exact current counts",P.counts,m.counts);eq("Exact current manifest",P.manifest,i.manifest.pin);eq("Exact current selection",P.selection,m.selection);
 const canonical=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";
 const dig=x=>{const p=H.textPin(canonical(x));return{sha256:p.sha256,bytes:p.bytes};};
 for(let j=0;j<m.build_order.length;j++){
  const a=m.build_order[j],b=P.targets[j];
  for(const k of ["index","module","source","relative_source","role","imports","evidence_kind"])eq("Target"+j+" "+k,b[k],a[k]);
  eq("Target"+j+" full dictionary digest",b.whole_target_digest,dig(a));eq("Target"+j+" exact driver",b.driver,a.public_type_audit);eq("Target"+j+" complete audits",b.ordered_audits,a.audits);eq("Target"+j+" source peer",b.closed_source_peer,a.independent_peer);
 }
 eq("Six source count",P.targets.length,6);eq("Full78 type count",P.targets.reduce((n,t)=>n+t.driver.public_type_count,0),78);eq("Ordered31 source audits",P.targets.reduce((n,t)=>n+t.ordered_audits.length,0),31);
 const ap=P.adopted_guard25,d=J("addition_descriptor");
 eq("Added complete provider",ap.provider,d.provider);eq("Added complete descriptor",ap.descriptor,i.addition_descriptor.pin);
 eq("Added exact retention",ap.retained,m.adopted_guard25_retention);eq("Added source0 expected result descriptor",ap.expected_result.descriptor,ap.descriptor);
 eq("Added source0 original qualification",ap.expected_restore_record.original_qualification_digest,d.provider.qualification.whole_row_digest);
 eq("Added record to result",ap.expected_result.copies,[ap.expected_restore_record]);
 eq("Added original type scope10",ap.expected_restore_record.original_public_types,10);eq("No new type credit",ap.expected_restore_record.new_full_public_type_credit,0);
 for(const [name,r]of Object.entries(ap.evidence)){eq("Exact original evidence "+name,r.pin,d.provider.evidence[name]);ok("Historical receipt outside current marker suffix "+name,r.path.endsWith(".original"));}
 for(const [name,r]of Object.entries(ap.authorities))eq("Exact original authority "+name,r.pin,d.authorities[name]);
 eq("Old omission count38",P.omission_contract.allowed_payloads,38);eq("Current copied prior39",P.prior_scope.copied_contract,39);eq("Current native14",P.prior_scope.native_contract,14);eq("Current external25",P.prior_scope.external_original_named_audits_contract,25);
 eq("Latest25 snapshot",P.guard25_consumption_snapshot,m.guard25_consumption_snapshot);
 for(const name of ["controller","authority","workflow"])eq("Frozen "+name,P.frozen[name],i["frozen_"+name].pin);
 eq("Schema observer",J("schema").observer.git_blob,i.source.pin.git_blob);eq("Schema expected plan",J("schema").expected_plan.git_blob,i.plan.pin.git_blob);
 eq("Eight focused cases",J("synthetic").cases,8);eq("Eight focused PASS",J("synthetic").passed,8);ok("No actual synthetic evidence",J("synthetic").results.every(x=>x.actual_evidence_used===false&&x.fixture_only_plan_rebind===true));
 const failures=checks.filter(x=>!x.pass);return{schema:"P196_GUARD26_PURE_OBSERVER_AUTHOR_STATIC_CHECKS_V1",comparisons:checks.length,findings:failures.length,checks,failures,execution:{actual_evidence:0,native_source_type_or_provider:0,helper_or_controller:0,endpoint:0,ref:0}};
}
