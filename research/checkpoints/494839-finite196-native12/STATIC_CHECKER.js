function checkNative12IdentitySuccessor(x,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,v)=>checks.push({name,pass:!!v});
 const old=JSON.parse(x.prior_manifest.raw),m=JSON.parse(x.manifest.raw);
 for(const [k,v]of Object.entries(x).filter(([k,v])=>v?.raw!==undefined))eq("whole "+k,H.textPin(v.raw),v.pin);
 let expected=JSON.parse(JSON.stringify(old));expected.schema="P196_FINITE196_NATIVE12_MANIFEST_V1";expected.checkpoint_root="research/checkpoints/494839-finite196-native12";expected.workflow_path=".github/workflows/research-494839-finite196-native12-once.yml";expected.activation_path=expected.checkpoint_root+"/ACTIVATE.json";
 eq("exact four-field manifest successor",m,expected);
 eq("counts remain fixed",m.counts,{copied_providers:127,copied_object_bytes:70841304,new_sources:3,source_bytes:28022,drivers:3,driver_bytes:7159,public_types:13,ordered_audits:13});
 eq("current127/current1033 unmodified",[m.baseline,m.current_consumption],[old.baseline,old.current_consumption]);eq("all source/type/API/peer rows literal",m.build_order,old.build_order);
 const changes=[["controller",JSON.parse(x.controller_inverse.raw)],["workflow",JSON.parse(x.workflow_inverse.raw)],["publisher",JSON.parse(x.publisher_inverse.raw)]];
 for(const [k,d]of changes){let v=d.before.whole_utf8;const es=d.regions||d.edits;for(const e of es){const at=e.start_utf16??e.start;eq(k+" forward region "+at,v.slice(at,at+e.before.length),e.before);v=v.slice(0,at)+e.after+v.slice(at+e.before.length);}eq(k+" whole forward",v,d.after.whole_utf8);for(const e of [...es].reverse()){const at=e.start_utf16??e.start;eq(k+" reverse region "+at,v.slice(at,at+e.after.length),e.after);v=v.slice(0,at)+e.before+v.slice(at+e.after.length);}eq(k+" whole reverse",v,d.before.whole_utf8);}
 const mask=s=>s.replace(/^MANIFEST_PIN=.*$/m,"MANIFEST_PIN=EXACT_CURRENT_MANIFEST");
 eq("all executable bytes identity-only",mask(x.controller.raw).replaceAll("finite196-native12","finite196-native11").replaceAll("FINITE196_NATIVE12","FINITE196_NATIVE11"),mask(x.prior_controller.raw));
 eq("workflow namespace/controller-pin only",x.prior_workflow.raw.replaceAll("native11","native12").replace(JSON.stringify(x.prior_controller.pin),JSON.stringify(x.controller.pin)),x.workflow.raw);
 eq("publisher namespace-only",x.prior_publisher.raw.replaceAll("Native11","Native12").replaceAll("NATIVE11","NATIVE12").replaceAll("native11","native12"),x.publisher.raw);
 const defs=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(a.map((v,i)=>[v[1],s.slice(v.index,i+1<a.length?a[i+1].index:s.indexOf('\nif __name__ == "__main__":',v.index))]));},a=defs(x.prior_controller.raw),b=defs(x.controller.raw),changed=Object.keys(a).filter(k=>a[k]!==b[k]);
 eq("only five current namespace functions differ",changed,["write_api","activation_guard","validate_inputs","main","preserve_current_evidence"]);for(const k of Object.keys(a).filter(k=>!changed.includes(k)))eq("literal inherited function "+k,a[k],b[k]);
 for(const k of ["controller","manifest","workflow","peer"])ok("flat Root release consumer "+k,b.activation_guard.includes('release["'+k+'"]'));
 ok("Root release status unchanged",b.activation_guard.includes('"ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"'));
 ok("current distinct peer label",b.activation_guard.includes('"CLOSED_COMPACT_FINITE196_NATIVE12_CONTROL"'));
 ok("no admitted held source",!m.build_order.some(t=>t.module==="P196.OriginalMotifBaseSafety"));
 ok("publisher JS syntax only",!!Function(x.publisher.raw));
 return{schema:"P196_FINITE196_NATIVE12_IDENTITY_SUCCESSOR_STATIC_CHECKS_V1",status:checks.every(c=>c.pass)?"EXACT_IDENTITY_ONLY_SUCCESSOR_PENDING_ROOT_PEER":"FINDINGS",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,literal_function_count:Object.keys(a).length-changed.length,total_functions:Object.keys(a).length,source_or_type_calls:0,native_calls:0,observer_calls:0,original_endpoint_requests:0,ref_mutations:0};
}