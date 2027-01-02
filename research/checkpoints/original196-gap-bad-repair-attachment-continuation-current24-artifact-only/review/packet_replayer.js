function replayGapBadCurrent24Packet(current, original, safeTexts, H, B) {
 const text = k => current[k].text;
 const json = k => JSON.parse(text(k));
 const require = (v,n) => {if(!v)throw Error(n);};
 for(const [name,r] of Object.entries(current)) require(JSON.stringify(H(r.text))===JSON.stringify(r.identity),"current full text "+name);
 const m=json("manifest"), cat=json("catalog"), providers=json("providers"), policy=json("policy");
 const render=Function(text("renderer")+";return renderGapBadKeyedCurrent24Authority;")();
 const fixture=Function(text("fixture_factory")+";return gapBadFixture;")()(m,text("catalog"),text("providers"),H,render);
 const core=Function(text("core_checker")+";return checkGapBadCurrent24;")()({
 controller:text("controller"),baseline:original.original_controller.text,catalog:cat,providers,
 manifest:m,policy,rendered:fixture.rendered,catalog_text:text("catalog"),providers_text:text("providers"),
 old_providers:JSON.parse(original.original_provider_catalog.text),safe_pins:json("input_map").safe_evidence,
 safe_validator:text("safe_validator"),zero_helper:text("held_helper"),workflow:text("workflow"),
 original_manifest:JSON.parse(original.original_manifest.text),budget:json("budget")},H);
 require(JSON.stringify(core,null,2)+"\n"===text("core_checks"),"155 assembled comparisons exactly reproduce");
 const safe=Function(text("safe_checker")+";return checkSafeAncestry;")()({
 texts:safeTexts,provider:json("safe_provider"),pins:json("input_map").safe_evidence,providers,
 part02_copy_validated:true,runtime:m.runtime,checker:m.checker,allowed_axioms:m.allowed_axioms},H,B);
 require(JSON.stringify(safe,null,2)+"\n"===text("safe_checks"),"54 Safe original/transport/physical comparisons exactly reproduce");
 const neg=Function(text("safe_negative_factory")+";return safeNegativeFixtures;")()({
 texts:safeTexts,provider:json("safe_provider"),pins:json("input_map").safe_evidence,providers,
 part02_copy_validated:true,runtime:m.runtime,checker:m.checker,allowed_axioms:m.allowed_axioms},H,B,text("safe_checker"));
 require(JSON.stringify(neg,null,2)+"\n"===text("safe_negatives"),"40 Safe semantic mutants exactly reproduce");
 const values=Object.fromEntries(Object.entries(original).filter(([n])=>!["original_controller","original_raw_admission"].includes(n)).map(([n,r])=>[n,JSON.parse(r.text)]));
 const held=Function("return ("+text("held_checker")+");")()({p:policy,c:cat,pr:providers,v:values,bank:{texts:original},iface:json("interface_current")},{ident:H});
 require(JSON.stringify(held,null,2)+"\n"===text("held_checks"),"208 original held-record comparisons exactly reproduce");
 const delta=Function(text("delta_replayer")+";return replayGapBadCurrent24Delta;")()(json("delta"),original.original_controller.text,text("controller"),H);
 require(JSON.stringify(delta,null,2)+"\n"===text("delta_checks"),"29 exact forward and inverse spans reproduce");
 return {schema:"P196_GAP_BAD_KEYED_CURRENT24_FINAL_REPLAY_V1",status:"PASS",
 core:core.comparisons,safe:safe.comparisons||safe.checks.length,held:held.comparisons,
 safe_semantic_mutants:40,delta_spans:delta.spans,
 renderer_binding_fields:fixture.rendered.files.map(f=>Object.keys(f.binding).length),
 admission_fields:Object.keys(fixture.rendered.admission).length,
 python_execution:"UNEXECUTED",native_processes:0,source_claims:0,ref_mutations:0,
 qualification:"Pure JS immutable-record and exact-source-predicate checks; synthetic metadata fixture is not live Root authority."};
}
