function checkRootNative27Controls(d,I,inv,author,H) {
  const checks=[]; const must=(v,label)=>{checks.push({label,matched:!!v});if(!v)throw Error(label);};
  must(author.comparisons===1181&&author.findings.length===0&&author.checks.length===1181&&author.checks.every(x=>x.matched),"Complete independently executed author static result");
  for(const k of ["manifest","controller","workflow","publisher"])must(H.equal(I.subject[k],d[k].pin)&&H.equal(H.textPin(d[k].raw),d[k].pin),"Exact current control "+k);
  must(H.equal(I.counts,d.manifest.data.counts),"Whole interface frozen counts");
  must(H.equal(I.source_order,d.targets.map(t=>t.API.data.subject.module)),"Whole interface exact fixed source order");
  must(H.equal(I.baseline.providers,d.actual168.pin)&&H.equal(I.baseline.current_consumption,d.current1089.pin)&&H.equal(I.baseline.adoption,d.native26_adoption.pin)&&H.equal(I.baseline.ratification,d.native26_ratification.pin),"Exact adopted current authority, without pending-source promotion");
  must(I.baseline.physical_checkpoint==="f1590c3c9b19bb628645022387bde2ac4e0b9be0"&&H.equal(I.baseline.physical_readback,d.authority_checkpoint_readback.pin),"Exact fully read CP724 authority");
  must(I.static.comparisons===author.comparisons&&H.equal(I.static.findings,[]),"Exact interface static scope");
  for(const k of ["controller","workflow","publisher","manifest"])must(H.equal(I.whole_inverses[k],d[k+"_inverse"].pin),"Whole inverse interface "+k);
  must(inv.data.after_utf8===JSON.stringify(I,null,2)+"\n"&&H.equal(inv.data.after,H.textPin(inv.data.after_utf8))&&H.equal(inv.data.before,H.textPin(inv.data.before_utf8)),"Whole interface inverse endpoints");
  let f=inv.data.before_utf8,b=inv.data.after_utf8;
  for(const e of inv.data.ordered_edits){must(f.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before,"Interface forward region "+e.label);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}
  for(const e of [...inv.data.ordered_edits].reverse()){must(b.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after,"Interface inverse region "+e.label);b=b.slice(0,e.at_utf16)+e.before+b.slice(e.at_utf16+e.after.length);}
  must(f===inv.data.after_utf8&&b===inv.data.before_utf8,"Complete interface literal roundtrip");
  must(H.equal(I.root_peer_required.subject,I.subject)&&I.root_peer_required.status==="CLOSED_COMPACT_FINITE196_NATIVE27_CONTROL"&&I.root_peer_required.findings.length===0,"Exact Root peer consumer");
  must(I.root_release_required.status==="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"&&["controller","manifest","workflow"].every(k=>H.equal(I.root_release_required[k],d[k].pin)),"Exact flat Root release consumer");
  must(I.activation_contract.first_attempt===1&&I.activation_contract.first_run===1&&I.activation_contract.automatic_retry_allowed===false&&I.activation_contract.prior_provider_compiler_invocations_authorized===0,"One fresh first-attempt batch, no prior compilation");
  must(d.targets.map(t=>t.source.pin.bytes).reduce((a,b)=>a+b,0)===112312&&d.targets.map(t=>t.driver.pin.bytes).reduce((a,b)=>a+b,0)===10129,"Independent complete selected byte sums");
  must(d.targets.map(t=>t.API.data.public_types.length).reduce((a,b)=>a+b,0)===10,"Independent ten complete public types");
  must(d.targets[3].source.pin.git_blob==="9340619790e1cdbead5e2d1c18c1e87ffa98f11c"&&d.targets[4].source.pin.git_blob==="e9cda34197736ec48c1602dbd34ed7c94abd3dcb","Only measured Signs repair and exact reviewed Predecessor");
  must(d.actual168.data.providers.length===168&&d.current1089.data.count===1089,"No premature authority extension");
  return {schema:"P196_NATIVE27_ROOT_CONTROL_CHECKS_V1",status:"CLOSED_PREPARATION_ONLY",subject:I.subject,author_comparisons:author.comparisons,root_comparisons:checks.length,comparisons:author.comparisons+checks.length,checks:[...author.checks,...checks],findings:[],execution:{pure_metadata_only:true,native:0,publisher:0,actual_observer:0,actual_adopter:0,original_endpoint:0}};
}