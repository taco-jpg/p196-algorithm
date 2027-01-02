function checkRootNative28Controls(d,I,iv,author,H){
 const checks=[],findings=[];const ck=(label,pass)=>{checks.push({label,matched:!!pass});if(!pass)findings.push(label);},eq=(l,a,b)=>ck(l,H.equal(a,b));
 eq("Author comparisons1139",author.comparisons,1139);eq("Author findings",author.findings,[]);ck("All exact author checks",author.checks.length===1139&&author.checks.every(c=>c.matched));
 for(const k of ["manifest","controller","workflow","publisher"]){eq("Exact current control "+k,I.subject[k],d[k].pin);eq("Whole current control "+k,H.textPin(d[k].raw),d[k].pin);}
 eq("Whole frozen counts",I.counts,{copied_providers:171,copied_object_bytes:88723552,new_sources:6,source_bytes:115884,drivers:6,driver_bytes:12895,public_types:16,ordered_audits:16});
 eq("Manifest counts",I.counts,d.manifest.data.counts);eq("Exact ordered modules",I.source_order,d.targets.map(t=>t.API.data.subject.module));
 for(const [k,n]of [["providers","actual171"],["current_consumption","current1093"],["adoption","native27_adoption"],["ratification","native27_ratification"]])eq("Immediate authority "+k,I.baseline[k],d[n].pin);
 eq("CP727 exact authority commit",I.baseline.physical_checkpoint,"cf8d33f0cbf05cc7668263b8bf8b4e42b4996f63");eq("CP727 whole readback",I.baseline.physical_readback,d.authority_checkpoint_readback.pin);
 eq("CP727250 physical paths",d.authority_checkpoint_readback.data.paths,250);eq("CP727 zero mismatches",d.authority_checkpoint_readback.data.mismatches,0);
 eq("Interface exact static result count",I.static.comparisons,1139);eq("Interface static findings",I.static.findings,[]);
 for(const k of ["controller","workflow","publisher","manifest"])eq("Complete inverse interface "+k,I.whole_inverses[k],d[k+"_inverse"].pin);
 eq("Interface inverse whole before",H.textPin(iv.data.before_utf8),iv.data.before);eq("Interface inverse whole after",H.textPin(iv.data.after_utf8),iv.data.after);eq("Interface complete actual bytes",iv.data.after_utf8,JSON.stringify(I,null,2)+"\n");
 let f=iv.data.before_utf8,b=iv.data.after_utf8;
 for(const e of iv.data.ordered_edits){eq("Interface forward "+e.label,f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}
 for(const e of [...iv.data.ordered_edits].reverse()){eq("Interface reverse "+e.label,b.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);b=b.slice(0,e.at_utf16)+e.before+b.slice(e.at_utf16+e.after.length);}
 eq("Whole interface forward",f,iv.data.after_utf8);eq("Whole interface inverse",b,iv.data.before_utf8);
 eq("Root peer exact subject",I.root_peer_required.subject,I.subject);eq("Root peer exact consumer",I.root_peer_required.status,"CLOSED_COMPACT_FINITE196_NATIVE28_CONTROL");eq("Root peer no findings",I.root_peer_required.findings,[]);
 eq("Root release exact status",I.root_release_required.status,"ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH");
 for(const k of ["controller","manifest","workflow"])eq("Root release flat binding "+k,I.root_release_required[k],d[k].pin);
 eq("One original first attempt",I.activation_contract.first_attempt,1);eq("One original first run",I.activation_contract.first_run,1);eq("No automatic retries",I.activation_contract.automatic_retry_allowed,false);eq("No provider compilation",I.activation_contract.prior_provider_compiler_invocations_authorized,0);
 eq("Actual171 complete rows",d.actual171.data.providers.length,171);eq("Actual current1093",d.current1093.data.count,1093);eq("Prior168 rows literal",d.actual171.data.providers.slice(0,168),d.actual168.data.providers);
 eq("Actual27 only admitted source modules",d.native27_adoption.data.source_and_type_admissions.map(r=>r.module),["P196.OriginalMotifNineExtendibleSignFlip","P196.OriginalMotifNinePrefixDeterminism","P196.OriginalMotifNineReturnSigns"]);
 eq("New source bytes",d.targets.reduce((n,t)=>n+t.source.pin.bytes,0),115884);eq("New full driver bytes",d.targets.reduce((n,t)=>n+t.driver.pin.bytes,0),12895);eq("Six complete public type totals",d.targets.reduce((n,t)=>n+t.API.data.public_types.length,0),16);
 eq("Fixed exact fresh source identities",d.targets.map(t=>t.source.pin.git_blob),["c1c44b2bbc66334e1d9c197ab8feea5ee9f4b84c","c9eb9ddf6b9bd02b2ec4041dd475eb4f660c1b85","a5f3e3a1314b54de4ed3019d5c373a7847b8607a","9a7409aa62fba779b23b69220bc9e69917a811c8","613616b29c9dc7ad944b621a1d1eb85c39612791","1f68aee102f7a7c3d552bfda2a1feb42135fb7d8"]);
 for(const t of d.targets){ck("Source unconsumed "+t.key,!d.current1093.data.excluded_source_ids.includes(t.source.pin.git_blob));ck("Module not already qualified "+t.key,!d.actual171.data.providers.some(p=>p.module===t.API.data.subject.module));eq("Closed distinct peer findings "+t.key,t.peer.data.findings,[]);}
 eq("Whole Native27 controller base",d.controller_inverse.data.before,d.prior_controller.pin);eq("Whole Native28 controller target",d.controller_inverse.data.after,d.controller.pin);eq("Controller23 bounded derivative regions",d.controller_inverse.data.ordered_edits.length,23);
 eq("Complete controller function census",author.function_comparisons.length,29);eq("Exactly23 literal complete function bodies",author.function_comparisons.filter(x=>x.literal===true&&H.equal(x.before,x.after)).length,23);
 ck("Publisher literal namespace derivative",d.publisher.raw.replaceAll("Native28","Native27").replaceAll("native28","native27").replaceAll("NATIVE28","NATIVE27")===d.prior_publisher.raw);
 ck("Sole CAS ref without force",d.publisher.raw.includes("expected_sha:head")&&d.publisher.raw.includes("force:false"));
 return{schema:"P196_NATIVE28_ROOT_CONTROL_CHECKS_V1",status:findings.length?"OPEN_FINDINGS":"CLOSED_PREPARATION_ONLY",subject:I.subject,author_comparisons:1139,root_comparisons:checks.length,comparisons:1139+checks.length,checks:[...author.checks,...checks],findings,execution:{pure_metadata_only:true,native:0,publisher:0,actual_observer:0,actual_adopter:0,original_endpoint:0}};
}