function reviewFiniteCore(p,H) {
 const checks=[]; const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const deep=(a,b)=>a===b || (a&&b&&typeof a==="object"&&typeof b==="object"&&Array.isArray(a)===Array.isArray(b)&&Object.keys(a).length===Object.keys(b).length&&Object.keys(a).every(k=>Object.hasOwn(b,k)&&deep(a[k],b[k])));
 const ck=(label,pass)=>checks.push({label,pass:!!pass});
 const count=(t,x)=>x.length?t.split(x).length-1:0;
 const inv=p.inverse;
 ck("controller baseline pin",eq(H.pin(p.oldController),inv.baseline));
 ck("controller current pin",eq(H.pin(p.controller),inv.current));
 ck("exact ten text edits",inv.operations.length===10);
 let forward=p.oldController;
 for(const [i,o] of inv.operations.entries()){ck("unique forward edit "+i,count(forward,o.before)===o.count&&o.count===1);forward=forward.replace(o.before,o.after);}
 ck("whole forward controller equality",forward===p.controller);
 let reverse=p.controller;
 for(const [i,o] of [...inv.operations].reverse().entries()){ck("unique inverse edit "+i,count(reverse,o.after)===o.count&&o.count===1);reverse=reverse.replace(o.after,o.before);}
 ck("whole controller inverse",reverse===p.oldController);
 function blocks(t){const ms=[...t.matchAll(/^(?:def|class) ([A-Za-z0-9_]+)\(/gm)];const out={};for(let i=0;i<ms.length;i++){let e=i+1<ms.length?ms[i+1].index:t.length;const tail=t.indexOf('\nif __name__',ms[i].index);if(tail>=0&&tail<e)e=tail;out[ms[i][1]]=t.slice(ms[i].index,e).trimEnd()+"\n";}return out;}
 const b=blocks(p.oldController),n=blocks(p.controller),d=p.delta;
 ck("complete top-level block counts",Object.keys(b).length===38&&Object.keys(n).length===39);
 ck("API complete partition",d.unchanged.length===35&&d.changed.length===3&&d.added.length===1&&d.removed.length===0);
 for(const r of d.unchanged){ck("unchanged block "+r.name,b[r.name]===n[r.name]&&eq(H.pin(b[r.name]),r.baseline)&&eq(H.pin(n[r.name]),r.current));}
 for(const r of d.changed){ck("complete changed before "+r.name,b[r.name]===r.before&&eq(H.pin(r.before),r.before_pin));ck("complete changed after "+r.name,n[r.name]===r.after&&eq(H.pin(r.after),r.after_pin));}
 for(const r of d.added){ck("complete added block "+r.name,!Object.hasOwn(b,r.name)&&n[r.name]===r.text&&eq(H.pin(r.text),r.pin));}
 ck("reviewed changed block set",eq(d.changed.map(x=>x.name).sort(),["emit_retained_text","main","validate_scope"]));
 ck("single added authenticator",d.added[0].name==="authenticate_finite97_originals");
 ck("restoration baseline pin",eq(H.pin(p.oldRestorationText),p.restorationInverse.baseline));
 ck("restoration current pin",eq(H.pin(p.restorationText),p.restorationInverse.current));
 const old=JSON.parse(p.oldRestorationText),cur=JSON.parse(p.restorationText),ri=p.restorationInverse;
 ck("exact29 restoration operations",ri.operations.length===29);
 const rr=JSON.parse(p.restorationText);
 for(const o of ri.operations){ck("restoration exact current "+o.field,Object.hasOwn(rr,o.field)===o.after_present&&(!o.after_present||deep(rr[o.field],o.after))); if(o.before_present)rr[o.field]=o.before;else delete rr[o.field];}
 const ordered=Object.fromEntries(ri.baseline_key_order.map(k=>[k,rr[k]]));
 ck("whole semantic restoration inverse",deep(rr,old));
 ck("whole byte restoration inverse",JSON.stringify(ordered,null,2)+"\n"===p.oldRestorationText);
 for(const k of ["scope","subjects","original_objects","foundation_bundle","imports","external","dependency_order","original_order","limits","branch","workflow","owned_prefix"]){ck("frozen contract field "+k,deep(cur[k],p.contract[k]));}
 ck("all old original rows retained",old.original_objects.every(x=>cur.original_objects.some(y=>deep(x,y))));
 ck("all old imports retained",Object.entries(old.imports).every(([k,v])=>deep(cur.imports[k],v)));
 ck("all old foundation exact",deep(old.foundation_bundle,cur.foundation_bundle));
 ck("limits unchanged",deep(old.limits,cur.limits));
 ck("three new published originals only",cur.original_objects.length===11&&old.original_objects.length===8&&cur.finite97_current_originals.length===3);
 ck("originals API hash",eq(H.pin(p.originalsApiText),cur.finite97_current_originals_api));
 const a=JSON.parse(p.originalsApiText);
 for(const [x,y] of [["selected_modules","selected_finite97_current_modules"],["original_objects","finite97_current_originals"],["metadata_bindings","finite97_current_metadata_bindings"],["batches","prior_finite97_current_verifications"]])ck("current API exact "+x,deep(a[x],cur[y]));
 ck("all current rows raw pending",a.raw_verification_completed===false&&a.raw_before_install_mandatory===true&&a.original_objects.every(r=>r.raw_identity_verified===false&&r.installed===false));
 ck("no adoption",a.canonical_acceptance===false&&a.ledger_adoption===false&&cur.scope.canonical_acceptance===false&&cur.scope.ledger_adoption===false);
 ck("fixed39 preserved",cur.required_synthetic_cases===39);
 ck("scope36/48/84/176",cur.subjects.length===36&&cur.foundation_bundle.selected.length===37&&cur.original_objects.length===11&&Object.keys(cur.imports).length===84&&cur.subjects.reduce((s,x)=>s+x.axiom_commands.length,0)===176);
 ck("old object code is exact",["decode_object","copy_original","restore_foundation","download_toolchain","run_process","audit_axioms"].every(k=>b[k]&&b[k]===n[k]));
 const auth=n.authenticate_finite97_originals;
 ck("new wrapper preserves producer authentication",auth.includes("authenticate_core97_originals(historical, gate, output)")&&auth.includes('historical["original_objects"] = list(EXPECTED_ORIGINAL_ROWS)'));
 ck("new wrapper exact metadata verification",auth.includes('verify_bytes(raw, FINITE97_CURRENT_ORIGINALS_API')&&auth.includes('verify_bytes(data, pin, "finite97 metadata "'));
 ck("new wrapper complete producer and custody",["old[\"imports\"]","FINITE97_CORE97_SUBJECTS","FINITE97_CORE97_ACTIVATION","comparison[\"checks\"]","release[\"checks\"] == 90","publication[\"postread\"][\"object\"][\"sha\"]","readback[\"files\"]"].every(x=>auth.includes(x)));
 ck("new wrapper full subject equality",["record[\"raw_object\"] == locator[\"raw_object\"]","record[\"execution\"] == locator[\"execution\"]","record[\"axioms\"] == locator[\"axioms\"]","row[\"transport\"][\"retained_commit\"] == custody[\"candidate\"]"].every(x=>auth.includes(x)));
 ck("raw verification ordered before installation",n.main.indexOf("original = decode_object(")<n.main.indexOf("copy_original(original,"));
 ck("three new imports never subjects",!cur.subjects.some(s=>cur.finite97_current_originals.some(r=>r.module===s.module)));
 return {schema:"p196-root-finite36-core-source-review-v1",status:checks.every(x=>x.pass)?"EXACT_CORE_SOURCE_AND_METADATA_REVIEW_PASS_FIXED39_READY_AND_NATIVE_PENDING":"REVIEW_FAILURE",checks_total:checks.length,checks_passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),checks,scope:"Frozen controller, restoration and current-original interface only. No Python AST, fixture, native, original replay, or accepted-object recomputation."};
}
