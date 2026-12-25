
const lib=Function(load("environmentRecoverySha256Source")+";return {sha256,utf8};")();
const pin=s=>({bytes:lib.utf8(s).length,sha256:lib.sha256(s)});
const cfg=load("accepted417PriorConfig");
const inv=Object.fromEntries(load("completion26OriginalZipInventory").members.map(r=>[r.path,r]));
const receipts=Object.fromEntries(load("completion26OriginalReceipts").map(r=>[r.path,r]));
const manifest=JSON.parse(load("accepted417PriorCompletion26SourceManifestRead").structuredContent.content);
const gate=receipts["new_target_gate/receipt.json"].json;
const member=p=>{const mark="/p196_exact380_completion26/";if(!p.includes(mark))throw Error("unexpected prior path");return p.split(mark)[1];};
const history=JSON.parse(JSON.stringify(cfg.prior_history_members));
for(const [rel,p] of Object.entries(cfg.cohort.files))history["prior_completion26/"+rel]={bytes:p.bytes,sha256:p.sha256};
const derived=[];
const add=(name,p,origin)=>{if(name in history)throw Error("duplicate prior history");history[name]=p;derived.push({path:name,...p,origin});};
for(let i=0;i<manifest.targets.length;i++){
 const row=manifest.targets[i],r=gate.targets[i];if(row.module!==r.module)throw Error("old target mismatch");
 const target="prior_completion26/records/"+row.module.replaceAll(".","_")+"/";
 const src="lean/"+row.target_source_path;
 if(inv[src].bytes!==row.source_utf8_bytes)throw Error("old source size");
 add(target+"source.lean",{bytes:row.source_utf8_bytes,sha256:row.source_sha256},{source:"FROZEN_ORIGINAL26_SOURCE_MANIFEST_AND_CENTRAL_DIRECTORY",member:src});
 if(!r.builder_receipt){if(r.status!=="BLOCKED_MISSING_ACCEPTED_IMPORTS")throw Error("unexpected unattempted target");continue;}
 const rp=member(r.builder_receipt),rr=receipts[rp];
 if(pin(rr.raw).sha256!==r.builder_receipt_sha256||pin(rr.raw).bytes!==inv[rp].bytes)throw Error("old receipt mismatch");
 add(target+"receipt.json",pin(rr.raw),{source:"ORIGINAL26_FULL_STDOUT_RECEIPT",member:rp});
 for(const step of rr.json.steps){const mem=member(step.log);add(target+step.name+".log",{bytes:inv[mem].bytes,sha256:step.log_sha256},{source:"ORIGINAL26_RECEIPT_LOG_PIN_AND_CENTRAL_DIRECTORY",member:mem});}
 if(r.status==="PASSED"){
  const a=r.imported_endpoint_audit,mem=member(a.command[a.command.length-1]);
  const raw="import "+row.module+"\n"+row.endpoints.map(e=>"#print axioms "+e+"\n").join("");
  if(pin(raw).bytes!==inv[mem].bytes)throw Error("old audit source size");
  add(target+"imported_audit.lean",pin(raw),{source:"EXACT_REVIEWED_IMPORTED_AUDIT_FORMULA_ROOT_ORIGINAL_VALIDATED",member:mem});
  const lm=member(a.log);add(target+"imported_audit.log",{bytes:inv[lm].bytes,sha256:a.log_sha256},{source:"ORIGINAL26_GATE_AUDIT_PIN_AND_CENTRAL_DIRECTORY",member:lm});
 }
}
if(manifest.targets.length!==28||derived.length!==110||Object.keys(history).length!==3151)throw Error("prior history count mismatch");
store("accepted417PriorHistoryPins",history);
store("accepted417PriorHistoryDerivation",{status:"EXACT_PIN_DERIVATION_FROM_PRESERVED_ORIGINAL26_METADATA",preserved_prior_pins:2860,prior_current_aliases:181,prior_target_records:110,total:3151,derived_records:derived,original27_zip_fixture_validation:"PENDING",proof_calls:0,adapter_imports:0});
text({prior_history_pins:Object.keys(history).length,added_target_records:derived.length});
