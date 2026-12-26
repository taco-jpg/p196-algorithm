"use strict";
function verifyFinalCollectorPacket(files, H) {
  const rows=[],check=(name,passed)=>{rows.push({check:name,passed:!!passed});if(!passed)throw Error(name);};
  const cfg=JSON.parse(files["INPUTS.json"]),expected=Object.fromEntries(Object.keys(files).filter(n=>!["INPUTS.json","INDEPENDENT_CONTROL_REVIEW.json"].includes(n)).sort().map(n=>[n,H.pins(files[n]).sha256]));
  check("complete exact current immutable map",JSON.stringify(cfg.immutable_files)===JSON.stringify(expected));
  check("honest disabled packet",cfg.enabled===false&&JSON.parse(files["INDEPENDENT_CONTROL_REVIEW.json"]).status==="PENDING_INDEPENDENT_CONTROL_REVIEW");
  check("exact pending descriptor",cfg.review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&cfg.review.sha256===H.pins(files[cfg.review.file]).sha256&&Object.keys(cfg.review).sort().join(",")==="file,sha256");
  for(const [name,sha] of Object.entries(cfg.immutable_files))check("whole current immutable body: "+name,H.pins(files[name]).sha256===sha);
  const manifest=JSON.parse(files["SOURCE_MANIFEST.json"]);
  const names=Object.keys(files).filter(n=>!["SOURCE_MANIFEST.json","INPUTS.json","INDEPENDENT_CONTROL_REVIEW.json"].includes(n)).sort();
  check("manifest exact noncircular path set",JSON.stringify(manifest.files.map(r=>r.path))===JSON.stringify(names));
  for(const r of manifest.files) {const p=H.pins(files[r.path]);check("whole manifest body: "+r.path,r.mode==="100644"&&r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob_sha1===p.git_blob_sha1);}
  const delta=JSON.parse(files["CONFIG_DELTA.json"]),baseRaw=files["prior/tenth_r3/INPUTS.json"],base=JSON.parse(baseRaw),back=JSON.parse(files["INPUTS.json"]);
  for(const g of [...delta.non_map_changes].reverse()){if(g.old_present)back[g.key]=g.before;else delete back[g.key];}
  back.immutable_files=base.immutable_files;
  const restored=JSON.stringify(Object.fromEntries(delta.original_key_order.map(k=>[k,back[k]])),null,2)+"\n";
  check("complete config inverse including original map and key order",restored===baseRaw);
  const before=JSON.parse(baseRaw);
  for(const g of delta.non_map_changes){if(g.new_present)before[g.key]=g.after;else delete before[g.key];}
  before.immutable_files=cfg.immutable_files;
  const forward=JSON.stringify(Object.fromEntries(delta.current_key_order.map(k=>[k,before[k]])),null,2)+"\n";
  check("complete config forward including actual complete map",forward===files["INPUTS.json"]);
  return {schema:1,status:"PASS_AUTHOR_FINAL_PACKET_BINDINGS",passed:rows.length,failed:[],checks:rows,files:Object.keys(files).length,immutable_entries:Object.keys(cfg.immutable_files).length,Python_AST:0,collector_execution:0,original_requests:0,native_processes:0,model_evaluations:0,ref_updates:0};
}
