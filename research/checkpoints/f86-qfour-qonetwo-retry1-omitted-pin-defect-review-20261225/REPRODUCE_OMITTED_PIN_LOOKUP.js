function reproduceOmittedPinLookup(files) {
 const target=JSON.parse(files["TARGET_BINDINGS.json"]),pins=JSON.parse(files["native/gate_pins.json"]);
 const loop='for path, sha in pins["files"].items():\n        check("original operative input pin: " + path,\n              path in expected_bootstrap and expected_bootstrap[path]["sha256"] == sha\n              and hashlib.sha256(files[prefix + path]).hexdigest() == sha)';
 if(!files["collect_original.py"].includes(loop)) throw Error("Exact original unguarded pin loop missing");
 if(target.bootstrap_files.length!==1774||Object.keys(pins.files).length!==1773||target.expected_omissions.length!==1) throw Error("Unexpected scope");
 const omission=target.expected_omissions[0],exported=new Set(target.bootstrap_files.map(x=>x.path).filter(x=>x!==omission.packet_path));
 const missing=Object.keys(pins.files).filter(path=>!exported.has(path));
 if(missing.length!==1||missing[0]!==omission.packet_path) throw Error("Missing pin differs from omitted object");
 const row=target.bootstrap_files.find(x=>x.path===missing[0]);
 if(row.sha256!==pins.files[missing[0]]||row.sha256!==omission.original_provider.sha256||row.git_blob_sha1!==omission.original_provider.git_blob||row.bytes!==omission.original_provider.bytes) throw Error("Provider mismatch");
 return {schema:1,status:"STATIC_BLOCKER_REPRODUCED_FROM_ACTUAL_DATA",original_pin_entries:1773,exported_bootstrap_entries:1773,present_pin_entries:1772,missing_pin_entries:missing,original_lookup:target.bootstrap_prefix+missing[0],expected_original_Python_failure:"KeyError at files[prefix + path] for the deliberately omitted accepted object",Python_execution:0,Lean_execution:0,provider_requests:0,artifact_requests:0,native_acceptance:null};
}
