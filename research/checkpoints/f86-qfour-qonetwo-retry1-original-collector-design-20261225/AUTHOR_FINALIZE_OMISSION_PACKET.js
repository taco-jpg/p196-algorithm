function finalizeOmissionPacket(files) {
  const j=x=>JSON.stringify(x,null,2)+"\n";
  const paths=Object.keys(files).sort();
  const req=JSON.parse(files["CONTROL_REVIEW_REQUIREMENTS.json"]);
  req.expected_packet_files=paths.length;
  req.expected_immutable_files=paths.length-2;
  req.approved_code_sha256={"collect_original.py":pins(files["collect_original.py"]).sha256};
  req.mandatory_review_points=req.mandatory_review_points.map(s=>s.replace("all46 source inverses","all47 source inverses"));
  const point="Execute the translated DATA pin-loop regression against the actual 1773 pins and frozen exported path set: preserve the original missing-key result; verify1772 present reads plus one authenticated omission and rejection cases.";
  if(!req.mandatory_review_points.includes(point))req.mandatory_review_points.push(point);
  files["CONTROL_REVIEW_REQUIREMENTS.json"]=j(req);
  const contract=JSON.parse(files["DATA_CHECKER_INPUT_CONTRACT.json"]);
  contract.required_paths=paths;
  contract.current_correction={rejected_candidate:"aff6a9a18db8a78a3d0606697a633407bd4bf55e",root_defect:"0be32c47d016ac40095c6f336840341f174fb42d",regression:"The current checker executes the translated path/digest-map regression. No actual archive body or native code is executed."};
  files["DATA_CHECKER_INPUT_CONTRACT.json"]=j(contract);
  const manifest=JSON.parse(files["SOURCE_MANIFEST.json"]);
  const excluded=new Set(["INPUTS.json","INDEPENDENT_CONTROL_REVIEW.json","SOURCE_MANIFEST.json"]);
  manifest.files=paths.filter(path=>!excluded.has(path)).map(path=>({path,mode:"100644",...pins(files[path])}));
  files["SOURCE_MANIFEST.json"]=j(manifest);
  const cfg=JSON.parse(files["INPUTS.json"]);
  cfg.immutable_files=Object.fromEntries(paths.filter(path=>path!=="INPUTS.json"&&path!=="INDEPENDENT_CONTROL_REVIEW.json").map(path=>[path,pins(files[path]).sha256]));
  files["INPUTS.json"]=j(cfg);
  return files;
}
