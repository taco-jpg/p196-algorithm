function buildNative47PhysicalAuthorityBlock(input,H){
 const rb=JSON.parse(input.readback.raw),J=x=>"json.loads("+JSON.stringify(JSON.stringify(x))+")";
 if(rb.status!=="ALL_PATHS_MATCH"||rb.mismatches!==0||rb.commit!==input.checkpoint.commit||!Array.isArray(rb.checks)||rb.checks.length!==rb.paths)throw Error("whole actual229 checkpoint readback");
 for(const x of input.required_paths){const r=rb.checks.find(r=>r.path===x.path);if(!r||r.sha!==x.pin.git_blob||r.matched!==true)throw Error("physical current authority "+x.role);}
 return [
 "    # Physical actual229 authority and completed original46 data adoption.",
 "    require(m[\"baseline\"][\"native46_adoption_checkpoint\"] == "+J(input.checkpoint.commit)+" and",
 "        m[\"baseline\"][\"native46_adoption_checkpoint_readback\"] == "+J(input.readback.pin)+",",
 "        \"Exact actual46 adoption checkpoint and whole physical readback identities\")",
 "    n47_authority_readback = json.loads(get_blob(m[\"baseline\"][\"native46_adoption_checkpoint_readback\"]))",
 "    require(n47_authority_readback == "+J(rb)+" and",
 "        n47_authority_readback[\"status\"] == \"ALL_PATHS_MATCH\" and n47_authority_readback[\"mismatches\"] == 0 and",
 "        len(n47_authority_readback[\"checks\"]) == n47_authority_readback[\"paths\"] == "+rb.paths+",",
 "        \"Complete actual229 authority checkpoint readback with every original path retained\")",
 "    n47_authority_paths = {r[\"path\"]:r for r in n47_authority_readback[\"checks\"]}",
 "    n47_authority_items = "+J(input.required_paths),
 "    for n47_item in n47_authority_items:",
 "        n47_row = n47_authority_paths[n47_item[\"path\"]]",
 "        require(n47_row[\"sha\"] == n47_item[\"pin\"][\"git_blob\"] and n47_row[\"matched\"] is True,",
 "            \"Completed actual46 authority and original data adoption are physically present\")",
 "    require(m[\"source_packet_checkpoint\"] == "+J(input.checkpoint)+",",
 "        \"Current source packet staging is based on physically closed actual229 authority\")",
 ""
 ].join("\n");
}
