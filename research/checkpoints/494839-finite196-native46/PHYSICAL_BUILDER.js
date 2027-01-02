function buildNative46PhysicalAuthorityBlock(input,H){
 const rb=JSON.parse(input.readback.raw),J=x=>"json.loads("+JSON.stringify(JSON.stringify(x))+")";
 if(rb.status!=="ALL_PATHS_MATCH"||rb.mismatches!==0||rb.commit!==input.checkpoint.commit||!Array.isArray(rb.checks)||rb.checks.length!==rb.paths)throw Error("whole actual225 checkpoint readback");
 for(const x of input.required_paths){const r=rb.checks.find(r=>r.path===x.path);if(!r||r.sha!==x.pin.git_blob||r.matched!==true)throw Error("physical current authority "+x.role);}
 return [
 "    # Physical actual225 authority and completed original45 data adoption.",
 "    require(m[\"baseline\"][\"native45_adoption_checkpoint\"] == "+J(input.checkpoint.commit)+" and",
 "        m[\"baseline\"][\"native45_adoption_checkpoint_readback\"] == "+J(input.readback.pin)+",",
 "        \"Exact actual45 adoption checkpoint and whole physical readback identities\")",
 "    n46_authority_readback = json.loads(get_blob(m[\"baseline\"][\"native45_adoption_checkpoint_readback\"]))",
 "    require(n46_authority_readback == "+J(rb)+" and",
 "        n46_authority_readback[\"status\"] == \"ALL_PATHS_MATCH\" and n46_authority_readback[\"mismatches\"] == 0 and",
 "        len(n46_authority_readback[\"checks\"]) == n46_authority_readback[\"paths\"] == "+rb.paths+",",
 "        \"Complete actual225 authority checkpoint readback with every original path retained\")",
 "    n46_authority_paths = {r[\"path\"]:r for r in n46_authority_readback[\"checks\"]}",
 "    n46_authority_items = "+J(input.required_paths),
 "    for n46_item in n46_authority_items:",
 "        n46_row = n46_authority_paths[n46_item[\"path\"]]",
 "        require(n46_row[\"sha\"] == n46_item[\"pin\"][\"git_blob\"] and n46_row[\"matched\"] is True,",
 "            \"Completed actual45 authority and original data adoption are physically present\")",
 "    require(m[\"source_packet_checkpoint\"] == "+J(input.checkpoint)+",",
 "        \"Current source packet staging is based on physically closed actual225 authority\")",
 ""
 ].join("\n");
}
