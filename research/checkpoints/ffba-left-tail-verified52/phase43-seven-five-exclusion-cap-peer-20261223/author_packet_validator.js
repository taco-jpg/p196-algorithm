function validateAuthor(packet,manifest,actual,own,H) {
  const checks=[],check=(id,pass)=>checks.push({id,pass:!!pass});
  check("all38_exact_paths",Object.keys(actual.hashes).length===38&&Object.keys(actual.sizes).length===38&&Object.keys(packet).length===38);
  for(const[path,text]of Object.entries(packet)){
    const pin=path==="manifest.json"?{sha256:H.sha256(text),bytes:H.utf8(text).length,git_blob:H.gitBlobOfText(text,H.utf8)}:manifest.files.find(x=>x.path===path);
    check("file."+path,!!pin&&actual.hashes[path]===pin.sha256&&actual.sizes[path]===pin.bytes&&H.sha256(text)===pin.sha256&&H.gitBlobOfText(text,H.utf8)===pin.git_blob);
  }
  check("payload.bytes989034",manifest.files.reduce((a,x)=>a+x.bytes,0)===989034&&manifest.total_payload_bytes===989034);
  for(const c of JSON.parse(packet["project_contracts.json"])){
    const d=own.project.find(x=>x.name===c.name&&x.module===c.module);
    check("author.contract."+c.name,!!d&&d.text===c.text&&d.sha256===c.sha256&&d.source_sha256===c.source_sha256);
  }
  for(const c of JSON.parse(packet["standard_contracts.json"])){
    const d=own.standard.find(x=>x.name===c.name&&x.module===c.module);
    check("author.standard."+c.name,!!d&&d.text===c.text&&d.sha256===c.sha256&&d.source_sha256===c.source_sha256);
  }
  for(const b of JSON.parse(packet["supplier_bindings.json"])){
    const q=own.suppliers.find(x=>x.module===b.module);
    check("author.supplier."+b.module,!!q&&q.sha256===b.sha256&&q.git_blob===b.git_blob&&q.bytes===b.bytes&&JSON.stringify(q.imports)===JSON.stringify(b.imports)&&(q.accepted_pair?q.accepted_pair.object_sha256===b.object_sha256:true));
  }
  for(const b of JSON.parse(packet["complete_new_declarations.json"])){
    const q=own.declarations.find(x=>x.name===b.name);
    check("author.full_declaration."+b.name,!!q&&q.header===b.header&&q.body===b.body&&q.header_sha256===b.header_sha256&&q.body_sha256===b.body_sha256);
  }
  check("adopted.c788.full_report_exact",packet["adopted_peers/zero_carry_review.json"]===own.zeroCarryReport);
  const ad=JSON.parse(packet["adopted_peers/zero_carry_root_adoption.json"]);
  check("adopted.c788.403_qualification",ad.binding.remote_fresh_readback===false&&ad.binding.sha256==="ef39c461e58a20a279bb2dec01b40c3b0583c6768877d4ee08a044b3503f3349");
  const gen=JSON.parse(packet["generated_standard_api.json"]);
  check("generated.same_List_source",gen.source_declaration===own.listDeclaration&&gen.source_sha256===own.preludePin.sha256);
  check("source.unpublished_uncompiled",JSON.parse(packet["source_identity.json"]).git_blob_state==="COMPUTED_NOT_CREATED"&&manifest.status==="SOURCE_ONLY_UNCOMPILED_UNPUBLISHED");
  return {schema:"p196-k7-head5-exclusion-author-packet-independent-checks/v1",checks,check_count:checks.length,all_pass:checks.every(x=>x.pass),failed:checks.filter(x=>!x.pass)};
}

