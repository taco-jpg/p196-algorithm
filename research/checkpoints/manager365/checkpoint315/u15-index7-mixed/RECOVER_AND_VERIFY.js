return function(records) {
  const get=path=>{const r=records.find(x=>x.path===path);if(!r)throw Error("missing "+path);return r.body;};
  const M=JSON.parse(get("CHECK_INPUTS.json")),H=Function(get(M.hash))(),S=Function(get(M.scanner))(),G=Function(get(M.generator))();
  const source=get(M.source.path),mixed=get(M.mixed.path),inv=JSON.parse(get(M.inverse)),api=JSON.parse(get(M.api));
  let parent=source;
  for(const sp of [...inv.source.ordered_spans].reverse()){if(parent.slice(sp.offset,sp.offset+sp.after.length)!==sp.after)throw Error("inverse span");parent=parent.slice(0,sp.offset)+sp.before+parent.slice(sp.offset+sp.after.length);}
  const full=get(M.audits.full),inherited=full.slice(0,M.audits.inherited.code_units);
  for(const [body,id]of[[source,M.source.identity],[mixed,M.mixed.identity],[parent,M.parent.identity],[inherited,M.audits.inherited.identity]])if(JSON.stringify(H.ident(body))!==JSON.stringify(id))throw Error("input identity");
  const I={source,source_identity:M.source.identity,parent,parent_identity:M.parent.identity,mixed_source:mixed,mixed_identity:M.mixed.identity,public_audit:get(M.audits.public),delta_audit:get(M.audits.delta),imported_audit:get(M.audits.imported),full_audit:full,inherited_audit:inherited,inverse:inv,api,inventory:api.inventory,flat_fields:get(M.fields)};
  const result=Function(get(M.checker))()(I,H,S,G);
  return {input_identities:true,result,result_identical:JSON.stringify(result,null,2)+"\n"===get(M.result)};
};