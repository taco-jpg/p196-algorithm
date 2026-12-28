(function assemblePeerInputs(manifest,textBySha){
 const byRole={};for(const f of manifest.files)for(const r of f.roles)byRole[r]=f.pin;
 const read=r=>{const p=byRole[r];if(!p)throw Error("Missing role "+r);const t=textBySha[p.git_blob];if(typeof t!=="string")throw Error("Missing full ordinary body "+p.git_blob);return t;};
 const json=r=>JSON.parse(read(r));
 const supplierRoles=Object.keys(byRole).filter(r=>r.startsWith("HX_supplier_"));
 const interfaceInput={source:read("HX_source"),api:json("HX_api"),dependencies:json("HX_dependencies"),actual_map:json("HX_actual_map"),required:json("HX_required"),heads_target:json("HX_heads_target"),heads_root:json("HX_heads_root"),suppliers:Object.fromEntries(supplierRoles.map(r=>[byRole[r].git_blob,read(r)]))};
 const mathInput={api:json("HX_api"),providers:Object.fromEntries(["Frames","Rotation","Frontier"].map(r=>[r,read("HX_supplier_"+r)])),finite:json("HX_finite_result")};
 const canonicalInput=eval(read("HX_canonicalAssembler"))(json("HX_canonicalInputs"),textBySha);
 return{interfaceInput,mathInput,canonicalInput};
})