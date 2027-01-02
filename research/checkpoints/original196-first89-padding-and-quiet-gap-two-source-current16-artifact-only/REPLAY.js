async function replayPaddingControl(read,H){
 const map=JSON.parse(await read("05a0138d2638406a83a838d764db7afc096f0e3b"));
 const T={};for(const row of map.rows){const s=await read(row.identity.git_blob);const actual=H(s);if(JSON.stringify(actual)!==JSON.stringify(row.identity))throw Error("Input identity "+row.role);T[row.role]=s;}
 function defs(s){const lines=s.split("\n"),out={};for(let i=0;i<lines.length;i++){const m=lines[i].match(/^def ([A-Za-z_]\w*)\(/);if(!m)continue;let j=i+1;for(;j<lines.length;j++)if(lines[j]&&!/^\s|^#/.test(lines[j]))break;out[m[1]]=lines.slice(i,j).join("\n");}return out;}
 const a=JSON.parse(T.controller_delta),D=defs(T.controller),B=defs(T.runtime_basis_controller),O=defs(T.executed_copy_controller);
 let s=T.runtime_basis_controller;for(const o of a.operations){if(s.slice(o.offset_utf16,o.offset_utf16+o.before.length)!==o.before)throw Error("Forward span "+o.label);s=s.slice(0,o.offset_utf16)+o.after+s.slice(o.offset_utf16+o.before.length);}if(s!==T.controller)throw Error("Forward result");
 for(const o of [...a.operations].reverse()){if(s.slice(o.offset_utf16,o.offset_utf16+o.after.length)!==o.after)throw Error("Inverse span "+o.label);s=s.slice(0,o.offset_utf16)+o.before+s.slice(o.offset_utf16+o.after.length);}if(s!==T.runtime_basis_controller)throw Error("Inverse result");
 for(const n of a.function_inventory.literal_from_Obs9)if(D[n]!==B[n])throw Error("Runtime function "+n);
 for(const n of a.function_inventory.literal_from_current24)if(D[n]!==O[n])throw Error("Copy function "+n);
 const inp={};for(const [role,pin]of Object.entries(map.integration_roles)){const row=map.rows.find(r=>r.identity.git_blob===pin.git_blob);if(!row)throw Error("Missing actual input "+role);inp[role]=T[row.role];}
 const r=Function(T.actual_record_checker+";return checkPaddingCurrentInputs;")()(inp,H);
 if(JSON.stringify(r)!==JSON.stringify(JSON.parse(T.actual_record_checks)))throw Error("Actual input replay differs");
 const render=Function(T.renderer+";return renderPaddingTwoAuthority;")();
 const typed=Function(T.typed_checker+";return checkPaddingTwoTyped;")()({manifest:JSON.parse(T.prepared_manifest),catalog:JSON.parse(T.source_catalog),catalog_text:T.source_catalog,providers:JSON.parse(T.provider_catalog),provider_text:T.provider_catalog,root_file_creation_authority:D.root_file_creation_authority},H,render);
 if(JSON.stringify(typed)!==JSON.stringify(JSON.parse(T.typed_checks)))throw Error("Typed replay differs");
 return{schema:"P196_PADDING_TWO_CURRENT16_COMPLETE_REPLAY_V1",status:"PASS_STATIC",complete_texts:map.rows.length,actual_record_comparisons:r.check_count,typed_comparisons:typed.check_count,typed_rejections:typed.negative_count,forward_inverse_spans:a.operations.length,literal_runtime_functions:a.function_inventory.literal_from_Obs9.length,literal_copy_functions:a.function_inventory.literal_from_current24.length,bindings:typed.rendered_binding_field_counts,admission_fields:typed.admission_field_count,Python_executed:false,native_processes:0,source_claims:0,source_mathematics_rechecked:false};
}
