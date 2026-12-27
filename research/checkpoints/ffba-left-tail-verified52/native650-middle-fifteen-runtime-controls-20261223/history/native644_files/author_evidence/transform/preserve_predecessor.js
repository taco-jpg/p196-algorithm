(() => {
 const H=eval(load("H_code")),f=load("native644_files"),old=load("native644_predecessor_files"),oldPins=load("native644_old_file_pins"),j=x=>JSON.stringify(x,null,2)+"\n";
 f["workflow.template.yml.txt"]=load("native644_workflow_draft");
 const bank=[];
 for(const [path,text] of Object.entries(old)){
   const reserved=path.startsWith("author_evidence/")||["controls_manifest.json","workflow.template.yml.txt","MANIFEST.json","BINDING.json"].includes(path);
   if(reserved||f[path]!==text){const saved="history/native643_files/"+path;if(f[saved]!==undefined&&f[saved]!==text)throw Error("Historical overwrite");f[saved]=text;bank.push({path,retained_as:saved,...oldPins[path],literal_current:false});if(path.startsWith("author_evidence/")||["MANIFEST.json","BINDING.json","controls_manifest.json"].includes(path))delete f[path];}
   else bank.push({path,retained_as:path,...oldPins[path],literal_current:true});
 }
 const oldmap=load("native644_predecessor_map"),restored={};for(const k of Object.keys(oldmap))restored[k]=k==="files"?Object.fromEntries(bank.map(r=>[r.path,f[r.retained_as]])):oldmap[k];
 if(j(restored)!==load("native644_predecessor_map_text"))throw Error("Old whole serialization differs");
 const inv={schema:"p196-native644-full-native643-inverse/v1",status:"PASS_EXACT_STRING_AND_ORDER_RECONSTRUCTION",old_complete_map:load("native644_predecessor_map_pin"),old_actual_transport:load("native644_predecessor_index_pin"),old_directory:oldmap.directory,rows:bank,old_file_count:397,literal_current:bank.filter(r=>r.literal_current).length,historical_replacements:bank.filter(r=>!r.literal_current).length,original_top_level_key_order:Object.keys(oldmap),original_serialization:"JSON.stringify(object,null,2) plus final LF",all_original_member_strings_exact:true,whole_map_text_exact:true,no_old_file_discarded:true};
 f["author_evidence/complete_predecessor_inverse.json"]=j(inv);const meta={...oldmap};delete meta.files;f["author_evidence/predecessor_map_metadata.json"]=j(meta);f["author_evidence/predecessor_transport_index.json"]=load("native643_index_text");
 f["author_evidence/transform/recover_metadata.js"]=load("native644_recover_metadata_code")+"\n";
 f["author_evidence/transform/finish_metadata.js"]=load("native644_finish_metadata_code")+"\n";
 f["author_evidence/transform/build_workflow.js"]=load("native644_build_workflow_code")+"\n";
 f["author_evidence/transform/line_delta.js"]=load("native644_line_delta_code")+"\n";
 f["author_evidence/derivation/derive_scope.js"]=load("native644_derive_scope_code")+"\n";
 f["author_evidence/derivation/complete_scope_derivation.json"]=j(load("native644_scope_derivation"));
 f["author_evidence/validation/hash_factory.js"]=load("H_code")+"\n";
 f["author_evidence/validation/declaration_parser.js"]=load("parser_code")+"\n";
 f["author_evidence/validation/audit_name_deriver.js"]=load("native644_audit_files")["validation/derive_audit_names.js"];
 f["author_evidence/validation/prior_audit_name_checks.json"]=load("native644_audit_files")["validation/checks.json"];
 f["author_evidence/python_positional_delta.json"]=j({schema:"p196-native644-recovered-full-python-inverses/v1",status:"EXACT_CURRENT_AND_PREDECESSOR_TEXT",files:load("native644_executable_deltas"),proof_or_python_execution:false,history:"The40 current line hunks are a new exact positional serialization. The pre-reset41-stage/82-site draft array was lost and is not claimed recovered."});
 f["author_evidence/provider_code/original643.py.txt"]=load("copy340_files")["copy_original643_selected340.py"];
 f["author_evidence/provider_code/original38.py.txt"]=load("copy161_files")["copy_original38_accepted161.py"];
 f["author_evidence/provider_code/original643_spec.json"]=load("copy340_files")["copy643_spec.json"];
 f["author_evidence/provider_code/original38_spec.json"]=load("copy161_files")["copy161_spec.json"];
 store("native644_predecessor_bank",bank);store("native644_files",f);store("native644_predecessor_reconstruction",inv);
 return {files:Object.keys(f).length,old_exact:397,literal:inv.literal_current,historical:inv.historical_replacements,whole_old_exact:true};
})
