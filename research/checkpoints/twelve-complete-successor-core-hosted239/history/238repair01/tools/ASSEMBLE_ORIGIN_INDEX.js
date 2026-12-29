function assembleOriginRows(F,B,refs,H){
 const old=JSON.parse(B.base_index),src=JSON.parse(B.source_index),author=new Set(["BUILD_CONTROLLERS.js","VERIFY_CURRENT_CONTROLS.js","AUTHOR_CURRENT_COMPARISONS.json","AUTHOR_CONTROL_ASSESSMENTS.json","AUTHOR_PREPARATION_OBSERVATIONS.json","AUTHOR_DATA_INPUT_RECIPE.json","AUTHOR_CONTROL_PREPARATION.json"]);
 const map=new Map();for(const row of old.members){const path=Object.prototype.hasOwnProperty.call(F,row.path)||author.has(row.path)?"history/original238/"+row.path:row.path;map.set(path,{...row,path,retained_original_path:row.path,retained_exact_custody_reused:true,fresh_whole_fetch_repeated:false});}
 const add=(row,allow=false)=>{const prior=map.get(row.path);if(prior&&prior.git_blob_sha1!==row.git_blob_sha1&&!allow)throw new Error("Origin conflict "+row.path);map.set(row.path,prior?{...prior,...row}:row);};
 for(const row of src.members)add({...row,path:"reference/source238repair01/"+row.path,retained_source_index:H.fingerprint(B.source_index),fresh_whole_fetch_repeated:false});
 for(const[path,raw]of Object.entries(refs)){const p=H.fingerprint(raw);add({path,...p,origin:{kind:"standalone_git_blob",repository:"taco-jpg/p196-algorithm",blob_sha:p.git_blob_sha1},whole_body_held:true,whole_fetched_current:true});}
 for(const[path,raw]of Object.entries(F)){const p=H.fingerprint(raw);add({path,...p,origin:{kind:"standalone_git_blob",repository:"taco-jpg/p196-algorithm",blob_sha:p.git_blob_sha1},current_author_body:true,whole_body_held:true});}
 return [...map.values()];
}
