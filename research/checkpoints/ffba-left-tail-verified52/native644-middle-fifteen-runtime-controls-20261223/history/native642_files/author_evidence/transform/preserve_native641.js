(function preserveNative641(files,oldMap,H){
 const bank=[],unchanged=[];
 for(const path of Object.keys(oldMap.files)){const text=oldMap.files[path];if(files[path]===text){unchanged.push(path);continue;}
 const retained_path="history/native641_files/"+path;
 if(Object.hasOwn(files,retained_path)&&files[retained_path]!==text)throw Error("History collision "+path);
 files[retained_path]=text;bank.push({path,retained_path,old:H.id(text),current_present:Object.hasOwn(files,path),current:Object.hasOwn(files,path)?H.id(files[path]):null});}
 const header=Object.fromEntries(Object.entries(oldMap).filter(([k])=>k!=="files"));
 return {schema:"p196-native642-exact-native641-map-reconstruction/v1",old_map:{bytes:14267156,sha256:"518a67e2a8aa55a837d4442922e2f5a9dec68c4387ea21789d1d11210ba4aaac",git_blob:"d7e8bc8ea0e698837bbac1d92260ec26209d42f6"},old_key_order:Object.keys(oldMap),old_header:header,old_file_order:Object.keys(oldMap.files),inverse_bank:bank,unchanged_paths:unchanged,rule:"Rebuild the old files in exact saved order, using retained_path for each inverse-bank row and the literal current path otherwise. Rebuild old top-level keys in exact order, then JSON.stringify with two-space indentation and one final LF.",author_metadata_only:true};
})