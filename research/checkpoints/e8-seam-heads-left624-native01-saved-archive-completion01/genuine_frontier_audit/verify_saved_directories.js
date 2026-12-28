function directoryReview(i,H,G){
 const checks=[],ck=(check,pass,detail)=>{checks.push({check,result:pass?"PASS":"FAIL",detail});if(!pass)throw Error(check);};
 for(const[k,v]of Object.entries(i))ck("input "+k,G.textPin(v.text).git_blob===v.pin.git_blob,v.pin);
 const j=k=>JSON.parse(i[k].text),r=j("baseline_receipt"),c=j("config"),existing=j("existing_paths"),expected=new Set(),sizes=[];
 ck("two complete directory observations",r.archive_directories.length===2,r.archive_directories.map(x=>x.artifact_id));
 for(const d of r.archive_directories){const a=c.archives.find(x=>x.id===d.artifact_id),label=d.artifact_id===18025166445?"original_upload_receipt":"original_output",names=new Set(),regular=d.members.filter(x=>!x.directory);
  ck("whole archive metadata "+d.artifact_id,a&&a.bytes===d.archive_bytes&&a.sha256===d.archive_sha256,{bytes:d.archive_bytes,sha256:d.archive_sha256});
  ck("recomputed directory size guards "+d.artifact_id,d.member_count===d.members.length&&d.members.length>0&&d.members.length<=10000&&d.expanded_bytes===d.members.reduce((s,x)=>s+x.bytes,0)&&d.expanded_bytes<=536870912&&Math.max(...regular.map(x=>x.bytes))===d.maximum_regular_member_bytes&&d.maximum_regular_member_bytes<=67108864,{members:d.member_count,expanded:d.expanded_bytes,maximum_regular:d.maximum_regular_member_bytes});
  for(const[n,x]of d.members.entries()){const name=x.name,clean=name.replace(/\/$/,""),parts=clean.split("/"),mode=Number.parseInt(x.original_zip_mode.slice(2),8)&61440;
   ck("saved safe member "+d.artifact_id+"/"+n,!names.has(name)&&!name.startsWith("/")&&!name.includes("\\")&&!name.includes("\0")&&parts.every(p=>p&&p!=="."&&p!=="..")&&[0,32768,16384].includes(mode)&&(x.directory||mode!==16384),name);names.add(name);
   if(!x.directory)expected.add(c.graft.path+"/"+label+"/"+name);
  }
  expected.add(c.graft.path+"/archive_directories/"+d.artifact_id+".json");
  const manifest=j(d.artifact_id===18025166445?"receipt_parts":"data_parts");
  for(const p of manifest.parts)expected.add(p.path);
  expected.add(c.graft.path+"/original_archives/"+d.artifact_id+"/PARTS.json");
  sizes.push({artifact_id:d.artifact_id,members:d.member_count,regular:regular.length,expanded:d.expanded_bytes,maximum_regular:d.maximum_regular_member_bytes});
 }
 for(const[path,p]of Object.entries(existing.files))ck("retained path occurs in original directories "+p.git_blob,expected.has(path),path);
 ck("all pending decoded rows retain exact scope",r.files.every(x=>expected.has(x.path)),{listed:r.files.length,expected:expected.size});
 return{schema:"p196.e8.seam-saved-completion.peer-saved-directory-checks.v1",status:"PASS",check_count:checks.length,checks,sizes,expected_final_paths:expected.size,opaque_body_reads:0,zip_payloads_not_executed:true,encryption_bits:"Not exposed by saved directory JSON; unchanged runtime ZIP flag_bits guard remains authoritative"};
}
