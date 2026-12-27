function bindFinalControls(files,pinText){
 const exclusions=["source_manifest.json","review_request.json","owned_decoder/review_request.json"];
 const put=(p,v)=>{const raw=JSON.stringify(v,null,2)+"\n";files[p]={raw,pin:pinText(raw)};};
 const desc=p=>({path:p,mode:"100644",...files[p].pin});
 const manifest=JSON.parse(files["source_manifest.json"].raw);
 manifest.files=Object.entries(files).filter(([p])=>!exclusions.includes(p)).map(([path,f])=>({path,mode:"100644",...f.pin})).sort((a,b)=>a.path.localeCompare(b.path));
 put("source_manifest.json",manifest);
 const request=JSON.parse(files["review_request.json"].raw);request.required_review_fields.source_manifest_sha256=files["source_manifest.json"].pin.sha256;request.source_manifest=desc("source_manifest.json");request.author_current_checks=desc("validation/comparison_summary.json");put("review_request.json",request);
 const decoder=JSON.parse(files["owned_decoder/review_request.json"].raw);decoder.required_fields.source_manifest_sha256=files["source_manifest.json"].pin.sha256;decoder.manifest=desc("source_manifest.json");put("owned_decoder/review_request.json",decoder);
 return files;
}