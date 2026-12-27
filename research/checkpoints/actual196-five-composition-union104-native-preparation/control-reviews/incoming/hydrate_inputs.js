function hydrateFive104Review(readLocal, readRepository, H) {
  const manifest=JSON.parse(readLocal("INPUT_MANIFEST.json"));
  const check=(text,pin,label)=>{const q=H(text);if(q.bytes!==pin.bytes||q.sha256!==pin.sha256||q.git_blob!==pin.git_blob)throw Error("Input pin differs: "+label);};
  const parts=manifest.parts.map(p=>{const text=readLocal(p.path);check(text,p,p.path);return text;});
  const joined=parts.join("");check(joined,manifest.complete_metadata_input,"complete metadata input");
  const I=JSON.parse(joined);I.files={};I.bound_documents={};
  const ids=new Set();let verified=0;
  for(const r of manifest.external_complete_text_references){
    if(ids.has(r.id))throw Error("Duplicate input reference");ids.add(r.id);
    if(r.path.startsWith("/")||r.path.split("/").some(x=>!x||x==="."||x==="..")||/\.(olean|log|zip|gz|tar)$/.test(r.path)||r.path.includes("/logs/"))throw Error("Disallowed review body path");
    const text=(r.location==="review"?readLocal:readRepository)(r.path);check(text,r.expected,r.id);verified++;
    if(r.place==="file")I.files[r.key]=text;
    else if(r.place==="provider_text")I.provider_texts[r.key].text=text;
    else if(r.place==="bound_document")I.bound_documents[r.key]=text;
    else if(r.place==="root_control")I.root_current_control[r.key+"_text"]=text;
    else if(r.place!=="verified_author_input")throw Error("Unexpected reference role");
  }
  I.bound_contract=JSON.parse(I.bound_documents["CONTROL_REVIEW_CONTRACT.json"]);
  I.baseline_sources.controller.text=I.files["baseline-runtime/prepare_six_union94_gate.py"];
  I.baseline_sources.reader.text=I.files["baseline-runtime/git_origin_cache.py"];
  I.baseline_sources.workflow.text=I.files["baseline-runtime/workflow.yml.txt"];
  if(verified!==manifest.external_count||verified!==259)throw Error("Complete input count");
  return {input:I,verified_text_references:verified,metadata_parts:parts.length};
}
