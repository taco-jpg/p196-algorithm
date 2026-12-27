function bindFrozenReviewInputSnapshots(F, I, H, self) {
 const out=JSON.parse(JSON.stringify(F)), txt=out.texts, dump=o=>JSON.stringify(o,null,2)+"\n";
 const put=(path,value)=>{txt[path]=typeof value==="string"?value:dump(value);return {path,mode:"100644",...H.pinText(txt[path])};};
 const mapPath="validation/restoration_repair1_check_input_map.json", priorMap=txt[mapPath], map=JSON.parse(priorMap);
 const hist="history/unpublished_restoration_repair1_input_map_correction/";
 put(hist+"before_input_map.json",priorMap);
 put(hist+"finding.json",I.finding);
 const changes=[];
 for(const row of I.finding.mismatches){
  const target=row.key==="activation_dispatch_contract.json"
   ?"validation/restoration_repair1_input_snapshots/activation_dispatch_contract.json"
   :"history/before_restoration_repair1/"+row.key;
  if(row.key==="activation_dispatch_contract.json")put(target,I.staticRaw[row.key]);
  map.raws[row.key].path=target;
  changes.push({key:row.key,before_path:row.path,after_path:target,identity_unchanged:{bytes:row.expected.bytes,sha256:row.expected.sha256,git_blob:row.expected.git_blob}});
 }
 put(mapPath,map);
 put("construction/bind_restoration_repair1_review_snapshots.js",self);
 put("metadata/restoration_repair1_input_snapshot_correction.json",{
  schema:"p196.rolling32.restoration_repair1.static_input_snapshot_alias_correction.v1",
  status:"FROZEN_PREVIOUSLY_COMPARED_BYTES_BOUND_EXPLICITLY",
  changes,reason:"The302 static comparisons preceded final outer review-count construction. Their exact raw inputs must resolve to explicit historical/snapshot aliases rather than later controls with the same filename.",
  failed_outer_metadata_rows_retained:4,subject_program_changes:0,mathematical_source_changes:0,
  static_successes_replayed:0,current_operator_controls_unchanged:true,execution_authorized:false
 });
 const rows=new Map(out.rows.filter(r=>!["source_manifest.json","review_request.json","owned_decoder/review_request.json"].includes(r.path)).map(r=>[r.path,r]));
 for(const [path,raw]of Object.entries(txt))if(!["source_manifest.json","review_request.json","owned_decoder/review_request.json"].includes(path))rows.set(path,{path,mode:"100644",...H.pinText(raw)});
 const manifest=JSON.parse(txt["source_manifest.json"]);
 manifest.files=Array.from(rows.values()).sort((a,b)=>a.path.localeCompare(b.path));manifest.file_count=manifest.files.length;
 manifest.current_static_input_snapshot_correction={path:"metadata/restoration_repair1_input_snapshot_correction.json",...H.pinText(txt["metadata/restoration_repair1_input_snapshot_correction.json"])};
 put("source_manifest.json",manifest);
 const manifestPin={path:"source_manifest.json",...H.pinText(txt["source_manifest.json"])};
 for(const path of ["review_request.json","owned_decoder/review_request.json"]){
  const r=JSON.parse(txt[path]);r.source_manifest=manifestPin;r.required_review_fields.source_manifest_sha256=manifestPin.sha256;
  r.current_static_input_snapshot_correction=manifest.current_static_input_snapshot_correction;
  r.unpublished_outer_metadata_alias_rows_corrected=4;r.successful_static_comparisons_replayed=0;
  put(path,r);
 }
 out.manifest_rows=manifest.files.length;
 out.rows=[...manifest.files,...["source_manifest.json","review_request.json","owned_decoder/review_request.json"].map(path=>({path,mode:"100644",...H.pinText(txt[path])}))].sort((a,b)=>a.path.localeCompare(b.path));
 out.package_paths=out.rows.length;out.status="FROZEN_CURRENT_SOURCE_PACKET_PENDING_OUTER_BINDING_REVIEW";
 return out;
}
return bindFrozenReviewInputSnapshots;