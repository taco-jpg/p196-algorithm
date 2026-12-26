function buildFourteen49Maps(inputFiles,graftRows,pinsTemplate,earlyRows) {
 const files={...inputFiles},j=x=>JSON.stringify(x,null,2)+"\n";
 const excluded=new Set(["gate_pins.json","SOURCE_MANIFEST.json","BODY_BINDINGS.json"]);
 for(const p of excluded)delete files[p];
 files["SOURCE_MANIFEST.json"]="";files["BODY_BINDINGS.json"]="";files["gate_pins.json"]="";
 const total=Object.keys(files).length+graftRows.length;
 const req=JSON.parse(files["CONTROL_REVIEW_REQUIREMENTS.json"]);
 req.current_file_count=total;req.pin_count=total-1;req.immutable_approval_count=total-2;files["CONTROL_REVIEW_REQUIREMENTS.json"]=j(req);
 const currentPaths=new Set([...Object.keys(files),...graftRows.map(r=>r.path)]),oldPaths=new Set(earlyRows.map(r=>r.path));
 const fresh=[...currentPaths].filter(p=>!oldPaths.has(p)).sort(),deleted=[...oldPaths].filter(p=>!currentPaths.has(p)).sort();
 const before=new Map(earlyRows.map(r=>[r.path,r])),modified=[];
 for(const [p,text]of Object.entries(files))if(before.has(p)&&!excluded.has(p)&&pins(text).git_blob_sha1!==before.get(p).git_blob_sha1)modified.push(p);
 files["CHANGE_INVENTORY.json"]=j({schema:1,baseline_commit:"b7b5f04afb78113c94eb885140133be2bb86f459",added_paths:fresh,modified_paths:modified.sort(),deleted_paths:deleted,
 derived_self_maps:["gate_pins.json","SOURCE_MANIFEST.json","BODY_BINDINGS.json"],grafted_2016_bodies_unchanged:true,baseline1969_source24_custody23:true});
 let rows=[...graftRows.map(r=>({path:r.path,mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1})),...Object.entries(files).filter(([p])=>!excluded.has(p)).map(([path,text])=>({path,mode:"100644",...pins(text)}))].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 for(const name of["SOURCE_MANIFEST.json","BODY_BINDINGS.json"])files[name]=j({schema:1,status:"EXACT_CURRENT_FOURTEEN49_BODY_BINDINGS",self_exclusions:[...excluded],files:rows});
 for(const name of["SOURCE_MANIFEST.json","BODY_BINDINGS.json"])rows.push({path:name,mode:"100644",...pins(files[name])});
 const cfg=JSON.parse(JSON.stringify(pinsTemplate));cfg.files=Object.fromEntries([...rows].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0).map(r=>[r.path,r.sha256]));
 cfg.control_review={file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:cfg.files["INDEPENDENT_CONTROL_REVIEW.json"]};
 files["gate_pins.json"]=j(cfg);rows.push({path:"gate_pins.json",mode:"100644",...pins(files["gate_pins.json"])});
 rows.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 if(rows.length!==total||new Set(rows.map(r=>r.path)).size!==total)throw Error("Current map census");
 return {files,rows,pins:cfg,total,immutable:total-2};
}
