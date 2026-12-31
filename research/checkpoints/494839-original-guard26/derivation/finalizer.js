function deriveGuard26Finalizer(i){
 let s=i.before;const operations=[];
 const one=(a,b,label)=>{const p=s.indexOf(a);if(p<0||s.indexOf(a,p+1)>=0)throw Error("Unique site "+label);operations.push({offset_utf16:p,before:a,after:b,label});s=s.slice(0,p)+b+s.slice(p+a.length);};
 one('    missing=[r["path"] for r in expected if r["path"] not in OMITTED_PRIOR_CLOUD_FILES]\n',i.addition+'    missing=[r["path"] for r in expected if r["path"] not in OMITTED_PRIOR_CLOUD_FILES]\n',"Verify additional retained and fully emitted accepted object");
 one("P196_GUARD25_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1","P196_GUARD26_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1","Current inventory schema");
 one('"complete":PRIOR_CARRIER_CATALOG_PIN is not None and not missing,','"complete":PRIOR_CARRIER_CATALOG_PIN is not None and not missing and adopted is not None and adopted["complete"],\n        "adopted_guard25_saved_object":adopted,',"Complete old38 omission plus separate retained saved1");
 return{source:s,operations};
}
