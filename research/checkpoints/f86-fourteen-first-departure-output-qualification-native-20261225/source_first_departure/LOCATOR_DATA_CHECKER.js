"use strict";
function verifyLocatorCorrection(before,files,H){
 const checks=[],C=(name,ok)=>checks.push({name,passed:!!ok}),same=(a,b)=>H.canon(a)===H.canon(b),J=p=>JSON.parse(files[p]);
 const old="prior_fourth/OuterElevenTenEightSeventeenFourteenFourthColumn.lean",now="pending/Fourth/Source.lean.txt";
 const changed=["EXACT_COPIES.json","AUTHOR_DATA_INPUTS.json","AUTHOR_DATA_CHECKS.json","BODY_BINDINGS.json","SOURCE_MANIFEST.json"],added=["LOCATOR_CORRECTION.json","LOCATOR_DATA_CHECKER.js","LOCATOR_DATA_CHECKS.json"];
 C("original96_current99",Object.keys(before).length===96&&Object.keys(files).length===99);
 C("exact_new_path_set",same(Object.keys(files).filter(p=>!Object.hasOwn(before,p)).sort(),added.sort()));
 C("one_unique_old_locator",before["EXACT_COPIES.json"].split('"path": "'+old+'"').length===2);
 C("one_unique_new_locator",files["EXACT_COPIES.json"].split('"path": "'+now+'"').length===2);
 C("whole_forward",before["EXACT_COPIES.json"].replace('"path": "'+old+'"','"path": "'+now+'"')===files["EXACT_COPIES.json"]);
 C("whole_inverse",files["EXACT_COPIES.json"].replace('"path": "'+now+'"','"path": "'+old+'"')===before["EXACT_COPIES.json"]);
 const cp=J("EXACT_COPIES.json").providers.Fourth,p=H.fingerprint(files[now]);C("current_locator_exists",cp.path===now);
 for(const k of ["bytes","sha256","git_blob_sha1","mode"])C("provider_pin."+k,cp[k]===p[k]);
 for(const path of Object.keys(before).sort())if(!changed.includes(path))C("unchanged."+path,files[path]===before[path]);
 const a=JSON.parse(before["AUTHOR_DATA_INPUTS.json"]),b=J("AUTHOR_DATA_INPUTS.json");
 C("same_author_input_paths",same(a.rows.map(x=>x.path),b.rows.map(x=>x.path)));
 for(let i=0;i<a.rows.length;i++)if(a.rows[i].path!=="EXACT_COPIES.json")C("same_input_pin."+a.rows[i].path,same(a.rows[i],b.rows[i]));
 const pin=b.rows.find(x=>x.path==="EXACT_COPIES.json");C("corrected_input_pin",same(pin,{path:"EXACT_COPIES.json",...H.fingerprint(files["EXACT_COPIES.json"])}));
 C("author_checker_exact",files["AUTHOR_DATA_CHECKER.js"]===before["AUTHOR_DATA_CHECKER.js"]);
 const report=J("AUTHOR_DATA_CHECKS.json");C("all1067_author_DATA_pass",report.check_count===1067&&report.failed.length===0&&report.checks.every(x=>x.pass));
 for(const path of ["BODY_BINDINGS.json","SOURCE_MANIFEST.json"]){const map=J(path);C(path+".complete_paths",same(map.rows.map(x=>x.path).sort(),Object.keys(files).filter(p=>!map.excluded.includes(p)).sort()));for(const r of map.rows)C(path+"."+r.path,same(r,{path:r.path,...H.fingerprint(files[r.path])}));}
 C("public_types_source_audit_exact",files["PUBLIC_TYPES.json"]===before["PUBLIC_TYPES.json"]&&files["draft/FullTypeAudit.lean.txt"]===before["draft/FullTypeAudit.lean.txt"]&&files["draft/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.lean.txt"]===before["draft/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.lean.txt"]);
 const failed=checks.filter(x=>!x.passed);return{schema:1,status:failed.length?"FAIL":"PASS_METADATA_ONLY_SOURCE_UNCHANGED",check_count:checks.length,failed,checks};
}
