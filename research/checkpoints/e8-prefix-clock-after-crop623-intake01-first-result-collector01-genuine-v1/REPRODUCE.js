async function reproduce(readText,H,G,verifyIndependent,verifyTree,inputManifest){
 async function exact(p){const t=await readText(p.git_blob),a=G.textPin(t);for(const k of ["git_blob","sha256","bytes"])if(a[k]!==p[k])throw Error("Input identity mismatch: "+p.git_blob+" "+k);return t;}
 const handoffText=await exact(inputManifest.author_handoff),packetText=await exact(inputManifest.author_packet),manifestText=await exact(inputManifest.author_manifest),custodyText=await exact(inputManifest.author_custody),freshText=await exact(inputManifest.fresh_bindings);
 const files=[],texts={},roles={};for(const f of inputManifest.author_primary_files){const t=await exact(f.pin);files.push({path:f.path,role:f.role,...f.pin});texts[f.pin.git_blob]=t;roles[f.role]={pin:f.pin,text:t};}
 const fresh=JSON.parse(freshText),I={files,texts,roles,handoff:JSON.parse(handoffText),packet:JSON.parse(packetText),packet_text:packetText,manifest:JSON.parse(manifestText),custody:JSON.parse(custodyText),fresh};
 const components=[["independent_complete_controls",verifyIndependent(I,H,G)],["independent_fresh_candidate_tree",verifyTree(fresh.candidate_prediction,G)],["independent_author_custody_tree",verifyTree(fresh.author_closure_prediction,G)]];
 const checks=components.flatMap(([component,r])=>r.checks.map(c=>({component,...c})));
 return{status:checks.every(c=>c.result==="PASS")?"PASS":"FAIL",check_count:checks.length,pass_count:checks.filter(c=>c.result==="PASS").length,components:components.map(([name,r])=>({name,checks:r.check_count,status:r.status})),checks};
}