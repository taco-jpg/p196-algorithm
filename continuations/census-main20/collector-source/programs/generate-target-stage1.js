
const clone=x=>JSON.parse(JSON.stringify(x));
const canonical=v=>JSON.stringify((function f(x){if(Array.isArray(x))return x.map(f);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,f(x[k])]));return x})(v),null,2)+"\n";
const out={},changes=[];
const get=p=>JSON.parse(OLD[p].raw),put=(p,v)=>{const raw=typeof v==="string"?v:canonical(v);out[p]={raw,identity:H.pin(raw)};return out[p].identity;};
const input=get("templates/input.json");
for(const k of ["run_id","attempt","job_id","job_name","controller","head_branch","run_conclusion","job_conclusion","expected_steps","artifact","source_candidate","source_tree","prior_evidence"])input[k]=clone(F[k]);
input.opaque_original_backup=null;
put("templates/input.json",input);
const opaque=get("templates/opaque-original-backup.json");
Object.assign(opaque,{destination_artifact:"p196-opaque-original-"+F.run_id+"-"+F.artifact.id,original_artifact_bytes:F.artifact.bytes,original_artifact_id:F.artifact.id,original_artifact_sha256:F.artifact.sha256,original_attempt:F.attempt,original_expires_at:F.expires_at,original_run_id:F.run_id});
put("templates/opaque-original-backup.json",opaque);
const request=get("templates/request.json");request.branch=F.branch;request.input=clone(input);put("templates/request.json",request);
let workflow=OLD["source/original-evidence-custody.yml"].raw;
const replace=(before,after,count=1)=>{const got=workflow.split(before).length-1;if(got!==count)throw Error("workflow replacement count "+before+" "+got);workflow=workflow.split(before).join(after);changes.push({before,after,occurrences:count});};
replace(get("templates/request.json").branch,F.branch,3);
const oldInput=get("templates/input.json");
replace('assert (subject["run_id"], subject["attempt"], subject["job_id"], subject["job_name"]) == (52355539132, 1, 161933920911, "accounting")','assert (subject["run_id"], subject["attempt"], subject["job_id"], subject["job_name"]) == ('+F.run_id+', 1, '+F.job_id+', "accounting")');
replace('assert subject["controller"] == "'+oldInput.controller+'"','assert subject["controller"] == "'+F.controller+'"');
replace('assert subject["head_branch"] == "'+oldInput.head_branch+'"','assert subject["head_branch"] == "'+F.head_branch+'"');
const oldLines=workflow.split("\n");
for(const [name,value]of [["artifact",F.artifact],["expected_steps",F.expected_steps],["prior_evidence",F.prior_evidence]]){
 const line=oldLines.find(l=>l.trim().startsWith('assert subject["'+name+'"] == '));if(!line)throw Error("missing fixed assertion "+name);
 const ordered=name==="artifact"?{id:value.id,name:value.name,bytes:value.bytes,sha256:value.sha256,created_at:value.created_at}:name==="expected_steps"?value.map(x=>({name:x.name,conclusion:x.conclusion})):value.map((x,i)=>i===0?{role:x.role,bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}:{role:x.role,bytes:x.bytes,git_blob:x.git_blob,sha256:x.sha256});
 replace(line,'          assert subject["'+name+'"] == '+JSON.stringify(ordered));
}
replace('opaque["original_expires_at"] == "2027-01-04T18:13:30Z"','opaque["original_expires_at"] == "'+F.expires_at+'"');
put("source/original-evidence-custody.yml",workflow);
put("source/collect_native_zip.py",OLD["source/collect_native_zip.py"].raw);
put("source/test_original_custody.py",OLD["source/test_original_custody.py"].raw);
const review=get("templates/Root-review.json");
review.subject.workflow=out["source/original-evidence-custody.yml"].identity;
review.qualification="Inactive Root-only SOURCE_CONTROL. Bind only the complete current helper/workflow/tests and final INPUT after genuine one-day opaque capability. Current transport25/assembly23, fresh target artifact18081561074 from failed52368406984/1, one ZIP and zero LOG. Requested source a886/tree1f55 is distinct from actual failed controller583907/tree3a0dc. The saved provider prepare step succeeded; worker and retention steps failed. Exact run.stderr, retain.stderr and member inventory remain unknown. No owner rows or accounting acceptance is inferred. All old budgets remain closed. Root must issue a new target-specific grant.";
put("templates/Root-review.json",review);
const control=get("templates/control-manifest.json");control.files[".github/workflows/original-evidence-custody.yml"]=out["source/original-evidence-custody.yml"].identity;put("templates/control-manifest.json",control);
return {out,workflow_changes:changes};
