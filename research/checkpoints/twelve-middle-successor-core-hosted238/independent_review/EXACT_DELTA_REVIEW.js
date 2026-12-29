function root238DeltaChecks(current,initial,baseline,H){
const checks=[],details=[],add=(id,pass,data)=>checks.push({id,pass:!!pass,data}),eq=(a,b)=>H.canon(a)===H.canon(b);
function text(label,a,b,groups){let f=a,r=b;for(const g of groups){add(label+" forward "+(g.id||g.name),f.split(g.before).length-1===g.occurrences,g.occurrences);f=f.split(g.before).join(g.after);}for(const g of groups.slice().reverse()){add(label+" reverse "+(g.id||g.name),r.split(g.after).length-1===g.occurrences,g.occurrences);r=r.split(g.after).join(g.before);}add(label+" whole forward",f===b);add(label+" whole inverse",r===a);}
const d0=JSON.parse(initial["EXACT_CONTROLLER_DELTA.json"]),d1=JSON.parse(current["EXACT_CONTROLLER_DELTA.json"]);
for(const [name,path,field] of [["runner","HOSTED_RUNNER.py","runner_groups"],["workflow","HOSTED_WORKFLOW.yml.txt","workflow_groups"]]){text("initial "+name,baseline[path],initial[path],d0[field]);text("bound "+name,initial[path],current[path],d1[field]);}
function at(o,p){let v=o;for(const k of p){if(v===null||typeof v!=="object"||!Object.prototype.hasOwnProperty.call(v,k))return{present:false,value:null};v=v[k];}return{present:true,value:v};}
function put(o,p,present,value){if(!p.length){if(!present)throw Error("delete document");return value;}let v=o;for(const k of p.slice(0,-1))v=v[k];if(present)v[p[p.length-1]]=value;else delete v[p[p.length-1]];return o;}
function order(o,p,ks){const x=at(o,p).value;if(!eq(Object.keys(x).sort(),ks.slice().sort()))throw Error("order set");return put(o,p,true,Object.fromEntries(ks.map(k=>[k,x[k]])));}
for(const [label,beforeFiles,afterFiles,delta,old] of [["initial",initial,initial,JSON.parse(initial["EXACT_METADATA_DELTA.json"]),true],["binding",initial,current,JSON.parse(current["EXACT_METADATA_DELTA.json"]),false]])for(const d of delta.documents){
const before=beforeFiles[old?d.baseline_path:d.path],after=afterFiles[d.path];if(typeof before!=="string"||typeof after!=="string")throw Error("missing "+d.path);
const a=JSON.parse(before),b=JSON.parse(after);let f=JSON.parse(before),r=JSON.parse(after);
for(const x of d.operations){const aa=at(a,x.path),bb=at(b,x.path);if(aa.present!==x.before_present||bb.present!==x.after_present||(aa.present&&!eq(aa.value,x.before))||(bb.present&&!eq(bb.value,x.after)))throw Error("operation "+label+" "+d.path+" "+x.path.join("."));f=put(f,x.path,x.after_present,x.after);}
for(const x of d.operations.slice().reverse())r=put(r,x.path,x.before_present,x.before);
for(const x of d.order_groups||[]){if(!eq(Object.keys(at(a,x.path).value),x.before)||!eq(Object.keys(at(b,x.path).value),x.after))throw Error("order original");f=order(f,x.path,x.after);}
for(const x of (d.order_groups||[]).slice().reverse())r=order(r,x.path,x.before);
add(label+" metadata forward "+d.path,JSON.stringify(f,null,2)+"\n"===after);
add(label+" metadata inverse "+d.path,JSON.stringify(r,null,2)+"\n"===before);
details.push({label,path:d.path,operations:d.operations.length,orders:(d.order_groups||[]).length,before:H.fingerprint(before),after:H.fingerprint(after)});
}
return {checks,details};
}
