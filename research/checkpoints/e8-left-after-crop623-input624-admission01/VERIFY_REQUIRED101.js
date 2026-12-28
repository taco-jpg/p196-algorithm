(function verifyRequired101(B,D,R,S,H,G){
const checks=[],eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b))}),ck=(id,x)=>checks.push({id,pass:!!x});
const map=B.metadata.find(x=>x.path.endsWith("/prefix_intake/modules.json")).json,name=B.acceptance.json.module;
eq("exact inherited source dependency",D.left_predecessor.source,B.acceptance.json.source);
eq("required original count",Object.keys(D.complete_accepted_original_records).length,100);
eq("required actual count",R.record_count,101);
eq("exact record names",Object.keys(R.records).sort(),[...Object.keys(D.complete_accepted_original_records),name].sort());
for(const [m,r]of Object.entries(R.records))eq("actual complete record."+m,r,map[m]);
for(const [m,r]of Object.entries(D.complete_accepted_original_records))eq("original dependency unchanged."+m,r,R.records[m]);
eq("genuine exact source pair",S.sources.map(x=>x.source.git_blob),["04b80472fd8a95540750b402ee73b41d583caea2","9ceeae862f59d13a8aea80efc489b30e59c794f4"]);
eq("source review passed",S.failures,0);eq("source pair not yet compiled",S.compiled,false);
eq("future targets",R.future_target_order,S.sources.map(x=>x.module));
const seen=new Set(),order=[];function visit(m){ck("accepted supplier."+m,Object.hasOwn(map,m));if(seen.has(m))return;seen.add(m);for(const x of map[m].imports)if(x.startsWith("P196."))visit(x);order.push(m);}visit(name);
eq("exact required transitive closure",[...seen].sort(),Object.keys(R.records).sort());
const positions=new Map(R.topological_order.map((x,i)=>[x,i]));
eq("one required topological occurrence",positions.size,101);
for(const m of R.topological_order)for(const x of map[m].imports)if(x.startsWith("P196."))ck("topological "+m+" -> "+x,positions.has(x)&&positions.get(x)<positions.get(m));
eq("historical catalog order preserved",R.original_required_order,D.accepted_required_original_order);
eq("new mathematical credit",B.publication.proof_calls,0);eq("no synthesized union",R.new_input_union_inferred,false);
return{schema:"p196.e8.left-actual624-required101-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,count:checks.length,failed:checks.filter(x=>!x.pass),new_theorems:0};
})
