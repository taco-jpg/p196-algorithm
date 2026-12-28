function verifyLeading716MetadataTransitions(input,G,H){
 const T=input.texts,doc=JSON.parse(T.metadata_inverse),checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),s=x=>JSON.stringify(x,null,2)+"\n";
 const ck=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
 function apply(original,groups,reverse,role){let x=JSON.parse(JSON.stringify(original));for(const g of reverse?groups.slice().reverse():groups){const wanted=reverse?g.after:g.before;if(g.path.length===0){ck(role+" root precondition "+reverse,eq(x,wanted));x=JSON.parse(JSON.stringify(reverse?g.before:g.after));continue;}const p=g.path.slice(),last=p.pop();let at=x;for(const k of p)at=at[k];ck(role+" "+(reverse?"reverse ":"forward ")+g.path.join("."),reverse?eq(at[last],g.after):(Object.prototype.hasOwnProperty.call(at,last)===g.before_exists&&(!g.before_exists||eq(at[last],g.before))));if(reverse&&!g.before_exists)delete at[last];else at[last]=JSON.parse(JSON.stringify(reverse?g.before:g.after));}return x;}
 for(const row of doc.records){const k=row.role,b=T["baseline_"+k],a=T[k],iv=row.inverse;ck(k+" complete before pin",eq(G.textPin(b),iv.before),iv.before);ck(k+" complete after pin",eq(G.textPin(a),iv.after),iv.after);ck(k+" forward exact bytes",s(apply(JSON.parse(b),iv.groups,false,k))===a);ck(k+" reverse exact bytes",s(apply(JSON.parse(a),iv.groups,true,k))===b);}
 const api=JSON.parse(T.API),bindings=JSON.parse(T.source_bindings),sourceApi=JSON.parse(T.source_API);
 ck("all five metadata roles",eq(doc.records.map(x=>x.role),["config","API","runtime","source_bindings","contract"]));
 ck("embedded complete source contract equals selected body",eq(api.source,bindings));
 ck("normalized import modules equal exact source import lines",eq(bindings.source_direct_imports.map(x=>"import "+x),sourceApi.source_imports));
 ck("complete source import lines appear literally",sourceApi.source_imports.every(x=>T.source.split("\n").includes(x)));
 ck("entire source API declarations retained",eq(bindings.source_declarations,sourceApi.declarations));
 ck("both exact public theorem records retained",eq(bindings.public_types,sourceApi.public_types)&&bindings.public_types.length===2);
 return{schema:"p196.e8-leading716-native02-metadata-transition-checks.v1",status:"PASS_EXACT_METADATA_FORWARD_AND_REVERSE",check_count:checks.length,checks,executable_or_source_changes:0};
}