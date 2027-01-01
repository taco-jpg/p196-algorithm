function checkGuard30DataInverse(spec,docs,H){
 const checks=[];const ck=(label,ok)=>checks.push({label,ok:!!ok});const eq=(label,a,b)=>ck(label,H.equal(a,b));
 const at=(o,p)=>p.reduce((x,k)=>x[k],o),parent=(o,p)=>at(o,p.slice(0,-1));
 function edit(o,e,reverse,label){const box=parent(o,e.path),k=e.path[e.path.length-1],has=Object.prototype.hasOwnProperty.call(box,k),wantHas=reverse?e.after_present:e.before_present,want=reverse?e.after:e.before;eq(label+" present",has,wantHas);if(wantHas)eq(label+" value",box[k],want);const newHas=reverse?e.before_present:e.after_present;if(newHas)box[k]=JSON.parse(JSON.stringify(reverse?e.before:e.after));else delete box[k];}
 function order(o,r,reverse,label){const x=at(o,r.path),ks=reverse?r.before_keys:r.after_keys;eq(label+" keys",Object.keys(x).sort(),[...ks].sort());const y=Object.fromEntries(ks.map(k=>[k,x[k]]));if(r.path.length)parent(o,r.path)[r.path[r.path.length-1]]=y;else o=y;return o;}
 for(const d of spec.documents){
  const bw=docs[d.name].before,aw=docs[d.name].after;eq(d.name+" original physical identity",H.textPin(bw.raw),d.before);eq(d.name+" successor physical identity",H.textPin(aw.raw),d.after);
  let fw=JSON.parse(bw.raw);for(const [j,e]of d.edits.entries())edit(fw,e,false,d.name+" forward "+j);for(const [j,r]of d.key_order_regions.entries())fw=order(fw,r,false,d.name+" forward order "+j);eq(d.name+" whole forward byte exact",JSON.stringify(fw,null,2)+"\n",aw.raw);
  let rv=JSON.parse(aw.raw);for(const [j,e]of [...d.edits].reverse().entries())edit(rv,e,true,d.name+" reverse "+j);for(const [j,r]of d.key_order_regions.entries())rv=order(rv,r,true,d.name+" reverse order "+j);eq(d.name+" whole reverse byte exact",JSON.stringify(rv,null,2)+"\n",bw.raw);
 }
 return{schema:"P196_GUARD30_DATA_INVERSE_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.ok),checks};
}
