function verifyQ13Metadata(I,G){
 const checks=[];
 for(const u of I.inverse.units){
  const a=I.bodies[u.before.git_blob],b=I.bodies[u.after.git_blob];
  if(!a||!b||JSON.stringify(G.textPin(a))!==JSON.stringify(u.before)||JSON.stringify(G.textPin(b))!==JSON.stringify(u.after))throw Error("Complete metadata identity "+u.role);
  const f=JSON.parse(a);for(const g of u.groups)if(g.after_exists)f[g.key]=g.after;else delete f[g.key];
  const r=JSON.parse(b);for(const g of u.groups.slice().reverse())if(g.before_exists)r[g.key]=g.before;else delete r[g.key];
  checks.push({label:u.role+".complete_forward",pass:JSON.stringify(f,null,2)+"\n"===b},{label:u.role+".complete_reverse",pass:JSON.stringify(r,null,2)+"\n"===a});
 }
 const failed=checks.filter(x=>!x.pass).length;
 return{schema:"p196.q13-source02-first-collector-metadata-checks.v1",status:failed?"FAIL":"PASS",passed:checks.length-failed,failed,checks};
}