function checkCofinalCapBindings(api,parents,placementReadback,H){
const checks=[];function ck(label,pass){checks.push({label,pass:!!pass,detail:null});}
for(const name of ["OrbitCluster","PersistentCapOrbit"]){
 const b=api.current_parent_bindings[name],p=parents[name];
 ck(name+" exact final peer",H.equal(b.closed_peer.document,p.pin));
 for(const f of ["source","driver","API"])ck(name+" exact peer subject "+f,H.equal(b[f],p.data.subject[f]));
 ck(name+" peer findings closed",p.data.findings.length===0);
}
const paths=new Map(placementReadback.readback.checks.map(x=>[x.path,x.sha]));
for(const f of placementReadback.files)ck("published author placement "+f.path,paths.get(f.path)===(f.pin||f).git_blob);
return checks;
}