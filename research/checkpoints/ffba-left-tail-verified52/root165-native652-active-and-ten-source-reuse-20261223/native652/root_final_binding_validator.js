function(final,prior,H){
 const checks=[];function C(n,v,d){checks.push({name:n,pass:!!v,...(d?{detail:d}:{})});if(!v)throw Error(n);}
 function eq(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b))return false;const ak=Object.keys(a),bk=Object.keys(b);return ak.length===bk.length&&ak.every(k=>Object.prototype.hasOwnProperty.call(b,k)&&eq(a[k],b[k]));}
 const c=final.construction,b=final.binding,m=final.manifest,p=final.plan;
 C("frozen base commit",c.base_commit==="63d1cb75f7a59209511217af8b52538ecff2fa3d");
 C("frozen base tree",c.base_tree==="cb7df3e4ea790f7da509721832cd58d9061cf16c");
 C("exact construction scope",eq(c.counts,{controls:1136,provider:71,workflows:1,total:1208,old_control_files:1062,old_inverse_rows:1062}));
 const rows=new Map(c.control_rows.map(x=>[x.path,x])),entries=new Map(c.entries.map(x=>[x.path,x]));
 C("construction unique1208",entries.size===1208&&c.entries.length===1208);C("control unique1136",rows.size===1136);
 for(const e of c.entries){C("canonical path "+e.path,e.path.split("/").every(x=>x&&x!=="."&&x!=="..")&&e.mode==="100644"&&e.type==="blob");if(e.section==="controls")C("control path binding "+e.relative_path,e.path===c.control_prefix+"/"+e.relative_path&&eq({bytes:e.bytes,sha256:e.sha256,git_blob:e.git_blob},{bytes:rows.get(e.relative_path)?.bytes,sha256:rows.get(e.relative_path)?.sha256,git_blob:rows.get(e.relative_path)?.git_blob}));}
 const old=new Map(prior.control_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 C("old actual1062",old.size===1062);C("inverse1062",c.old_inverse.length===1062&&new Set(c.old_inverse.map(x=>x.old_path)).size===1062);
 for(const x of c.old_inverse){const o=old.get(x.old_path),n=rows.get(x.current_preserved_path);C("old literal "+x.old_path,!!o&&!!n&&o.sha===x.git_blob&&o.size===x.bytes&&o.mode===x.mode&&n.git_blob===x.git_blob&&n.bytes===x.bytes&&n.sha256===x.sha256&&n.mode===x.mode);}
 C("manifest1134",m.files.length===1134);C("binding1135",b.files.length===1135);
 for(const [kind,rs]of [["manifest",m.files],["binding",b.files]]){C(kind+" unique",new Set(rs.map(x=>x.path)).size===rs.length);for(const r of rs)C(kind+" exact "+r.path,eq(r,rows.get(r.path)));}
 C("manifest excluded only self and binding",eq([...rows.keys()].filter(x=>!m.files.some(r=>r.path===x)).sort(),["BINDING.json","MANIFEST.json"]));
 C("binding excluded only self",eq([...rows.keys()].filter(x=>!b.files.some(r=>r.path===x)),["BINDING.json"]));
 for(const [name,id]of Object.entries(final.report.current_subjects)){const actual=H.id(final.files[name]);C("primary actual "+name,eq(actual,id));const r=rows.get(name);C("primary construction "+name,actual.git_blob===r.git_blob&&actual.sha256===r.sha256&&actual.bytes===r.bytes);}
 for(const [name,t]of Object.entries(prior.templates)){const expected=t.replace("__NATIVE652_PLAN_SHA_PENDING_FINAL_BINDINGS__",final.report.current_subjects["target_plan.json"].sha256).replace("__NATIVE652_RUNTIME_MANIFEST_SHA_PENDING_FINAL_BINDINGS__",final.report.current_subjects["controls_manifest.json"].sha256);C("complete reviewed executable "+name,final.files[name]===expected);}
 const np=JSON.parse(JSON.stringify(p)),op=JSON.parse(JSON.stringify(prior.plan));
 for(const x of [np,op]){delete x.status;delete x.current_control_logic_review;delete x.scope_revision.root_scope_sha256;delete x.providers[0].peer;delete x.providers[0].author_packet;}
 C("plan all execution fields literal",eq(np,op));C("thirty exact targets",p.targets.length===30);
 C("reviewed Root2365",p.current_control_logic_review.report.git_blob==="25423741a2111f0a64003ceda1f7002accd45d5d"&&p.current_control_logic_review.checks_adopted_not_rerun===2365);
 C("reviewed Root3216",p.providers[0].peer.report.git_blob==="79c4d682ecb46a0cae3439db3c1f43e53790ad6b"&&p.providers[0].peer.checks_adopted_not_rerun===3216);
 C("provider author",p.providers[0].author_packet.transport.git_blob==="ccc222e5cc4e14403370c4f74af4ee4b60469962");
 const providers=c.entries.filter(x=>x.section==="provider");C("71 provider paths",providers.length===71);
 for(const r of providers){const t=prior.provider_files[r.relative_path];C("provider full reviewed "+r.relative_path,typeof t==="string"&&eq(H.id(t),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));}
 const rm=JSON.parse(final.files["controls_manifest.json"]);C("961 runtime inputs",rm.files.length===961);
 for(const r of rm.files){const cr=rows.get(r.path);C("runtime input "+r.path,!!cr&&cr.bytes===r.bytes&&cr.sha256===r.sha256);}
 C("runtime no duplicate paths",new Set(rm.files.map(x=>x.path)).size===961);
 const wf=c.entries.filter(x=>x.section==="workflow");C("unique workflow",wf.length===1&&wf[0].path===".github/workflows/ffba-middle-fifteen-native652.yml"&&wf[0].git_blob===final.report.current_subjects["workflow.template.yml.txt"].git_blob);
 return {schema:"p196-native652-final-root-binding/v1",status:"PASS",checks_count:checks.length,checks,base_commit:c.base_commit,base_tree:c.base_tree,adopted_without_reexecution:{Root210:210,Root2365:2365,Root3216:3216},counts:c.counts};
}
