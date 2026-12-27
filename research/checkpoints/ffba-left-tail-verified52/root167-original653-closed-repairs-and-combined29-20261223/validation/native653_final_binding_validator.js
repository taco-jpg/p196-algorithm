function(final,prior,H){
 const checks=[];function C(name,value){checks.push({name,pass:!!value});if(!value)throw Error(name);}
 function eq(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a),kb=Object.keys(b);return ka.length===kb.length&&ka.every(k=>Object.prototype.hasOwnProperty.call(b,k)&&eq(a[k],b[k]));}
 const c=final.construction,b=final.binding,m=final.manifest,p=final.plan,f=final.files,rows=new Map(c.control_rows.map(x=>[x.path,x]));
 C("frozen Root166 commit",c.base_commit==="6ac18329d0b6f77716dade4d2b4394381b0bb455");
 C("frozen Root166 tree",c.base_tree==="d92348828b2af3eeae2bf66fec21165aa24b6145");
 C("exact1279 scope",eq(c.counts,{controls:1207,provider:71,workflows:1,total:1279,old_control_files:1136,old_inverse_rows:1136}));
 C("unique1279 construction",c.entries.length===1279&&new Set(c.entries.map(x=>x.path)).size===1279);C("unique1207 controls",rows.size===1207);
 for(const r of c.entries){C("canonical file "+r.path,r.path.split("/").every(x=>x&&x!=="."&&x!=="..")&&r.mode==="100644"&&r.type==="blob");if(r.section==="controls"){const cr=rows.get(r.relative_path);C("exact control "+r.relative_path,r.path===c.control_prefix+"/"+r.relative_path&&eq({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},{bytes:cr?.bytes,sha256:cr?.sha256,git_blob:cr?.git_blob}));}}
 const old=new Map(prior.control_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));C("old actual1136",old.size===1136);C("complete1136 inverse",c.old_inverse.length===1136&&new Set(c.old_inverse.map(x=>x.old_path)).size===1136);
 for(const x of c.old_inverse){const o=old.get(x.old_path),n=rows.get(x.current_preserved_path);C("old complete literal "+x.old_path,!!o&&!!n&&o.sha===x.git_blob&&o.size===x.bytes&&o.mode===x.mode&&n.git_blob===x.git_blob&&n.bytes===x.bytes&&n.sha256===x.sha256&&n.mode===x.mode);}
 C("manifest1205",m.files.length===1205);C("binding1206",b.files.length===1206);
 for(const [kind,rs]of [["manifest",m.files],["binding",b.files]]){C(kind+" unique",new Set(rs.map(x=>x.path)).size===rs.length);for(const r of rs)C(kind+" exact "+r.path,eq(r,rows.get(r.path)));}
 C("manifest omits only self/binding",eq([...rows.keys()].filter(x=>!m.files.some(r=>r.path===x)).sort(),["BINDING.json","MANIFEST.json"]));
 C("binding omits only self",eq([...rows.keys()].filter(x=>!b.files.some(r=>r.path===x)),["BINDING.json"]));
 for(const [name,id]of Object.entries(final.report.current_subjects)){C("primary full text "+name,eq(H.id(f[name]),id));const r=rows.get(name);C("primary row "+name,id.git_blob===r.git_blob&&id.sha256===r.sha256&&id.bytes===r.bytes);}
 for(const [name,template]of Object.entries(prior.templates)){const expected=template.replaceAll("__TEN4_PLAN_SHA_PENDING_ROOT_FINAL_BINDINGS__",H.id(f["target_plan.json"]).sha256).replaceAll("__TEN4_MANIFEST_SHA_PENDING_ROOT_FINAL_BINDINGS__",H.id(f["controls_manifest.json"]).sha256);C("reviewed complete executable "+name,f[name]===expected);}
 const np=JSON.parse(JSON.stringify(p)),op=JSON.parse(JSON.stringify(prior.plan));
 for(const x of [np,op]){delete x.schema;delete x.status;delete x.current_control_logic_review;delete x.provider_current_tuple_rebinding.old695_literal_check_file;delete x.provider_current_tuple_rebinding.author_scope_validation_file;delete x.source_scope;delete x.execution_cohort;}
 C("all reviewed plan execution fields literal",eq(np,op));C("four exact targets",p.targets.length===4);
 C("Root1341 report exact",p.current_control_logic_review.report.git_blob==="0e1480e879fc5ea5b575b773cba06c5a0ac06968"&&p.current_control_logic_review.independent_checks_adopted_not_repeated===1341);
 C("Root1341 binding exact",p.current_control_logic_review.binding.git_blob==="a6ccf6dd9b8e8f8a480f01558b3573b51fcd8ed1");
 C("Root1341 full map exact",p.current_control_logic_review.complete_map.git_blob==="6fe9fc604ee0e14f9704cb20e4b81e616327203a");
 for(const name of ["report","binding","complete_map"]){const r=p.current_control_logic_review[name];C("full Root1341 attachment "+name,H.id(f[r.path]).git_blob===r.git_blob);}
 C("current authority700 full",f["core700.json"]===prior.core700_text);
 const pr=c.entries.filter(x=>x.section==="provider"),pm=new Map(prior.provider_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));C("71 unchanged provider objects",pr.length===71&&pm.size===71);
 for(const r of pr){const v=pm.get(r.relative_path);C("provider exact actual "+r.relative_path,!!v&&r.path===c.provider_prefix+"/"+r.relative_path&&r.git_blob===v.sha&&r.bytes===v.size&&r.mode===v.mode);}
 const rm=JSON.parse(f["controls_manifest.json"]);C("980 runtime inputs",rm.files.length===980&&new Set(rm.files.map(x=>x.path)).size===980);for(const r of rm.files){const cr=rows.get(r.path);C("runtime input "+r.path,!!cr&&r.bytes===cr.bytes&&r.sha256===cr.sha256);}
 const wf=c.entries.filter(x=>x.section==="workflow");C("one653 workflow",wf.length===1&&wf[0].path===".github/workflows/ffba-whole-ten-native653.yml"&&wf[0].git_blob===H.id(f["workflow.template.yml.txt"]).git_blob);
 C("86 current texts",Object.keys(f).length===86&&final.current_bindings.length===86);for(const r of final.current_bindings){C("complete current text "+r.path,typeof f[r.path]==="string"&&eq(H.id(f[r.path]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));C("complete current row "+r.path,eq(r,rows.get(r.path)));}
 return {schema:"p196-native653-root-final-binding/v1",status:"PASS",checks_count:checks.length,checks,base_commit:c.base_commit,base_tree:c.base_tree,counts:c.counts,adopted_without_reexecution:{Root1341:1341,Root3216:3216},native_compilation_claimed:false};
}