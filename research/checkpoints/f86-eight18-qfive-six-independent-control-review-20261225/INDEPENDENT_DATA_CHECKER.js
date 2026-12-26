function verifyRootCurrent(m,b,w,hash) {
 const checks=[],same=(a,z)=>JSON.stringify(a)===JSON.stringify(z),ck=(name,passed,detail)=>checks.push({name,passed:!!passed,...(detail===undefined?{}:{detail})});
 const obj=p=>JSON.parse(b[p]),blobMap=t=>Object.fromEntries(t.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
 const cur=blobMap(m.current_packet),old=blobMap(m.baseline_packet),src=blobMap(m.source_packet),rev=blobMap(m.source_review_packet);
 const body=obj("BODY_BINDINGS.json"),bm=Object.fromEntries(body.files.map(r=>[r.path,r])),pins=obj("gate_pins.json"),prior=obj("prior/three_row_current/gate_pins.json"),wh=Object.fromEntries(w.map(r=>[r.path,r]));
 const req=obj("CONTROL_REVIEW_REQUIREMENTS.json"),pres=obj("BASELINE45_PRESERVATION.json").files,pm=Object.fromEntries(pres.map(r=>[r.current_path,r]));
 ck("git.current1775",Object.keys(cur).length===1775);ck("git.current120031835",Object.values(cur).reduce((s,r)=>s+r.size,0)===120031835);
 ck("git.baseline1631",Object.keys(old).length===1631);ck("git.source85",Object.keys(src).length===85);ck("git.review93",Object.keys(rev).length===93);
 ck("body_map.unique1773",body.files.length===1773&&Object.keys(bm).length===1773);
 ck("whole.unique283",w.length===283&&Object.keys(wh).length===283);ck("whole.bytes25584819",w.reduce((s,r)=>s+r.bytes,0)===25584819);
 for(const [path,r] of Object.entries(cur)){
  const a=bm[path]||wh[path];ck("git.current."+path,!!a&&a.git_blob_sha1===r.sha&&a.bytes===r.size&&a.mode===r.mode);
  ck("pin.current."+path,path==="gate_pins.json"?!(path in pins.files):pins.files[path]===a?.sha256);
  ck("coverage."+path,!!wh[path]||!!pm[path]);
 }
 ck("pins.exact1774",Object.keys(pins.files).length===1774&&Object.keys(pins.files).every(p=>p in cur&&p!=="gate_pins.json"));
 for(const r of w){ck("whole.git."+r.path,cur[r.path]?.sha===r.git_blob_sha1&&cur[r.path]?.size===r.bytes&&r.response_git_sha===r.git_blob_sha1);if(bm[r.path])ck("whole.manifest."+r.path,["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===bm[r.path][k]));}
 ck("preservation.unique1631",pres.length===1631&&new Set(pres.map(r=>r.original_path)).size===1631);
 const preservedOld=new Set();
 for(const r of pres){const a=old[r.original_path],z=cur[r.current_path],h=r.original_path==="gate_pins.json"?hash(b["prior/three_row_current/gate_pins.json"]).sha256:prior.files[r.original_path];preservedOld.add(r.original_path);
 ck("preservation.actual."+r.original_path,!!a&&!!z&&a.sha===r.git_blob_sha1&&z.sha===a.sha&&a.size===r.bytes&&z.size===a.size&&a.mode===r.mode&&z.mode===a.mode);
 ck("preservation.approval."+r.original_path,h===r.sha256&&pins.files[r.current_path]===h);
 }
 ck("preservation.actual_path_set",Object.keys(old).every(p=>preservedOld.has(p)));
 const outside=[["root","research"],["research","checkpoints"],["checkpoints","f86-eight18-qfive-six-native-20261225"]];
 for(const [level,changed] of outside){const before=m["parent_"+level].tree,after=m["current_"+level].tree,oldmap=Object.fromEntries(before.map(r=>[r.path,r])),newmap=Object.fromEntries(after.map(r=>[r.path,r]));ck("outside."+level,Object.keys({...oldmap,...newmap}).every(p=>p===changed||same(oldmap[p],newmap[p])));ck("changed_path."+level,level==="checkpoints"?!oldmap[changed]&&newmap[changed]?.sha===m.current_packet.sha:oldmap[changed]?.sha!==newmap[changed]?.sha);}
 ck("commit.parent",m.candidate_commit.parents.length===1&&m.candidate_commit.parents[0].sha==="e6a9f33056a42e7f078ab87d2756d18a5822a787"&&m.candidate_commit.tree.sha===m.current_root.sha);
 ck("commit.sidecar_parent",m.sidecar_commit.parents.length===1&&m.sidecar_commit.parents[0].sha===m.candidate_commit.sha);
 for(const [path,r] of Object.entries(rev)){const target=(src[path]?"qfive_source/":"qfive_review/")+path,a=cur[target],h=wh[target];ck("source.actual."+target,!!a&&!!h&&r.sha===a.sha&&r.size===a.size&&r.mode===a.mode&&h.git_blob_sha1===r.sha&&h.bytes===r.size);}
 ck("source.unchanged_from_candidate",Object.entries(src).every(([p,r])=>rev[p]?.sha===r.sha&&rev[p]?.size===r.size&&rev[p]?.mode===r.mode));
 const priorReview=obj("prior/three_row_current/GENUINE_CONTROL_REVIEW.json");
 ck("historical.genuine_review_body",hash(b["prior/three_row_current/GENUINE_CONTROL_REVIEW.json"]).sha256==="e0a0ab7481c78f3310ca88667f0c9a366ce9f71baba24aa37928cc913c91eca2");
 ck("historical.immutable_approval_exact",same(priorReview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(prior.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 ck("historical.source_pending_preserved",obj("prior/three_row_current/INDEPENDENT_CONTROL_REVIEW.json").status.startsWith("PENDING"));
 for(const [p,h] of Object.entries(req.approved_code_sha256))ck("code."+p,wh[p]?.sha256===h&&pins.files[p]===h&&cur[p]?.sha===wh[p]?.git_blob_sha1);
 ck("code.nine",Object.keys(req.approved_code_sha256).length===9);
 for(const [kind,current,baseline] of [["controller","run_gate.py","prior/three_row_current/run_gate.py"],["workflow","WORKFLOW.yml","prior/three_row_current/WORKFLOW.yml"]]){
 const gs=obj(kind==="controller"?"CURRENT_CONTROLLER_DELTA.json":"CURRENT_WORKFLOW_DELTA.json").changes;let s=b[current];
 ck(kind+".groups",gs.length===(kind==="controller"?15:6));
 for(const g of [...gs].reverse()){ck(kind+".inverse_count."+g.label,s.split(g.after).length-1===g.count);s=s.split(g.after).join(g.before);}
 ck(kind+".entire_inverse",s===b[baseline]);
 }
 ck("workflow.current_hash",hash(b["WORKFLOW.yml"]).sha256===req.approved_workflow_sha256);
 ck("manifest.original45",hash(b["accepted_imports.json"]).sha256==="db767f52470abf6bd7f8f617abbc69e585b0c8902342efc1889961c22ec26f41");
 ck("manifest.exact45",obj("accepted_imports.json").imports.length===45&&same(obj("accepted_imports.json").imports,obj("qfive_source/INPUT_SPEC45.json").imports));
 ck("disabled.exact",pins.enabled===false&&obj("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW"&&obj("INDEPENDENT_CONTROL_REVIEW.json").candidate===null);
 ck("disabled.descriptor",same(Object.keys(pins.control_review).sort(),["file","sha256"])&&pins.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&pins.control_review.sha256===hash(b["INDEPENDENT_CONTROL_REVIEW.json"]).sha256);
 ck("scope.exact",same(pins.new_scope,{accepted_inputs:45,new_modules:1,new_endpoints:1,native_stages:3}));
 ck("limits.exact",same(pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
 ck("runtime.unchanged",same(pins.runtime,prior.runtime)&&pins.files["runtime_manifest.json"]===prior.files["runtime_manifest.json"]);
 ck("workflow.no_extra_scope",b["WORKFLOW.yml"].includes("timeout-minutes: 90")&&!b["WORKFLOW.yml"].includes("workflow_dispatch"));
 const sr=obj("qfive_review/INDEPENDENT_SOURCE_REVIEW.json"),pub=obj("qfive_source/PUBLIC_TYPES.json");
 ck("source.review_genuine",hash(b["qfive_review/INDEPENDENT_SOURCE_REVIEW.json"]).sha256==="03df84f6cd0aea43acc66ee88344872ce1bafce3281fbda655b5f2712f430001"&&sr.status==="PASS_UNCOMPILED");
 ck("source.complete_types",sr.complete_source_type===pub.complete_source_type&&sr.complete_literal_audit_type===pub.complete_literal_audit_type&&sr.public_telescope===pub.public_telescope);
 ck("source.full17_14_five",sr.original_binders===17&&sr.original_premises===14&&sr.conclusion_implications===5&&sr.scope.new_public_premises===0);
 ck("source31_and33",sr.public_support.current_rows===31&&sr.public_support.retained_accepted_rows===33&&same(sr.public_support.removed_exactly,[[9,9,5,0],[9,9,6,0]]));
 ck("source.review_identity_actual",wh["qfive_review/INDEPENDENT_SOURCE_REVIEW.json"].git_blob_sha1==="2829592da5989e25a587c8e05ad686ce35576f86");
 ck("no_workflow_publication",Object.keys(cur).every(p=>!p.startsWith(".github/")));
 return {schema:1,status:checks.every(c=>c.passed)?"PASS_INDEPENDENT_CURRENT_DATA":"FAILED_INDEPENDENT_CURRENT_DATA",check_count:checks.length,failed:checks.filter(c=>!c.passed),checks,qualification:"Independent actual Git/body/preservation/control joins. DATA only; no project execution or native acceptance."};
}
