function verifyActual656(x){
const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass});
const c=x.construction,cm=new Map(x.controls.tree.filter(r=>r.type==="blob").map(r=>[r.path,r])),pm=new Map(x.provider.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
C("actual controls1412",x.controls.sha===x.controlSha&&!x.controls.truncated&&cm.size===1412);
C("actual provider138",x.provider.sha===x.providerSha&&!x.provider.truncated&&pm.size===138);
for(const [label,expected,actual] of [["control",c.control_rows,cm],["provider",c.provider_rows,pm]])for(const r of expected){const a=actual.get(r.path);C("exact actual "+label+" "+r.path,a&&a.sha===r.git_blob&&a.size===r.bytes&&a.mode===r.mode&&a.type==="blob");}
const base=[x.baseRoot,x.baseResearch,x.baseCheckpoints,x.baseFfba],now=[x.root,x.research,x.checkpoints,x.ffba],next=["research","checkpoints","ffba-left-tail-verified52"];
const add={[c.control_prefix.split("/").at(-1)]:x.controlSha,[c.provider_prefix.split("/").at(-1)]:x.providerSha};
for(let i=0;i<4;i++){const b=base[i],n=now[i],allowed=new Set(i===0?["research",".github"]:i===3?Object.keys(add):[next[i]]);C("complete ancestor "+i,!b.truncated&&!n.truncated);for(const r of b.tree){const a=n.tree.find(z=>z.path===r.path);C("literal old sibling "+i+" "+r.path,a&&a.mode===r.mode&&a.type===r.type&&(allowed.has(r.path)||a.sha===r.sha&&a.size===r.size));}C("exact ancestor size "+i,n.tree.length===b.tree.length+(i===3?2:0));C("only intended added names "+i,n.tree.filter(r=>!b.tree.some(a=>a.path===r.path)).every(r=>i===3&&Object.keys(add).includes(r.path)));if(i<3)C("exact next ancestor "+i,n.tree.some(r=>r.path===next[i]&&r.sha===now[i+1].sha&&r.type==="tree"));}
for(const [name,sha] of Object.entries(add))C("exact added subtree "+name,x.ffba.tree.some(r=>r.path===name&&r.sha===sha&&r.mode==="040000"&&r.type==="tree"));
C("exact root github child",x.root.tree.some(r=>r.path===".github"&&r.sha===x.github.sha));
C("complete github trees",!x.github.truncated&&!x.baseGithub.truncated&&x.github.tree.length===x.baseGithub.tree.length);
for(const r of x.baseGithub.tree){const a=x.github.tree.find(z=>z.path===r.path);C("literal github sibling "+r.path,a&&a.mode===r.mode&&a.type===r.type&&(r.path==="workflows"||a.sha===r.sha&&a.size===r.size));}
C("exact workflow child",x.github.tree.some(r=>r.path==="workflows"&&r.sha===x.workflows.sha));
C("complete71plus1 workflow inventory",!x.workflows.truncated&&!x.baseWorkflows.truncated&&x.baseWorkflows.tree.length===71&&x.workflows.tree.length===72);
for(const r of x.baseWorkflows.tree){const a=x.workflows.tree.find(z=>z.path===r.path);C("literal inherited workflow "+r.path,a&&a.sha===r.sha&&a.size===r.size&&a.mode===r.mode&&a.type===r.type);}
const wf=x.workflows.tree.find(r=>r.path==="ffba-middle-fifteen-native656.yml");
C("exact reviewed native656 workflow",wf&&wf.sha==="1ef0e79865898ad02382297a6c7e4a500503bf81"&&wf.size===4692&&wf.mode==="100644");
C("exact candidate root tree",x.root.sha===x.rootSha);
C("frozenRoot171 exact",c.base_commit==="fdbcd772df26320fd09feb9b5c9253bd78643d60"&&c.base_tree==="436ea7a76313dfaf52cccc2161accc95d8564c34"&&x.baseRoot.sha===c.base_tree);
C("Root9353 final bindings passed",x.finalGate.checks_count===9353&&x.finalGate.passed===9353&&x.finalGate.failed.length===0);
C("dedicated branch absent",x.branchAbsent===true);C("originals655 permanently closed",x.closedThrough===655);
return {schema:"p196-root-native656-actual-candidate-tree-gate/v1",status:checks.every(r=>r.pass)?"PASS_ACTUAL_TREE_ENV_FINAL_GATE_AND_COMMIT_BINDING_PENDING":"FAIL",checks_count:checks.length,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass),checks,base_commit:c.base_commit,base_tree:c.base_tree,candidate_tree:x.rootSha,controls_tree:x.controlSha,provider_tree:x.providerSha,workflow_blob:"1ef0e79865898ad02382297a6c7e4a500503bf81",accepted_proof_rebuild:false,originals_closed_through:655,activation:false};
}