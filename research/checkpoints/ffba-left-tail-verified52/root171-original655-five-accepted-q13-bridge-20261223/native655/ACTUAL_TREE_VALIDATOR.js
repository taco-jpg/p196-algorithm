function checkActual655(input){
const checks=[],C=(name,p)=>checks.push({name,pass:!!p});
const cs=new Map(input.controls.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
C("actual controls exact",input.controls.sha===input.controlSha&&!input.controls.truncated&&cs.size===1339);
for(const x of input.construction.control_rows){const y=cs.get(x.path);C("actual control "+x.path,y&&y.sha===x.git_blob&&y.size===x.bytes&&y.mode===x.mode&&y.type===x.type);}
const paths=["research","checkpoints","ffba-left-tail-verified52"],af=[input.root,input.research,input.checkpoints,input.ffba];
const add={};add[input.construction.control_prefix.split("/").at(-1)]=input.controlSha;add[input.construction.provider_prefix.split("/").at(-1)]="60e763a5c62570112febedcad63a63fe554bdf35";
for(let i=0;i<4;i++){const old=input.baseAncestors[i],now=af[i],allowed=new Set(i===0?["research",".github"]:i===3?Object.keys(add):[paths[i]]);C("ancestor not truncated "+i,!now.truncated);for(const x of old.tree){const y=now.tree.find(z=>z.path===x.path);C("old ancestor preserved "+i+" "+x.path,y&&y.mode===x.mode&&y.type===x.type&&(allowed.has(x.path)||y.sha===x.sha&&y.size===x.size));}const newNames=now.tree.filter(x=>!old.tree.some(z=>z.path===x.path));C("only intended new names "+i,newNames.every(x=>i===3&&Object.keys(add).includes(x.path)));C("ancestor count "+i,now.tree.length===old.tree.length+(i===3?Object.keys(add).filter(k=>!old.tree.some(x=>x.path===k)).length:0));}
for(const [name,sha] of Object.entries(add))C("new exact subtree "+name,input.ffba.tree.some(x=>x.path===name&&x.sha===sha&&x.mode==="040000"&&x.type==="tree"));
for(const x of input.oldGithub.tree){const y=input.github.tree.find(z=>z.path===x.path);C("old github preserved "+x.path,y&&y.mode===x.mode&&y.type===x.type&&(x.path==="workflows"||y.sha===x.sha&&y.size===x.size));}
C("github entries count",input.github.tree.length===input.oldGithub.tree.length);
for(const x of input.oldWorkflows.tree){const y=input.workflows.tree.find(z=>z.path===x.path);C("old workflow literal "+x.path,y&&y.sha===x.sha&&y.size===x.size&&y.mode===x.mode&&y.type===x.type);}
C("one new workflow",input.workflows.tree.length===72&&input.oldWorkflows.tree.length===71);
const nw=input.workflows.tree.find(x=>x.path==="ffba-middle-fifteen-native655.yml");
C("new workflow exact",nw&&nw.sha==="7b87c1e9d383dd92d3f5121feadde17082990433"&&nw.size===4690&&nw.mode==="100644");
C("root exact candidate SHA",input.root.sha===input.rootSha);
C("frozen Root169",input.construction.base_commit==="dc55467e98afba21fce0177d9244c69000b53e91"&&input.construction.base_tree==="6d200f0fbd2f7e8f0645a474c657723a90238779");
C("final9242 bindings passed",input.finalGate.checks_count===9242&&input.finalGate.failed.length===0);
C("unique branch absent",input.branchAbsent===true);C("original654 closed",input.closed654===true);
return {schema:"p196-root-native655-actual-candidate-tree-gate/v1",status:checks.every(x=>x.pass)?"PASS_READY_FOR_SOLE_ROOT_ACTIVATION":"FAIL",checks_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,base_commit:input.construction.base_commit,base_tree:input.construction.base_tree,candidate_tree:input.rootSha,controls_tree:input.controlSha,provider_tree:"60e763a5c62570112febedcad63a63fe554bdf35",workflow_blob:"7b87c1e9d383dd92d3f5121feadde17082990433",no_accepted_proof_rebuild:true,originals_closed_through:654};
}
