"use strict";
function checkPhysicalRepair(E){
 const checks=[],C=(name,value)=>checks.push({name,pass:value===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 C("actual repair core sole retired parent",E.core.sha==="ccb847ce3b0932967f6092c970d0cb75a7d99791"&&E.core.parents.length===1&&E.core.parents[0].sha==="f7e7adbcc169898febcabea27c2afd03f15290b1");
 C("actual repair prefix identity",E.prefixLeaf.sha==="1b84178421cd995df954cc8adf925a907141ba39");
 C("complete111 configured grafts",E.bindings.grafts.length===111&&E.graftRows.length===111);
 C("actual member tree complete107",E.members.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc"&&E.members.truncated===false&&E.members.tree.filter(x=>x.type==="blob").length===107);
 const map=new Map(E.members.tree.filter(x=>x.type==="blob").map(x=>["original-members/"+x.path,x]));for(const x of E.prefixTree.tree.filter(x=>x.type==="blob"))map.set(x.path,x);
 for(const b of E.bindings.grafts){const l=map.get(b.path);C("actual legacy graft "+b.path,!!l&&l.sha===b.git_blob&&l.size===b.bytes&&l.mode==="100644"&&l.type==="blob");}
 C("exact77 current runtime roles",E.roles.length===77&&Object.keys(E.contract.roles).length===77);
 for(const r of E.roles){const p=E.contract.roles[r.role],l=r.leaf;C("unchanged actual role "+r.role,!!l&&l.sha===p.git_blob&&l.size===p.bytes&&l.mode==="100644"&&l.type==="blob"&&r.pin.path===p.path);}
 C("exact108 additions only",E.diff.length===108&&E.diff.every(x=>x.before===null&&x.after?.type==="blob"));
 const missing=new Set(E.bindings.grafts.filter(x=>x.path.startsWith("original-members/")||x.path==="original92-actual-evidence.tar.gz").map(x=>E.prefix+"/"+x.path));
 C("all and only108 required paths added",missing.size===108&&E.diff.every(x=>missing.has(x.path)));
 C("whole selected cache unchanged",E.prefixTree.tree.find(x=>x.path==="origin-cache").sha===E.beforeTree.tree.find(x=>x.path==="origin-cache").sha&&E.prefixTree.tree.find(x=>x.path==="origin-cache").sha==="de4a90bad909bc4a68f3964599ddf3dcb721af62");
 C("new source audit and all other trees untouched",E.diff.every(x=>x.path.startsWith(E.prefix+"/original-members/")||x.path===E.prefix+"/original92-actual-evidence.tar.gz"));
 C("two actual immutable root links",E.prefixTree.tree.find(x=>x.path==="original-members").sha===E.members.sha&&E.prefixTree.tree.find(x=>x.path==="original92-actual-evidence.tar.gz").sha==="1f70556031ef5f7113c9a85e8c8b6829f9af1c4f");
 C("inherited five-field frozen scope preserved",E.prefixTree.tree.find(x=>x.path==="scope.json").sha===E.beforeTree.tree.find(x=>x.path==="scope.json").sha);
 return{schema:"p196-four-physical111-root-readiness-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,opaque_body_reads:0,archive_transfers:0,original_requests:0,parser_invocations:0,native_processes:0,accepted_proof_replays:0};
}
module.exports={checkPhysicalRepair};
