return function(input){
const checks=[];function check(n,b){checks.push({name:n,pass:!!b});if(!b)throw Error(n);}
function pin(s){const b=H.utf8(s),z=S.createBlobHasher(b.length);for(let i=0;i<b.length;i+=100000)z.updateBytes(b.slice(i,i+100000));return z.digest();}
const same=(a,b)=>["bytes","git_blob","sha256"].every(k=>a[k]===b[k]);
const records={};for(const r of input.source.records){check("whole record "+r.path,same(pin(r.complete_utf8),r.identity));check("unique record "+r.path,!records[r.path]);records[r.path]=r;}
check("36 complete records",Object.keys(records).length===36);check("no missing external bodies",input.source.required_external_source_bodies.length===0);
const pairs=input.correspondence.pairs,by=Object.fromEntries(pairs.map(p=>[p.name,p])),manifest=input.manifest;
check("16 whole pairs",pairs.length===16);
let spans=0;for(const p of pairs){
 check("whole before "+p.name,same(pin(p.before.complete_utf8),p.before.identity));check("whole after "+p.name,same(pin(p.after.complete_utf8),p.after.identity));
 check("exact selected after "+p.name,records["after/"+p.name].complete_utf8===p.after.complete_utf8&&same(records["after/"+p.name].identity,p.after.identity));
 const prior=input.previousMap[p.name]||(p.name==="host/contracts/checkpoint-setup-contract.json"?input.checkpointBefore:null);
 check("exact current predecessor "+p.name,prior&&same(prior,p.before.identity));
 for(const direction of ["forward","inverse"]){let body=direction==="forward"?p.before.complete_utf8:p.after.complete_utf8;const untouched=body;
 const ranges=p.spans.map(s=>direction==="forward"?{start:s.start_utf16,end:s.end_utf16,bstart:s.start_utf8,bend:s.end_utf8,old:s.removed_utf8,next:s.inserted_utf8}:{start:s.inverse_start_utf16,end:s.inverse_end_utf16,bstart:s.inverse_start_utf8,bend:s.inverse_end_utf8,old:s.inserted_utf8,next:s.removed_utf8}).sort((a,b)=>b.start-a.start);
 let limit=body.length;for(const r of ranges){check("valid nonoverlap "+p.name+" "+direction,Number.isInteger(r.start)&&r.start>=0&&r.end>=r.start&&r.end<=limit);check("byte and text offsets "+p.name+" "+direction,H.utf8(untouched.slice(0,r.start)).length===r.bstart&&H.utf8(untouched.slice(0,r.end)).length===r.bend);check("exact splice "+p.name+" "+direction,untouched.slice(r.start,r.end)===r.old);body=body.slice(0,r.start)+r.next+body.slice(r.end);limit=r.start;}
 check("whole "+direction+" "+p.name,body===(direction==="forward"?p.after.complete_utf8:p.before.complete_utf8));}
 spans+=p.spans.length;
}
check("66 spans each direction",spans===66);
const pinPairs=Object.fromEntries(pairs.map(p=>[p.name,{before:p.before.identity,after:p.after.identity}]));
for(const p of input.canonicalPairs)pinPairs[p.path]={before:p.before,after:p.after};
function diff(a,b,path=""){if(a===b)return[];if(a&&b&&typeof a==="object"&&typeof b==="object"&&Array.isArray(a)===Array.isArray(b)){check("same JSON keys "+path,JSON.stringify(Object.keys(a).sort())===JSON.stringify(Object.keys(b).sort()));return Object.keys(a).flatMap(k=>diff(a[k],b[k],path+"/"+k.replace(/~/g,"~0").replace(/\//g,"~1")));}return[{pointer:path,before:a,after:b}];}
for(const p of pairs.filter(p=>p.name.endsWith(".json"))){const actual=diff(JSON.parse(p.before.complete_utf8),JSON.parse(p.after.complete_utf8)),declared=p.changes.map(x=>({pointer:x.pointer,before:x.before,after:x.after}));check("exact JSON difference "+p.name,JSON.stringify(actual.sort((a,b)=>a.pointer.localeCompare(b.pointer)))===JSON.stringify(declared.sort((a,b)=>a.pointer.localeCompare(b.pointer))));
 for(const c of p.changes){const q=pinPairs[c.subject],field=c.pointer.split("/").pop();check("typed current pin propagation "+p.name+c.pointer,q&&["bytes","git_blob","sha256"].includes(field)&&q.before[field]===c.before&&q.after[field]===c.after);}
}
const cm=manifest.current_source_map;check("22 operative current leaves",Object.keys(cm).length===22);for(const[name,p]of Object.entries(cm)){check("current leaf "+name,records["after/"+name]&&same(records["after/"+name].identity,p));if(!by[name])check("literal unchanged leaf "+name,same(p,input.previousMap[name]));}
const core=by["core/controls/final11.py"],host=by["host/source/host_final11.py"],workflow=by["host/workflow/final-eleven-gates.yml"],fixture=by["source-tests/test_final11_fresh_scope.py"];
function replacePins(s){for(const q of Object.values(pinPairs)){for(const k of ["sha256","git_blob"])s=s.split(q.before[k]).join(q.after[k]);}return s;}
check("core only current plan identity",core.spans.length===1&&replacePins(core.before.complete_utf8)===core.after.complete_utf8);
const exactReads=[['    raw=read(repo/map_spec["path"],128*1024**2)\n','    raw=read(repo/map_spec["path"],160*1024**2)\n'],['    before_map=file_identity(map_path,128*1024**2)\n','    before_map=file_identity(map_path,160*1024**2)\n'],['            after_map=file_identity(map_path,128*1024**2)\n','            after_map=file_identity(map_path,160*1024**2)\n']];
let expectedHost=replacePins(host.before.complete_utf8);for(const[a,b]of exactReads){check("exact one map read "+a.trim(),expectedHost.split(a).length===2);expectedHost=expectedHost.replace(a,b);}check("only three map reads plus pin joins",host.spans.length===6&&expectedHost===host.after.complete_utf8);
check("workflow only typed pins",workflow.spans.length===2&&replacePins(workflow.before.complete_utf8)===workflow.after.complete_utf8);
check("fixture additive only",fixture.spans.length===1&&fixture.spans[0].removed_utf8==="");
function methods(s){const re=/^    def (test_\w+)\(self\):/gm,m=[...s.matchAll(re)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,i+1<m.length?m[i+1].index:s.indexOf("\nif __name__",x.index)>0?s.indexOf("\nif __name__",x.index):s.length)]));}
const bm=methods(fixture.before.complete_utf8),am=methods(fixture.after.complete_utf8);check("same14 source fixture methods",Object.keys(bm).length===14&&JSON.stringify(Object.keys(bm))===JSON.stringify(Object.keys(am)));
for(const k of Object.keys(bm))if(k!=="test_10_exact_runtime_limits_and_exports")check("literal fixture "+k,bm[k]===am[k]);
for(const word of ["T.hydrate_original_map_objects","T.checkpoint_contexts","143283167","opened.assert_not_called()","observed.st_uid = T.os.getuid() + 1","observed.st_mode = 0o120600"])check("added boundary/identity fixture "+word,fixture.spans[0].inserted_utf8.includes(word));
const oldPlan=JSON.parse(by["core/controls/final11-plan.json"].before.complete_utf8),plan=JSON.parse(by["core/controls/final11-plan.json"].after.complete_utf8);
check("968 tests92 tools11 gates",plan.maintenance.test_count===968&&plan.python_tool_universe.count===92&&plan.phases.length===11);
for(const k of ["budgets","environment","boundaries","phases","maintenance"])check("literal execution policy "+k,JSON.stringify(plan[k])===JSON.stringify(oldPlan[k]));
check("same canonical47-test accepted repair",same(manifest.canonical_compatibility_source,input.canonicalSource)&&manifest.canonical_afterimages["tools/audit_checkpoints.py"].git_blob==="476169c37d2967fe611bd50c91f5a5e461b553e3");
return {schema:"p196.final11.map-compatibility.Root-checks.v1",checks,passed:checks.length,failed:0,whole_records:36,whole_pairs:16,spans_each_direction:66,Python:null,actual_runtime:null,qualification:"Independent complete-source/pin/whole-inverse checks only. Actual source fixtures, canonical47 tests, final map fit and11 gates remain mandatory."};
};