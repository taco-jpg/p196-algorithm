async function verifyExactCommitDelta(tools,H,spec){
const api="https://api.github.com/repos/taco-jpg/p196-algorithm";
async function get(path){const r=await tools.mcp__codex_apps__github_fetch({url:api+path});if(r.isError||typeof r.structuredContent?.content!=="string")throw Error("Git read "+path);return JSON.parse(r.structuredContent.content);}
async function all(xs){const rs=await Promise.allSettled(xs);const errors=rs.filter(r=>r.status!=="fulfilled");if(errors.length)throw Error(errors.map(r=>String(r.reason)).join("; "));return rs.map(r=>r.value);}
const [c,p]=await all([get("/git/commits/"+spec.commit),get("/git/commits/"+spec.parent)]);
if(c.sha!==spec.commit||c.tree.sha!==spec.tree||c.parents.length!==1||c.parents[0].sha!==spec.parent||p.sha!==spec.parent||p.tree.sha!==spec.parent_tree)throw Error("commit boundary");
const expected=new Map(spec.files.map(x=>[x.path,x]));if(expected.size!==spec.files.length)throw Error("duplicate expected path");
const cache=new Map(),walks=[],changes=[];
async function tree(sha){if(!sha)return new Map();if(cache.has(sha))return cache.get(sha);const t=await get("/git/trees/"+sha);if(t.sha!==sha||t.truncated||new Set(t.tree.map(e=>e.path)).size!==t.tree.length)throw Error("tree identity");const m=new Map(t.tree.map(e=>[e.path,e]));cache.set(sha,m);return m;}
async function walk(before,after,prefix){
if(before===after)return;if(walks.length>=64)throw Error("tree walk bound");
const [a,b]=await all([tree(before),tree(after)]);walks.push({prefix,before,after});
for(const name of Array.from(new Set([...a.keys(),...b.keys()])).sort()){
const x=a.get(name),y=b.get(name),path=prefix+name;
if(x&&y&&x.sha===y.sha&&x.type===y.type&&x.mode===y.mode)continue;
if(y?.type==="tree"&&(!x||x.type==="tree")){if(y.mode!=="040000"||![...expected.keys()].some(k=>k.startsWith(path+"/")))throw Error("unexpected changed directory "+path);await walk(x?.sha,y.sha,path+"/");continue;}
const e=expected.get(path),status=!x?"added":!y?"removed":"modified";
if(!e||status!==e.status||!y||y.type!=="blob"||y.mode!=="100644"||y.sha!==e.git_blob||y.size!==e.bytes)throw Error("unexpected changed leaf "+path);
if(x&&e.before_git_blob&&x.sha!==e.before_git_blob)throw Error("old leaf pin "+path);
changes.push({path,status,before:x?{git_blob:x.sha,mode:x.mode,type:x.type,bytes:x.size}:null,after:{git_blob:y.sha,mode:y.mode,type:y.type,bytes:y.size}});
}}
await walk(p.tree.sha,c.tree.sha,"");
if(changes.length!==expected.size||new Set(changes.map(x=>x.path)).size!==expected.size)throw Error("changed path count");
const reads=await all(spec.files.map(async e=>{const r=await tools.mcp__codex_apps__github_fetch_file({repository_full_name:"taco-jpg/p196-algorithm",ref:spec.commit,path:e.path,encoding:"utf-8"});const raw=r.structuredContent?.content;if(r.isError||typeof raw!=="string")throw Error("committed read "+e.path);const pin=H.pin(raw);if(["git_blob","bytes","sha256"].some(k=>pin[k]!==e[k]))throw Error("committed bytes "+e.path);return {path:e.path,...pin,full_committed_text_readback:true};}));
return {schema:"p196-exact-commit-delta-boundary-v1",status:"PASS_EXACT_PARENT_TREE_PATHS_AND_COMMITTED_TEXTS",commit:spec.commit,tree:spec.tree,sole_parent:spec.parent,parent_tree:spec.parent_tree,tree_walks:walks,changes,full_committed_reads:reads,reference_changes:0,subject_invocations:0,original_artifact_acquisitions:0};
}
