async function(cfg){
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
 const ancestors=[],checks=[];let current=cfg.output_tree;const base="https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/";
 function ck(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
 for(const segment of cfg.prefix.split("/")){
  const raw=await tools.mcp__codex_apps__github_fetch({url:base+current}),d=H.unwrap(raw);
  ck("complete ancestor "+current,d.sha===current&&!d.truncated&&Array.isArray(d.tree)&&G.treeHash(d.tree)===current);
  const child=d.tree.find(x=>x.path===segment);ck("actual subtree "+segment,child?.type==="tree"&&child.mode==="040000");
  ancestors.push(d);current=child.sha;
 }
 const recursive=H.unwrap(await tools.mcp__codex_apps__github_fetch({url:base+current+"?recursive=1"}));
 ck("complete recursive graft",recursive.sha===current&&!recursive.truncated&&Array.isArray(recursive.tree));
 const rows=recursive.tree,dirs=[{path:"",sha:current},...rows.filter(x=>x.type==="tree")];
 for(const dir of dirs){const prefix=dir.path?dir.path+"/":"";const children=rows.filter(x=>x.path.startsWith(prefix)&&!x.path.slice(prefix.length).includes("/")).map(x=>({...x,path:x.path.slice(prefix.length)}));ck("canonical original node "+(dir.path||"/"),G.treeHash(children)===dir.sha);}
 const byPath=new Map(rows.filter(x=>x.type==="blob").map(x=>[cfg.prefix+"/"+x.path,x])),receipts=cfg.files;
 ck("exact leaf count",byPath.size===receipts.length);
 for(const row of receipts){const file=byPath.get(row.path);ck("exact original leaf "+row.path,file?.mode==="100644"&&file.sha===row.git_blob_sha&&file.size===row.bytes);}
 const out={schema:"p196.e8.actual-original-graft-audit.v1",status:"PASS",output_tree:cfg.output_tree,prefix:cfg.prefix,graft:current,file_count:receipts.length,canonical_nodes:dirs.length,ancestors,recursive,checks,check_count:checks.length,opaque_body_reads:0,original_downloads:0};
 if(cfg.key)store(cfg.key,out);return out;
}
