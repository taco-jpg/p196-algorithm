function checkSource(source, expectedGit, H, groupsFn, owned) {
 const need=(label, ok)=>{if(!ok)throw Error(label);};
 need("actual immutable source git identity",H.git(source)===expectedGit);
 need("no YAML merge",!/^\s*<<\s*:/.test(source)&&!/^\s*<<\s*:/m.test(source));
 need("no quoted concurrency key",!/^\s*["']concurrency["']\s*:/m.test(source));
 need("no reusable workflow",!/^\s+uses\s*:\s*[^\n]*\.github\/workflows\//m.test(source));
 const concurrency=groupsFn(source);
 need("literal groups are disjoint",concurrency.groups.every(g=>!owned.some(x=>x.toLowerCase()===g.toLowerCase())));
 return{bytes:H.bytes(source),sha256:H.sha256(source),git_blob:H.git(source),concurrency,no_reusable_workflow:true,no_yaml_merge:true,no_quoted_concurrency_key:true,disjoint_from_owned:true,passed:true};
}
