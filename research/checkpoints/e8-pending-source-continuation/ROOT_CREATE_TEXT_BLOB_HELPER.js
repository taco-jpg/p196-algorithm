async function(textBody){
 const H=eval(load("RootRecoveryUtilitiesSource"));
 const raw=await tools.mcp__codex_apps__github_create_blob({repository_full_name:"taco-jpg/p196-algorithm",content:textBody,encoding:"utf-8"});
 const r=H.unwrap(raw); if(!r.sha)throw Error("Missing Git blob identity");
 return {git_blob:r.sha,sha256:H.sha256(textBody),bytes:H.utf8(textBody).length};
}