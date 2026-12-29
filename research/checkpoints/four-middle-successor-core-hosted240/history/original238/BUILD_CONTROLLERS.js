function bindSource238Peer(baseRunner,baseWorkflow,target,H){
 const originalLine=baseRunner.split("\n").find(x=>x.startsWith("TARGETS = "));
 const blocker='    require(False, "SOURCE238_GENUINE_SOURCE_REVIEW_UNBOUND: exact independent receipt and reviewed binding successor required before activation")\n';
 if(baseRunner.split(blocker).length!==2)throw Error("Expected one original source-review blocker");
 const runner=baseRunner.replace(originalLine,"TARGETS = "+JSON.stringify([target])).replace(blocker,"");
 const oldHash=H.fingerprint(baseRunner).sha256,newHash=H.fingerprint(runner).sha256;
 if(baseWorkflow.split(oldHash).length!==3)throw Error("Expected two workflow runner-hash pins");
 const workflow=baseWorkflow.split(oldHash).join(newHash);
 return {runner,workflow};
}
