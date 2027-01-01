return function(H,raw){
const c=JSON.parse(raw),checks=[];function ok(n,v){if(!v)throw Error(n);checks.push(n);}
ok("schema",c.schema==="p196.fixedce08eb-ffc579.native-commit-core.v1");
ok("finite endpoints",c.before==="ce08eb9466dc1d27410cab103b4538002ee421b9"&&c.after==="ffc5798da67bd2817754cb6ee337d1e626c861bc");
ok("exact counts",c.stage_count===210&&c.commit_count===211&&c.ordered_commit_providers.length===211);
const seen=new Set(),parsed=[];
for(let i=0;i<c.ordered_commit_providers.length;i++){const r=c.ordered_commit_providers[i],p=JSON.parse(r.complete_provider_utf8),pin=H.pin(r.complete_provider_utf8);
ok("whole provider "+i,pin.bytes===r.identity.bytes&&pin.sha256===r.identity.sha256&&pin.git_blob===r.identity.git_blob);
ok("native identities "+i,/^[a-f0-9]{40}$/.test(p.sha)&&/^[a-f0-9]{40}$/.test(p.tree.sha));
ok("unique commit "+i,!seen.has(p.sha));seen.add(p.sha);
ok("strict single parent "+i,Array.isArray(p.parents)&&p.parents.length===1);
if(i)ok("exact chronological parent "+i,p.parents[0].sha===parsed[i-1].sha);
parsed.push(p);}
ok("before provider",parsed[0].sha===c.before);
ok("after provider",parsed[210].sha===c.after);
ok("no original Actions request",c.original_Actions_requests===0);
return{schema:"p196.fixedce08eb-ffc579.native-chain-check.v1",input:H.pin(raw),stage_count:210,commit_count:211,before:{commit:parsed[0].sha,tree:parsed[0].tree.sha},after:{commit:parsed[210].sha,tree:parsed[210].tree.sha},condition_count:checks.length,checks,status:"PASS_NATIVE_ANCESTRY_ONLY"};};
