function recoverActualD1FollowingPrefix433(I,U){
 const checks=[],failures=[];
 function ob(id,ok,detail){const r={id,pass:!!ok};if(detail!==undefined)r.detail=detail;checks.push(r);if(!ok)failures.push(r);}
 const norm=s=>s.replace(/\s+/g," ").trim();
 const rid=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const w=role=>{const id=I.roles[role];if(!id||!I.pool[id])throw Error("missing role "+role);return I.pool[id];};
 const body=role=>w(role).body;
 for(const [sha,x] of Object.entries(I.pool)){const r=rid(x.body);ob("body."+sha,same(r,x.record)&&r.computed_git_blob===sha);}
 ob("pool.count",Object.keys(I.pool).length===I.whole_body_count);
 const parse=Function(body("declaration_parser")+";return declaration;")();
 const lex=Function(body("lexical")+";return q14ThreeLexical437;")()();
 const cfg=I.config,source=body("source"),audit=body("audit");
 const d=parse(source,cfg.endpoint),p=parse(body("actual_parent_source"),cfg.parent_endpoint),raw=parse(body("raw_source"),cfg.raw_endpoint);
 const strip=lex.strip,split=lex.split,atoms=lex.atoms;
 const fq=cfg.module+"."+cfg.endpoint,pfq=cfg.parent_module+"."+cfg.parent_endpoint,rfq=cfg.raw_module+"."+cfg.raw_endpoint;
 ob("source.selected",same(rid(source),I.selected.source));
 ob("audit.selected",same(rid(audit),I.selected.audit));
 ob("header.original.literal",d.header===p.header&&d.header===cfg.original_header);
 ob("header.named7",d.args.length===7&&d.args.join("|")==="t|W|f|ht|hf|hRoom|hPrefix");
 const expectedPrefix=cfg.parent_result_prefix;
 ob("parent.prefix.literal",p.result.startsWith(expectedPrefix));
 ob("current.prefix.literal",d.result.startsWith(expectedPrefix));
 const pp=p.result.slice(expectedPrefix.length).trim(),np=d.result.slice(expectedPrefix.length).trim();
 const halves=split(np,"∧");
 ob("whole.parent.first",halves.length===2&&strip(halves[0])===strip(pp));
 ob("whole.parent.map",strip(pp)===strip(cfg.parent_payload));
 ob("new.branch.literal",strip(halves[1])===strip(cfg.new_branch));
 const branches=split(halves[1],"→");
 const expectedBranch=["s 14=1","s 15=0","d 17=17","r 17=8","d 18=1"];
 ob("new.branch.count",branches.length===6);
 expectedBranch.forEach((x,k)=>ob("new.branch."+k,norm(strip(branches[k]))===norm(x)));
 const outerPayload=split(branches[5],"∧");
 ob("output.guard20.first",outerPayload.length===2&&norm(strip(outerPayload[0]))===norm(cfg.guard20));
 const payload=[outerPayload[0],...split(outerPayload[1],"∧")];
 const rawHalves=split(raw.result,"∧"),rawConditions=split(rawHalves[1],"→");
 ob("raw.original63",raw.args.length===63);
 ob("raw.conditions5",rawConditions.length===6);
 rawConditions.slice(0,5).forEach((x,k)=>ob("raw.condition."+k,strip(x)===strip(cfg.raw_conditions[k])));
 const rawProfile=rawConditions[5];
 ob("raw.profile.whole",strip(rawProfile)===strip(cfg.raw_profile));
 function instantiate(s){
  return s.replace(/\(i\+11\)/g,"21").replace(/\(i\+10\)/g,"20")
   .replace(/\(L\+4\)/g,"(N+1)").replace(/\(L\+3\)/g,"N")
   .replace(/\(L\+2\)/g,"(W+2)").replace(/\(L\+1\)/g,"(W+1)")
   .replace(/\bi\+10\b/g,"20").replace(/\bL\b/g,"W").replace(/\bf\b/g,"ff");
 }
 const rawGroups=split(rawProfile,"∧");
 ob("raw.profile.ten",rawGroups.length===10);
 rawGroups.forEach((x,k)=>ob("output.profile."+k,norm(strip(payload[k+1]))===norm(strip(instantiate(x)))));
 ob("output.profile.map",norm(cfg.actual_profile)===norm(instantiate(rawProfile)));

 return {schema:"p196-actual13-d1-following-recovered-prefix-v1",status:failures.length?"FAIL_RECOVERY_PREFIX":"PASS_LABELED_RECOVERY_PREFIX",count:checks.length,passed:checks.length-failures.length,failures,checks,selected:I.selected,complete_input:"c99fc45077816ab87a238283eb602f0c968e5cb7",boundary:"Before output.strict20; includes the exact recovered prefix and corrected outer-payload flattening.",first_original_outcome:"ERROR; prefix observation ledger unavailable",whole_main_replay:0,selected_source_changes:0,native_invocations:0};
}