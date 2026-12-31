function verifyExactTacticRepair(x,H){
 const d=JSON.parse(x.delta),fp=s=>H.fingerprint(s),eq=(a,b)=>H.canon(a)===H.canon(b),checks=[],C=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);};
 C("old source exact whole pin",eq(fp(x.before),d.original));
 C("new source exact whole pin",eq(fp(x.after),d.current));
 C("complete unchanged literal audit",eq(fp(x.audit),d.unchanged_full_literal));
 C("exact intended edit count",d.groups.length===x.expected_groups);
 let v=x.before;for(const[gidx,g]of d.groups.entries()){C("unique exact forward span "+gidx,v.split(g.before).length===2);C("only redundant rfl removed "+gidx,g.before===g.after+"    rfl\n");v=v.replace(g.before,g.after);}
 C("complete forward reconstruction",v===x.after);
 for(const[gidx,g]of [...d.groups].reverse().entries()){C("unique inverse span "+gidx,v.split(g.after).length===2);v=v.replace(g.after,g.before);}
 C("complete inverse reconstruction",v===x.before);
 const lines=s=>s.split("\n"),commands=s=>lines(s).filter(l=>/^#/.test(l)),prefix=s=>s.slice(0,s.indexOf("private theorem"));
 C("options imports namespace unchanged",prefix(x.before)===prefix(x.after));
 C("ordered commands unchanged and complete",eq(commands(x.before),commands(x.after))&&commands(x.after).length===x.outputs&&commands(x.audit).length===x.outputs);
 const start=s=>s.search(new RegExp("^(?:private )?theorem "+x.changed+"\\b","m")),span=s=>{const i=start(s);if(i<0)throw Error("Missing changed theorem");const tail=s.slice(i),z=/\n(?=(?:private )?(?:theorem|def)\b|end |#)/.exec(tail);return[i,i+(z?z.index:tail.length)];};
 const [oa,ob]=span(x.before),[na,nb]=span(x.after);
 C("all surrounding declarations exact",x.before.slice(0,oa)===x.after.slice(0,na)&&x.before.slice(ob)===x.after.slice(nb));
 const oldBody=x.before.slice(oa,ob),newBody=x.after.slice(na,nb);
 C("changed theorem complete signature exact",oldBody.slice(0,oldBody.indexOf(":= by"))===newBody.slice(0,newBody.indexOf(":= by")));
 C("no new proof holes or custom axioms",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(x.after.replace(/\/-[\s\S]*?-\//g,"")));
 if(x.compile_log){const errors=lines(x.compile_log).filter(l=>l.includes(": error:"));C("all three measured errors exact",errors.length===3&&[350,354,358].every(n=>errors.some(l=>l.includes(".lean:"+n+":4: error: no goals to be solved"))));C("measured source lines are the removed closing tactics",[350,354,358].every(n=>lines(x.before)[n-1]==="    rfl"));C("old failure independently retained",fp(x.compile_log).git_blob_sha1==="ec3d7f6266008d43bbd2319b49cf927a391b6cc7");}
 return{schema:"p196-root-exact-redundant-tactic-repair-review-v1",status:"PASS_EXACT_SOURCE_REPAIR_NATIVE_PENDING",checks,current_comparisons:checks.length,source:fp(x.after),full_literal_audit:fp(x.audit),native:0,provider_execution:0,old_suites_repeated:false};
}