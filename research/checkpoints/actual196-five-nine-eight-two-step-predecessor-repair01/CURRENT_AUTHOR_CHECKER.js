function check296Repair(I,H,R){
 const checks=[];const c=(name,pass)=>checks.push({name,pass:!!pass});
 const names=[...I.old.matchAll(/^(?:private )?theorem (\w+)/gm)].map(x=>x[1]);
 const block=(s,n)=>{let a=s.indexOf("private theorem "+n);if(a<0)a=s.indexOf("theorem "+n);let e=s.slice(a+1).search(/\n(?:private )?theorem /);return e<0?s.slice(a):s.slice(a,a+1+e+1)};
 const header=s=>s.slice(0,s.indexOf(":= by"));
 let f=I.old;for(const x of I.delta.changes){c(x.label+" exact original occurrence",f.split(x.before).length===2);f=f.replace(x.before,x.after)}
 c("whole forward source",f===I.current);
 let b=I.current;for(const x of [...I.delta.changes].reverse()){c(x.label+" exact inverse occurrence",b.split(x.after).length===2);b=b.replace(x.after,x.before)}
 c("whole inverse source",b===I.old);
 c("nine spans",I.delta.changes.length===9);
 c("eight declarations unchanged",JSON.stringify(names)===JSON.stringify([...I.current.matchAll(/^(?:private )?theorem (\w+)/gm)].map(x=>x[1]))&&names.length===8);
 for(const n of names){const oh=header(block(I.old,n)),ch=header(block(I.current,n));c(n+" header",ch===oh.replace("(prefix :","(givenPrefix :"));}
 for(const n of ["image_prefix","first_prefix_options","bad_first_prefix_impossible","actual_five_nine_eight_both_one_impossible"])c(n+" complete body",block(I.old,n)===block(I.current,n));
 const lines=(s,re)=>s.split("\n").filter(x=>re.test(x));
 c("import exact",JSON.stringify(lines(I.old,/^import /))===JSON.stringify(lines(I.current,/^import /)));
 c("options exact",JSON.stringify(lines(I.old,/^set_option /))===JSON.stringify(lines(I.current,/^set_option /)));
 c("queries exact",JSON.stringify(lines(I.old,/^#(?:check|print axioms) /))===JSON.stringify(lines(I.current,/^#(?:check|print axioms) /)));
 c("four queries",lines(I.current,/^#(?:check|print axioms) /).length===4);
 c("audit exact",H.fingerprint(I.audit).git_blob_sha1==="a4e96bbcddfb8a9f1201420531ebeea2831ed685");
 c("no reserved local prefix remains",! /\bprefix\b/.test(R.strip(I.current)));
 c("six renamed local tokens", (R.strip(I.current).match(/\bgivenPrefix\b/g)||[]).length===6);
 c("no new source holes",! /\b(sorry|admit|native_decide)\b/.test(R.strip(I.current)));
 for(const n of ["actual_width_four_positive","nongrowing_prefix","prefix_four","growing_four_frame","prefix_two"])c(n+" exact defining API present",I.api.includes("theorem "+n+" ")||I.api.includes("theorem "+n+"\n"));
 c("all intended API occurrences qualified",! /(?<![.\w])(actual_width_four_positive|nongrowing_prefix|prefix_four|growing_four_frame|prefix_two)\b/.test(R.strip(I.current)));
 for(const [name,x]of Object.entries(I.origins))c(name+" whole pin",JSON.stringify(H.fingerprint(x.body))===JSON.stringify(x.pin));
 c("actual complete error coverage",JSON.stringify([...I.log.matchAll(/\.lean:(\d+):\d+: error:/g)].map(x=>Number(x[1])))===JSON.stringify([35,35,50,112,120,128,137,149,154,174,175,175,236,212,236,208,236,236,237,238]));
 return{checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),native:0,old_scalar_tables:0,old_author_suite:0};
}
