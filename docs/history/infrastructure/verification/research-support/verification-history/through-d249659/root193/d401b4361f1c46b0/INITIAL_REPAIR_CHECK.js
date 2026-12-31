"use strict";
const H=new Function(I.hash_helper)(),checks=[];
const ok=(id,v)=>checks.push({id,pass:!!v});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const k of ["original_source","selected_source","full","imported"])ok("pin."+k,eq(H.pin(I[k].body),I[k].pin));
const f=I.finding,a=I.original_source.body,b=I.selected_source.body;
ok("exact single original site",a.split(f.original).length===2);
ok("exact forward",a.replace(f.original,f.selected)===b);
ok("exact inverse",b.replace(f.selected,f.original)===a);
ok("three byte delta",H.pin(b).bytes-H.pin(a).bytes===3);
const pub=s=>[...s.matchAll(/^theorem ([A-Za-z0-9_]+)[\s\S]*?(?=:= by)/gm)].map(m=>m[0]);
ok("two entire public headers literal",pub(a).length===2&&eq(pub(a),pub(b)));
ok("all source after private helper literal",a.slice(a.indexOf("\ntheorem actual_one_seven"))===b.slice(b.indexOf("\ntheorem actual_one_seven")));
const module="P196.Direct196Overflow.BOneSevenSevenEightNineSixthBound";
for(const [k,r] of Object.entries(I.plans)){
 ok(k+".original pin",eq(H.pin(r.original.body),r.original.pin));
 ok(k+".selected pin",eq(H.pin(r.body),r.pin));
 const old=JSON.parse(r.original.body),n=JSON.parse(r.body);
 const row=k==="core"?n.targets[0]:n.pending_providers[module];
 ok(k+".selected source pin",eq(row.source,I.selected_source.pin));
 row.source=I.original_source.pin;
 ok(k+".whole inverse only source field",eq(old,n));
 ok(k+".whole124 literal",Object.keys(old.providers).length===124&&eq(old.providers,n.providers));
}
ok("full2 imported2 unchanged",(I.full.body.match(/#print axioms /g)||[]).length===2&&(I.imported.body.match(/#print axioms /g)||[]).length===2);
ok("no target entry",Object.values(I.scope).every(x=>x===0));
return{schema:"p196.17789.static-readiness-repair-checks.v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,scope:I.scope};
